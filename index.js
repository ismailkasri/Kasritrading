try {
  require('dotenv').config();
} catch (_) {}

const fs = require('fs');
const http = require('http');
const path = require('path');
const axios = require('axios');
const _bs58 = require('bs58');
const bs58 = _bs58.default || _bs58;
const { Telegraf, Markup } = require('telegraf');
const {
  Connection,
  Keypair,
  PublicKey,
  Transaction,
  VersionedTransaction,
  LAMPORTS_PER_SOL,
} = require('@solana/web3.js');
const {
  createCloseAccountInstruction,
  TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
} = require('@solana/spl-token');

// ============================================================================
// 1. ENVIRONMENT & SECURITY CONFIGURATION
// ============================================================================
const REQUIRED_ENV = ['BOT_TOKEN', 'ADMIN_ID', 'SOLANA_PRIVATE_KEY', 'RPC_URL'];
for (const key of REQUIRED_ENV) {
  if (!process.env[key] || !process.env[key].trim()) {
    console.error(`[FATAL] Missing required environment variable: ${key}`);
    process.exit(1);
  }
}

const BOT_TOKEN = process.env.BOT_TOKEN.trim();
const ADMIN_ID = String(process.env.ADMIN_ID).trim();
const RPC_URL = process.env.RPC_URL.trim();
const PORT = Number(process.env.PORT || 10000);
const JUPITER_BASE_URL = (process.env.JUPITER_BASE_URL || 'https://api.jup.ag/swap/v1').replace(/\/+$/, '');
const JUPITER_API_KEY = process.env.JUPITER_API_KEY ? process.env.JUPITER_API_KEY.trim() : null;

const WSOL_MINT = 'So11111111111111111111111111111111111111112';
const POSITIONS_FILE = path.resolve(__dirname, 'positions.json');

// Discovery & API Endpoints
const DEXSCREENER_USER_AGENT = 'Mozilla/5.0 (Solana-Helius-Trading-Bot)';
const DEXSCREENER_BOOSTS_URL = 'https://api.dexscreener.com/token-boosts/latest/v1';
const DEXSCREENER_PROFILES_URL = 'https://api.dexscreener.com/token-profiles/latest/v1';
const DEXSCREENER_SEARCH_PUMP_URL = 'https://api.dexscreener.com/latest/dex/search?q=pump';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';
const RUGCHECK_BASE_URL = 'https://api.rugcheck.xyz/v1/tokens';

// Scanner & Anti-429 Guard Settings
const DISCOVERY_INTERVAL_MS = 80 * 1000;       // 80s polling interval
const DEX_MIN_CALL_SPACING_MS = 2000;          // 2s minimum spacing between discovery requests
const DEX_429_COOLDOWN_MS = 90 * 1000;         // 90s cooldown on HTTP 429
const DEXSCREENER_MAX_BATCH = 30;              // Max 30 addresses per /tokens request
const REJECT_COOLDOWN_MS = 15 * 60 * 1000;     // Skip re-checking rejected tokens for 15m
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;    // Memory cleanup every 10m

// Known Solana DEX AMM Vault Authorities (excluded from Top-10 Holder concentration)
const KNOWN_DEX_AUTHORITIES = new Set([
  '5Q544fKrFoe6tsEbD7S8EmxGTJYAKtTVhAW5Q5pge4j1', // Raydium Authority V4
  'GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL', // Raydium CPMM Authority
  '39azUYFWPz3VHgKCf3VChUwbpURdCHRxjWVowf5jUJjg', // Pump.fun Migration / AMM
  'CapuXNQoDviLvU1PxFiizLgPNQCxrsag1uMeyk6zLVps', // Meteora / Vault Authority
  '6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P',  // Pump.fun Program
  'TSLvdd1pWpHVjahSpsvCXUbgwsL3JAcvokwaKt1eokM',  // Pump.fun Mint Authority
  'pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA',  // PumpSwap Program
  '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8', // Raydium V4 Program
  'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C', // Raydium CPMM Program
]);

let wallet;
try {
  const secretKey = bs58.decode(process.env.SOLANA_PRIVATE_KEY.trim());
  wallet = Keypair.fromSecretKey(secretKey);
} catch (err) {
  console.error('[FATAL] Invalid SOLANA_PRIVATE_KEY (must be base58 encoded):', err.message);
  process.exit(1);
}

const connection = new Connection(RPC_URL, {
  commitment: 'confirmed',
  confirmTransactionInitialTimeout: 60000,
});

const bot = new Telegraf(BOT_TOKEN);

// ============================================================================
// 2. BOT STATE & PERSISTENCE (positions.json)
// ============================================================================
const state = {
  autoSniper: false,
  buyAmountSol: 0.1,
  slippageBps: 500, // 5%
  timeStopMinutes: 45, // Configurable 30-60m
  tpMultiplier: 1.5, // +50% Take Profit
  slMultiplier: 0.75, // -25% Stop Loss
};

/** @type {Map<string, object>} */
const activePositions = new Map();
/** @type {Set<string>} */
const seenBoughtMints = new Set();
/** @type {Set<string>} */
const processingTokens = new Set();
/** @type {Set<string>} */
const sellingTokens = new Set();
/** @type {Map<string, number>} */
const rejectedTokensCache = new Map(); // mint -> rejectedAt

// Scanner & DexScreener Anti-429 State
let isScanningDexScreener = false;
let lastDexCallAt = 0;
let dexRateLimitUntil = 0;
let dexRequestLock = Promise.resolve();

function loadPositions() {
  try {
    if (!fs.existsSync(POSITIONS_FILE)) {
      fs.writeFileSync(POSITIONS_FILE, JSON.stringify([], null, 2), 'utf8');
      return;
    }
    const raw = fs.readFileSync(POSITIONS_FILE, 'utf8');
    const list = JSON.parse(raw || '[]');
    if (Array.isArray(list)) {
      for (const pos of list) {
        if (pos && pos.mint) {
          activePositions.set(pos.mint, pos);
          seenBoughtMints.add(pos.mint);
        }
      }
    }
    console.log(`[INIT] Loaded ${activePositions.size} active position(s) from positions.json`);
  } catch (err) {
    console.error('[ERROR] Failed to load positions.json:', err.message);
  }
}

function savePositions() {
  try {
    const tmpFile = `${POSITIONS_FILE}.tmp`;
    const data = Array.from(activePositions.values());
    fs.writeFileSync(tmpFile, JSON.stringify(data, null, 2), 'utf8');
    fs.renameSync(tmpFile, POSITIONS_FILE);
  } catch (err) {
    console.error('[ERROR] Failed to save positions.json:', err.message);
  }
}

// ============================================================================
// 3. HELPER UTILITIES
// ============================================================================
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function escapeHtml(str) {
  return String(str ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function shortMint(mint) {
  if (!mint || mint.length < 10) return mint;
  return `${mint.slice(0, 6)}...${mint.slice(-4)}`;
}

function isValidSolanaAddress(str) {
  if (!str || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(str)) return false;
  try {
    new PublicKey(str);
    return true;
  } catch {
    return false;
  }
}

async function getSolBalance() {
  const lamports = await connection.getBalance(wallet.publicKey, 'confirmed');
  return lamports / LAMPORTS_PER_SOL;
}

async function getWalletTokenBalance(mintAddress) {
  const mintPubkey = new PublicKey(mintAddress);
  const res = await connection.getParsedTokenAccountsByOwner(wallet.publicKey, {
    mint: mintPubkey,
  });

  let totalRaw = 0n;
  let decimals = 6;
  for (const acc of res.value) {
    const info = acc.account.data?.parsed?.info?.tokenAmount;
    if (info) {
      totalRaw += BigInt(info.amount || '0');
      decimals = Number(info.decimals ?? decimals);
    }
  }
  return { raw: totalRaw, decimals, accounts: res.value };
}

function jupiterHeaders() {
  const headers = { 'Content-Type': 'application/json' };
  if (JUPITER_API_KEY) {
    headers['x-api-key'] = JUPITER_API_KEY;
  }
  return headers;
}

async function sendAdminAlert(htmlMessage) {
  try {
    await bot.telegram.sendMessage(ADMIN_ID, htmlMessage, {
      parse_mode: 'HTML',
      disable_web_page_preview: true,
    });
  } catch (err) {
    console.error('[TELEGRAM] Failed to send admin alert:', err.message);
  }
}

async function fetchDexScreenerPairs(mintAddresses) {
  const joined = Array.isArray(mintAddresses) ? mintAddresses.join(',') : mintAddresses;
  const url = `${DEXSCREENER_TOKENS_URL}/${joined}`;
  try {
    const { data } = await axios.get(url, {
      headers: {
        'User-Agent': DEXSCREENER_USER_AGENT,
        Accept: 'application/json',
      },
      timeout: 10000,
    });
    return Array.isArray(data?.pairs) ? data.pairs : [];
  } catch (err) {
    if (err.response?.status === 429) {
      dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
      console.warn(
        `[DEXSCREENER 429] Rate limited on /tokens. Cooling down discovery for ${DEX_429_COOLDOWN_MS / 1000}s...`
      );
    }
    throw err;
  }
}

function pickBestSolanaPair(pairs, mintAddress) {
  const solPairs = pairs.filter(
    (p) =>
      String(p.chainId || '').toLowerCase() === 'solana' &&
      (!mintAddress || p.baseToken?.address === mintAddress)
  );
  if (solPairs.length === 0) return null;
  solPairs.sort((a, b) => Number(b.liquidity?.usd || 0) - Number(a.liquidity?.usd || 0));
  return solPairs[0];
}

async function getSolUsdPrice() {
  try {
    const pairs = await fetchDexScreenerPairs(WSOL_MINT);
    const best = pickBestSolanaPair(pairs, WSOL_MINT);
    return Number(best?.priceUsd || 0);
  } catch {
    return 0;
  }
}

// ============================================================================
// 4. TOKEN DISCOVERY SCANNER (Boosts + Profiles + Organic Search)
// ============================================================================
function dexScreenerGet(url) {
  const run = async () => {
    try {
      const now = Date.now();
      if (now < dexRateLimitUntil) {
        const waitSec = Math.ceil((dexRateLimitUntil - now) / 1000);
        console.log(`[SCANNER] Skipping DexScreener call (429 cooldown: ${waitSec}s left)`);
        return null;
      }

      const elapsed = now - lastDexCallAt;
      if (elapsed < DEX_MIN_CALL_SPACING_MS) {
        await sleep(DEX_MIN_CALL_SPACING_MS - elapsed);
      }

      if (Date.now() < dexRateLimitUntil) {
        return null;
      }

      lastDexCallAt = Date.now();
      const response = await axios.get(url, {
        headers: {
          'User-Agent': DEXSCREENER_USER_AGENT,
          Accept: 'application/json',
        },
        timeout: 8000,
      });

      return response.data;
    } catch (err) {
      if (err.response?.status === 429) {
        dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
        console.warn(
          `[SCANNER] DexScreener 429 Too Many Requests. Cooling down for ${DEX_429_COOLDOWN_MS / 1000}s...`
        );
      } else {
        console.error('[SCANNER] DexScreener request failed:', err.message);
      }
      return null;
    }
  };

  const next = dexRequestLock.then(run, run);
  dexRequestLock = next.catch(() => null);
  return next;
}

function mergeSolanaPairsIntoMap(pairs, targetMap) {
  if (!Array.isArray(pairs)) return;

  for (const pair of pairs) {
    if (String(pair?.chainId || '').toLowerCase() !== 'solana') continue;
    const mint = pair?.baseToken?.address;
    if (!mint) continue;

    const liquidityUsd = Number(pair?.liquidity?.usd) || 0;
    const volumeH1 = Number(pair?.volume?.h1) || 0;
    const existing = targetMap.get(mint);

    if (
      !existing ||
      liquidityUsd > existing.liquidityUsd ||
      (liquidityUsd === existing.liquidityUsd && volumeH1 > existing.volumeH1)
    ) {
      targetMap.set(mint, {
        mint,
        pairAddress: pair.pairAddress || '',
        dexId: String(pair.dexId || '').toLowerCase(),
        name: pair?.baseToken?.name || 'Unknown Token',
        symbol: pair?.baseToken?.symbol || 'UNKNOWN',
        priceUsd: Number(pair.priceUsd) || 0,
        marketCapUsd: Number(pair.marketCap) || Number(pair.fdv) || 0,
        fdv: Number(pair.fdv) || Number(pair.marketCap) || 0,
        liquidityUsd,
        volumeH1,
        buysH1: Number(pair?.txns?.h1?.buys) || 0,
        sellsH1: Number(pair?.txns?.h1?.sells) || 0,
        pairCreatedAt: Number(pair.pairCreatedAt) || 0,
      });
    }
  }
}

async function fetchSolanaPairsBatch(mints) {
  const bestPairsByMint = new Map();
  try {
    if (!Array.isArray(mints) || mints.length === 0) return bestPairsByMint;

    const batch = [...new Set(mints.filter(Boolean))].slice(0, DEXSCREENER_MAX_BATCH);
    if (batch.length === 0) return bestPairsByMint;

    const data = await dexScreenerGet(`${DEXSCREENER_TOKENS_URL}/${batch.join(',')}`);
    mergeSolanaPairsIntoMap(data?.pairs, bestPairsByMint);
  } catch (err) {
    console.error('[SCANNER] Error in fetchSolanaPairsBatch:', err.message);
  }
  return bestPairsByMint;
}

async function discoverAndBatchSolanaPairs() {
  const allPairsMap = new Map();

  try {
    const boostsData = await dexScreenerGet(DEXSCREENER_BOOSTS_URL);
    const profilesData = await dexScreenerGet(DEXSCREENER_PROFILES_URL);
    const organicSearchData = await dexScreenerGet(DEXSCREENER_SEARCH_PUMP_URL);

    const now = Date.now();
    const isEligibleForBatch = (mint) => {
      if (!mint || activePositions.has(mint) || seenBoughtMints.has(mint)) return false;
      const rejectedAt = rejectedTokensCache.get(mint);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) return false;
      return true;
    };

    const priorityMints = new Set();
    const addMintsFromList = (list) => {
      if (!Array.isArray(list)) return;
      for (const item of list) {
        if (String(item?.chainId || '').toLowerCase() !== 'solana' || !item?.tokenAddress) continue;
        const mint = String(item.tokenAddress).trim();
        if (isEligibleForBatch(mint)) {
          priorityMints.add(mint);
        }
      }
    };

    addMintsFromList(boostsData);
    addMintsFromList(profilesData);

    const organicPairs = Array.isArray(organicSearchData?.pairs) ? organicSearchData.pairs : [];
    mergeSolanaPairsIntoMap(organicPairs, allPairsMap);

    const combinedBatchMints = [...priorityMints];
    for (const pair of organicPairs) {
      if (String(pair?.chainId || '').toLowerCase() !== 'solana') continue;
      const mint = pair?.baseToken?.address;
      if (isEligibleForBatch(mint) && !priorityMints.has(mint)) {
        combinedBatchMints.push(mint);
      }
    }

    if (combinedBatchMints.length > 0) {
      const batchPairs = await fetchSolanaPairsBatch(combinedBatchMints);
      for (const [mint, pairObj] of batchPairs.entries()) {
        allPairsMap.set(mint, pairObj);
      }
    }
  } catch (err) {
    console.error('[SCANNER] Error in discoverAndBatchSolanaPairs:', err.message);
  }

  return allPairsMap;
}

async function scanForNewTokens() {
  if (!state.autoSniper || isScanningDexScreener) return;
  isScanningDexScreener = true;

  try {
    const pairsMap = await discoverAndBatchSolanaPairs();
    if (pairsMap.size === 0) return;

    const now = Date.now();
    const candidates = [];

    for (const pair of pairsMap.values()) {
      if (
        !pair.mint ||
        activePositions.has(pair.mint) ||
        seenBoughtMints.has(pair.mint) ||
        processingTokens.has(pair.mint)
      ) {
        continue;
      }

      const rejectedAt = rejectedTokensCache.get(pair.mint);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) continue;

      if (!pair.pairCreatedAt) continue;
      const ageMinutes = (now - pair.pairCreatedAt) / 60000;
      if (ageMinutes >= 30) {
        rejectedTokensCache.set(pair.mint, now);
        continue;
      }

      candidates.push(pair);
    }

    // Prioritize highest 1h volume candidates first
    candidates.sort((a, b) => b.volumeH1 - a.volumeH1);
    console.log(
      `[SCANNER] Discovered ${pairsMap.size} Solana pairs | Forwarding ${candidates.length} candidate(s) (<30m) to Sniper Filter`
    );

    for (const candidate of candidates) {
      if (!state.autoSniper) break;
      await onNewTokenDetected(candidate.mint);
      await sleep(350);
    }
  } catch (err) {
    console.error('[SCANNER] Error in scanForNewTokens:', err.message);
  } finally {
    isScanningDexScreener = false;
  }
}

function startDiscoverySchedulers() {
  setTimeout(() => {
    scanForNewTokens();
  }, 3000);

  setInterval(() => {
    scanForNewTokens();
  }, DISCOVERY_INTERVAL_MS);

  setInterval(() => {
    try {
      const now = Date.now();
      let clearedRejects = 0;

      for (const [mint, rejectedAt] of rejectedTokensCache.entries()) {
        if (now - rejectedAt > REJECT_COOLDOWN_MS) {
          rejectedTokensCache.delete(mint);
          clearedRejects++;
        }
      }

      console.log(
        `[CLEANUP] Cleared ${clearedRejects} expired rejections | Sniper: ${
          state.autoSniper ? 'ON' : 'OFF'
        } | Active Positions: ${activePositions.size}`
      );
    } catch (err) {
      console.error('[CLEANUP] Error:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);

  console.log(`[SCANNER] Discovery scheduler started (every ${DISCOVERY_INTERVAL_MS / 1000}s)`);
}

// ============================================================================
// 5. STRICT 9-POINT TOKEN FILTER ENGINE
// ============================================================================
async function passesStrictFilters(mintAddress) {
  const logReject = (reason) => {
    console.log(`[FILTER REJECT] ${mintAddress} -> ${reason}`);
    rejectedTokensCache.set(mintAddress, Date.now());
    return false;
  };

  // --- A. DexScreener Checks (1 - 5) ---
  let allPairs;
  try {
    allPairs = await fetchDexScreenerPairs(mintAddress);
  } catch (err) {
    return logReject(`DexScreener API error: ${err.message}`);
  }

  const pair = pickBestSolanaPair(allPairs, mintAddress);
  if (!pair) {
    return logReject('No Solana DEX pair found on DexScreener');
  }

  // 1. Token Age < 30 minutes
  if (!pair.pairCreatedAt) {
    return logReject('Filter #1 Failed: Missing pairCreatedAt');
  }
  const ageMinutes = (Date.now() - Number(pair.pairCreatedAt)) / 60000;
  if (ageMinutes >= 30) {
    return logReject(`Filter #1 Failed: Token age ${ageMinutes.toFixed(1)}m >= 30m`);
  }

  // 2. Market Cap between $50,000 and $300,000
  const marketCap = Number(pair.marketCap ?? pair.fdv ?? 0);
  if (marketCap < 50000 || marketCap > 300000) {
    return logReject(`Filter #2 Failed: Market Cap $${marketCap.toLocaleString()} outside $50k-$300k`);
  }

  // 3. Liquidity > $20,000
  const liquidityUsd = Number(pair.liquidity?.usd ?? 0);
  if (liquidityUsd <= 20000) {
    return logReject(`Filter #3 Failed: Liquidity $${liquidityUsd.toLocaleString()} <= $20,000`);
  }

  // 4. 1h Volume > 3x FDV
  const fdv = Number(pair.fdv ?? pair.marketCap ?? 0);
  const volumeH1 = Number(pair.volume?.h1 ?? 0);
  if (fdv <= 0 || volumeH1 <= fdv * 3) {
    return logReject(
      `Filter #4 Failed: 1h Volume ($${volumeH1.toLocaleString()}) <= 3x FDV ($${(fdv * 3).toLocaleString()})`
    );
  }

  // 5. 1h Buy Ratio > 60%
  const buysH1 = Number(pair.txns?.h1?.buys ?? 0);
  const sellsH1 = Number(pair.txns?.h1?.sells ?? 0);
  const totalTxnsH1 = buysH1 + sellsH1;
  const buyRatio = totalTxnsH1 > 0 ? buysH1 / totalTxnsH1 : 0;
  if (totalTxnsH1 === 0 || buyRatio <= 0.6) {
    return logReject(
      `Filter #5 Failed: 1h Buy Ratio ${(buyRatio * 100).toFixed(1)}% <= 60% (${buysH1}B/${sellsH1}S)`
    );
  }

  // --- B. RugCheck API Fetch (Used for LP exclusion + Checks 7, 8, 9) ---
  let rugReport;
  try {
    const { data } = await axios.get(`${RUGCHECK_BASE_URL}/${mintAddress}/report`, {
      timeout: 12000,
      headers: {
        'User-Agent': DEXSCREENER_USER_AGENT,
        Accept: 'application/json',
      },
    });
    rugReport = data;
  } catch (err) {
    return logReject(`RugCheck API error: ${err.message}`);
  }

  if (!rugReport || typeof rugReport !== 'object') {
    return logReject('RugCheck returned empty or invalid report');
  }

  if (rugReport.rugged === true) {
    return logReject('RugCheck flagged token as RUGGED');
  }

  // Build LP exclusion set from DexScreener pairs + RugCheck markets
  const lpExcludedSet = new Set(KNOWN_DEX_AUTHORITIES);
  for (const p of allPairs) {
    if (p.pairAddress) lpExcludedSet.add(p.pairAddress);
  }
  const markets = Array.isArray(rugReport.markets) ? rugReport.markets : [];
  for (const m of markets) {
    if (m.pubkey) lpExcludedSet.add(m.pubkey);
    if (m.liquidityA) lpExcludedSet.add(m.liquidityA);
    if (m.liquidityB) lpExcludedSet.add(m.liquidityB);
  }

  // --- C. Helius RPC On-Chain Check (6. Top 10 Holders < 20%) ---
  let totalSupplyRaw = 0n;
  try {
    const mintPubkey = new PublicKey(mintAddress);
    const [largestRes, supplyRes] = await Promise.all([
      connection.getTokenLargestAccounts(mintPubkey, 'confirmed'),
      connection.getTokenSupply(mintPubkey, 'confirmed'),
    ]);

    totalSupplyRaw = BigInt(supplyRes?.value?.amount || '0');
    if (totalSupplyRaw <= 0n) {
      return logReject('Filter #6 Failed: Token supply is 0 on-chain');
    }

    const largestAccounts = largestRes?.value || [];
    const accountPubkeys = largestAccounts.map((a) => a.address);
    const parsedInfos = accountPubkeys.length
      ? await connection.getMultipleParsedAccounts(accountPubkeys, { commitment: 'confirmed' })
      : { value: [] };

    const nonLpHolders = [];
    for (let i = 0; i < largestAccounts.length; i++) {
      const acc = largestAccounts[i];
      const addrStr = acc.address.toBase58();
      const parsedOwner = parsedInfos.value[i]?.data?.parsed?.info?.owner;

      if (lpExcludedSet.has(addrStr) || (parsedOwner && lpExcludedSet.has(parsedOwner))) {
        continue; // Exclude LP pool vault/address
      }
      nonLpHolders.push(BigInt(acc.amount || '0'));
      if (nonLpHolders.length >= 10) break;
    }

    const top10SumRaw = nonLpHolders.reduce((sum, val) => sum + val, 0n);
    const top10Pct = Number((top10SumRaw * 10000n) / totalSupplyRaw) / 100;

    if (top10Pct >= 20) {
      return logReject(`Filter #6 Failed: Top 10 non-LP holders own ${top10Pct.toFixed(2)}% (>= 20%)`);
    }
  } catch (err) {
    return logReject(`Filter #6 Failed (Helius RPC error): ${err.message}`);
  }

  // --- D. RugCheck Filters (7, 8, 9) ---
  const risks = Array.isArray(rugReport.risks) ? rugReport.risks : [];

  // 7. LP Status: 100% Locked or Burned
  let maxLpLockedPct = Number(rugReport.lpLockedPct ?? 0);
  for (const m of markets) {
    const pct = Number(m.lp?.lpLockedPct ?? 0);
    if (pct > maxLpLockedPct) maxLpLockedPct = pct;
  }

  const hasUnlockedLpRisk = risks.some((r) => {
    const text = `${r.name || ''} ${r.description || ''}`.toLowerCase();
    return (
      (text.includes('lp') || text.includes('liquidity')) &&
      (text.includes('unlocked') || text.includes('not locked') || text.includes('low amount of lp'))
    );
  });

  if (maxLpLockedPct < 99.9 || hasUnlockedLpRisk) {
    return logReject(
      `Filter #7 Failed: LP not 100% locked/burned (lpLockedPct=${maxLpLockedPct.toFixed(2)}%, riskFlag=${hasUnlockedLpRisk})`
    );
  }

  // 8. Dev Holding: Creator/Dev has sold (0% or < 1%)
  const creatorAddr = rugReport.creator || null;
  let devPct = 0;

  if (rugReport.creatorBalance !== undefined && rugReport.creatorBalance !== null && totalSupplyRaw > 0n) {
    try {
      const creatorRaw = BigInt(String(rugReport.creatorBalance));
      devPct = Number((creatorRaw * 10000n) / totalSupplyRaw) / 100;
    } catch {
      devPct = 0;
    }
  }

  if (creatorAddr && Array.isArray(rugReport.topHolders)) {
    for (const h of rugReport.topHolders) {
      if (h.owner === creatorAddr || h.address === creatorAddr) {
        const holderPct = Number(h.pct ?? 0);
        if (holderPct > devPct) devPct = holderPct;
      }
    }
  }

  if (creatorAddr && isValidSolanaAddress(creatorAddr) && totalSupplyRaw > 0n) {
    try {
      const creatorAccounts = await connection.getParsedTokenAccountsByOwner(
        new PublicKey(creatorAddr),
        { mint: new PublicKey(mintAddress) },
        'confirmed'
      );
      let onChainCreatorRaw = 0n;
      for (const acc of creatorAccounts.value) {
        onChainCreatorRaw += BigInt(acc.account.data?.parsed?.info?.tokenAmount?.amount || '0');
      }
      const onChainDevPct = Number((onChainCreatorRaw * 10000n) / totalSupplyRaw) / 100;
      if (onChainDevPct > devPct) devPct = onChainDevPct;
    } catch {
      // Fallback to RugCheck creator balance if RPC query fails
    }
  }

  const hasDevRisk = risks.some((r) => {
    const text = `${r.name || ''} ${r.description || ''}`.toLowerCase();
    return (text.includes('creator') || text.includes('dev')) && r.level === 'danger';
  });

  if (devPct >= 1 || hasDevRisk) {
    return logReject(`Filter #8 Failed: Creator/Dev holds ${devPct.toFixed(2)}% (>= 1%) or flagged danger`);
  }

  // 9. No Bundles / Insider Cluster Warnings
  const insiderNetworks = Array.isArray(rugReport.insiderNetworks) ? rugReport.insiderNetworks : [];
  const graphInsiders = Number(rugReport.graphInsidersDetected ?? 0);
  const hasInsiderHolder = Array.isArray(rugReport.topHolders)
    ? rugReport.topHolders.some((h) => h.insider === true)
    : false;
  const hasBundleOrInsiderRisk = risks.some((r) => {
    const text = `${r.name || ''} ${r.description || ''}`.toLowerCase();
    return (
      text.includes('bundle') ||
      text.includes('insider') ||
      text.includes('cluster') ||
      text.includes('sybil')
    );
  });

  if (insiderNetworks.length > 0 || graphInsiders > 0 || hasInsiderHolder || hasBundleOrInsiderRisk) {
    return logReject(
      `Filter #9 Failed: Bundle/Insider cluster detected (networks=${insiderNetworks.length}, graph=${graphInsiders}, insiderHolder=${hasInsiderHolder}, risk=${hasBundleOrInsiderRisk})`
    );
  }

  console.log(
    `[FILTER PASS] ${mintAddress} (${pair.baseToken?.symbol || 'UNKNOWN'}) | MC: $${marketCap.toLocaleString()} | Liq: $${liquidityUsd.toLocaleString()} | Vol1h: $${volumeH1.toLocaleString()} | BuyRatio: ${(buyRatio * 100).toFixed(1)}%`
  );
  return { passed: true, pair };
}

// ============================================================================
// 6. JUPITER SWAP EXECUTION (BUY, SELL & AUTO RENT RECLAIM)
// ============================================================================
async function signAndSendJupiterSwap(quoteResponse) {
  const { data: swapData } = await axios.post(
    `${JUPITER_BASE_URL}/swap`,
    {
      quoteResponse,
      userPublicKey: wallet.publicKey.toBase58(),
      wrapAndUnwrapSol: true,
      dynamicComputeUnitLimit: true,
      prioritizationFeeLamports: {
        priorityLevelWithMaxLamports: {
          maxLamports: 1_000_000, // Dynamic priority fee capped at 0.001 SOL
          priorityLevel: 'high',
        },
      },
    },
    {
      headers: jupiterHeaders(),
      timeout: 15000,
    }
  );

  if (!swapData || !swapData.swapTransaction) {
    throw new Error('Jupiter /swap response missing swapTransaction');
  }

  const txBuffer = Buffer.from(swapData.swapTransaction, 'base64');
  const transaction = VersionedTransaction.deserialize(txBuffer);
  transaction.sign([wallet]);

  const latestBlockhash = await connection.getLatestBlockhash('confirmed');
  const txid = await connection.sendRawTransaction(transaction.serialize(), {
    skipPreflight: true,
    maxRetries: 3,
  });

  const confirmation = await connection.confirmTransaction(
    {
      signature: txid,
      blockhash: latestBlockhash.blockhash,
      lastValidBlockHeight: latestBlockhash.lastValidBlockHeight,
    },
    'confirmed'
  );

  if (confirmation.value?.err) {
    throw new Error(`On-chain tx failed: ${JSON.stringify(confirmation.value.err)} | tx: ${txid}`);
  }

  return txid;
}

async function reclaimEmptyTokenAccountsRent(mintAddress) {
  const mintPubkey = new PublicKey(mintAddress);
  const tokenAccountsRes = await connection.getParsedTokenAccountsByOwner(
    wallet.publicKey,
    { mint: mintPubkey },
    'confirmed'
  );

  const emptyAccounts = [];
  let expectedLamports = 0;

  for (const acc of tokenAccountsRes.value) {
    const rawAmount = BigInt(acc.account.data?.parsed?.info?.tokenAmount?.amount || '0');
    if (rawAmount === 0n) {
      const ownerProgram = acc.account.owner;
      const programId =
        ownerProgram && ownerProgram.equals(TOKEN_2022_PROGRAM_ID)
          ? TOKEN_2022_PROGRAM_ID
          : TOKEN_PROGRAM_ID;

      emptyAccounts.push({ pubkey: acc.pubkey, programId });
      expectedLamports += Number(acc.account.lamports || 0);
    }
  }

  if (emptyAccounts.length === 0) {
    return { closedCount: 0, rentReclaimedSol: 0, closeTxid: null };
  }

  const closeTx = new Transaction();
  for (const item of emptyAccounts) {
    closeTx.add(
      createCloseAccountInstruction(
        item.pubkey,       // Empty SPL Token Account to close
        wallet.publicKey,  // Destination for reclaimed SOL rent
        wallet.publicKey,  // Authority / Owner
        [],                // Multi-signers
        item.programId     // SPL Token or Token-2022 program ID
      )
    );
  }

  const latestBlockhash = await connection.getLatestBlockhash('confirmed');
  closeTx.recentBlockhash = latestBlockhash.blockhash;
  closeTx.feePayer = wallet.publicKey;
  closeTx.sign(wallet);

  const closeTxid = await connection.sendRawTransaction(closeTx.serialize(), {
    skipPreflight: false,
    maxRetries: 3,
  });

  const confirmation = await connection.confirmTransaction(
    {
      signature: closeTxid,
      blockhash: latestBlockhash.blockhash,
      lastValidBlockHeight: latestBlockhash.lastValidBlockHeight,
    },
    'confirmed'
  );

  if (confirmation.value?.err) {
    throw new Error(`CloseAccount tx failed: ${JSON.stringify(confirmation.value.err)}`);
  }

  const rentReclaimedSol = expectedLamports / LAMPORTS_PER_SOL;
  console.log(
    `[RENT RECLAIM] Closed ${emptyAccounts.length} empty account(s) for ${mintAddress} -> +${rentReclaimedSol.toFixed(6)} SOL (${closeTxid})`
  );

  return {
    closedCount: emptyAccounts.length,
    rentReclaimedSol,
    closeTxid,
  };
}

async function executeBuy(mintAddress, amountSol, source = 'auto', prefetchedPair = null) {
  const solBalance = await getSolBalance();
  if (solBalance < amountSol + 0.01) {
    throw new Error(
      `Insufficient SOL balance (${solBalance.toFixed(4)} SOL) for ${amountSol} SOL buy + fee buffer`
    );
  }

  const amountLamports = Math.floor(amountSol * LAMPORTS_PER_SOL);
  const { data: quote } = await axios.get(`${JUPITER_BASE_URL}/quote`, {
    params: {
      inputMint: WSOL_MINT,
      outputMint: mintAddress,
      amount: amountLamports,
      slippageBps: state.slippageBps,
      restrictIntermediateTokens: 'true',
    },
    headers: jupiterHeaders(),
    timeout: 12000,
  });

  if (!quote || !quote.outAmount) {
    throw new Error('Jupiter failed to return a valid buy quote');
  }

  const txid = await signAndSendJupiterSwap(quote);

  await sleep(1200);
  let { raw: walletRaw, decimals } = await getWalletTokenBalance(mintAddress);
  if (walletRaw === 0n) {
    walletRaw = BigInt(quote.outAmount);
  }

  let pair = prefetchedPair;
  if (!pair) {
    try {
      const pairs = await fetchDexScreenerPairs(mintAddress);
      pair = pickBestSolanaPair(pairs, mintAddress);
    } catch {
      // Non-fatal
    }
  }

  const symbol = pair?.baseToken?.symbol || shortMint(mintAddress);
  let entryPriceUsd = Number(pair?.priceUsd || 0);

  // Fallback USD entry price calculation via SOL/USD if DexScreener hasn't indexed price yet
  if (entryPriceUsd <= 0 && walletRaw > 0n) {
    const solUsd = await getSolUsdPrice();
    const tokensUi = Number(walletRaw) / Math.pow(10, decimals);
    if (solUsd > 0 && tokensUi > 0) {
      entryPriceUsd = (amountSol * solUsd) / tokensUi;
    }
  }

  const existing = activePositions.get(mintAddress);
  let mergedEntryPriceUsd = entryPriceUsd;
  if (existing && existing.entryPriceUsd > 0 && entryPriceUsd > 0) {
    const prevSol = existing.entrySolSpent || amountSol;
    mergedEntryPriceUsd =
      (existing.entryPriceUsd * prevSol + entryPriceUsd * amountSol) / (prevSol + amountSol);
  } else if (entryPriceUsd <= 0) {
    mergedEntryPriceUsd = existing?.entryPriceUsd || 0;
  }

  const position = {
    mint: mintAddress,
    symbol,
    entryPriceUsd: mergedEntryPriceUsd,
    entrySolSpent: (existing?.entrySolSpent || 0) + amountSol,
    tokenAmountRaw: walletRaw.toString(),
    decimals,
    entryTimestamp: existing?.entryTimestamp || Date.now(),
    buyTx: txid,
    source,
    lastPriceUsd: entryPriceUsd > 0 ? entryPriceUsd : existing?.lastPriceUsd || 0,
    lastPnlPct: 0,
  };

  activePositions.set(mintAddress, position);
  seenBoughtMints.add(mintAddress);
  savePositions();

  console.log(
    `[POSITION REGISTERED] ${symbol} (${mintAddress}) | Source: ${source} | Entry: $${
      position.entryPriceUsd ? position.entryPriceUsd.toPrecision(5) : 'N/A'
    } | Active Positions: ${activePositions.size}`
  );

  return { txid, position };
}

async function executeSell(mintAddress, percentage = 100, reason = 'Manual Sell') {
  if (sellingTokens.has(mintAddress)) {
    throw new Error(`Sell already in progress for ${mintAddress}`);
  }
  sellingTokens.add(mintAddress);

  try {
    const position = activePositions.get(mintAddress);
    const { raw: onChainRaw } = await getWalletTokenBalance(mintAddress);

    const effectiveRaw = onChainRaw > 0n ? onChainRaw : BigInt(position?.tokenAmountRaw || '0');
    if (effectiveRaw <= 0n) {
      activePositions.delete(mintAddress);
      savePositions();
      throw new Error('Zero token balance found on-chain; removed stale position.');
    }

    const sellAmountRaw =
      percentage >= 100 ? effectiveRaw : (effectiveRaw * BigInt(percentage)) / 100n;
    if (sellAmountRaw <= 0n) {
      throw new Error('Calculated sell amount is 0');
    }

    const { data: quote } = await axios.get(`${JUPITER_BASE_URL}/quote`, {
      params: {
        inputMint: mintAddress,
        outputMint: WSOL_MINT,
        amount: sellAmountRaw.toString(),
        slippageBps: state.slippageBps,
      },
      headers: jupiterHeaders(),
      timeout: 12000,
    });

    if (!quote || !quote.outAmount) {
      throw new Error('Jupiter failed to return a valid sell quote');
    }

    const txid = await signAndSendJupiterSwap(quote);
    const solReceived = Number(quote.outAmount) / LAMPORTS_PER_SOL;

    let pnlText = '';
    if (position && position.entryPriceUsd > 0 && position.lastPriceUsd > 0) {
      const pnl = ((position.lastPriceUsd - position.entryPriceUsd) / position.entryPriceUsd) * 100;
      pnlText = `${pnl >= 0 ? '+' : ''}${pnl.toFixed(2)}%`;
    }

    let rentInfo = { closedCount: 0, rentReclaimedSol: 0, closeTxid: null };

    if (percentage >= 100) {
      activePositions.delete(mintAddress);

      // Automatically close empty SPL Token Account(s) & reclaim ~0.002039 SOL rent
      try {
        await sleep(1200);
        rentInfo = await reclaimEmptyTokenAccountsRent(mintAddress);
      } catch (rentErr) {
        console.warn(`[RENT RECLAIM WARN] ${mintAddress}: ${rentErr.message}`);
      }
    } else if (position) {
      const remaining = effectiveRaw - sellAmountRaw;
      position.tokenAmountRaw = (remaining > 0n ? remaining : 0n).toString();
      if (remaining <= 0n) activePositions.delete(mintAddress);
    }
    savePositions();

    const symbol = escapeHtml(position?.symbol || shortMint(mintAddress));
    let rentLine = '';
    if (percentage >= 100 && rentInfo.closedCount > 0 && rentInfo.closeTxid) {
      rentLine =
        `♻️ <b>Rent Reclaimed:</b> +${rentInfo.rentReclaimedSol.toFixed(6)} SOL ` +
        `(<a href="https://solscan.io/tx/${rentInfo.closeTxid}">Close Tx</a>)\n`;
    }

    const alertMsg =
      `🔔 <b>POSITION SOLD (${percentage}%)</b>\n\n` +
      `🪙 <b>Token:</b> ${symbol} (<code>${mintAddress}</code>)\n` +
      `📌 <b>Reason:</b> ${escapeHtml(reason)}\n` +
      (pnlText ? `📈 <b>Est. PnL:</b> ${pnlText}\n` : '') +
      `💰 <b>Est. SOL Received:</b> ${solReceived.toFixed(4)} SOL\n` +
      rentLine +
      `🔗 <a href="https://solscan.io/tx/${txid}">View Swap on Solscan</a>`;

    await sendAdminAlert(alertMsg);
    return { txid, solReceived, pnlText, ...rentInfo };
  } finally {
    sellingTokens.delete(mintAddress);
  }
}

// ============================================================================
// 7. 3-SECOND POSITION MONITOR (TP / SL / TIME-STOP FOR AUTO & MANUAL BUYS)
// ============================================================================
let monitorRunning = false;

async function monitorPositionsTick() {
  if (monitorRunning || activePositions.size === 0) return;
  monitorRunning = true;

  try {
    const mints = Array.from(activePositions.keys());
    let pairs = [];
    if (Date.now() >= dexRateLimitUntil) {
      try {
        for (let i = 0; i < mints.length; i += 30) {
          const chunk = mints.slice(i, i + 30);
          const chunkPairs = await fetchDexScreenerPairs(chunk);
          pairs.push(...chunkPairs);
        }
      } catch (err) {
        console.warn('[MONITOR] DexScreener price fetch warning:', err.message);
      }
    }

    const now = Date.now();
    const timeStopMs = state.timeStopMinutes * 60 * 1000;

    for (const [mint, pos] of Array.from(activePositions.entries())) {
      if (sellingTokens.has(mint)) continue;

      const pair = pickBestSolanaPair(pairs, mint);
      const currentPriceUsd = Number(pair?.priceUsd || 0);
      if (currentPriceUsd > 0) {
        pos.lastPriceUsd = currentPriceUsd;
        if (pos.entryPriceUsd <= 0) {
          pos.entryPriceUsd = currentPriceUsd;
          savePositions();
        }
      }

      const elapsedMs = now - Number(pos.entryTimestamp || now);
      let exitReason = null;

      if (pos.entryPriceUsd > 0 && currentPriceUsd > 0) {
        const ratio = currentPriceUsd / pos.entryPriceUsd;
        pos.lastPnlPct = (ratio - 1) * 100;

        if (ratio >= state.tpMultiplier) {
          exitReason = `Take Profit (+50% Target Hit | ${pos.lastPnlPct.toFixed(2)}%)`;
        } else if (ratio <= state.slMultiplier) {
          exitReason = `Stop Loss (-25% Triggered | ${pos.lastPnlPct.toFixed(2)}%)`;
        }
      }

      if (!exitReason && elapsedMs >= timeStopMs) {
        exitReason = `Time-Stop (${state.timeStopMinutes}m Elapsed)`;
      }

      if (exitReason) {
        console.log(`[EXIT TRIGGER] ${mint} (${pos.source || 'auto'}) -> ${exitReason}`);
        try {
          await executeSell(mint, 100, exitReason);
        } catch (err) {
          console.error(`[EXIT ERROR] Failed auto-sell for ${mint}:`, err.message);
          await sendAdminAlert(
            `⚠️ <b>AUTO-SELL FAILED</b>\nToken: <code>${mint}</code>\nReason: ${escapeHtml(
              exitReason
            )}\nError: <code>${escapeHtml(err.message)}</code>`
          );
        }
      }
    }
  } finally {
    monitorRunning = false;
  }
}

setInterval(monitorPositionsTick, 3000);

// ============================================================================
// 8. TELEGRAM BOT MIDDLEWARE & INTERACTIVE MEVX-STYLE UI
// ============================================================================

// Strict ADMIN_ID Access Control Middleware
bot.use(async (ctx, next) => {
  const userId = ctx.from?.id ? String(ctx.from.id) : null;
  if (!userId || userId !== ADMIN_ID) {
    console.warn(`[SECURITY] Blocked unauthorized access from Telegram ID: ${userId}`);
    return;
  }
  return next();
});

function buildMainKeyboard() {
  const sniperLabel = state.autoSniper ? '🟢 Sniper: ON' : '🔴 Sniper: OFF';
  return Markup.inlineKeyboard([
    [Markup.button.callback('💳 Wallets', 'menu_wallets'), Markup.button.callback(sniperLabel, 'toggle_sniper')],
    [Markup.button.callback('🛠️ Settings', 'menu_settings'), Markup.button.callback('📊 Active Positions', 'menu_positions')],
  ]);
}

async function buildDashboardText() {
  let solBalance = 0;
  try {
    solBalance = await getSolBalance();
  } catch {
    solBalance = 0;
  }

  return (
    `⚡ <b>Solana Memecoin Sniper</b>\n\n` +
    `🔑 <b>Wallet:</b> <code>${wallet.publicKey.toBase58()}</code>\n` +
    `💰 <b>Balance:</b> <b>${solBalance.toFixed(4)} SOL</b>\n\n` +
    `<b>Current Configuration:</b>\n` +
    `• Sniper Mode: <b>${state.autoSniper ? '🟢 ON' : '🔴 OFF'}</b>\n` +
    `• Buy Amount: <b>${state.buyAmountSol} SOL</b>\n` +
    `• Slippage: <b>${(state.slippageBps / 100).toFixed(1)}%</b>\n` +
    `• TP / SL: <b>+50% (1.5x) / -25%</b>\n` +
    `• Time-Stop: <b>${state.timeStopMinutes} mins</b>\n` +
    `• Active Positions: <b>${activePositions.size}</b>\n\n` +
    `💡 <i>Paste any Solana Contract Address (CA) in chat for an instant manual buy (auto-tracked with TP/SL/Time-Stop).</i>`
  );
}

async function safeEditOrReply(ctx, text, keyboard) {
  try {
    if (ctx.callbackQuery) {
      await ctx.editMessageText(text, {
        parse_mode: 'HTML',
        disable_web_page_preview: true,
        ...keyboard,
      });
    } else {
      await ctx.reply(text, {
        parse_mode: 'HTML',
        disable_web_page_preview: true,
        ...keyboard,
      });
    }
  } catch (err) {
    if (!err.message?.includes('message is not modified')) {
      console.error('[UI ERROR]', err.message);
    }
  }
}

bot.start(async (ctx) => {
  const text = await buildDashboardText();
  await safeEditOrReply(ctx, text, buildMainKeyboard());
});

bot.action('menu_home', async (ctx) => {
  await ctx.answerCbQuery();
  const text = await buildDashboardText();
  await safeEditOrReply(ctx, text, buildMainKeyboard());
});

bot.action('menu_wallets', async (ctx) => {
  await ctx.answerCbQuery('Fetching live balance...');
  const balance = await getSolBalance();
  const pubkey = wallet.publicKey.toBase58();
  const text =
    `💳 <b>Wallet Overview</b>\n\n` +
    `📍 <b>Public Address:</b>\n<code>${pubkey}</code>\n\n` +
    `💰 <b>Live Balance:</b> <b>${balance.toFixed(6)} SOL</b>\n` +
    `🔗 <a href="https://solscan.io/account/${pubkey}">View Wallet on Solscan</a>`;

  await safeEditOrReply(
    ctx,
    text,
    Markup.inlineKeyboard([
      [Markup.button.callback('🔄 Refresh', 'menu_wallets'), Markup.button.callback('⬅️ Back', 'menu_home')],
    ])
  );
});

bot.action('toggle_sniper', async (ctx) => {
  state.autoSniper = !state.autoSniper;
  await ctx.answerCbQuery(`Auto-Sniper is now ${state.autoSniper ? 'ON' : 'OFF'}`);
  if (state.autoSniper) {
    scanForNewTokens();
  }
  const text = await buildDashboardText();
  await safeEditOrReply(ctx, text, buildMainKeyboard());
});

bot.action('menu_settings', async (ctx) => {
  await ctx.answerCbQuery();
  const text =
    `🛠️ <b>Trading & Exit Settings</b>\n\n` +
    `• <b>Buy Amount:</b> ${state.buyAmountSol} SOL\n` +
    `• <b>Slippage:</b> ${(state.slippageBps / 100).toFixed(1)}%\n` +
    `• <b>Time-Stop:</b> ${state.timeStopMinutes} minutes (30–60m)\n` +
    `• <b>Take Profit:</b> +50% (1.5x) [Fixed]\n` +
    `• <b>Stop Loss:</b> -25% [Fixed]\n\n` +
    `<b>Commands to update:</b>\n` +
    `<code>/setamount 0.25</code> — Set Buy Amount (SOL)\n` +
    `<code>/setslippage 5</code> — Set Slippage (%)\n` +
    `<code>/settime 45</code> — Set Time-Stop (30–60 mins)`;

  await safeEditOrReply(
    ctx,
    text,
    Markup.inlineKeyboard([[Markup.button.callback('⬅️ Back', 'menu_home')]])
  );
});

bot.action('menu_positions', async (ctx) => {
  await ctx.answerCbQuery('Refreshing positions...');
  await renderPositionsMenu(ctx);
});

async function renderPositionsMenu(ctx) {
  if (activePositions.size === 0) {
    return safeEditOrReply(
      ctx,
      `📊 <b>Active Positions</b>\n\n<i>No active token positions currently held.</i>`,
      Markup.inlineKeyboard([
        [Markup.button.callback('🔄 Refresh', 'menu_positions'), Markup.button.callback('⬅️ Back', 'menu_home')],
      ])
    );
  }

  const mints = Array.from(activePositions.keys());
  let pairs = [];
  try {
    pairs = await fetchDexScreenerPairs(mints.slice(0, 30));
  } catch {
    // Use cached lastPriceUsd if DexScreener is briefly unreachable
  }

  const now = Date.now();
  const timeStopMs = state.timeStopMinutes * 60 * 1000;
  let text = `📊 <b>Active Positions (${activePositions.size})</b>\n\n`;
  const buttons = [];

  for (const [mint, pos] of activePositions.entries()) {
    const pair = pickBestSolanaPair(pairs, mint);
    const livePrice = Number(pair?.priceUsd || pos.lastPriceUsd || 0);
    if (livePrice > 0) pos.lastPriceUsd = livePrice;

    let pnlStr = 'N/A';
    if (pos.entryPriceUsd > 0 && livePrice > 0) {
      const pnl = ((livePrice - pos.entryPriceUsd) / pos.entryPriceUsd) * 100;
      const emoji = pnl >= 0 ? '🟢' : '🔴';
      pnlStr = `${emoji} ${pnl >= 0 ? '+' : ''}${pnl.toFixed(2)}%`;
    }

    const remainingMs = Math.max(0, timeStopMs - (now - Number(pos.entryTimestamp || now)));
    const remainingMins = Math.ceil(remainingMs / 60000);
    const symbol = escapeHtml(pos.symbol || shortMint(mint));
    const tag = pos.source === 'manual' ? '🖐 Manual' : '🤖 Auto';

    text +=
      `🪙 <b>${symbol}</b> (${tag}) | <code>${shortMint(mint)}</code>\n` +
      `   • PnL: <b>${pnlStr}</b> | Time Left: <b>${remainingMins}m</b>\n` +
      `   • Entry: $${pos.entryPriceUsd ? pos.entryPriceUsd.toPrecision(4) : 'N/A'} → Now: $${
        livePrice ? livePrice.toPrecision(4) : 'N/A'
      }\n` +
      `   • <a href="https://dexscreener.com/solana/${mint}">DexScreener</a> | <a href="https://solscan.io/token/${mint}">Solscan</a>\n\n`;

    buttons.push([
      Markup.button.callback(`Sell 50% (${pos.symbol || shortMint(mint)})`, `sell:${mint}:50`),
      Markup.button.callback(`Sell 100% (${pos.symbol || shortMint(mint)})`, `sell:${mint}:100`),
    ]);
  }

  buttons.push([
    Markup.button.callback('🔄 Refresh', 'menu_positions'),
    Markup.button.callback('⬅️ Back', 'menu_home'),
  ]);

  await safeEditOrReply(ctx, text, Markup.inlineKeyboard(buttons));
}

// Manual Sell Inline Button Handler
bot.action(/^sell:([1-9A-HJ-NP-Za-km-z]{32,44}):(50|100)$/, async (ctx) => {
  const mint = ctx.match[1];
  const pct = Number(ctx.match[2]);
  await ctx.answerCbQuery(`Executing ${pct}% sell...`);

  try {
    await ctx.reply(`⏳ Selling <b>${pct}%</b> of <code>${mint}</code> via Jupiter...`, {
      parse_mode: 'HTML',
    });
    await executeSell(mint, pct, `Manual Sell (${pct}%)`);
  } catch (err) {
    await ctx.reply(`❌ Sell failed for <code>${mint}</code>:\n<code>${escapeHtml(err.message)}</code>`, {
      parse_mode: 'HTML',
    });
  }
});

// Settings Update Commands
bot.command('setamount', async (ctx) => {
  const arg = ctx.message.text.split(/\s+/)[1];
  const val = Number(arg);
  if (!Number.isFinite(val) || val <= 0 || val > 100) {
    return ctx.reply('⚠️ Usage: <code>/setamount 0.25</code> (value in SOL > 0)', { parse_mode: 'HTML' });
  }
  state.buyAmountSol = val;
  return ctx.reply(`✅ Buy Amount updated to <b>${val} SOL</b>`, { parse_mode: 'HTML' });
});

bot.command('setslippage', async (ctx) => {
  const arg = ctx.message.text.split(/\s+/)[1];
  const val = Number(arg);
  if (!Number.isFinite(val) || val < 0.1 || val > 50) {
    return ctx.reply('⚠️ Usage: <code>/setslippage 5</code> (percentage between 0.1 and 50)', {
      parse_mode: 'HTML',
    });
  }
  state.slippageBps = Math.round(val * 100);
  return ctx.reply(`✅ Slippage updated to <b>${val}%</b> (${state.slippageBps} bps)`, {
    parse_mode: 'HTML',
  });
});

bot.command('settime', async (ctx) => {
  const arg = ctx.message.text.split(/\s+/)[1];
  const val = Math.round(Number(arg));
  if (!Number.isFinite(val) || val < 30 || val > 60) {
    return ctx.reply('⚠️ Usage: <code>/settime 45</code> (must be between 30 and 60 minutes)', {
      parse_mode: 'HTML',
    });
  }
  state.timeStopMinutes = val;
  return ctx.reply(`✅ Time-Stop updated to <b>${val} minutes</b>`, { parse_mode: 'HTML' });
});

// Paste Solana CA in Chat -> Immediate Manual Buy (auto-tracked by 3s TP/SL/Time-Stop Monitor)
bot.on('text', async (ctx) => {
  const input = ctx.message.text.trim();
  if (input.startsWith('/')) return;

  if (!isValidSolanaAddress(input) || input === WSOL_MINT) {
    return ctx.reply('⚠️ Send a valid Solana token Contract Address (CA) to buy, or use /start.');
  }

  await ctx.reply(
    `⏳ Executing manual buy of <b>${state.buyAmountSol} SOL</b> for <code>${input}</code>...`,
    { parse_mode: 'HTML' }
  );

  try {
    const { txid, position } = await executeBuy(input, state.buyAmountSol, 'manual');
    const entryStr = position.entryPriceUsd ? `$${position.entryPriceUsd.toPrecision(4)}` : 'Pending';
    await ctx.reply(
      `✅ <b>MANUAL BUY EXECUTED</b>\n\n` +
        `🪙 <b>Token:</b> ${escapeHtml(position.symbol)} (<code>${input}</code>)\n` +
        `💵 <b>Spent:</b> ${state.buyAmountSol} SOL\n` +
        `💲 <b>Entry Price:</b> ${entryStr}\n` +
        `🎯 <b>Auto-Exit Active:</b> TP +50% (1.5x) | SL -25% | Time-Stop ${state.timeStopMinutes}m\n` +
        `🔗 <a href="https://solscan.io/tx/${txid}">View on Solscan</a>`,
      { parse_mode: 'HTML', disable_web_page_preview: true }
    );
  } catch (err) {
    console.error(`[MANUAL BUY ERROR] ${input}:`, err.message);
    await ctx.reply(
      `❌ <b>Manual Buy Failed</b>\nToken: <code>${input}</code>\nError: <code>${escapeHtml(
        err.message
      )}</code>`,
      { parse_mode: 'HTML' }
    );
  }
});

// ============================================================================
// 9. PROCESS PROTECTION, KEEP-ALIVE HTTP SERVER & BOOTSTRAP
// ============================================================================
process.on('uncaughtException', (err) => {
  console.error('[UNCAUGHT EXCEPTION]', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('[UNHANDLED REJECTION]', reason);
});

try {
  const server = http.createServer((req, res) => {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        chain: 'Solana',
        wallet: wallet.publicKey.toBase58(),
        autoSniper: state.autoSniper,
        activePositions: activePositions.size,
        discoveryIntervalSeconds: DISCOVERY_INTERVAL_MS / 1000,
        rejectedCacheSize: rejectedTokensCache.size,
        uptimeSeconds: Math.floor(process.uptime()),
      })
    );
  });

  server.listen(PORT, () => {
    console.log(`[HTTP] Keep-alive server listening on port ${PORT}`);
  });
} catch (err) {
  console.error('[HTTP] Unable to start keep-alive server:', err.message);
}

loadPositions();
startDiscoverySchedulers();

bot
  .launch()
  .then(() => {
    console.log(`[BOT ONLINE] Wallet: ${wallet.publicKey.toBase58()} | Admin ID: ${ADMIN_ID}`);
  })
  .catch((err) => {
    console.error('[FATAL] Failed to launch Telegram bot:', err);
    process.exit(1);
  });

process.once('SIGINT', () => bot.stop('SIGINT'));
process.once('SIGTERM', () => bot.stop('SIGTERM'));

// ============================================================================
// 10. TOKEN SCANNER INTEGRATION HOOK
// ============================================================================
/**
 * Evaluates a discovered token against all 9 strict filters and auto-buys if passed.
 * @param {string} mintAddress
 */
async function onNewTokenDetected(mintAddress) {
  try {
    if (!state.autoSniper) return;
    if (!isValidSolanaAddress(mintAddress) || mintAddress === WSOL_MINT) return;

    // Prevent duplicate buys and concurrent race conditions for the same mint
    if (
      activePositions.has(mintAddress) ||
      seenBoughtMints.has(mintAddress) ||
      processingTokens.has(mintAddress)
    ) {
      return;
    }

    processingTokens.add(mintAddress);
    console.log(`[SCANNER HOOK] Evaluating new token: ${mintAddress}`);

    const filterResult = await passesStrictFilters(mintAddress);
    if (!filterResult || !filterResult.passed) {
      return;
    }

    // Re-check duplicate guard right before execution
    if (activePositions.has(mintAddress) || seenBoughtMints.has(mintAddress)) return;

    const { txid, position } = await executeBuy(
      mintAddress,
      state.buyAmountSol,
      'auto',
      filterResult.pair
    );

    await sendAdminAlert(
      `🚀 <b>AUTO-SNIPE EXECUTED</b>\n\n` +
        `🪙 <b>Token:</b> ${escapeHtml(position.symbol)} (<code>${mintAddress}</code>)\n` +
        `💵 <b>Buy Amount:</b> ${state.buyAmountSol} SOL\n` +
        `💲 <b>Entry Price:</b> $${position.entryPriceUsd ? position.entryPriceUsd.toPrecision(4) : 'N/A'}\n` +
        `🎯 <b>Exit Rules:</b> TP +50% | SL -25% | Time-Stop ${state.timeStopMinutes}m\n` +
        `🔗 <a href="https://solscan.io/tx/${txid}">View on Solscan</a>`
    );
  } catch (err) {
    console.error(`[AUTO-SNIPE ERROR] ${mintAddress}:`, err.message);
    await sendAdminAlert(
      `⚠️ <b>AUTO-SNIPE FAILED</b>\nToken: <code>${mintAddress}</code>\nError: <code>${escapeHtml(
        err.message
      )}</code>`
    );
  } finally {
    processingTokens.delete(mintAddress);
  }
}

module.exports = { onNewTokenDetected };
