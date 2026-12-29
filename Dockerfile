FROM node:20-alpine

WORKDIR /app

# Install production dependencies
COPY package*.json ./
RUN npm install --omit=dev

# Copy application source
COPY index.js ./

# Ensure positions.json can be created/persisted cleanly
RUN touch positions.json

ENV NODE_ENV=production

CMD ["node", "index.js"]
