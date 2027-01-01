// Known V2-PIN-9 deployments (proofs/v2/DEVNET9.md, proofs/v2/EDGENET9.md,
// proofs/v2/devnet9/evidence/ids.json and proofs/v2/edgenet9/evidence/masters_check.json).
// Field names are those of the browser wallet's runtime config.
export const NATIVE_SOL_MINT = '7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd';
export const NATIVE_SOL_TOKEN_PROGRAM = '7ZQeDPznstdEYyPSnJAcZ8euB6jPoPGADxaZHRYeYgPr';
export const SPL_TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';

export const EDGENET_GENESIS = 'AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC';
export const EDGENET_RPC_URL = 'https://edgenet.solana.com';

const DEVNET_PROGRAMS = {
  pool: 'HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4',
  verifier: 'Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4',
  registry_program: '7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip',
  upload: '6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk',
  domain: '8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64',
};

export const devnet = Object.freeze({
  /** Native SOL pool: asset 1, 1 unit = 1,000,000 lamports (0.001 SOL). */
  sol: Object.freeze({
    cluster: 'devnet',
    genesis_hash: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
    ...DEVNET_PROGRAMS,
    mint: NATIVE_SOL_MINT,
    token_program: NATIVE_SOL_TOKEN_PROGRAM,
    pool_account: '9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG',
    vault: 'FbjH5JQoAgigmAUyA1ZKzUhDQka8vbEX3cWxoHSH8qeP',
    pool_creation_signature: '25yE3b5pw9b6hPpChypqLaWDTJXKNbN986isL4j25UvBNegdvDLvffWM3byu2YwQhYYqXxQm7NzybbxezPBVYqo8',
    asset_id: 1,
    unit: 1_000_000,
    decimals: 9,
    symbol: 'SOL',
  }),
  /** SPL test pool: asset 77, 1 unit = 1,000 base units of the test mint. */
  spl: Object.freeze({
    cluster: 'devnet',
    genesis_hash: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
    ...DEVNET_PROGRAMS,
    mint: 'DzYFfZdZeNRgMWY2HZkQKbK7P9HCPGZLXHhv5cWiSSpS',
    token_program: SPL_TOKEN_PROGRAM,
    pool_account: 'GGhha4nDjUAy8bWNFQuG2WDM1ckWCEzL8engE2ASYSLW',
    vault: 'JEFJqHyGMQjBBuTzjrrURCDWBMQjtWmGivMwFypbsCZL',
    pool_creation_signature: '22VSfEKdtPDwjRLYXwhxjkLeWLbLtf6W2ZuPaDN1Y1hZggbcD14KhnpjfehR62wefB4qp2LLXcUoGQ3LXHfvSJjc',
    asset_id: 77,
    unit: 1_000,
    decimals: 6,
    symbol: 'TEST',
  }),
});

const EDGENET_PROGRAMS = {
  pool: 'A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg',
  verifier: 'J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T',
  registry_program: '68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU',
  upload: 'HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo',
  domain: '8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64',
};

/** Edgenet V2-PIN-9 deployments (Solana v2 transactions, ML-DSA-44 scheme 0x01). */
export const edgenet = Object.freeze({
  /** Native SOL pool: asset 1, 1 unit = 1,000,000 lamports (0.001 SOL). */
  sol: Object.freeze({
    cluster: 'edgenet',
    genesis_hash: EDGENET_GENESIS,
    ...EDGENET_PROGRAMS,
    mint: NATIVE_SOL_MINT,
    token_program: NATIVE_SOL_TOKEN_PROGRAM,
    pool_account: 'F8fePinsHVFuivrX4BEfA2FemmGCunih3BZby7C5k8UR',
    vault: '2yBA9WwM5oz5stx6yTN2QXbu8T87fCnvxvfKgAYMBRzn',
    pool_creation_signature: '7a8b62e2dc9bcf1d559719e809c764a22c67e80ca71fa2947532052e060a4253',
    lanes: Object.freeze([
      '97xDo4Xcgy4mqjQaMiHLYoQzR2945LUHy9nTCGw91ydf',
      'CdUAMgS23ScQFL2x9NND4CZhiWScA89egGs3k7qRRRSm',
      'AS8gTJMW6nCaq4uZ11hQD2wZwmLB9DJxCabS1V7V5F8G',
      'EMjHWkpcrYhaXkRWVYtCwTQnucsGfe7nGo4w3rw275T1',
      '48XFrqxDnmVHLXKN2J9CM42eqJCM2Y28toLTJFkHJSeW',
      '6ENxTCudzvLKNKcMf9ibteTXkRn22LMJ5VmNBZPEatcg',
      'HLgXUzdZefgZNy6QmjzsWmh9vnTfvtk7aXj6djPwH6Gj',
      '6DiGWE4UJR9RrBrBX97G41xrAfHJGYJfm88wxvcCxLB',
    ]),
    asset_id: 1,
    unit: 1_000_000,
    decimals: 9,
    symbol: 'SOL',
  }),
  /** SPL test pool (bump 241): asset 77, 1 unit = 1,000 base units of the test mint. */
  spl: Object.freeze({
    cluster: 'edgenet',
    genesis_hash: EDGENET_GENESIS,
    ...EDGENET_PROGRAMS,
    mint: '2iWsM2ChCKazhDTXvyRCVZ3tY9X9KyPFqtoBMYfDeVZs',
    token_program: SPL_TOKEN_PROGRAM,
    pool_account: 'HiXDnUtGskSgd6hLPj7Z5fRocZD9pwV2x5dcDn5Vxdoa',
    vault: 'EC4Q4n1RbWQ9rAmhjCGREcrnZvocQrQS6TvxopQUEUNS',
    pool_creation_signature: '1043d66292fb1caec1221ecb5679283f95b376f5fab752c19a3c6a35500be439',
    lanes: Object.freeze([
      'FKPLQq7Fuay4CFAJgYPiD2Zy4kavLdcjhzZJugDcDrMB',
      'H11MSBE8DY9xryjy7fnUm9ZCDx3Vgnym5661fZ2tx38m',
      'E4wQNZHJj9RzmbfGXrMZMPfzuYN71Djdw4xZWePR6w7Y',
      '7ztTFpQY1qE4hNTCv6RWXJcdg4hKzNGBBKwsk16otPhx',
      '7raX9rsw6qXeA1QGErryds9NJ7qLGQ6AMuLvzyZbTms8',
      '7mNxDFERShGtHatwT5Zz39DKNuc4mKTkTNH65KjisjSE',
      'BuuZBGVMG2Vuj5gwGyUTvCezPiEay7TXSczMLmJgaUVp',
      'DRsj4h28yRmh2ebMYGcN5w1wH3HqaLfcmQhnJQgL4bw7',
    ]),
    asset_id: 77,
    unit: 1_000,
    decimals: 6,
    symbol: 'TEST',
  }),
});

export function isEdgenetDeployment(d) {
  return d?.genesis_hash === EDGENET_GENESIS || d?.cluster === 'edgenet' || d?.cluster === 'edgenet-pq';
}

/** The `deployment` object the flow worker expects (drops SDK-only fields). */
export function workerDeployment(d) {
  const {cluster, genesis_hash, decimals, symbol, ...rest} = d;
  return {...rest};
}
