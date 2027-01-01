// Typed errors. `code` is stable; `message` is for people.
export class AspisError extends Error {
  constructor(message, code = 'ASPIS', details = {}) {
    super(message);
    this.name = 'AspisError';
    this.code = code;
    Object.assign(this, details);
  }
}

/** Every responsive relayer asks more than `maxRelayerFee` (in pool units). */
export class RelayerFeeTooHighError extends AspisError {
  constructor(maxRelayerFee, offers) {
    super(`every responsive relayer asks more than maxRelayerFee=${maxRelayerFee} units (cheapest ${Math.min(...offers.map(o => o.fee))})`, 'RELAYER_FEE_TOO_HIGH', {maxRelayerFee, offers});
    this.name = 'RelayerFeeTooHighError';
  }
}

/** No configured relayer answered `GET /fees` with a fee row for the pool's asset. */
export class NoRelayerError extends AspisError {
  constructor(tried) {
    super('no configured relayer is reachable', 'NO_RELAYER', {tried});
    this.name = 'NoRelayerError';
  }
}

/** The pool's lanes hold leaves that no checkpoint covers yet (a keeper has not run). */
export class CheckpointPendingError extends AspisError {
  constructor(waitedMs) {
    super(`the pool has deposits or payments after its latest checkpoint; waited ${Math.round(waitedMs / 1000)} s for a keeper`, 'CHECKPOINT_PENDING', {waitedMs});
    this.name = 'CheckpointPendingError';
  }
}

/** A settled destination-pays withdrawal moved the destination balance by an unexpected amount. */
export class SettlementCheckError extends AspisError {
  constructor(message, details) {
    super(message, 'SETTLEMENT_CHECK', details);
    this.name = 'SettlementCheckError';
  }
}

/** A deposit was refused by the pool's on-chain deposit limits (paused, above single limit, or above total cap). */
export class DepositLimitError extends AspisError {
  constructor(message, details = {}) {
    super(message, 'DEPOSIT_LIMIT', details);
    this.name = 'DepositLimitError';
  }
}
