// Bounded, error-checked polling of `GET /status/{id}` on relayer_v2 (Defect D5).
// Checks `r.ok`, parses JSON safely, bounds total wait time so the exclusive Web Lock
// cannot be held indefinitely, and retries transient 5xx/network errors within the deadline.
export const DEFAULT_POLL_TIMEOUT_MS = 180_000;

export async function pollRelayerStatus(relay, id, {
  timeoutMs = DEFAULT_POLL_TIMEOUT_MS,
  intervalMs = 75,
  longPollMs = 0,
  maxTransientErrors = 5,
  fetchImpl = globalThis.fetch,
  now = () => performance.now(),
  sleep = ms => new Promise(r => setTimeout(r, ms)),
  onPlan = () => {},
  onTx = () => {},
} = {}) {
  const stageOf = { fund: 'upload', upload: 'upload', verify: 'verify', close: 'settle' };
  const deadline = now() + timeoutMs;
  let planSeen = 0, outcomeName = null, lastStatus = null, transientFails = 0, lastTxCount = 0, first = true;
  const seenState = new Map();
  while (!outcomeName) {
    if (now() >= deadline) throw Error('Outcome unknown; do not resend');
    if (longPollMs <= 0 || !first) {
      await sleep(intervalMs);
      if (now() >= deadline) throw Error('Outcome unknown; do not resend');
    }
    first = false;
    const url = longPollMs > 0
      ? `${relay}/status/${id}?wait_ms=${Math.min(10_000, Math.trunc(longPollMs))}&after_txs=${lastTxCount}`
      : `${relay}/status/${id}`;
    const callAt = now();
    let r;
    try {
      r = await fetchImpl(url, { cache: 'no-store' });
    } catch {
      if (++transientFails >= maxTransientErrors || now() >= deadline) {
        throw Error('Outcome unknown; do not resend');
      }
      continue;
    }
    if (!r.ok) {
      if (r.status >= 400 && r.status < 500) throw Error('Outcome unknown; do not resend');
      if (++transientFails >= maxTransientErrors || now() >= deadline) {
        throw Error('Outcome unknown; do not resend');
      }
      continue;
    }
    transientFails = 0;
    let st;
    try {
      st = await r.json();
    } catch {
      throw Error('Outcome unknown; do not resend');
    }
    if (!st || typeof st !== 'object') throw Error('Outcome unknown; do not resend');
    lastStatus = st;
    const planArr = Array.isArray(st.plan) ? st.plan : [];
    const txArr = Array.isArray(st.txs) ? st.txs : [];
    const prevTxCount = lastTxCount;
    lastTxCount = txArr.length;
    while (planSeen < planArr.length) {
      const p = planArr[planSeen++];
      onPlan({ id: stageOf[p.stage], add: p.n });
    }
    for (const t of txArr) {
      if (seenState.get(t.sig) !== t.state) {
        seenState.set(t.sig, t.state);
        onTx({ id: stageOf[t.stage], sig: t.sig, state: t.state });
      }
    }
    outcomeName = st.outcome;
    // If long-poll returned immediately because new txs arrived, re-enter immediately without sleeping.
    if (!outcomeName && longPollMs > 0 && (txArr.length > prevTxCount || now() - callAt >= 40)) {
      first = true;
    }
  }
  return { outcomeName, lastStatus };
}
