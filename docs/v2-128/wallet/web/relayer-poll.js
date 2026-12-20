// Bounded, error-checked polling of `GET /status/{id}` on relayer_v2 (Defect D5).
// Checks `r.ok`, parses JSON safely, bounds total wait time so the exclusive Web Lock
// cannot be held indefinitely, and retries transient 5xx/network errors within the deadline.
export const DEFAULT_POLL_TIMEOUT_MS = 180_000;

export async function pollRelayerStatus(relay, id, {
  timeoutMs = DEFAULT_POLL_TIMEOUT_MS,
  intervalMs = 300,
  maxTransientErrors = 5,
  fetchImpl = globalThis.fetch,
  now = () => performance.now(),
  sleep = ms => new Promise(r => setTimeout(r, ms)),
  onPlan = () => {},
  onTx = () => {},
} = {}) {
  const stageOf = { fund: 'upload', upload: 'upload', verify: 'verify', close: 'settle' };
  const deadline = now() + timeoutMs;
  let planSeen = 0, outcomeName = null, lastStatus = null, transientFails = 0;
  const seenState = new Map();
  while (!outcomeName) {
    if (now() >= deadline) throw Error('Outcome unknown; do not resend');
    await sleep(intervalMs);
    if (now() >= deadline) throw Error('Outcome unknown; do not resend');
    let r;
    try {
      r = await fetchImpl(`${relay}/status/${id}`, { cache: 'no-store' });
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
  }
  return { outcomeName, lastStatus };
}
