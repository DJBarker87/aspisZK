// Parallel proof-staging upload, batched confirmation polling, selective retry,
// and byte-for-byte staged account read-back (matching relayer_v2 in PARUPLOAD.md).

const RELAY_MAGIC = [0x41, 0x53, 0x32, 0x52, 0x45, 0x4c, 0x30, 0x31]; // "AS2REL01"
const TERMINAL_REQUEST_24_BYTES = 429;
const BLOB_OFFSET = RELAY_MAGIC.length + TERMINAL_REQUEST_24_BYTES; // 437

const defaultSleep = ms => new Promise(resolve => setTimeout(resolve, ms));

function decodeBase64(b64) {
  if (typeof Buffer !== 'undefined' && typeof Buffer.from === 'function') {
    const buf = Buffer.from(b64, 'base64');
    return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
  }
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

/**
 * Extract the exact staged blob (afterstate || proof) from a framed AS2REL01 relay body.
 */
export function extractExpectedBlob(body, expectedLen) {
  if (!(body instanceof Uint8Array)) throw Error('relay body must be Uint8Array');
  if (body.length < BLOB_OFFSET + expectedLen) throw Error('relay body shorter than expected staged blob');
  for (let i = 0; i < RELAY_MAGIC.length; i++) {
    if (body[i] !== RELAY_MAGIC[i]) throw Error('invalid AS2REL01 relay body magic');
  }
  return body.subarray(BLOB_OFFSET, BLOB_OFFSET + expectedLen);
}

/**
 * Upload all proof chunks concurrently using async JSON-RPC requests, confirm them in one
 * batched `getSignatureStatuses` poll loop, and resend only unconfirmed chunks on retry rounds.
 */
export async function stageChunksParallel({
  chunkCount,
  buildChunk,
  signChunk = null,
  fallbackSendChunk = null,
  rpcAsync,
  initialBlockhash = null,
  maxRounds = 4,
  roundTimeoutMs = 30_000,
  pollIntervalMs = 100,
  retryDelayMs = 150,
  onConfirmed = null,
  sleep = defaultSleep,
  now = () => performance.now(),
}) {
  const done = Array(chunkCount).fill(null);
  let useSignOnly = typeof signChunk === 'function';
  let lastBlockhash = initialBlockhash;

  for (let round = 0; round < maxRounds; round++) {
    const pend = [];
    for (let i = 0; i < chunkCount; i++) {
      if (!done[i]) pend.push(i);
    }
    if (!pend.length) break;

    let bh;
    if (round === 0 && lastBlockhash) {
      bh = lastBlockhash;
    } else {
      const bhRes = await rpcAsync('getLatestBlockhash', [{ commitment: 'confirmed' }]);
      bh = bhRes?.value?.blockhash;
      if (!bh) throw Error('missing blockhash for chunk upload');
      lastBlockhash = bh;
    }

    const built = pend.map(i => ({ i, ...buildChunk(bh, i) }));

    if (signChunk && useSignOnly) {
      // Sign all pending chunks concurrently in one wave.
      const signed = await Promise.all(
        built.map(w =>
          signChunk(w.wire_b64)
            .then(signedTx => ({ i: w.i, ok: true, signed: signedTx }))
            .catch(err => ({ i: w.i, ok: false, err })),
        ),
      );
      if (signed.every(x => !x.ok)) {
        useSignOnly = false;
      } else {
        // Send all signed chunks concurrently via async RPC requests.
        const sendResults = await Promise.all(
          signed
            .filter(x => x.ok && typeof x.signed === 'string')
            .map(x =>
              rpcAsync('sendTransaction', [x.signed, { encoding: 'base64', skipPreflight: true, maxRetries: 5 }])
                .then(sig => (typeof sig === 'string' ? { i: x.i, sig } : null))
                .catch(() => null),
            ),
        );
        const sent = sendResults.filter(Boolean);
        await pollBatchConfirmation({
          sent,
          done,
          rpcAsync,
          roundTimeoutMs,
          pollIntervalMs,
          onConfirmed,
          sleep,
          now,
        });
      }
    } else if (!signChunk) {
      // Self-submit: chunks are already signed locally; send all pending chunks concurrently.
      const sendResults = await Promise.all(
        built.map(w =>
          rpcAsync('sendTransaction', [w.wire_b64, { encoding: 'base64', skipPreflight: true, maxRetries: 5 }])
            .then(sig => {
              if (typeof sig !== 'string') return null;
              if (w.sig && sig !== w.sig) return null;
              return { i: w.i, sig };
            })
            .catch(() => null),
        ),
      );
      const sent = sendResults.filter(Boolean);
      await pollBatchConfirmation({
        sent,
        done,
        rpcAsync,
        roundTimeoutMs,
        pollIntervalMs,
        onConfirmed,
        sleep,
        now,
      });
    }

    if (signChunk && !useSignOnly && typeof fallbackSendChunk === 'function') {
      const pend2 = built.filter(w => !done[w.i]);
      const res = await Promise.all(
        pend2.map(w =>
          fallbackSendChunk(w.wire_b64)
            .then(sig => (typeof sig === 'string' ? { i: w.i, sig } : null))
            .catch(() => null),
        ),
      );
      for (const r of res) {
        if (r && r.sig) {
          done[r.i] = r.sig;
          onConfirmed?.(r.i, r.sig);
        }
      }
    }

    if (round + 1 < maxRounds && done.some(x => !x) && retryDelayMs > 0) {
      await sleep(retryDelayMs);
    }
  }

  if (done.some(x => !x)) {
    throw Error(signChunk ? 'Kora upload incomplete' : 'self-submit upload incomplete');
  }
  return { signatures: done, blockhash: lastBlockhash, usedSignOnly: useSignOnly };
}

async function pollBatchConfirmation({
  sent,
  done,
  rpcAsync,
  roundTimeoutMs,
  pollIntervalMs,
  onConfirmed,
  sleep,
  now,
}) {
  const dl = now() + roundTimeoutMs;
  let inflight = sent;
  while (inflight.length && now() < dl) {
    let rows = null;
    try {
      const st = await rpcAsync('getSignatureStatuses', [
        inflight.map(x => x.sig),
        { searchTransactionHistory: true },
      ]);
      rows = st?.value;
    } catch {
      rows = null;
    }
    if (Array.isArray(rows)) {
      const next = [];
      for (let k = 0; k < inflight.length; k++) {
        const row = rows[k];
        if (row && row.err === null && (row.confirmationStatus === 'confirmed' || row.confirmationStatus === 'finalized')) {
          done[inflight[k].i] = inflight[k].sig;
          onConfirmed?.(inflight[k].i, inflight[k].sig);
        } else if (!row || row.err === null) {
          next.push(inflight[k]);
        }
      }
      inflight = next;
    }
    if (inflight.length && now() < dl) {
      await sleep(pollIntervalMs);
    }
  }
}

/**
 * Verify that the on-chain staging account exists, is owned by `expectedOwner` (when supplied),
 * and matches `expectedBlob` byte for byte before submitting Stage 3 settlement.
 */
export async function verifyStagedProofReadback({
  rpcAsync,
  proofPk,
  expectedOwner = null,
  expectedBlob,
  maxAttempts = 6,
  retryDelayMs = 100,
  sleep = defaultSleep,
}) {
  let lastReason = 'staging account missing';
  for (let attempt = 0; attempt < maxAttempts; attempt++) {
    try {
      const info = await rpcAsync('getAccountInfo', [
        proofPk,
        { encoding: 'base64', commitment: 'confirmed' },
      ]);
      const val = info?.value;
      if (!val) {
        lastReason = 'staging account not found';
      } else if (expectedOwner && val.owner !== expectedOwner) {
        lastReason = `staging account owner mismatch: ${val.owner} != ${expectedOwner}`;
      } else if (!Array.isArray(val.data) || typeof val.data[0] !== 'string') {
        lastReason = 'staging account data missing';
      } else {
        const raw = decodeBase64(val.data[0]);
        if (raw.length !== expectedBlob.length) {
          lastReason = `staging account length ${raw.length} != ${expectedBlob.length}`;
        } else {
          let mismatch = -1;
          for (let i = 0; i < raw.length; i++) {
            if (raw[i] !== expectedBlob[i]) {
              mismatch = i;
              break;
            }
          }
          if (mismatch < 0) return true;
          lastReason = `staging account byte mismatch at offset ${mismatch}`;
        }
      }
    } catch (err) {
      lastReason = String(err?.message || err);
    }
    if (attempt + 1 < maxAttempts) {
      await sleep(retryDelayMs);
    }
  }
  throw Error(`staged proof read-back failed: ${lastReason}`);
}
