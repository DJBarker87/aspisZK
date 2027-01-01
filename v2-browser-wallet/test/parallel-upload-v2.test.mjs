import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {extractExpectedBlob, stageChunksParallel, verifyStagedProofReadback} from '../web/parallel-upload.js';

const sleep = ms => new Promise(r => setTimeout(r, ms));

test('extractExpectedBlob slices afterstate || proof after AS2REL01 + 429-byte request', () => {
  const body = new Uint8Array(8 + 429 + 128 + 32);
  body.set(new TextEncoder().encode('AS2REL01'), 0);
  for (let i = 0; i < 128; i++) body[8 + 429 + i] = (i * 7 + 3) & 0xff;
  const blob = extractExpectedBlob(body, 128);
  assert.equal(blob.length, 128);
  assert.equal(blob[0], 3);
  assert.equal(blob[127], (127 * 7 + 3) & 0xff);
  const bad = body.slice();
  bad[0] = 0x00;
  assert.throws(() => extractExpectedBlob(bad, 128), /magic/);
});

test('Kora stageChunksParallel signs and sends all 19 chunks concurrently with overlapping intervals and reuses initialBlockhash', async () => {
  const N = 19;
  let activeSign = 0, maxActiveSign = 0;
  let activeSend = 0, maxActiveSend = 0;
  let bhCalls = 0, pollCalls = 0;
  const sendIntervals = [];
  const confirmed = [];

  const signChunk = async wire => {
    activeSign++;
    if (activeSign > maxActiveSign) maxActiveSign = activeSign;
    await sleep(30);
    activeSign--;
    return `signed:${wire}`;
  };

  const rpcAsync = async (method, params) => {
    if (method === 'getLatestBlockhash') {
      bhCalls++;
      return { value: { blockhash: `bh-${bhCalls}` } };
    }
    if (method === 'sendTransaction') {
      const start = performance.now();
      activeSend++;
      if (activeSend > maxActiveSend) maxActiveSend = activeSend;
      await sleep(35);
      activeSend--;
      const end = performance.now();
      sendIntervals.push([start, end]);
      return `sig:${params[0]}`;
    }
    if (method === 'getSignatureStatuses') {
      pollCalls++;
      const sigs = params[0];
      assert.equal(sigs.length, N, 'single batched status poll for all chunks');
      return {
        value: sigs.map(() => ({ err: null, confirmationStatus: 'confirmed' })),
      };
    }
    throw Error(`unexpected RPC ${method}`);
  };

  const res = await stageChunksParallel({
    chunkCount: N,
    buildChunk: (bh, i) => ({ wire_b64: `${bh}:chunk-${i}` }),
    signChunk,
    rpcAsync,
    initialBlockhash: 'bh-open',
    pollIntervalMs: 10,
    onConfirmed: (i, sig) => confirmed.push({ i, sig }),
  });

  assert.equal(bhCalls, 0, 'round 0 reuses initialBlockhash');
  assert.equal(pollCalls, 1, 'all 19 chunks confirmed in one batched poll');
  assert.equal(res.signatures.length, N);
  assert.equal(confirmed.length, N);
  assert.ok(maxActiveSign >= 10, `expected concurrent sign wave, got maxActiveSign=${maxActiveSign}`);
  assert.ok(maxActiveSend >= 10, `expected concurrent send wave, got maxActiveSend=${maxActiveSend}`);
  // Verify overlapping send intervals exist
  let overlaps = 0;
  for (let i = 0; i < sendIntervals.length; i++) {
    for (let j = i + 1; j < sendIntervals.length; j++) {
      if (sendIntervals[i][0] < sendIntervals[j][1] && sendIntervals[j][0] < sendIntervals[i][1]) overlaps++;
    }
  }
  assert.ok(overlaps > 0, 'expected overlapping async sendTransaction intervals');
});

test('selective retry resends only unconfirmed chunks against a fresh blockhash (out-of-order confirmations)', async () => {
  const N = 19;
  const sentCounts = Array(N).fill(0);
  let bhCalls = 0;
  let round1Poll = 0;

  const rpcAsync = async (method, params) => {
    if (method === 'getLatestBlockhash') {
      bhCalls++;
      return { value: { blockhash: `bh-retry-${bhCalls}` } };
    }
    if (method === 'sendTransaction') {
      const m = /chunk-(\d+)$/.exec(params[0]);
      const idx = Number(m[1]);
      sentCounts[idx]++;
      // Chunk 11 fails send on round 1
      if (idx === 11 && sentCounts[idx] === 1) throw Error('transient send error');
      return `sig-r${sentCounts[idx]}-${idx}`;
    }
    if (method === 'getSignatureStatuses') {
      const sigs = params[0];
      round1Poll++;
      return {
        value: sigs.map(sig => {
          const idx = Number(sig.split('-').at(-1));
          // Chunk 7 dropped on round 1 (never confirms until round 2)
          if (idx === 7 && sig.startsWith('sig-r1-')) return null;
          // Out-of-order: even indices confirm on poll 1, odd on poll 2
          if (round1Poll === 1 && idx % 2 === 1) return null;
          return { err: null, confirmationStatus: 'confirmed' };
        }),
      };
    }
    throw Error(`unexpected RPC ${method}`);
  };

  let fakeNow = 0;
  const res = await stageChunksParallel({
    chunkCount: N,
    buildChunk: (bh, i) => ({ wire_b64: `${bh}:chunk-${i}`, sig: `sig-r${sentCounts[i] + 1}-${i}` }),
    rpcAsync,
    initialBlockhash: 'bh-0',
    roundTimeoutMs: 50,
    pollIntervalMs: 15,
    retryDelayMs: 5,
    now: () => fakeNow,
    sleep: async ms => { fakeNow += ms; },
  });

  assert.equal(bhCalls, 1, 'exactly one fresh blockhash fetched for round 2');
  assert.equal(res.signatures.length, N);
  for (let i = 0; i < N; i++) {
    const want = (i === 7 || i === 11) ? 2 : 1;
    assert.equal(sentCounts[i], want, `chunk ${i} sent ${sentCounts[i]} times, expected ${want}`);
  }
});

test('verifyStagedProofReadback passes on exact bytes, recovers from 1 lag retry, and rejects single flipped byte or wrong owner', async () => {
  const expected = new Uint8Array(256);
  for (let i = 0; i < expected.length; i++) expected[i] = (i * 13 + 5) & 0xff;
  const expectedB64 = Buffer.from(expected).toString('base64');

  // Recovers after 1 transient lag attempt
  let calls = 0;
  const ok = await verifyStagedProofReadback({
    rpcAsync: async () => {
      calls++;
      if (calls === 1) return { value: null };
      return { value: { owner: 'UploadProg111', data: [expectedB64, 'base64'] } };
    },
    proofPk: 'Proof111',
    expectedOwner: 'UploadProg111',
    expectedBlob: expected,
    maxAttempts: 3,
    retryDelayMs: 1,
  });
  assert.equal(ok, true);
  assert.equal(calls, 2);

  // Rejects single flipped byte
  const bad = expected.slice();
  bad[142] ^= 0x01;
  const badB64 = Buffer.from(bad).toString('base64');
  await assert.rejects(
    verifyStagedProofReadback({
      rpcAsync: async () => ({ value: { owner: 'UploadProg111', data: [badB64, 'base64'] } }),
      proofPk: 'Proof111',
      expectedOwner: 'UploadProg111',
      expectedBlob: expected,
      maxAttempts: 2,
      retryDelayMs: 1,
    }),
    /byte mismatch at offset 142/,
  );

  // Rejects wrong owner
  await assert.rejects(
    verifyStagedProofReadback({
      rpcAsync: async () => ({ value: { owner: 'WrongOwner', data: [expectedB64, 'base64'] } }),
      proofPk: 'Proof111',
      expectedOwner: 'UploadProg111',
      expectedBlob: expected,
      maxAttempts: 2,
      retryDelayMs: 1,
    }),
    /owner mismatch/,
  );
});

test('flow-worker and page defer Stage 4 close/sweep to background after settlement and run read-back before settle', () => {
  const fw = fs.readFileSync(new URL('../web/flow-worker.js', import.meta.url), 'utf8');
  const pg = fs.readFileSync(new URL('../web/page.js', import.meta.url), 'utf8');
  // Read-back occurs before settle in both selfSubmit and koraSubmit
  const rb1 = fw.indexOf('verifyStagedProofReadback(');
  const rb2 = fw.indexOf('verifyStagedProofReadback(', rb1 + 1);
  assert.ok(rb1 > 0 && rb2 > rb1, 'read-back present in both self-submit and Kora paths');
  assert.ok(rb1 < fw.indexOf('self_submit_build_settle('), 'self-submit read-back precedes settle');
  assert.ok(rb2 < fw.indexOf('kora_build_settle('), 'Kora read-back precedes settle');
  // Non-blocking background cleanup wired in page.js after resolve()
  assert.match(fw, /pendingBgCleanup=\{kind:'kora-close'/);
  assert.match(fw, /pendingBgCleanup=\{kind:'self-recover'\}/);
  const resIdx = pg.indexOf('resolve();');
  const bgIdx = pg.indexOf("bgCleanup?.kind==='kora-close'");
  assert.ok(resIdx > 0 && bgIdx > resIdx, 'page.js triggers background cleanup after resolving settled');
});
