// node --test test/poll-status-v2.test.mjs : Defect D5 regression tests for r.ok,
// non-JSON handling, transient 5xx retry cap, and bounded polling timeout.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const src = fs.readFileSync(new URL('../web/relayer-poll.js', import.meta.url));
const { pollRelayerStatus } = await import(
  'data:text/javascript;base64,' + src.toString('base64')
);

test('D5: HTTP 404 plain text "unknown id" maps cleanly without SyntaxError', async () => {
  let calls = 0;
  await assert.rejects(
    () =>
      pollRelayerStatus('http://relay', 'abc', {
        intervalMs: 1,
        timeoutMs: 500,
        sleep: async () => {},
        fetchImpl: async () => {
          calls++;
          return {
            ok: false,
            status: 404,
            json: async () => {
              throw new SyntaxError('Unexpected token u');
            },
          };
        },
      }),
    /^Error: Outcome unknown; do not resend$/
  );
  assert.equal(calls, 1, '404 must fail immediately without spinning');
});

test('D5: HTTP 200 with malformed non-JSON body maps cleanly to Outcome unknown', async () => {
  await assert.rejects(
    () =>
      pollRelayerStatus('http://relay', 'abc', {
        intervalMs: 1,
        timeoutMs: 500,
        sleep: async () => {},
        fetchImpl: async () => ({
          ok: true,
          status: 200,
          json: async () => {
            throw new SyntaxError('bad json');
          },
        }),
      }),
    /^Error: Outcome unknown; do not resend$/
  );
});

test('D5: stalled relayer (outcome=null forever) exits at bounded timeoutMs', async () => {
  let fakeNow = 0;
  let calls = 0;
  await assert.rejects(
    () =>
      pollRelayerStatus('http://relay', 'abc', {
        intervalMs: 100,
        timeoutMs: 350,
        now: () => fakeNow,
        sleep: async ms => {
          fakeNow += ms;
        },
        fetchImpl: async () => {
          calls++;
          return { ok: true, status: 200, json: async () => ({ plan: [], txs: [], outcome: null }) };
        },
      }),
    /^Error: Outcome unknown; do not resend$/
  );
  assert.equal(calls, 3);
});

test('D5: transient 503 recovers and returns settled with plan and tx events', async () => {
  let n = 0;
  const plans = [], txs = [];
  const res = await pollRelayerStatus('http://relay', 'job1', {
    intervalMs: 1,
    timeoutMs: 1000,
    sleep: async () => {},
    onPlan: p => plans.push(p),
    onTx: t => txs.push(t),
    fetchImpl: async () => {
      n++;
      if (n === 1) return { ok: false, status: 503, json: async () => ({}) };
      if (n === 2) {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            plan: [{ stage: 'verify', n: 1 }],
            txs: [{ stage: 'verify', sig: 'sig1', state: 'sent' }],
            outcome: null,
          }),
        };
      }
      return {
        ok: true,
        status: 200,
        json: async () => ({
          plan: [{ stage: 'verify', n: 1 }],
          txs: [{ stage: 'verify', sig: 'sig1', state: 'finalized', cu: 1245000 }],
          outcome: 'settled',
        }),
      };
    },
  });
  assert.equal(res.outcomeName, 'settled');
  assert.deepEqual(plans, [{ id: 'verify', add: 1 }]);
  assert.equal(txs.length, 2);
});
