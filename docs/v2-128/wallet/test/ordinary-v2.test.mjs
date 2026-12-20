// node --test test/ordinary-v2.test.mjs : Defect D8 regression tests for 2-signer sponsored
// SPL deposit priority-fee injection, non-signer account reordering, and cap enforcement.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const src = fs.readFileSync(new URL('../web/ordinary.js', import.meta.url));
const {
  hex,
  concat,
  le,
  un58,
  base58,
  sameDeposit,
  checkedDeposit,
  decodeMessageV0,
  MAX_SPONSOR_PRIORITY_LAMPORTS,
} = await import('data:text/javascript;base64,' + src.toString('base64'));

const CB = 'ComputeBudget111111111111111111111111111111';
const POOL = '5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx';
const SPONSOR = base58(new Uint8Array(32).fill(0x11));
const USER = base58(new Uint8Array(32).fill(0x22));
const ACC_A = base58(new Uint8Array(32).fill(0x33));
const ACC_B = base58(new Uint8Array(32).fill(0x44));
const BH = base58(new Uint8Array(32).fill(0x55));

function encodeV0({ keys, readonlySigned, readonlyUnsigned, signers, instructions }) {
  const keyBytes = keys.map(un58);
  const idx = k => keys.indexOf(k);
  const ixs = instructions.map(ix => concat(
    [idx(ix.program), ix.accounts.length],
    Uint8Array.from(ix.accounts.map(idx)),
    [ix.data.length],
    ix.data,
  ));
  return concat(
    [128, signers, readonlySigned, readonlyUnsigned, keys.length],
    ...keyBytes,
    un58(BH),
    [ixs.length],
    ...ixs,
    [0],
  );
}

const cuLimitData = concat([2], le(1_299_999, 4));
const cuPriceData = micro => concat([3], le(micro, 8));
const poolData = new TextEncoder().encode('AS2D' + 'x'.repeat(20));

test('D8: 2-signer sponsored SPL deposit accepts bounded SetComputeUnitPrice and reordered keys', () => {
  const expected = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, USER, ACC_A, ACC_B, CB, POOL],
    instructions: [
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });

  // Wallet injects a bounded SetComputeUnitPrice (50,000 micro-lamports/CU -> ~65,000 lamports <= 100,000)
  // AND swaps non-signer writable keys (ACC_B, ACC_A) and readonly unsigned keys (POOL, CB).
  const actual = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, USER, ACC_B, ACC_A, POOL, CB],
    instructions: [
      { program: CB, accounts: [], data: cuPriceData(50_000n) },
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });

  const dec = decodeMessageV0(actual);
  assert.equal(dec.signers, 2);
  assert.equal(dec.readonlySigned, 1);

  // Must pass sameDeposit without throwing.
  sameDeposit(actual, expected);

  // Must pass checkedDeposit when signature[1] verifies against USER over `actual`.
  const sig1 = new Uint8Array(64).fill(0x7a);
  const signed = {
    message: { serialize: () => actual },
    signatures: [new Uint8Array(64), sig1],
    serialize: () => concat([2], new Uint8Array(64), sig1, actual),
  };
  const out = checkedDeposit(signed, expected, USER, (pk, msg, sig) =>
    pk === USER && hex(msg) === hex(actual) && hex(sig) === hex(sig1)
  );
  assert.equal(out.sponsored, true);
  assert.equal(out.message, hex(actual));
  assert.equal(out.user_signature, hex(sig1));
});

test('D8: sponsored SPL deposit rejects excessive priority fee, changed co-signer, and extra instructions', () => {
  assert.equal(MAX_SPONSOR_PRIORITY_LAMPORTS, 100_000n);
  const expected = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, USER, ACC_A, ACC_B, CB, POOL],
    instructions: [
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });

  // Priority fee > 100,000 lamports (200,000 micro-lamports/CU * 1.3M CU = 260,000 lamports) -> REJECT.
  const tooHigh = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, USER, ACC_A, ACC_B, CB, POOL],
    instructions: [
      { program: CB, accounts: [], data: cuPriceData(200_000n) },
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });
  assert.throws(() => sameDeposit(tooHigh, expected), /priority fee too high/);

  // Changed co-signer (keys[1]) -> REJECT.
  const wrongCoSigner = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, ACC_A, USER, ACC_B, CB, POOL],
    instructions: [
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });
  assert.throws(() => sameDeposit(wrongCoSigner, expected), /co-signer/);

  // Extra Pool instruction -> REJECT.
  const extraIx = encodeV0({
    signers: 2,
    readonlySigned: 1,
    readonlyUnsigned: 2,
    keys: [SPONSOR, USER, ACC_A, ACC_B, CB, POOL],
    instructions: [
      { program: CB, accounts: [], data: cuLimitData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
      { program: POOL, accounts: [ACC_A, ACC_B, USER], data: poolData },
    ],
  });
  assert.throws(() => sameDeposit(extraIx, expected), /instructions/);
});
