// Pending AS2D v2 deposit error-clearing and blockhash-expiry reconciliation (Defect F1).

export function shouldClearDepositOnError(error) {
  const msg = String(error ?? '');
  return (
    /simulation rejected/.test(msg) ||
    /RPC sendTransaction rejected:/.test(msg) ||
    /finalized transaction rejected/.test(msg) ||
    /RPC simulateTransaction transport failed/.test(msg) ||
    /deposit signature mismatch|sponsored deposit mismatch|sponsored deposit signature invalid|wallet changed the deposit/.test(msg)
  );
}

export function clearPendingDepositRecords({ bridge, secretBridge, key, skey }) {
  bridge.store(key + '-deposit-submitted', null);
  bridge.store(key + '-deposit-pending', null);
  secretBridge.store(skey + '-notes', null);
}

export function reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid }) {
  const sig = bridge.load(key + '-deposit-submitted');
  if (!sig) return { cleared: false, reason: 'none' };
  const pending = bridge.load(key + '-deposit-pending');
  const st = bridge.balanceRpc('getSignatureStatuses', [[sig], { searchTransactionHistory: true }]).value[0];
  const notes = secretBridge.load(skey + '-notes');
  if (!st) {
    const matchesPending = pending && pending.sig === sig;
    const rawLvh = matchesPending ? pending.lastValidBlockHeight : null;
    const lvh = rawLvh !== null && rawLvh !== undefined ? Number(rawLvh) : NaN;
    if (Number.isFinite(lvh) && lvh >= 0) {
      let currentHeight = null;
      try {
        currentHeight = Number(bridge.balanceRpc('getBlockHeight', [{ commitment: 'finalized' }]));
      } catch {}
      if (Number.isFinite(currentHeight) && currentHeight > lvh) {
        clearPendingDepositRecords({ bridge, secretBridge, key, skey });
        return { cleared: true, reason: 'blockhash_expired' };
      }
    } else if (matchesPending && typeof pending.blockhash === 'string' && pending.blockhash.length > 0) {
      let valid = null;
      try {
        const res = bridge.balanceRpc('isBlockhashValid', [pending.blockhash, { commitment: 'finalized' }]);
        valid = res?.value;
      } catch {}
      if (valid === false) {
        clearPendingDepositRecords({ bridge, secretBridge, key, skey });
        return { cleared: true, reason: 'blockhash_invalid' };
      }
    }
    throw Error('previous shield not yet confirmed; wait and retry');
  }
  if (st.err === null && st.confirmationStatus !== 'finalized') {
    throw Error('previous shield not yet finalized; wait and retry');
  }
  if (st.err === null && notes && secretBridge.load(skey + '-held') && !held().some(n => nid(n) === nid(notes.input))) {
    setHeld([...held(), notes.input]);
  }
  clearPendingDepositRecords({ bridge, secretBridge, key, skey });
  return { cleared: true, reason: st.err === null ? 'finalized' : 'failed_on_chain' };
}
