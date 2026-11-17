import AspisVaultTraceComplete6
/-! Keyed facade. Definition and verbatim adopted paragraph are in
AspisVaultTraceComplete6, avoiding X21 read-only contracts-directory shadowing.
No new trust. EntryOwner and RuntimeAtomic6 remain named and pending. -/
#print AspisContracts.RUNTIME_CUSTODY21.traceComplete6
#print axioms AspisContracts.RUNTIME_CUSTODY21.traceComplete6

/-! RUNTIME-CUSTODY21, adopted complete-trace paragraph, verbatim:

The ordered instruction/CPI/write trace is complete and faithful to validator
execution, including every writable-account effect and success/failure result.
Nested failed calls roll back to their entry states. Top-level instruction
failure aborts instruction effects. Full transaction endpoints also contain
fee effects and, for validated durable-nonce transactions, the retained nonce
advance. These runtime preprocessing and rollback effects must instantiate
`atom before entry` and `rollback before entry tentative rolledBack` in the
new relation; no claim that failed physical post-state equals original pre-state
is made.

-/
