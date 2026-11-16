# P2-SEM round 5

Continuation from 2bf4787031f. Read /Users/dominic/ZK/AGENTS.md completely.
Initial environment check passed all four pinned emission hashes. No HOLD at
the first launch. No Rust, emission, model, library or wallet key changed.

## Four-row group step

AspisSemanticPoseidonGroupStep.lean:16 proves actual successful execution of
one external_linear_lazy_loop0 body, preservation of canonicality, and its
four addressed lanes equal to the existing R0P.poseidonMat4. stateGroupMat
only names this existing model operation and address expression.

```lean
theorem state_external_group_step (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val < 4)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, external_linear_lazy_loop0.body state g =
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val / 4 = g.val then
        stateGroupMat state ⟨g.val,hg⟩ ⟨j.val % 4,Nat.mod_lt _ (by decide)⟩
        else absQM31 (arrayAt state j))
```

Hypotheses: canonical input is the named arithmetic domain; group<4 is the
active source-loop domain. The named CoreArraySliceOps.arrayMap contract
is reused unchanged from round 4, with the same CoreArraySliceOps HM-D trust
row and ordered map justification. All address bounds, four actual array
reads/writes and row calls are discharged. No width premise. This is a local
source-loop-step refinement, not the entire external layer or oracle.

P2-SEM-r5-groupstep-4: exit 0, wall 4.29s, peak RSS 4,212,932 KiB,
swap 0. Axioms: propext, Classical.choice, Quot.sound, core.array.Array.map
(the pinned external, CoreArraySliceOps HM-D, used under its explicit contract).
Attempts 1–3 failed on local proof elaboration: read-lemma names, coordinate
reconstruction, numeric scalar normalization and monadic pure normalization.
No domain weakening or resource-limit increase. Full source hashes, exact
commands, revisions, cap/admission and receipts for every attempt are in
P2-SEM-ROUND5-COMPILES.json. Every launch checks HOLD, uses fv_slot with
8 GiB/no swap, and runs one lane scope. Dependencies reused by reference
from the round-4 source-matched cache; no full replay.

Status: target not yet established.
