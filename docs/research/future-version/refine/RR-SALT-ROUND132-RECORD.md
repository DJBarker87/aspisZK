# RR-SALT round 132

Proved stage-coordinate identification for every actual visited stage and an alias-to-collision implication for distinct saved coordinates, without the salt-identification hypothesis from round 131. The lazy END event law and its combined seed and salt-output bound, public-replay factorisation, A1–A3, and the new joint satisfier remain open. Out of scope: the real program; any bit figure.

Obligation note: these are model theorems advancing RR obligation 15 toward obligation 13; they are not source refinements or a composed probability bound.

The following are the complete statements, in namespace `AspisRR.RoundSalt132`:

`AspisRRSalt132Coordinate.lean:20`:

```lean
theorem stage_leaf_coordinate {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (y : Yc) (mid root : State) (i : Fin 262144)
    (stage : completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K v)
    (bound : y.s < 3 * nAttempts D (tapeOf seeds) v.history) (h24 : y.s < 24) :
    ∃ m : Fin n, m.val = v.history.replies.length ∧
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).salt =
      K (derivAddress D seeds (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i)))
```

`AspisRRSalt132Stage.lean:16`:

```lean
theorem actual_stage_coordinates {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (es : List SEvent) (mem : es ∈ RoundSalt82.visitStages D (tapeOf seeds) K v) :
    ∃ (y : Yc) (mid root : State) (h24 : y.s < 24) (m : Fin n),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∧
      m.val = v.history.replies.length ∧ ∀ i : Fin 262144,
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).salt =
      K (derivAddress D seeds (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i)))
```

`AspisRRSalt132Alias.lean:15`:

```lean
theorem saved_alias_collision {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (halias : Round67.DuplicateHonestLeaf (run K (genI nodeC D (tapeOf seeds) C dec))) :
    ¬ Function.Injective seeds ∨ RoundSalt131.SaltOutputCollision D seeds K
```

The first theorem takes a visit, a stage expression, bounds on its stage counter, and a bounded leaf index. Its stage membership hypothesis is not used in the proof: the execution bounds and visit history supply the needed sampler entry. The second theorem obtains those bounds and a representation from actual stage membership and covers every leaf index. Neither theorem assumes distinct seeds. The final theorem uses the existing `FreshSaltInventory` under distinct seeds, so a distinct-coordinate alias of saved leaves implies one of the two explicitly named collision events. It does not claim this for arbitrary leaves without a stage or saved-leaf connection.

The new salt-output term remains `choose(24 n * 262144, 2) / 2^256` conditional on distinct seeds in the installed uniform-value experiment. In units of `2^-100` it is approximately `2.16667084305 × 10^-34` at n = 1 and `2.38228016415 × 10^-22` at n = 2^20. Round 131 supplies that conditional bound; this round does not transport the oracle-wide event to the lazy END experiment or add it to the end bound.

The c88da9f6fbd `leaf_salt_seed` search found derivation readers at `state_only_entropy.rs:700,724,747,807`, classified by the round 126 lead ruling; other hits are construction, moves, and tests. This is not source-to-model correspondence. The pinned prover's identification with an `R3Data` satisfying the real squeeze frame and public-replay factorisation, and any further structural premises including payW if reached, remains an OPEN instance obligation. D0 remains a model instance obligation.

Focused compile receipts are in RR-SALT-ROUND132-RECEIPTS.json. Failed stage attempts a1 and a2 had elaboration errors; failed alias attempts a1–a3 had syntax or name/type errors. No memory limit was raised. Earlier compiled dependencies were reused. The next step is U2: extend the lazy END observation to include derivation answers and establish the collision-event law, then discharge the seed complement and explicitly add both charges. U3 and U4 remain open. Items 1–3 remain done at model whole-visit level; item 4 partial, item 5 done at public replay level, item 6 partial, item 7 done only for its earlier one-call premises, item 8 partial, and items 9–10 open. Round 107's memory failure was not rerun. Landing check exits 0.

Status: target not yet established.
