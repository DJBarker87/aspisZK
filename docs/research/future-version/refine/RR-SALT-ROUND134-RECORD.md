# RR-SALT round 134

Proved that aliases between distinct derivation coordinates of actual executed stage leaves imply a seed collision or salt-output collision, whether or not either leaf was saved. The alias case for a replacement salt, public-replay factorisation, A1–A3, the joint satisfier for the new premises, and the composed RR end bound remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15 toward obligation 13. It is not a source refinement or a composed security bound.

`AspisRRSalt134Alias.lean:17`, complete statement in namespace `AspisRR.RoundSalt134`:

```lean
theorem actual_stage_alias_collision {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v w : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (hw : w ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (y z : Yc) (mid root mid' root' : State) (i j : Fin 262144)
    (by24 : y.s < 24) (bz24 : z.s < 24)
    (byrun : y.s < 3 * nAttempts D (tapeOf seeds) v.history)
    (bzrun : z.s < 3 * nAttempts D (tapeOf seeds) w.history)
    (hy : completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K v)
    (hz : completed nodeC (famT (stageFamily z)) (stageId w.history.replies.length z)
      (stageLeaf D (tapeOf seeds) w.history w.history.replies.length z mid'
        (stageId w.history.replies.length z) root' K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K w)
    (different : v.history.replies.length ≠ w.history.replies.length ∨ y.s ≠ z.s ∨ i ≠ j)
    (halias : (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).address =
      (stageLeaf D (tapeOf seeds) w.history w.history.replies.length z mid'
        (stageId w.history.replies.length z) root' K j.val).address) :
    ¬ Function.Injective seeds ∨ RoundSalt131.SaltOutputCollision D seeds K
```

The visits must be actual campaign visits; the two stage-membership and stage-bound hypotheses identify executed stages. The indices are bounded by the `Fin 262144` types. `different` asserts distinct call, stage or leaf coordinates and `halias` is the equality being analyzed. The result has no saved-leaf premise and no premise on the adversary's submission or queries. It uses the previously proved stage-coordinate identification and seed-address injectivity. A replacement salt in the proposed swap need not be an answer at an original derivation coordinate; this theorem does not settle aliases involving that replacement. The proof also does not identify any additional unsaved coordinate as structurally unable to alias. Different leaf families are structurally separated by the existing `famAddr_family_ne` theorem.

Source inspection at pin c88da9f6fbd finds `leaf_salt_seed` uses in `crates/aspis-prover/src/state_only_entropy.rs`; readers at lines 700, 724, 747 and 807 are derivations, as classified by the round 126 lead ruling. The earlier one-call joint satisfier does not discharge the new swap premises. D0 is a model instance still to be constructed, and identification of the pinned prover's data with an instance satisfying the real squeeze frame, public-replay factorisation and any further structural premises remains open.

The focused compile receipt is in `RR-SALT-ROUND134-RECEIPTS.json`. Attempt a1 could not start Lean, a2 used an incompatible toolchain, and a3 had a syntax error; a4 used the recorded X20 environment after correcting the source. No limit was raised. The next step is the replacement-salt alias case, accounting for any additional collision event required by its sampling, before public replay and the swap. The prior round's collision terms have not been attached to `RR_end_R3`. Item status otherwise remains as in round 133. Landing check exits 0.

Status: target not yet established.
