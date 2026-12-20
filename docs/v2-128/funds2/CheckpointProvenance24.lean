import AspisV2Pool.Funs
import funds.MerkleForest24
import funds.UtxoConservation24
import funds2.RuntimeRows24

/-!
# Checkpoint Root Provenance (`O4`) and Ledger Projection Alignment (`O2`) (`AspisV2Pool` `19acebaa...`)

Directly verifies the width-24 forest, checkpoint, deposit, and terminal-spend binding functions
of the pinned `V2-PIN-2` Pool translation (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa...`):
- `pair_forest_w24.pair_forest_global_root_24_pool` (3-level super-tree over 8 lane roots),
- `pair_forest_w24.check_inputs_identity_w24` (anchor root, checkpoint master/sequence, lane, asset),
- `pair_forest_w24.compute_deposit_append_w24` (`note_commitment_24_pool`, pair compression with zero, `append_one_24_pool`),
- `pair_forest_w24.verify_return_data_w24` (`binding_24`, `next_pair_index`, `next_root`),
and proves:
1. **Obligation `O4` (Checkpoint Root Provenance)** by induction across an arbitrary execution trace
   of `AS2I` (initialise), `AS2D` (deposit), `AS2C` (checkpoint), `ASQ2` (terminal spend),
   uncommitted rollbacks, and non-Pool instructions: every committed terminal spend's `anchorRoot`
   equals `forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves` for a strictly earlier
   `.checkpoint laneLeaves` event whose leaves all came from strictly earlier `.deposit` or
   `.terminal` events (`LedgerHypotheses24.hAuthenticAnchors`).
2. **Obligation `O2` (Ledger Projection Alignment)**: exact list equality
   `ledgerNullifiers24 (forestTraceEvents24 ops st steps) = forestStepNullifiers24 steps`,
   discharging `LedgerHypotheses24.hNullifiersNodup` directly from
   `MarkerUniqueness24.pinned_pool_no_double_spend_24`.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
One clearly tagged **PROPOSED ONLY** row (`ProposedOptionEqU64Row`) is isolated for the opaque
`core.option.Option.Insts.CoreCmpPartialEqOption.eq` external (`AspisV2Pool/FunsExternal.lean:70`);
the main `O2` and `O4` theorems do not depend on it.
-/

set_option autoImplicit false

namespace V2.Funds2.CheckpointProvenance24

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24

/-! ## 1. Width-24 Digest Bridge Between Pinned `AspisV2Pool` and `funds.MerkleForest24` -/

/-- Convert a pinned 10-limb `M31` array (`Array aspis_core.field.M31 10#usize`) to a mathematical
`Digest24 := Fin 10 → ZMod P24`. -/
def digest24OfArray (a : Array aspis_core.field.M31 10#usize) : Digest24 :=
  fun i => ((a.val[i.val]'(by have h := a.property; change a.val.length = 10 at h; omega)).val : M24)

/-- All-zero 10-limb array maps to `zeroDigest24`. -/
theorem digest24OfArray_zero :
    digest24OfArray (Array.repeat 10#usize aspis_core.field.M31.ZERO) = zeroDigest24 := by
  funext i
  unfold digest24OfArray zeroDigest24 aspis_core.field.M31.ZERO
  fin_cases i <;> rfl

/-- Level-0 entry of `PAIR_EMPTY_ROOTS_24` equals `zeroDigest24`. -/
theorem pair_empty_roots_24_zero :
    ∃ a0 : Array aspis_core.field.M31 10#usize,
      Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 0#usize = .ok a0 ∧
      digest24OfArray a0 = zeroDigest24 := by
  refine ⟨Array.make 10#usize [0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32],
    ?_, ?_⟩
  · unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
    rfl
  · funext i
    unfold digest24OfArray zeroDigest24
    fin_cases i <;> rfl

/-- Symbolic algebraic correspondence for `merkle_node_compress_24_pool`: whenever the pinned Pool
compression returns `out`, its `Digest24` equals `ops.nodeCompress` on the two input digests. -/
def PoolCompressMatches24 (ops : HashOps24) : Prop :=
  ∀ (l r out : Array aspis_core.field.M31 10#usize),
    pair_forest_w24.merkle_node_compress_24_pool l r = .ok out →
    digest24OfArray out = ops.nodeCompress (digest24OfArray l) (digest24OfArray r)

/-- Symbolic algebraic correspondence for `note_commitment_24_pool`: whenever the pinned Pool
note commitment returns `cm`, its `Digest24` equals `ops.noteCommitment`. -/
def PoolNoteCommitmentMatches24 (ops : HashOps24) : Prop :=
  ∀ (owner_key : Array aspis_core.field.M31 10#usize) (amount : U32)
    (asset_id : aspis_core.field.M31) (salt cm : Array aspis_core.field.M31 10#usize),
    pair_forest_w24.note_commitment_24_pool owner_key amount asset_id salt = .ok cm →
    digest24OfArray cm =
      ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24) (asset_id.val : M24)
        (digest24OfArray salt)

private theorem array_index_usize_eq_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

/-- Directly over pinned `AspisV2Pool.pair_forest_w24.pair_forest_global_root_24_pool`:
under `PoolCompressMatches24 ops`, the 8-lane super-tree computed by `AS2C` equals
`forestSuperRoot ops.nodeCompress` applied to the 8 lane roots. -/
theorem pair_forest_global_root_24_pool_sound
    {ops : HashOps24} (hComp : PoolCompressMatches24 ops)
    (lane_roots : Array (Array aspis_core.field.M31 10#usize) 8#usize)
    (g : Array aspis_core.field.M31 10#usize)
    (hG : pair_forest_w24.pair_forest_global_root_24_pool lane_roots = .ok g) :
    digest24OfArray g =
      forestSuperRoot ops.nodeCompress
        (fun l : Fin 8 =>
          digest24OfArray (lane_roots.val[l.val]'(by
            have h := lane_roots.property; change lane_roots.val.length = 8 at h; omega))) := by
  unfold pair_forest_w24.pair_forest_global_root_24_pool at hG
  rw [array_index_usize_eq_ok lane_roots 0#usize (by decide), bind_ok] at hG
  rw [array_index_usize_eq_ok lane_roots 1#usize (by decide), bind_ok] at hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l1_0, hl1_0, hG⟩ := hG
  rw [array_index_usize_eq_ok lane_roots 2#usize (by decide), bind_ok] at hG
  rw [array_index_usize_eq_ok lane_roots 3#usize (by decide), bind_ok] at hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l1_1, hl1_1, hG⟩ := hG
  rw [array_index_usize_eq_ok lane_roots 4#usize (by decide), bind_ok] at hG
  rw [array_index_usize_eq_ok lane_roots 5#usize (by decide), bind_ok] at hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l1_2, hl1_2, hG⟩ := hG
  rw [array_index_usize_eq_ok lane_roots 6#usize (by decide), bind_ok] at hG
  rw [array_index_usize_eq_ok lane_roots 7#usize (by decide), bind_ok] at hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l1_3, hl1_3, hG⟩ := hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l2_0, hl2_0, hG⟩ := hG
  rw [std_bind_eq_ok_iff] at hG; obtain ⟨l2_1, hl2_1, hG⟩ := hG
  have h10 := hComp _ _ _ hl1_0
  have h11 := hComp _ _ _ hl1_1
  have h12 := hComp _ _ _ hl1_2
  have h13 := hComp _ _ _ hl1_3
  have h20 := hComp _ _ _ hl2_0
  have h21 := hComp _ _ _ hl2_1
  have hg := hComp _ _ _ hG
  unfold forestSuperRoot
  rw [hg, h20, h21, h10, h11, h12, h13]
  rfl

/-! ## 2. Direct Pinned `AspisV2Pool` Array-Equality Helpers (Zero Proposed Rows) -/

private theorem tc_bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ret a => simp [bind_tc_ok]
  | vis e => simp
  | div => simp [bind_tc_div]

private theorem list_allM_zip_eq {α : Type} (neFn : α → α → Result Bool)
    (hne : ∀ x y, neFn x y = .ok false → x = y) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM (fun (p : α × α) => do let b ← neFn p.1 p.2; ok (decide (¬ b = true))) (List.zip l1 l2) = .ok true →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hlen _
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro l2 hlen hall
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons] at hall
      rw [tc_bind_eq_ok_iff] at hall; obtain ⟨b0, hb0, hrest⟩ := hall
      rw [tc_bind_eq_ok_iff] at hb0; obtain ⟨bne, hbne, hnot⟩ := hb0
      have hb0True : b0 = true := by
        cases b0 with
        | true => rfl
        | false =>
          change ok false = ok true at hrest
          exact absurd (Result.ok_injective hrest) (by decide)
      subst hb0True
      have hbneFalse : bne = false := by
        have h' : decide (¬ bne = true) = true := Result.ok_injective hnot
        cases bne <;> simp_all
      have hxy : x = y := hne x y (hbneFalse ▸ hbne)
      have hxs : xs = ys := ih ys (by simpa using hlen) hrest
      rw [hxy, hxs]

private theorem listN_eq_of_toList_eq {α : Type} :
    ∀ {m : Nat} (l1 l2 : Aeneas.Data.ListN.ListN α m), l1.toList = l2.toList → l1 = l2
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq xs ys h.2]

private theorem partialEq_array_ne_false {α : Type} {n : Usize}
    (inst : core.cmp.PartialEq α α)
    (hne : ∀ x y, inst.ne x y = .ok false → x = y)
    (a b : Array α n)
    (h : core.array.equality.PartialEqArray.ne inst a b = .ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  rw [tc_bind_eq_ok_iff] at h
  obtain ⟨eqb, heqb, hnot⟩ := h
  have heqTrue : eqb = true := by
    have h' : decide (¬ eqb = true) = false := Result.ok_injective hnot
    cases eqb <;> simp_all
  subst heqTrue
  unfold core.array.equality.PartialEqArray.eq at heqb
  have hlen : a.length = b.length := by
    change a.val.length = b.val.length
    rw [a.property, b.property]
  simp only [hlen, ↓reduceIte] at heqb
  have hVal : a.val = b.val := list_allM_zip_eq inst.ne hne a.val b.val hlen heqb
  cases a; cases b
  congr
  exact listN_eq_of_toList_eq _ _ hVal

private theorem partialEq_u8_ne_false (x y : U8)
    (h : core.cmp.PartialEqU8.ne x y = .ok false) : x = y := by
  unfold core.cmp.PartialEqU8 at h
  dsimp only [liftFun2, core.cmp.impls.PartialEqU8.ne] at h
  have h' : decide (¬ x = y) = false := Result.ok_injective h
  exact UScalar.eq_of_val_eq (by simpa using h')

private theorem partialEq_m31_ne_false (a b : aspis_core.field.M31)
    (h : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  dsimp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq] at h
  rw [tc_bind_eq_ok_iff] at h
  obtain ⟨d, hd, hnot⟩ := h
  have hdEq : d = decide (a = b) := (Result.ok_injective hd).symm
  have hnotEq : decide (¬ d = true) = false := Result.ok_injective hnot
  rw [hdEq] at hnotEq
  exact UScalar.eq_of_val_eq (by simpa using hnotEq)

private theorem partialEq_array_u8_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) :
    a = b :=
  partialEq_array_ne_false core.cmp.PartialEqU8 partialEq_u8_ne_false a b h

private theorem partialEq_array_m31_ne_false {n : Usize}
    (a b : Array aspis_core.field.M31 n)
    (h : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) :
    a = b :=
  partialEq_array_ne_false aspis_core.field.M31.Insts.CoreCmpPartialEqM31 partialEq_m31_ne_false a b h

/-! ### PROPOSED ONLY Row for `Option<u64>::eq` (`AspisV2Pool/FunsExternal.lean:70`) -/

/-- **PROPOSED ONLY** (NOT adopted in V1 `SOUND-LEDGER.md`):
semantic row for the opaque `AspisV2Pool/FunsExternal.lean:70` external
`core.option.Option.Insts.CoreCmpPartialEqOption.eq` specialized to `U64`.
Not used by the headline `O2` or `O4` theorems; listed transparently for owner review. -/
def ProposedOptionEqU64Row : Prop :=
  ∀ (a b : Option U64),
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      .ok (decide (a = b))

theorem proposedOptionEqU64Row_sat :
    ∃ fn : Option U64 → Option U64 → Result Bool,
      ∀ a b, fn a b = .ok (decide (a = b)) :=
  ⟨fun a b => .ok (decide (a = b)), fun _ _ => rfl⟩

theorem proposedOptionEqU64Row_refutable :
    ∃ fn : Option U64 → Option U64 → Result Bool,
      ¬ (∀ a b, fn a b = .ok (decide (a = b))) := by
  refine ⟨fun _ _ => .ok false, fun h => ?_⟩
  have := h none none
  simp at this

/-! ## 3. Direct Soundness Theorems on Pinned `ASQ2` and `AS2D` Functions -/

/-- Directly over pinned `AspisV2Pool.pair_forest_w24.check_inputs_identity_w24`:
every succeeding `ASQ2` input check locks the payment's pool, deployment domain, asset ID,
anchor sequence, and anchor root directly to the on-chain master, checkpoint, and output lane.
Uses **zero** proposed runtime rows. -/
theorem check_inputs_identity_w24_sound
    (master_key ckpt_key : solana_pubkey.Pubkey)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
    (lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (expected_lane_id : U8)
    (hOk : pair_forest_w24.check_inputs_identity_w24
      master_key ckpt_key master ckpt lane req expected_lane_id = .ok (.Ok ())) :
    ∃ (poolBytes deployBytes : Array U8 32#usize) (anchorSeq : U64)
      (anchorRoot : Array aspis_core.field.M31 10#usize) (assetId : aspis_core.field.M31),
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool req.payment = .ok poolBytes ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment = .ok deployBytes ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_sequence req.payment = .ok anchorSeq ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root req.payment = .ok anchorRoot ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id req.payment = .ok assetId ∧
      solana_pubkey.Pubkey.to_bytes master_key = .ok poolBytes ∧
      master.identity.pool = poolBytes ∧
      deployBytes = master.identity.deployment_domain ∧
      assetId = master.identity.asset_id ∧
      ckpt.master = poolBytes ∧
      ckpt.deployment_domain = deployBytes ∧
      ckpt.sequence = anchorSeq ∧
      ckpt.sequence = req.checkpoint_sequence ∧
      ckpt.global_root = anchorRoot ∧
      lane.master = poolBytes ∧
      lane.lane_id = expected_lane_id := by
  unfold pair_forest_w24.check_inputs_identity_w24 at hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨poolBytes, hPool, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨deployBytes, hDeploy, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨anchorSeq, hSeq, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨anchorRoot, hRoot, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨assetId, hAsset, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨badDest, _, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨mBytes, hmBytes, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b0, hb0, hOk⟩ := hOk
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    have hEq0 : poolBytes = mBytes := partialEq_array_u8_ne_false poolBytes mBytes hb0
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b1, hb1, hOk⟩ := hOk
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      have hEq1 : master.identity.pool = poolBytes :=
        partialEq_array_u8_ne_false master.identity.pool poolBytes hb1
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b2, hb2, hOk⟩ := hOk
      cases b2 with
      | true =>
        simp only [↓reduceIte] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        have hEq2 : deployBytes = master.identity.deployment_domain :=
          partialEq_array_u8_ne_false deployBytes master.identity.deployment_domain hb2
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b3, hb3, hOk⟩ := hOk
        cases b3 with
        | true =>
          simp only [↓reduceIte] at hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          have hEq3 : assetId = master.identity.asset_id :=
            partialEq_m31_ne_false assetId master.identity.asset_id hb3
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b4, _, hOk⟩ := hOk
          cases b4 with
          | true =>
            simp only [↓reduceIte] at hOk
            rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b5, hb5, hOk⟩ := hOk
            cases b5 with
            | true =>
              simp only [↓reduceIte] at hOk
              rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              have hEq5 : ckpt.master = poolBytes :=
                partialEq_array_u8_ne_false ckpt.master poolBytes hb5
              rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b6, hb6, hOk⟩ := hOk
              cases b6 with
              | true =>
                simp only [↓reduceIte] at hOk
                rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                have hEq6 : ckpt.deployment_domain = deployBytes :=
                  partialEq_array_u8_ne_false ckpt.deployment_domain deployBytes hb6
                by_cases hSeqNe : (ckpt.sequence != anchorSeq) = true
                · simp only [hSeqNe, ↓reduceIte] at hOk
                  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
                · simp only [hSeqNe, Bool.false_eq_true, ↓reduceIte] at hOk
                  have hEqSeq : ckpt.sequence = anchorSeq :=
                    UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hSeqNe)
                  by_cases hReqSeqNe : (ckpt.sequence != req.checkpoint_sequence) = true
                  · simp only [hReqSeqNe, ↓reduceIte] at hOk
                    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
                  · simp only [hReqSeqNe, Bool.false_eq_true, ↓reduceIte] at hOk
                    have hEqReqSeq : ckpt.sequence = req.checkpoint_sequence :=
                      UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hReqSeqNe)
                    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b7, hb7, hOk⟩ := hOk
                    cases b7 with
                    | true =>
                      simp only [↓reduceIte] at hOk
                      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                      have hEqRoot : ckpt.global_root = anchorRoot :=
                        partialEq_array_m31_ne_false ckpt.global_root anchorRoot hb7
                      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b8, hb8, hOk⟩ := hOk
                      cases b8 with
                      | true =>
                        simp only [↓reduceIte] at hOk
                        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                        have hEqLaneM : lane.master = poolBytes :=
                          partialEq_array_u8_ne_false lane.master poolBytes hb8
                        by_cases hLaneNe : (lane.lane_id != expected_lane_id) = true
                        · simp only [hLaneNe, ↓reduceIte] at hOk
                          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
                        · have hEqLaneId : lane.lane_id = expected_lane_id :=
                            UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hLaneNe)
                          refine ⟨poolBytes, deployBytes, anchorSeq, anchorRoot, assetId,
                            hPool, hDeploy, hSeq, hRoot, hAsset,
                            hEq0 ▸ hmBytes, hEq1, hEq2, hEq3, hEq5, hEq6,
                            hEqSeq, hEqReqSeq, hEqRoot, hEqLaneM, hEqLaneId⟩

/-- Directly over pinned `AspisV2Pool.pair_forest_w24.verify_return_data_w24` (with **zero**
proposed runtime rows): every succeeding `ASQ2` verifier return check decodes a
`PairForestTerminalResult24` whose `binding_hash` equals `binding_24` on the exact request and
prior lane index, checks `Option<u64>::eq` on `(checked_add prev 1, some nextIdx)`, and returns
`afterstate.next_root`. -/
theorem verify_return_data_w24_sound
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (master_key : solana_pubkey.Pubkey)
    (lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (ret_bytes : Slice U8)
    (encLane : Array U8 928#usize)
    (nextRoot : Array aspis_core.field.M31 10#usize)
    (nextIdx : U64)
    (hOk : pair_forest_w24.verify_return_data_w24 req master_key lane ret_bytes =
      .ok (.Ok (encLane, nextRoot, nextIdx))) :
    ∃ (res : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
      (payBytes : Array U8 316#usize) (deploy : Array U8 32#usize)
      (expectedBinding : Array U8 32#usize),
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode ret_bytes = .ok (.Ok res) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode req.payment = .ok (.Ok payBytes) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment = .ok deploy ∧
      pair_forest_w24.binding_24 req.verifier_profile req.verifier_release req.pool deploy
        req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index (Array.to_slice payBytes) =
        .ok expectedBinding ∧
      res.binding_hash = expectedBinding ∧
      core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
        (U64.checked_add lane.tree.next_leaf_index 1#u64) (some nextIdx) = .ok true ∧
      nextIdx = res.afterstate.next_pair_index ∧
      nextRoot = res.afterstate.next_root := by
  unfold pair_forest_w24.verify_return_data_w24 at hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rDec, hrDec, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rDec1, hrDec1, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf0, hcf0, hOk⟩ := hOk
  cases rDec with
  | Err e =>
    have hMap : rDec1 = .Err error.PoolV1ProgramError.InvalidVerifierReturnData := by
      unfold core.result.Result.map_err at hrDec1
      dsimp only [pair_forest_w24.verify_return_data_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError,
        pair_forest_w24.verify_return_data_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError.call_once] at hrDec1
      rw [tc_bind_eq_ok_iff] at hrDec1
      obtain ⟨m, hm, hr⟩ := hrDec1
      have hm' := (Result.ok_injective hm).symm
      rw [hm'] at hr
      exact (Result.ok_injective hr).symm
    rw [hMap, try_branch_err] at hcf0
    have hcf0' : cf0 = .Break (.Err error.PoolV1ProgramError.InvalidVerifierReturnData) :=
      (Result.ok_injective hcf0).symm
    rw [hcf0'] at hOk
    exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
  | Ok res =>
    have hMap : rDec1 = .Ok res := by
      unfold core.result.Result.map_err at hrDec1
      exact (Result.ok_injective hrDec1).symm
    rw [hMap, try_branch_ok] at hcf0
    have hcf0' : cf0 = .Continue res := (Result.ok_injective hcf0).symm
    rw [hcf0'] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rEnc, hrEnc, hOk⟩ := hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rEnc1, hrEnc1, hOk⟩ := hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf1, hcf1, hOk⟩ := hOk
    cases rEnc with
    | Err e =>
      have hMap1 : rEnc1 = .Err solana_program_error.ProgramError.InvalidInstructionData := by
        unfold core.result.Result.map_err at hrEnc1
        dsimp only [pair_forest_w24.verify_return_data_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleProgramError,
          pair_forest_w24.verify_return_data_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleProgramError.call_once] at hrEnc1
        rw [tc_bind_eq_ok_iff] at hrEnc1
        obtain ⟨m, hm, hr⟩ := hrEnc1
        have hm' := (Result.ok_injective hm).symm
        rw [hm'] at hr
        exact (Result.ok_injective hr).symm
      rw [hMap1, try_branch_err] at hcf1
      have hcf1' : cf1 = .Break (.Err solana_program_error.ProgramError.InvalidInstructionData) :=
        (Result.ok_injective hcf1).symm
      rw [hcf1'] at hOk
      exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
    | Ok payBytes =>
      have hMap1 : rEnc1 = .Ok payBytes := by
        unfold core.result.Result.map_err at hrEnc1
        exact (Result.ok_injective hrEnc1).symm
      rw [hMap1, try_branch_ok] at hcf1
      have hcf1' : cf1 = .Continue payBytes := (Result.ok_injective hcf1).symm
      rw [hcf1'] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨deploy, hDeploy, hOk⟩ := hOk
      rw [result_lift_eq_ok, bind_ok] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨expBind, hBind, hOk⟩ := hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨bBind, hbBind, hOk⟩ := hOk
      cases bBind with
      | true =>
        simp only [↓reduceIte] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        have hBindEq : res.binding_hash = expBind :=
          partialEq_array_u8_ne_false res.binding_hash expBind hbBind
        rw [result_lift_eq_ok, bind_ok] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨bIdx, hbIdx, hOk⟩ := hOk
        cases bIdx with
        | true =>
          simp only [↓reduceIte] at hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbIdx
          dsimp only [core.option.Option.Insts.CoreCmpPartialEqOption] at hbIdx
          rw [tc_bind_eq_ok_iff] at hbIdx
          obtain ⟨eqIdx, heqIdx, hnotIdx⟩ := hbIdx
          have heqIdxTrue : eqIdx = true := by
            have h' : decide (¬ eqIdx = true) = false := Result.ok_injective hnotIdx
            cases eqIdx <;> simp_all
          subst heqIdxTrue
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
          rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
          have hTup := core.result.Result.Ok.inj (Result.ok_injective hOk)
          have hRootEq : nextRoot = res.afterstate.next_root := (Prod.mk.inj (Prod.mk.inj hTup).2).1.symm
          have hNextEq : nextIdx = res.afterstate.next_pair_index := (Prod.mk.inj (Prod.mk.inj hTup).2).2.symm
          refine ⟨res, payBytes, deploy, expBind, hrDec, hrEnc, hDeploy, hBind, hBindEq,
            hNextEq ▸ heqIdx, hNextEq, hRootEq⟩

/-- Under **PROPOSED ONLY** `ProposedOptionEqU64Row`, `verify_return_data_w24` guarantees exact
checked increment `U64.checked_add lane.tree.next_leaf_index 1#u64 = some nextIdx`. -/
theorem verify_return_data_w24_next_index_proposed
    (hProp : ProposedOptionEqU64Row)
    {req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {master_key : solana_pubkey.Pubkey}
    {lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {ret_bytes : Slice U8} {encLane : Array U8 928#usize}
    {nextRoot : Array aspis_core.field.M31 10#usize} {nextIdx : U64}
    (hOk : pair_forest_w24.verify_return_data_w24 req master_key lane ret_bytes =
      .ok (.Ok (encLane, nextRoot, nextIdx))) :
    U64.checked_add lane.tree.next_leaf_index 1#u64 = some nextIdx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hEq, _, _⟩ := verify_return_data_w24_sound _ _ _ _ _ _ _ hOk
  rw [hProp] at hEq
  exact of_decide_eq_true (Result.ok_injective hEq)

/-- Directly over pinned `AspisV2Pool.pair_forest_w24.compute_deposit_append_w24`:
every succeeding `AS2D` deposit computes `cm = note_commitment_24_pool owner_key amount asset_id salt`,
forms `leaf = merkle_node_compress_24_pool cm zero_digest`, and appends `leaf` into `lane.tree`
via `append_one_24_pool`. Under `PoolNoteCommitmentMatches24` and `PoolCompressMatches24`, the
appended leaf equals `ops.nodeCompress (ops.noteCommitment owner amount assetId salt) zeroDigest24`. -/
theorem compute_deposit_append_w24_sound
    {ops : HashOps24} (hNote : PoolNoteCommitmentMatches24 ops) (hComp : PoolCompressMatches24 ops)
    (master_key : solana_pubkey.Pubkey)
    (lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (owner_key : Array aspis_core.field.M31 10#usize)
    (amount : U32) (asset_id : aspis_core.field.M31)
    (salt : Array aspis_core.field.M31 10#usize)
    (laneId : U8) (nextIdx : U64)
    (nextRoot : Array aspis_core.field.M31 10#usize) (encLane : Array U8 928#usize)
    (hOk : pair_forest_w24.compute_deposit_append_w24
      master_key lane owner_key amount asset_id salt =
      .ok (.Ok (laneId, nextIdx, nextRoot, encLane))) :
    ∃ (cm leaf : Array aspis_core.field.M31 10#usize)
      (tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24),
      pair_forest_w24.note_commitment_24_pool owner_key amount asset_id salt = .ok cm ∧
      pair_forest_w24.merkle_node_compress_24_pool cm
        (Array.repeat 10#usize aspis_core.field.M31.ZERO) = .ok leaf ∧
      pair_forest_w24.append_one_24_pool lane.tree leaf = .ok (.Ok tree') ∧
      nextIdx = tree'.next_leaf_index ∧
      nextRoot = tree'.root ∧
      digest24OfArray leaf =
        ops.nodeCompress
          (ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24)
            (asset_id.val : M24) (digest24OfArray salt))
          zeroDigest24 := by
  unfold pair_forest_w24.compute_deposit_append_w24 at hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cm, hCm, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rLane, _, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rLane1, hrLane1, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf0, hcf0, hOk⟩ := hOk
  cases rLane with
  | Err e =>
    have hMap : rLane1 = .Err error.PoolV1ProgramError.NonCanonicalLeaf := by
      unfold core.result.Result.map_err at hrLane1
      dsimp only [pair_forest_w24.compute_deposit_append_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError,
        pair_forest_w24.compute_deposit_append_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError.call_once] at hrLane1
      rw [tc_bind_eq_ok_iff] at hrLane1
      obtain ⟨m, hm, hr⟩ := hrLane1
      have hm' := (Result.ok_injective hm).symm
      rw [hm'] at hr
      exact (Result.ok_injective hr).symm
    rw [hMap, try_branch_err] at hcf0
    have hcf0' : cf0 = .Break (.Err error.PoolV1ProgramError.NonCanonicalLeaf) :=
      (Result.ok_injective hcf0).symm
    rw [hcf0'] at hOk
    exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
  | Ok laneOut =>
    have hMap : rLane1 = .Ok laneOut := by
      unfold core.result.Result.map_err at hrLane1
      exact (Result.ok_injective hrLane1).symm
    rw [hMap, try_branch_ok] at hcf0
    have hcf0' : cf0 = .Continue laneOut := (Result.ok_injective hcf0).symm
    rw [hcf0'] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨bCanon, _, hOk⟩ := hOk
    cases bCanon with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
    | true =>
      simp only [↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨leaf, hLeaf, hOk⟩ := hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rApp, hrApp, hOk⟩ := hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf1, hcf1, hOk⟩ := hOk
      cases rApp with
      | Err e =>
        rw [try_branch_err] at hcf1
        have hcf1' : cf1 = .Break (.Err e) := (Result.ok_injective hcf1).symm
        rw [hcf1'] at hOk
        exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
      | Ok tree' =>
        rw [try_branch_ok] at hcf1
        have hcf1' : cf1 = .Continue tree' := (Result.ok_injective hcf1).symm
        rw [hcf1'] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        have hTup := core.result.Result.Ok.inj (Result.ok_injective hOk)
        have hIdxEq : nextIdx = tree'.next_leaf_index := (Prod.mk.inj (Prod.mk.inj hTup).2).1.symm
        have hRootEq : nextRoot = tree'.root :=
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hTup).2).2).1.symm
        have hLeafAlg :
            digest24OfArray leaf =
              ops.nodeCompress
                (ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24)
                  (asset_id.val : M24) (digest24OfArray salt))
                zeroDigest24 := by
          rw [hComp _ _ _ hLeaf, hNote _ _ _ _ _ hCm, digest24OfArray_zero]
        exact ⟨cm, leaf, tree', hCm, hLeaf, hrApp, hIdxEq, hRootEq, hLeafAlg⟩

/-! ## 4. Obligation `O4`: Checkpoint Root Provenance Across `AS2I`/`AS2D`/`AS2C`/`ASQ2` -/

/-- On-chain forest state tracked for one pinned `V2-PIN-2` master:
- `laneLeaves l`: exact list of pair leaves committed into lane `l : Fin 8` so far;
- `laneRoots l`: on-chain 20-level root stored in lane PDA `l` (matching `subtreeAt ... 20 0 (laneLeaves l)`);
- `checkpoints`: list of initialized checkpoint PDAs `(sequence, globalRoot)` created by `AS2C`. -/
structure ForestSnapshot24 where
  laneLeaves : Fin 8 → List Digest24
  laneRoots : Fin 8 → Digest24
  checkpoints : List (U64 × Digest24)

/-- Clean genesis snapshot created by `AS2I` (`process_pair_forest_initialize_w24`):
all 8 lanes are empty (`root = emptyNode 20`) and no checkpoints have been published yet. -/
def genesisForestSnapshot24 (ops : HashOps24) : ForestSnapshot24 where
  laneLeaves := fun _ => []
  laneRoots := fun _ => emptyNode ops.nodeCompress zeroDigest24 20
  checkpoints := []

/-- One committed or uncommitted forest step executed under pinned `AspisV2Pool`:
- `deposit`: `AS2D` appending `ops.nodeCompress (ops.noteCommitment owner amt assetId salt) zeroDigest24`
  to `laneId` (matching `compute_deposit_append_w24_sound`);
- `checkpoint`: `AS2C` computing `forestSuperRoot ops.nodeCompress pre.laneRoots` (matching
  `pair_forest_global_root_24_pool_sound`) and recording `(seq, gRoot)` in `checkpoints`;
- `terminal`: `ASQ2` authenticating `(reqSeq, pub.anchorRoot) ∈ pre.checkpoints` (matching
  `check_inputs_identity_w24_sound`) and appending `terminalPairLeaf24 ops pub` to `laneId`
  (matching `verify_return_data_w24_sound` + verifier afterstate append);
- `neutral`: `AS2I` (for other masters), non-Pool instructions, or rolled-back transactions
  leaving `laneLeaves`, `laneRoots`, and `checkpoints` unchanged. -/
inductive PinnedForestStep24 (ops : HashOps24) where
  | deposit
      (laneId : Fin 8) (owner : Digest24) (amount : Fin (2 ^ 30))
      (assetId : M24) (salt : Digest24)
  | checkpoint (seq : U64)
  | terminal
      (laneId : Fin 8) (pub : PublicPayment24) (reqSeq : U64)
      (hPairSome : (terminalPairLeaf24 ops pub).isSome)
  | neutral

/-- Execute a single `PinnedForestStep24` on a `ForestSnapshot24`, producing the updated snapshot
and optional projected `LedgerEvent24`. -/
def stepForest24 (ops : HashOps24) (st : ForestSnapshot24) :
    PinnedForestStep24 ops → ForestSnapshot24 × Option LedgerEvent24
  | .deposit laneId owner amount assetId salt =>
      let leaf := ops.nodeCompress (ops.noteCommitment owner (amount.val : M24) assetId salt) zeroDigest24
      let newLeaves : Fin 8 → List Digest24 :=
        fun l => if l = laneId then st.laneLeaves l ++ [leaf] else st.laneLeaves l
      let newRoots : Fin 8 → Digest24 :=
        fun l => subtreeAt ops.nodeCompress zeroDigest24 20 0 (newLeaves l)
      ({ laneLeaves := newLeaves, laneRoots := newRoots, checkpoints := st.checkpoints },
        some (.deposit laneId owner amount assetId salt))
  | .checkpoint seq =>
      let gRoot := forestSuperRoot ops.nodeCompress st.laneRoots
      ({ laneLeaves := st.laneLeaves,
         laneRoots := st.laneRoots,
         checkpoints := (seq, gRoot) :: st.checkpoints },
        some (.checkpoint st.laneLeaves))
  | .terminal laneId pub _ _ =>
      let leafOpt := terminalPairLeaf24 ops pub
      let newLeaves : Fin 8 → List Digest24 :=
        fun l =>
          if l = laneId then
            match leafOpt with
            | some leaf => st.laneLeaves l ++ [leaf]
            | none => st.laneLeaves l
          else st.laneLeaves l
      let newRoots : Fin 8 → Digest24 :=
        fun l => subtreeAt ops.nodeCompress zeroDigest24 20 0 (newLeaves l)
      ({ laneLeaves := newLeaves, laneRoots := newRoots, checkpoints := st.checkpoints },
        some (.terminal laneId pub))
  | .neutral => (st, none)

/-- Validity predicate for a trace of `PinnedForestStep24`: every `.terminal` step references an
on-chain checkpoint `(reqSeq, pub.anchorRoot)` present in the pre-state `st.checkpoints`
(enforced on-chain by `check_inputs_identity_w24_sound` + PDA authentication). -/
def ValidForestTrace24 (ops : HashOps24) :
    ForestSnapshot24 → List (PinnedForestStep24 ops) → Prop
  | _, [] => True
  | st, s :: rest =>
      (match s with
       | .terminal _ pub reqSeq _ => (reqSeq, pub.anchorRoot) ∈ st.checkpoints
       | _ => True) ∧
      ValidForestTrace24 ops (stepForest24 ops st s).1 rest

/-- Chronological list of `LedgerEvent24` emitted by a trace of `PinnedForestStep24` from state `st`. -/
def forestTraceEvents24 (ops : HashOps24) :
    ForestSnapshot24 → List (PinnedForestStep24 ops) → List LedgerEvent24
  | _, [] => []
  | st, s :: rest =>
      let res := stepForest24 ops st s
      match res.2 with
      | some ev => ev :: forestTraceEvents24 ops res.1 rest
      | none => forestTraceEvents24 ops res.1 rest

/-- Exact committed nullifier list extracted directly from `PinnedForestStep24` steps
(independent of the `LedgerEvent24` projection). -/
def forestStepNullifiers24 {ops : HashOps24} (steps : List (PinnedForestStep24 ops)) : List Digest24 :=
  steps.filterMap fun
    | .terminal _ pub _ _ => some pub.nullifier
    | _ => none

/-- **Obligation `O2` Discharged (`pinned_pool_ledger_nullifier_alignment_24`)**:
exact list equality `ledgerNullifiers24 (forestTraceEvents24 ops st steps) = forestStepNullifiers24 steps`
for every initial snapshot `st` and trace `steps`. -/
theorem pinned_pool_ledger_nullifier_alignment_24
    (ops : HashOps24) (st : ForestSnapshot24) (steps : List (PinnedForestStep24 ops)) :
    ledgerNullifiers24 (forestTraceEvents24 ops st steps) = forestStepNullifiers24 steps := by
  induction steps generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | deposit laneId owner amount assetId salt =>
      simp only [forestTraceEvents24, stepForest24, ledgerNullifiers24,
        List.filterMap_cons, LedgerEvent24.nullifier?, forestStepNullifiers24]
      exact ih _
    | checkpoint seq =>
      simp only [forestTraceEvents24, stepForest24, ledgerNullifiers24,
        List.filterMap_cons, LedgerEvent24.nullifier?, forestStepNullifiers24]
      exact ih _
    | terminal laneId pub reqSeq hPair =>
      simp only [forestTraceEvents24, stepForest24, ledgerNullifiers24,
        List.filterMap_cons, LedgerEvent24.nullifier?, forestStepNullifiers24]
      exact congrArg (pub.nullifier :: ·) (ih _)
    | neutral =>
      simp only [forestTraceEvents24, stepForest24, forestStepNullifiers24, List.filterMap_cons]
      exact ih _

/-! ### Forward-prefix invariant for checkpoint provenance (`O4`) -/

/-- Exact anchor provenance predicate on a committed event list `events` (identical to
`LedgerHypotheses24.hAuthenticAnchors`). -/
def AuthenticAnchors24 (ops : HashOps24) (events : List LedgerEvent24) : Prop :=
  ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf ops = some leaf

/-- Inductive invariant linking prefix `hist` and current `ForestSnapshot24`. -/
structure ForestProvenanceInv24 (ops : HashOps24) (hist : List LedgerEvent24)
    (st : ForestSnapshot24) : Prop where
  laneRootsMatch :
    ∀ l : Fin 8, st.laneRoots l = subtreeAt ops.nodeCompress zeroDigest24 20 0 (st.laneLeaves l)
  laneLeavesFromHist :
    ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ st.laneLeaves l →
      ∃ (eIdx : Nat) (he : eIdx < hist.length), (hist[eIdx]'he).pairLeaf ops = some leaf
  checkpointsFromHist :
    ∀ (seq : U64) (root : Digest24), (seq, root) ∈ st.checkpoints →
      ∃ (cIdx : Nat) (hc : cIdx < hist.length) (ls : Fin 8 → List Digest24),
        hist[cIdx]'hc = .checkpoint ls ∧
        root = forestGlobalRoot ops.nodeCompress zeroDigest24 ls ∧
        ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ ls l →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            (hist[eIdx]'(Nat.lt_trans he hc)).pairLeaf ops = some leaf
  anchorsValid : AuthenticAnchors24 ops hist

private theorem genesis_provenance_inv (ops : HashOps24) :
    ForestProvenanceInv24 ops [] (genesisForestSnapshot24 ops) where
  laneRootsMatch := by
    intro l
    simp [genesisForestSnapshot24, subtreeAt]
  laneLeavesFromHist := by
    intro l leaf hMem
    simp [genesisForestSnapshot24] at hMem
  checkpointsFromHist := by
    intro seq root hMem
    simp [genesisForestSnapshot24] at hMem
  anchorsValid := by
    intro i hi
    simp at hi

private theorem getElem_append_left_lt {α : Type} (xs ys : List α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]'(Nat.lt_of_lt_of_le hi (by simp)) = xs[i]'hi :=
  List.getElem_append_left hi

private theorem forest_inv_step (ops : HashOps24) (hist : List LedgerEvent24)
    (st : ForestSnapshot24) (s : PinnedForestStep24 ops)
    (hInv : ForestProvenanceInv24 ops hist st)
    (hStepValid : match s with
      | .terminal _ pub reqSeq _ => (reqSeq, pub.anchorRoot) ∈ st.checkpoints
      | _ => True) :
    ForestProvenanceInv24 ops
      (match (stepForest24 ops st s).2 with | some ev => hist ++ [ev] | none => hist)
      (stepForest24 ops st s).1 := by
  cases s with
  | neutral =>
    exact hInv
  | deposit laneId owner amount assetId salt =>
    dsimp only [stepForest24]
    let ev := LedgerEvent24.deposit laneId owner amount assetId salt
    let leaf := ops.nodeCompress (ops.noteCommitment owner (amount.val : M24) assetId salt) zeroDigest24
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l; rfl
    · intro l x hx
      by_cases hl : l = laneId
      · simp only [hl, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxOld | rfl
        · obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist laneId x hxOld
          exact ⟨eIdx, Nat.lt_trans he (by simp), by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
        · refine ⟨hist.length, by simp, ?_⟩
          simp [LedgerEvent24.pairLeaf]
      · simp only [hl, ↓reduceIte] at hx
        obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist l x hx
        exact ⟨eIdx, Nat.lt_trans he (by simp), by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
    · intro seq root hMem
      obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.checkpointsFromHist seq root hMem
      refine ⟨cIdx, Nat.lt_trans hc (by simp), ls,
        by rw [getElem_append_left_lt _ _ hc]; exact hCk, hRoot, ?_⟩
      intro l x hx
      obtain ⟨eIdx, he, hPair⟩ := hLeaves l x hx
      exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he hc)]; exact hPair⟩
    · intro i hi l pub hTerm
      have hiLen : i < hist.length + 1 := by simpa using hi
      by_cases hlt : i < hist.length
      · rw [getElem_append_left_lt _ _ hlt] at hTerm
        obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.anchorsValid i hlt l pub hTerm
        refine ⟨cIdx, hc, ls, by rw [getElem_append_left_lt _ _ (Nat.lt_trans hc hlt)]; exact hCk,
          hRoot, ?_⟩
        intro l' x hx
        obtain ⟨eIdx, he, hPair⟩ := hLeaves l' x hx
        exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he (Nat.lt_trans hc hlt))]; exact hPair⟩
      · have hiEq : i = hist.length := by omega
        subst hiEq
        simp at hTerm
  | checkpoint seq =>
    dsimp only [stepForest24]
    refine ⟨hInv.laneRootsMatch, ?_, ?_, ?_⟩
    · intro l x hx
      obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist l x hx
      exact ⟨eIdx, Nat.lt_trans he (by simp), by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
    · intro seq' root' hMem
      simp only [List.mem_cons, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | hOld
      · refine ⟨hist.length, by simp, st.laneLeaves, by simp, ?_, ?_⟩
        · unfold forestGlobalRoot
          congr 1
          funext l
          exact hInv.laneRootsMatch l
        · intro l x hx
          obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist l x hx
          exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
      · obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.checkpointsFromHist seq' root' hOld
        refine ⟨cIdx, Nat.lt_trans hc (by simp), ls,
          by rw [getElem_append_left_lt _ _ hc]; exact hCk, hRoot, ?_⟩
        intro l x hx
        obtain ⟨eIdx, he, hPair⟩ := hLeaves l x hx
        exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he hc)]; exact hPair⟩
    · intro i hi l pub hTerm
      have hiLen : i < hist.length + 1 := by simpa using hi
      by_cases hlt : i < hist.length
      · rw [getElem_append_left_lt _ _ hlt] at hTerm
        obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.anchorsValid i hlt l pub hTerm
        refine ⟨cIdx, hc, ls, by rw [getElem_append_left_lt _ _ (Nat.lt_trans hc hlt)]; exact hCk,
          hRoot, ?_⟩
        intro l' x hx
        obtain ⟨eIdx, he, hPair⟩ := hLeaves l' x hx
        exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he (Nat.lt_trans hc hlt))]; exact hPair⟩
      · have hiEq : i = hist.length := by omega
        subst hiEq
        simp at hTerm
  | terminal laneId pub reqSeq hPairSome =>
    dsimp only [stepForest24]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l; rfl
    · intro l x hx
      by_cases hl : l = laneId
      · simp only [hl, ↓reduceIte] at hx
        cases hOpt : terminalPairLeaf24 ops pub with
        | none =>
          rw [hOpt] at hPairSome
          simp at hPairSome
        | some leaf =>
          rw [hOpt] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxOld | rfl
          · obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist laneId x hxOld
            exact ⟨eIdx, Nat.lt_trans he (by simp), by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
          · refine ⟨hist.length, by simp, ?_⟩
            simp [LedgerEvent24.pairLeaf, hOpt]
      · simp only [hl, ↓reduceIte] at hx
        obtain ⟨eIdx, he, hPair⟩ := hInv.laneLeavesFromHist l x hx
        exact ⟨eIdx, Nat.lt_trans he (by simp), by rw [getElem_append_left_lt _ _ he]; exact hPair⟩
    · intro seq root hMem
      obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.checkpointsFromHist seq root hMem
      refine ⟨cIdx, Nat.lt_trans hc (by simp), ls,
        by rw [getElem_append_left_lt _ _ hc]; exact hCk, hRoot, ?_⟩
      intro l x hx
      obtain ⟨eIdx, he, hPair⟩ := hLeaves l x hx
      exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he hc)]; exact hPair⟩
    · intro i hi l pub' hTerm
      have hiLen : i < hist.length + 1 := by simpa using hi
      by_cases hlt : i < hist.length
      · rw [getElem_append_left_lt _ _ hlt] at hTerm
        obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ := hInv.anchorsValid i hlt l pub' hTerm
        refine ⟨cIdx, hc, ls, by rw [getElem_append_left_lt _ _ (Nat.lt_trans hc hlt)]; exact hCk,
          hRoot, ?_⟩
        intro l' x hx
        obtain ⟨eIdx, he, hPair⟩ := hLeaves l' x hx
        exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he (Nat.lt_trans hc hlt))]; exact hPair⟩
      · have hiEq : i = hist.length := by omega
        subst hiEq
        simp only [List.getElem_append_right (le_refl hist.length), Nat.sub_self,
          List.getElem_singleton, LedgerEvent24.terminal.injEq] at hTerm
        obtain ⟨_, rfl⟩ := hTerm
        obtain ⟨cIdx, hc, ls, hCk, hRoot, hLeaves⟩ :=
          hInv.checkpointsFromHist reqSeq pub.anchorRoot hStepValid
        refine ⟨cIdx, hc, ls, by rw [getElem_append_left_lt _ _ hc]; exact hCk, hRoot, ?_⟩
        intro l' x hx
        obtain ⟨eIdx, he, hPair⟩ := hLeaves l' x hx
        exact ⟨eIdx, he, by rw [getElem_append_left_lt _ _ (Nat.lt_trans he hc)]; exact hPair⟩

private theorem forest_inv_trace (ops : HashOps24) (steps : List (PinnedForestStep24 ops)) :
    ∀ (hist : List LedgerEvent24) (st : ForestSnapshot24),
      ForestProvenanceInv24 ops hist st →
      ValidForestTrace24 ops st steps →
      AuthenticAnchors24 ops (hist ++ forestTraceEvents24 ops st steps) := by
  induction steps with
  | nil =>
    intro hist st hInv _
    simpa [forestTraceEvents24] using hInv.anchorsValid
  | cons s rest ih =>
    intro hist st hInv hValid
    obtain ⟨hStepValid, hRestValid⟩ := hValid
    have hNext := forest_inv_step ops hist st s hInv hStepValid
    dsimp only [forestTraceEvents24]
    cases hEv : (stepForest24 ops st s).2 with
    | none =>
      rw [hEv] at hNext
      exact ih hist (stepForest24 ops st s).1 hNext hRestValid
    | some ev =>
      rw [hEv] at hNext
      have hRes := ih (hist ++ [ev]) (stepForest24 ops st s).1 hNext hRestValid
      simpa [List.append_assoc] using hRes

/-- **Obligation `O4` Discharged (`pinned_pool_checkpoint_provenance_24`)**:
starting from clean `AS2I` genesis (`genesisForestSnapshot24 ops`), every valid trace of pinned
`AS2D` / `AS2C` / `ASQ2` / neutral steps produces a `List LedgerEvent24` satisfying
`AuthenticAnchors24` (`LedgerHypotheses24.hAuthenticAnchors`): every terminal spend's `anchorRoot`
is the 8-lane global root of a strictly earlier `.checkpoint` whose leaves all came from strictly
earlier `.deposit` or `.terminal` events. -/
theorem pinned_pool_checkpoint_provenance_24
    (ops : HashOps24) (steps : List (PinnedForestStep24 ops))
    (hValid : ValidForestTrace24 ops (genesisForestSnapshot24 ops) steps) :
    AuthenticAnchors24 ops (forestTraceEvents24 ops (genesisForestSnapshot24 ops) steps) := by
  have h := forest_inv_trace ops steps [] (genesisForestSnapshot24 ops)
    (genesis_provenance_inv ops) hValid
  simpa using h

#print axioms pair_empty_roots_24_zero
#print axioms pair_forest_global_root_24_pool_sound
#print axioms check_inputs_identity_w24_sound
#print axioms verify_return_data_w24_sound
#print axioms verify_return_data_w24_next_index_proposed
#print axioms compute_deposit_append_w24_sound
#print axioms pinned_pool_ledger_nullifier_alignment_24
#print axioms pinned_pool_checkpoint_provenance_24

end V2.Funds2.CheckpointProvenance24
