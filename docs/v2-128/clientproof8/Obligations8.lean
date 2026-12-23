import BitReversalCore8
import AttemptComposeRefine
import Guard12

noncomputable section
namespace V2.ClientProof.Obligations8
open Aeneas Aeneas.Std Result AspisV2Prover
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Helper3
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Concrete V2.ZK3.StrictRank
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover f5w24_format f5w24_verify r1_wire
open aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_trace
open aspis_prover.state_only_hiding
open aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-! ## Discharging Three Core External Contracts (Zero External Axioms)

With `core.result.Result.is_err` defined by pattern matching in `AspisV2/FunsExternal.lean`
and `core.num.{U8,U32}.reverse_bits` defined at the bit level in
`AspisV2Prover/FunsExternal.lean`, three of the thirteen stdlib contracts previously
assumed by `AttemptComposeRefine.prove_f5w24_attempt_refines_wire` are now proved
unconditionally with zero external axioms. -/

/-- Unconditional proof of `ResultIsErrSpec` (zero external axioms). -/
theorem resultIsErrSpec_proved : ResultIsErrSpec :=
  fun r => result_is_err_eq r

/-- Unconditional proof of `U8ReverseBitsExactSpec` (zero external axioms). -/
theorem u8ReverseBitsExactSpec_proved : U8ReverseBitsExactSpec :=
  fun x => u8_reverse_bits_eq_rev x (bitRev8_lt x.val)

/-- Unconditional proof of `U32ReverseBitsExactSpec` (zero external axioms). -/
theorem u32ReverseBitsExactSpec_proved : U32ReverseBitsExactSpec :=
  fun x => u32_reverse_bits_eq_rev x (bitRev32_lt x.val)

/-- Specialization of `AttemptComposeRefine.prove_f5w24_attempt_refines_wire` discharging
`ResultIsErrSpec`, `U32ReverseBitsExactSpec`, and `U8ReverseBitsExactSpec` unconditionally
(reducing the external stdlib contract bundle from 13 to 10). -/
theorem prove_f5w24_attempt_refines_wire8 {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (pub : PairForestTerminalStatement24) (hv : PaymentPublic24Valid pub.payment)
    (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24Spec pub termFn)
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (seed : Block)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_eq : PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes))
    (hpub_len : pub_bytes.val.length = 2037)
    (stmt_digest mask_nonce leaf_seed field_entropy : Block)
    (hstmt : stmt_digest = O (bytes (alloc.vec.Vec.deref pub_bytes).val))
    (hmn : mask_nonce = O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hls : leaf_seed = O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hfe : field_entropy = O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (ctxBytes : Bytes)
    (hctx : ctxBytes = [1] ++ octets (value stmt_digest) ++ (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints))
    (binding : Block)
    (hbind : binding = O (bytes privateAttemptDom.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes))
    (salt_root c1_salt c2_salt fold_salt : Block)
    (hsr : salt_root = modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)
    (hc1s : c1_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C1_TAG]))
    (hc2s : c2_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C2_TAG]))
    (hfs : fold_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8]))
    (hn1 : mask_nonce ≠ zeroBlk)
    (hn3 : leaf_seed ≠ zeroBlk)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (hmat_run :
      build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr))
    (ms : List M) (cnt_end : ℕ)
    (hseq :
      rustRunningSeq O (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8246 0 =
        some (ms, cnt_end))
    (hd_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes maskDDomain.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh1_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h1PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh2_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h2PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (htr_ref : ∀ u, beforeHelpers inst pub trace shared1024 shared256 hash seed =
        Result.ok (core.result.Result.Ok u) →
      TraceStateRefines u.noised.state
        (V2.Sound.IOP.Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)))
    (hsum_zero : SumAt termFn (continueAt
      (beforeHelpers inst pub trace shared1024 shared256 hash seed)
      (sumInput inst hash pub shared1024 shared256)))
    (hrep : ReplayAt inst pub hash (continueAt
      (beforeHelpers inst pub trace shared1024 shared256 hash seed)
      (replayInput inst hash pub shared1024 shared256))) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error),
      f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed = Result.ok res ∧
      (res = core.result.Result.Err verifier.Error.Rejected ∨
       res = core.result.Result.Err verifier.Error.Transcript ∨
       ∃ (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize)
         (base_coeffs : Array (Array M31 1024#usize) 27#usize)
         (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
         (sem_bytes : alloc.vec.Vec U8)
         (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
         (folded_root : Block)
         (q1 : alloc.vec.Vec Decic) (hq1_l : q1.val.length = 256)
         (is : Fin 21 → Line₁),
         res = core.result.Result.Ok (proof, ranks) ∧
         AttemptWireOk O c1_salt c2_salt fold_salt proof base_coeffs d_coeffs h1_coeffs h2_coeffs
           sem_bytes ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is) :=
  prove_f5w24_attempt_refines_wire inst hash O hO
    hlt hrc hbt hz hbox htr htrunc hclr resultIsErrSpec_proved hsort hdedup
    u32ReverseBitsExactSpec_proved u8ReverseBitsExactSpec_proved
    pub hv s t x hvar happ termFn hterm trace hwf shared1024 shared256 hsh1024 hsh256 seed
    pub_bytes hpub_eq hpub_len stmt_digest mask_nonce leaf_seed field_entropy hstmt hmn hls hfe
    ctxBytes hctx binding hbind salt_root c1_salt c2_salt fold_salt hsr hc1s hc2s hfs hn1 hn3
    mat pr hmat_run ms cnt_end hseq hd_ok hh1_ok hh2_ok htr_ref hsum_zero hrep

/-! ## COUPLING15 Obligation 1: Closing Both Rank-Guard Clauses (`hiding_rank_f5` & `trace_guard_w24`)

In `coupling15/Decision15.lean`, `arithmetic` requires that at the pre-rank gate:
1. `f5w24_rank.hiding_rank_f5 ranks a b = .ok true` iff `StrictRank.basis e z ∧ StrictRank.four (d z).joint`;
2. on joint pass, `∃ v, f5w24_rank.trace_guard_w24 w (Array.to_slice q) 3#usize = .ok (.Ok v)` when
   `StrictRank.rank12 e Trial.Domain.node z` holds, and `= .ok (.Err .Rejected)` otherwise.

Below we close BOTH clauses unconditionally (zero external axioms), proving that
`StrictRank.rank12` coincides exactly with `Columns.passes` (`∀ col, freeColTraceRank = fullBalancedTraceRank`)
and discharging `U32ReverseBitsExactSpec` via `u32ReverseBitsExactSpec_proved`. -/

private theorem adjust_eq_balanced (p : Points) (j : ℕ) :
    Columns.adjust p j =
      (fun obs : Fin 119 =>
        baseEntry p obs.val j -
          if inactive j then baseEntry p obs.val 1023 else 0) := by
  funext obs
  unfold Columns.adjust Columns.raw
  split_ifs <;> rfl

/-- Equivalence between `Columns.passes p` (the balanced trace test in `Guard12`)
and `∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p`
(the predicate refined by `RankGuardsRefine.trace_guard_w24_refines`). -/
theorem columns_passes_iff_freeColTraceRank (p : Points) :
    Columns.passes p ↔ ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p := by
  have hspan : Columns.span p = Submodule.span M
      { v : Fin 119 → M | ∃ r < 1023,
        v = fun obs : Fin 119 =>
          baseEntry p obs.val (Concrete.row r) -
            if inactive (Concrete.row r) then baseEntry p obs.val 1023 else 0 } := by
    unfold Columns.span
    congr 1; ext v; simp only [Set.mem_ofPred_eq, adjust_eq_balanced]
  have hallow (c : Fin 27) : Columns.allowed p c = Submodule.span M
      { v : Fin 119 → M | ∃ r < 1023,
        27 - width (r / 16) (r % 16) ≤ c.val ∧
        v = fun obs : Fin 119 =>
          baseEntry p obs.val (Concrete.row r) -
            if inactive (Concrete.row r) then baseEntry p obs.val 1023 else 0 } := by
    unfold Columns.allowed
    congr 1; ext v; simp only [Set.mem_ofPred_eq, adjust_eq_balanced]
  unfold Columns.passes freeColTraceRank fullBalancedTraceRank
  constructor
  · intro h col
    have hc := h col
    rw [hallow col, hspan] at hc
    exact hc
  · intro h col
    rw [hallow col, hspan]
    exact h col

attribute [local irreducible] Concrete.blocks Concrete.full Concrete.freeMap V2.ZK3.Honest.Trial.pointsOf

/-- Unconditional equivalence between `StrictRank.rank12` (`Guard12`) and the balanced
per-column trace-rank guard (`∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p`),
using `RankGuardsRefine.trace_guard_iff_strict_trace` (zero external axioms). -/
theorem rank12_iff_columns_passes (e : Fin orderF ≃ F) (node : Line₁ → M) (z : V2.ZK3.Honest.Trial.Pool) :
    StrictRank.rank12 e node z ↔
      ∀ col : Fin 27,
        freeColTraceRank (V2.ZK3.Honest.Trial.pointsOf e node (V2.ZK3.Honest.Trial.remaining z)) col =
        fullBalancedTraceRank (V2.ZK3.Honest.Trial.pointsOf e node (V2.ZK3.Honest.Trial.remaining z)) := by
  let p := V2.ZK3.Honest.Trial.pointsOf e node (V2.ZK3.Honest.Trial.remaining z)
  have h1 :
      (Module.finrank M (LinearMap.range ((V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap)) =
        Module.finrank M (LinearMap.range (V2.ZK3.Concrete.full p))) ↔
      ((∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p) ∧
        fullBalancedTraceRank p = fullRawTraceRank p) :=
    trace_guard_iff_strict_trace p
  have hpub : (V2.ZK3.Honest.Trial.model e node z).pub.trace =
      (V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap := rfl
  have hfull : (V2.ZK3.Honest.Trial.model e node z).full = V2.ZK3.Concrete.full p := rfl
  unfold StrictRank.rank12
  rw [hpub, hfull, h1, columns_passes_iff_freeColTraceRank p]
  tauto

/-- Exact rank-guard agreement for the `Decision15.joint` call (`f5w24_rank.hiding_rank_f5`):
zero external axioms. -/
theorem hiding_rank_f5_matches_joint (e : Fin orderF ≃ F) (z : V2.ZK3.Honest.Trial.Pool)
    (ranks : Array Usize 4#usize)
    (a b : Decic)
    (hr0 : (ranks.val[0]'(by rw [ranks.property]; decide)).val =
      Module.finrank F (StrictRank.spareD (blocks (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)))))
    (hr1 : (ranks.val[1]'(by rw [ranks.property]; decide)).val =
      Module.finrank F (StrictRank.allD (blocks (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)))))
    (hr2 : (ranks.val[2]'(by rw [ranks.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocks (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z))).random))
    (hr3 : (ranks.val[3]'(by rw [ranks.property]; decide)).val =
      Module.finrank F (LinearMap.range (blocks (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z))).whole))
    (ha : CanonG a) (hb : CanonG b)
    (halo : absF a.lo = V2.ZK3.Honest.value e 15 z.2)
    (hahi : absF a.hi = V2.ZK3.Honest.value e 16 z.2)
    (hblo : absF b.lo = V2.ZK3.Honest.value e 17 z.2)
    (hbhi : absF b.hi = V2.ZK3.Honest.value e 18 z.2) :
    f5w24_rank.hiding_rank_f5 ranks a b =
      Result.ok (decide (StrictRank.basis e z ∧
        StrictRank.four (V2.ZK3.Honest.Trial.model e V2.ZK3.Honest.Trial.Domain.node z).joint)) := by
  have href := hiding_rank_f5_refines
    (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z))
    ranks hr0 hr1 hr2 hr3 a b ha hb
  rw [href, halo, hahi, hblo, hbhi]
  congr 1
  rw [decide_eq_decide]
  have hjoint : (V2.ZK3.Honest.Trial.model e V2.ZK3.Honest.Trial.Domain.node z).joint =
      Concrete.blocks (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)) := rfl
  rw [hjoint, StrictRank.determinantTest e z]

/-- Exact rank-guard agreement for the `Decision15.columns` call (`f5w24_rank.trace_guard_w24`),
discharging `U32ReverseBitsExactSpec` unconditionally via `u32ReverseBitsExactSpec_proved`
and `StrictRank.rank12` via `rank12_iff_columns_passes` (zero external axioms). -/
theorem trace_guard_w24_matches_rank12 (e : Fin orderF ≃ F) (z : V2.ZK3.Honest.Trial.Pool)
    (w : f5w24_weights.PointWeightsF5W24) (q : Array U32 21#usize)
    (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3,
      let p := V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)
      zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (hw : PointWeightsInv (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)).x zs w)
    (hqlt : ∀ qi : Fin 21,
      ((Array.to_slice q).val[qi.val]'(by rw [Array.to_slice, Slice.from_val, q.property]; exact qi.isLt)).val < 2097152)
    (hqnode : ∀ qi : Fin 21,
      2 * (V2.ZK3.Honest.Trial.Domain.factored
        ((Array.to_slice q).val[qi.val]'(by rw [Array.to_slice, Slice.from_val, q.property]; exact qi.isLt)).val).1 ^ 2 - 1 =
      (V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)).node qi) :
    if StrictRank.rank12 e V2.ZK3.Honest.Trial.Domain.node z then
      ∃ v, f5w24_rank.trace_guard_w24 w (Array.to_slice q) 3#usize = Result.ok (core.result.Result.Ok v)
    else
      f5w24_rank.trace_guard_w24 w (Array.to_slice q) 3#usize = Result.ok (core.result.Result.Err verifier.Error.Rejected) := by
  let p := V2.ZK3.Honest.Trial.pointsOf e V2.ZK3.Honest.Trial.Domain.node (V2.ZK3.Honest.Trial.remaining z)
  have hrank_iff := rank12_iff_columns_passes e V2.ZK3.Honest.Trial.Domain.node z
  have hqlen : (Array.to_slice q).val.length = 21 := by
    rw [Array.to_slice, Slice.from_val, q.property]; rfl
  have htr := trace_guard_w24_refines u32ReverseBitsExactSpec_proved p zs hzs w hw
    (Array.to_slice q) hqlen hqlt hqnode
  rcases htr with ⟨hpass, cr, full, hok, _, _⟩ | ⟨⟨col, hlt⟩, hrej⟩
  · have hr : StrictRank.rank12 e V2.ZK3.Honest.Trial.Domain.node z := hrank_iff.mpr hpass
    simp only [hr, ↓reduceIte]
    exact ⟨(cr, full), hok⟩
  · have hr : ¬ StrictRank.rank12 e V2.ZK3.Honest.Trial.Domain.node z := by
      intro h
      have hpass : freeColTraceRank p col = fullBalancedTraceRank p := hrank_iff.mp h col
      omega
    simp only [hr, ↓reduceIte]
    exact hrej

#print axioms resultIsErrSpec_proved
#print axioms u8ReverseBitsExactSpec_proved
#print axioms u32ReverseBitsExactSpec_proved
#print axioms prove_f5w24_attempt_refines_wire8
#print axioms columns_passes_iff_freeColTraceRank
#print axioms rank12_iff_columns_passes
#print axioms hiding_rank_f5_matches_joint
#print axioms trace_guard_w24_matches_rank12
end V2.ClientProof.Obligations8
