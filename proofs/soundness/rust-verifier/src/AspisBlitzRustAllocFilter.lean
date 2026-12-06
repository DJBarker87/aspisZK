import AspisBlitzRustFinal
import AspisFirstBatchCalls
import AspisFirstBaseTight
import AspisSemanticVerifiedCarried
import AspisAcceptanceSemanticCut

/-! Wave 17 (allocation): Step 1 & Step 2.
All seven `Vec::try_reserve_exact` calls in the emitted Rust verifier pass a freshly created
empty vector `Vec.new _` and a static compile-time constant length:
  1. `(U8, 14759)` in `prepare_packed` (14,759 bytes)
  2. `(Array QM31 29, 3)` in `r1_semantic.claims` (1,392 bytes)
  3. `(Array QM31 6, 22)` in `one_tx.coefficients` (2,112 bytes)
  4. `(Array QM31 4, 22)` in `one_tx.coefficients` (1,408 bytes)
  5. `(QM31, 22)` in `one_tx.coefficients` (352 bytes)
  6. `(U64, 416)` in `one_tx.base_lanes_tight` (3,328 bytes)
  7. `(Array QM31 4, 26)` in `one_tx.base_lanes_tight` (1,664 bytes)
Because each call site passes constant arguments independent of both the oracle `H` and the
entry context `c`, the predicate `VerifierSevenAllocsOK` (and `AllocOK c := VerifierSevenAllocsOK`)
requires NO new axiom and NO outcome-by-size hypothesis.
We prove:
  - `rustAccepts_implies_sevenAllocsOK`: every accepting run of the emitted verifier must succeed
    at all seven `try_reserve_exact` sites (under adopted `sliceArrayNe` and `tryReserveExact`).
  - `callerFilter3_verdict_false`: if `callerFilter3 c = true` (where
    `callerFilter3 := callerFilter2 ∨ ¬ AllocOK`), then `rustVerdict H c = false` for every `H`.
  - `rustCampaignMassF_eq_zero_of_not_sevenAllocsOK`: if `¬ VerifierSevenAllocsOK`, then
    `rustCampaignMassF S D d adv k g = 0` for every filter `S`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustAlloc
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.SemanticTranscript
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleFiniteSupport
open AspisRefine.Extension AspisV8PairedCommitment AspisBlitzRustCampW2
open AspisBlitzRustConvW2 AspisBlitzRustConvW4 AspisBlitzRustConvW5
open AspisBlitzRustConvW15 AspisBlitzRustEmb AspisBlitzRustFinal
attribute [local instance] Classical.propDecidable

/-- Exact conjunction of the seven static `Vec::try_reserve_exact` calls made by the emitted
Rust verifier (each on a fresh empty `Vec::new` with a compile-time constant length). -/
def VerifierSevenAllocsOK : Prop :=
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U8) 14759#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 29#usize)) 3#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 6#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.QM31) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U64) 416#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 26#usize = .ok (.Ok (), out))

/-- Extraction of `try_reserve_exact` success from a successful `aspis_core.r0.heap.filled` call.
Requires no allocator contract. -/
theorem try_reserve_exact_of_filled {T : Type} (inst : core.marker.Copy T)
    (n : Usize) (value : T) (out : alloc.vec.Vec T)
    (h : aspis_core.r0.heap.filled inst n value = .ok (.Ok out)) :
    ∃ v, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new T) n = .ok (.Ok (), v) := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, v⟩, hr, h⟩ := (first_bind_return _ _ _).mp h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    exact ⟨v, hr⟩

/-- Pointwise replacement for `AspisBlitzRustConvW4.filled_success`: builds a successful
`aspis_core.r0.heap.filled` call from the single matching `try_reserve_exact` success witness
and the adopted `tryReserveExact` preservation contract. -/
theorem filled_of_try_reserve_exact
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    {T : Type} (inst : core.marker.Copy T) (n : Usize) (value : T)
    (clone : inst.cloneInst.clone value = .ok value)
    (hres : ∃ v, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new T) n = .ok (.Ok (), v)) :
    ∃ out, aspis_core.r0.heap.filled inst n value = .ok (.Ok out) ∧
      out.val.length = n.val := by
  obtain ⟨v, hv⟩ := hres
  have ev := reserve alloc.alloc.Global (alloc.vec.Vec.new T) n (.Ok ()) v hv
  subst v
  obtain ⟨out, ho, lo⟩ := Final.result_of_spec _ _
    (alloc.vec.Vec.resize_spec inst.cloneInst (alloc.vec.Vec.new T) n value clone)
  refine ⟨out, ?_, ?_⟩
  · unfold aspis_core.r0.heap.filled
    simp! only [hv, bind_tc_eq, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, ho]
  · rw [lo, List.resize_length]

/-- Successful `r1_semantic.claims` implies its `filled 3#usize` allocation succeeded. -/
theorem claims_filled_of_ok (p : r1_wire.Prefix)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (h : r1_semantic.claims p = .ok (.Ok claims)) :
    ∃ vec, aspis_core.r0.heap.filled
      (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
      3#usize (Array.repeat 29#usize aspis_core.field.QM31.ZERO) = .ok (.Ok vec) := by
  unfold r1_semantic.claims at h
  obtain ⟨r, _, h⟩ := (first_bind_return _ _ _).mp h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (first_bind_return _ _ _).mp h
    cases r1 with
    | Err e =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok vec =>
      exact ⟨vec, hr1⟩

/-- Successful `base_lanes_tight` implies both of its `filled` allocations (`416#usize` and
`26#usize`) succeeded, using only the adopted `tryReserveExact` preservation contract. -/
theorem base_lanes_tight_filled_of_ok
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (base : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (h : verifier.candidate.one_tx.base_lanes_tight openings circle = .ok (.Ok base)) :
    (∃ raw, aspis_core.r0.heap.filled core.marker.CopyU64 416#usize 0#u64 = .ok (.Ok raw)) ∧
    (∃ seed, aspis_core.r0.heap.filled
      (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
      26#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO) = .ok (.Ok seed)) := by
  unfold verifier.candidate.one_tx.base_lanes_tight at h
  have mul : Usize.wrapping_mul 26#usize 16#usize = 416#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [UScalar.ofNatCore_val_eq]
    · simpa only [UScalar.ofNatCore_val_eq] using (by decide : 26 * 16 < 4294967296)
  simp only [mul, bind_lift] at h
  obtain ⟨r, hr, h⟩ := (first_bind_return _ _ _).mp h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      verifier.candidate.one_tx.base_lanes_tight.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok raw =>
    have lr : raw.val.length = 416 := first_heap_filled_length reserve core.marker.CopyU64 416#usize 0#u64 raw hr
    have hs : raw.slice.len = 416#usize := by
      apply UScalar.val_eq_imp
      change raw.val.length = 416
      exact lr
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_eq, pure_tc_eq,
      core.array.TryFromMutArraySlice.try_from, hs, _root_.dite_true] at h
    obtain ⟨⟨racc, mid⟩, _, h⟩ := (first_bind_return _ _ _).mp h
    cases racc with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok u =>
      cases u
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨rseed, hseed, h⟩ := (first_bind_return _ _ _).mp h
      cases rseed with
      | Err e =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          verifier.candidate.one_tx.base_lanes_tight.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok seed =>
        exact ⟨⟨raw, hr⟩, ⟨seed, hseed⟩⟩

/-- Every accepting run of the emitted Rust verifier executes all seven static `try_reserve_exact`
call sites and requires all seven to return `.ok (.Ok (), _)`. -/
theorem rustAccepts_implies_sevenAllocsOK
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (c : EntryContext) (H : Bytes → State) (input : Input)
    (h : RustAccepts c H input) :
    VerifierSevenAllocsOK := by
  obtain ⟨pub, proof, _, hvh, _⟩ := rust_accepts_cut c H input h
  obtain ⟨_, prepared, gout, scratch, _, source, hfill1, _, hpath, _, hcont, hgeom⟩ :=
    Parser.verify_success_parser_cut ContractNe (dig H) pub proof () .NONE hvh
  -- Alloc 1: 14759 bytes
  have h1 := try_reserve_exact_of_filled _ _ _ _ hfill1
  -- Alloc 2: 3 * QM31[29] inside r1_semantic.claims
  have hbuf := Parser.allocated_cut_buffered proof scratch source hpath
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprefix⟩ :=
    (Parser.packed_buffered_path_iff ContractNe proof source).mp hbuf
  obtain ⟨sem, hs, _⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ gout source prepared hcont
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  obtain ⟨p, _, _, _, _, _, _, claims, _, _, _, _, _, _, _, _, _, hclaims, _⟩ :=
    verified_carried_fields H pub source.1.semantic sem hverify
  obtain ⟨vec, hfill2⟩ := claims_filled_of_ok p claims hclaims
  have h2 := try_reserve_exact_of_filled _ _ _ _ hfill2
  -- Allocs 3-7: inside fold_sums (coefficients & base_lanes_tight)
  obtain ⟨geometry, openings, sums, _, _, _, _, _, _, _, _, hfold, _⟩ :=
    Parser.native_tail_of_success (dig H) pub proof () .NONE gout prepared hgeom
  obtain ⟨_, coeff, _, base, _, _, _, _, _, _, _, _, _, _, hcoeff, _, hbase, _⟩ :=
    first_batch_calls openings prepared.queries prepared.rho prepared.alpha gout geometry sums hfold
  obtain ⟨l, cvec, pvec, _, _, _, hfill3, hfill4, hfill5, _⟩ :=
    first_coefficients_inputs prepared.rho geometry coeff hcoeff
  simp only [aspis_r1_cost_probe.compact.QUERIES] at hfill3 hfill4 hfill5
  have h3 := try_reserve_exact_of_filled _ _ _ _ hfill3
  have h4 := try_reserve_exact_of_filled _ _ _ _ hfill4
  have h5 := try_reserve_exact_of_filled _ _ _ _ hfill5
  obtain ⟨⟨raw, hfill6⟩, ⟨seed, hfill7⟩⟩ :=
    base_lanes_tight_filled_of_ok ContractReserve openings (alloc.vec.Vec.deref coeff.circle) base hbase
  have h6 := try_reserve_exact_of_filled _ _ _ _ hfill6
  have h7 := try_reserve_exact_of_filled _ _ _ _ hfill7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- All seven allocations of the verifier run on entry context `c` succeed.
In the emitted Aeneas model, all seven calls have static constant arguments, so `AllocOK c`
is independent of both the oracle `H` and the entry context `c`. -/
def AllocOK (_c : EntryContext) : Prop := VerifierSevenAllocsOK

/-- Extended caller filter: adds allocation failure (`¬ AllocOK c`) to `callerFilter2`. -/
def callerFilter3 (c : EntryContext) : Bool :=
  AspisBlitzRustConvW15.callerFilter2 c || decide (¬ AllocOK c)

theorem callerFilter3_false_parts (c : EntryContext) (h : callerFilter3 c = false) :
    AspisBlitzRustConvW15.callerFilter2 c = false ∧ AllocOK c := by
  unfold callerFilter3 at h
  rw [Bool.or_eq_false_iff] at h
  exact ⟨h.1, by_contra fun hn => by simp [hn] at h⟩

theorem callerFilter3_sub (c : EntryContext) (h : callerFilter3 c = false) :
    callerFilter c = false :=
  (AspisBlitzRustConvW15.callerFilter2_false_parts c (callerFilter3_false_parts c h).1).1

theorem callerFilter3_rejects
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (c : EntryContext) (hS : callerFilter3 c = true) (H : Bytes → State) :
    ¬ ∃ input, RustAccepts c H input := by
  unfold callerFilter3 at hS
  rw [Bool.or_eq_true] at hS
  rcases hS with h2 | hna
  · exact AspisBlitzRustConvW15.callerFilter2_rejects ContractNe c h2 H
  · rintro ⟨input, hacc⟩
    exact of_decide_eq_true hna (rustAccepts_implies_sevenAllocsOK ContractNe ContractReserve c H input hacc)

theorem callerFilter3_verdict_false
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (c : EntryContext) (hS : callerFilter3 c = true) (H : Bytes → State) :
    rustVerdict H c = false := by
  unfold rustVerdict
  exact decide_eq_false (callerFilter3_rejects ContractNe ContractReserve c hS H)

theorem not_sevenAllocsOK_verdict_false
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hna : ¬ VerifierSevenAllocsOK) (c : EntryContext) (H : Bytes → State) :
    rustVerdict H c = false := by
  apply callerFilter3_verdict_false ContractNe ContractReserve c _ H
  unfold callerFilter3 AllocOK
  simp [hna]

private theorem shadow_reply_eq {I A C : Type} (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    ∀ r ∈ shadow V R adv H n own full hist, r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => intro r hr; cases hr
  | succ n ih =>
    intro r hr
    simp only [shadow, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rfl
    · exact ih _ _ _ r hr

/-- If any of the seven static allocations fails, the Rust verifier rejects every submission
under every oracle, so `rustCampaignMassF S` is identically `0` for every filter `S`. -/
theorem rustCampaignMassF_eq_zero_of_not_sevenAllocsOK
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hna : ¬ VerifierSevenAllocsOK)
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    rustCampaignMassF S D d adv k g = 0 := by
  unfold rustCampaignMassF
  have hzero : ∀ h : {q // q ∈ embDomainF S D d adv k} → State,
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) = 0 := by
    intro h
    have hinner : ∀ coins : GSConcreteByteDecoderBank.RawCoins,
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins) = 0 := by
      intro coins
      have hnf : ¬ rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins := by
        rintro ⟨r, hr, hfail⟩
        have hrep := shadow_reply_eq (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] [] r hr
        have hfv := not_sevenAllocsOK_verdict_false ContractNe ContractReserve hna r.context
          (extendWith (embDomainF S D d adv k) h g)
        rw [hfv] at hrep
        have ht : r.reply = true := hfail.1
        rw [hrep] at ht
        exact Bool.noConfusion ht
      unfold indicator
      simp [hnf]
    simp_rw [hinner]
    exact mean_const 0
  simp_rw [hzero]
  exact mean_const 0

#check @rustAccepts_implies_sevenAllocsOK
#print axioms rustAccepts_implies_sevenAllocsOK
#check @callerFilter3_verdict_false
#print axioms callerFilter3_verdict_false
#check @rustCampaignMassF_eq_zero_of_not_sevenAllocsOK
#print axioms rustCampaignMassF_eq_zero_of_not_sevenAllocsOK

end AspisBlitzRustAlloc
end
