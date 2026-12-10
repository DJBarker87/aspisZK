import R2LRepairHelperMatch
import CpAlignHelperC2
import R0P.HelperTotal

/-!
# Emitted total helper refines `R0P.HvzkModel.totalHelper` (`R2LRepairHelperTotalModel`)

HVZK pin, step 3, task 1.  The emitted `build_copy_logup_helper_total` (through
`build_pool_v1_pair_forest_copy_helper_v1` and `host_semantic.build_with_material.closure_1`)
is connected to the adopted muted model `R0P.HvzkModel.totalHelper`
(`proofs/foundations/core/R0P/HelperTotal.lean`) for EVERY pair `(lam, chi)`, with no pole
exclusion:

1. `helperTermR_eq_totalSlotTerm`, `helperRowR_eq_totalHelperRow`: the privacy model's
   successful helper row (`TraceValidityP.helperRowR`, `0⁻¹ = 0`) is `totalHelperRow`.
2. `helperR_physEquiv_eq_totalHelper`: for a trace `A` that is `pre` read through `physEquiv`,
   the privacy model's helper column at physical row `physEquiv b` is `totalHelper pub lam chi A b`
   (active rows by `CpAlign.accumulated_eq_copyRowsAt`, inactive rows by
   `totalHelper_inactive_eq_zero`).
3. `s57HelperExact_eq_totalHelper`: for a compiled payment, every `lam chi : Q4`,
   `s57HelperExact payment compiled lam chi = .ok (List.ofFn fun k => SRep.symm (totalHelper ... k))`.
4. `closure_1_call_once_ok`: the emitted closure returns `ok (.Ok hv)` with
   `qm31ListToQ4 hv.val` equal to that list, for every canonical `lam chi`.  It never returns
   `.Err`, in particular never `Error.ActivePole`.

Nothing here assumes `chi` is off a pole.  The Rust sort/dedup library rows are not used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.Repair

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.S57 PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.Satisfier
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open PTOP.TracePhysP PTOP.TraceReadDecomposeP PTOP.TraceValidityP
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.EarlyRows
open PTOP.SpecAttempt (Public)

local infix:25 " ≃ₑ " => _root_.Equiv

attribute [local instance] Classical.propDecidable Classical.decEq

/-- The privacy model's helper term is the muted model's total slot term, at every `chi`. -/
theorem helperTermR_eq_totalSlotTerm {F : Type} [Field F] (chi v w : F) :
    TraceValidityP.helperTermR chi v w = R0P.HvzkModel.totalSlotTerm chi v w := by
  unfold TraceValidityP.helperTermR R0P.HvzkModel.totalSlotTerm
  by_cases hw : w = 0
  · simp [hw]
  · by_cases hd : chi - v = 0
    · simp [hw, hd]
    · simp [hw, hd, div_eq_inv_mul]

theorem helperRowR_eq_totalHelperRow {F : Type} [Field F]
    (row : R0P.CopyRowExtension F) (chi : F) :
    TraceValidityP.helperRowR row chi = R0P.HvzkModel.totalHelperRow row chi := by
  unfold TraceValidityP.helperRowR R0P.HvzkModel.totalHelperRow
  simp only [helperTermR_eq_totalSlotTerm, zero_add]

private theorem copyRowExtension_ext {F : Type} (x y : R0P.CopyRowExtension F)
    (h1 : ∀ k, x.producerValues k = y.producerValues k)
    (h2 : ∀ k, x.producerWeights k = y.producerWeights k)
    (h3 : ∀ k, x.consumerValues k = y.consumerValues k)
    (h4 : ∀ k, x.consumerWeights k = y.consumerWeights k) : x = y := by
  cases x; cases y
  simp only [R0P.CopyRowExtension.mk.injEq]
  exact ⟨funext h1, funext h2, funext h3, funext h4⟩

/-- The privacy model's helper column, read at physical row `physEquiv b`, is the muted model's
`totalHelper` on the trace `A` that reads `pre` through `physEquiv`.  No pole premise. -/
theorem helperR_physEquiv_eq_totalHelper {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lam chi : F)
    (pub : R0P.Public F) (hidx : pub.nextPairIndex = index) (hvar : pub.variant = variant)
    (A : R0P.Trace F) (hA : ∀ c b, A c b = pre c (physEquiv b)) (b : Fin 1024) :
    TraceValidityP.helperR pre index variant lam chi (physEquiv b) =
      R0P.HvzkModel.totalHelper pub lam chi A b := by
  have hrow : R0P.rowOf (physEquiv b) = b := TraceReadGeometryP.row_physical b
  unfold TraceValidityP.helperR
  change (if R0P.CopyActiveRow (R0P.rowOf (physEquiv b)) then
      helperRowR (TraceReadDecomposeP.accumulated
        (fun l : Fin 16 => pre ⟨l.val, by omega⟩ (physEquiv b))
        (R0P.copySelectors (R0P.rowSel (R0P.rowOf (physEquiv b)))) lam index variant) chi
    else 0) = _
  rw [hrow]
  by_cases hb : R0P.CopyActiveRow b
  · rw [if_pos hb, helperRowR_eq_totalHelperRow]
    unfold R0P.HvzkModel.totalHelper
    congr 1
    have hA' : (fun l : Fin 16 => pre ⟨l.val, by omega⟩ (physEquiv b)) =
        (fun l : Fin 16 => A ⟨l.val, by omega⟩ b) := by
      funext l; rw [hA]
    rw [hA', ← hidx, ← hvar]
    obtain ⟨h1, h2, h3, h4⟩ := CpAlign.accumulated_eq_copyRowsAt pub A lam b
    exact copyRowExtension_ext _ _ h1 h2 h3 h4
  · rw [if_neg hb]
    exact (R0P.HvzkModel.totalHelper_inactive_eq_zero pub lam chi A b hb).symm

/-- Under the layout `physEquiv`, `helperAllSlots23` is `totalHelper` list-wise, for every
`(lam, chi)`. -/
theorem helperAllSlots23_eq_totalHelper {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (pub : R0P.Public F) (hidx : pub.nextPairIndex = index) (hvar : pub.variant = variant)
    (A : R0P.Trace F) (hA : ∀ c b, A c b = pre c (physEquiv b)) (lam chi : Semantic.Q) :
    helperAllSlots23 pivot g layout rep pre index variant lam chi =
      .ok (List.ofFn (fun k : Fin 1024 => rep.symm
        (R0P.HvzkModel.totalHelper pub (rep lam) (rep chi) A k))) := by
  unfold helperAllSlots23
  congr 2
  funext k
  have hpk : layout.phys k = physEquiv k := congrFun (congrArg DFunLike.coe hphys) k
  rw [hpk, helperR_physEquiv_eq_totalHelper pre index variant (rep lam) (rep chi) pub hidx hvar A hA k]

/-- The emitted closure never returns an error on a compiled payment: for every canonical
`(lam, chi)` (including every pole) it returns `ok (.Ok hv)`, and `build_pool_v1_pair_forest_copy_helper_v1`
returns the same `hv`. -/
theorem closure_1_call_once_ok
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (lam chi : aspis_core.field.QM31) (hlam : CanonQM31 lam) (hchi : CanonQM31 chi) :
    ∃ hv,
      (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments).call_once
        (compiled, I3.publicOf32 payment compiled) (lam, chi) = ok (.Ok hv) ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam chi = ok (.Ok hv) := by
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).1 p w ctx s compiled h
    | Withdrawal p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).2 p w ctx s compiled h
  have htrans : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
      (I3.publicOf32 payment compiled) = ok compiled.public_statement := by
    cases payment <;>
      simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public,
        I3.publicOf32]
  obtain ⟨R, rows, hR, hRlen, hrows, hrows_len, _, _⟩ :=
    pool_v1_pair_forest_copy_rows_v1_ok_and_clear platform contents reserve72
      compiled.trace hcan.1 hcan.2.1 compiled.public_statement.live_snapshot.next_pair_index lam hlam
  obtain ⟨_, _, _, hrc, _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
    compiled.public_statement.live_snapshot.next_pair_index lam hcan.1 hcan.2.1 hlam rows hrows
  obtain ⟨hv, hhv⟩ := build_copy_logup_helper_total platform (alloc.vec.Vec.deref rows)
    (by simpa [alloc.vec.Vec.deref] using hrows_len)
    (by simpa [alloc.vec.Vec.deref] using hrc) chi hchi
  have hbh_full : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam chi = ok (.Ok hv) := by
    unfold aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
    simp only [hrows, core.result.Result.Insts.CoreOpsTry.branch, hhv, bind_tc_eq, bind_ok]
  refine ⟨hv, ?_, hbh_full⟩
  have hcall_eq :
      (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments).call_once
        (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        (do
          let t ← aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
            (I3.publicOf32 payment compiled)
          let r1 ← aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
            compiled.trace t.live_snapshot.next_pair_index lam chi
          core.result.Result.map_err
            (host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error
              oracleDigest realBackendCommitments) r1 ()) := rfl
  rw [hcall_eq]
  simp only [htrans, hbh_full, core.result.Result.map_err, bind_tc_eq, bind_ok]

/-- **Total-helper refinement of the muted model, every `chi`.**  For a compiled payment, every
`(lam, chi : Q4)`, the Stage 6 helper callback of the emitted prover is
`.ok (List.ofFn fun k => rep.symm (R0P.HvzkModel.totalHelper pub (rep lam) (rep chi) A k))`,
where `A` is the trace read through `physEquiv`.  No pole exclusion, no refusal. -/
theorem s57HelperExact_eq_totalHelper {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled) (hst : I2.CompilationStorage compiled)
    (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot g (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pub : R0P.Public QM31Exact)
    (hidx : pub.nextPairIndex = I3.indexOf47 compiled)
    (hvar : pub.variant = I3.modelVariantOf48 payment)
    (A : R0P.Trace QM31Exact)
    (hA : ∀ c b, A c b = (I3.preOf39 (I3.canonicalEmbedding42 base) compiled) c (physEquiv b))
    (lam chi : Q4) :
    s57HelperExact payment compiled lam chi =
      .ok (List.ofFn (fun k : Fin 1024 => SRep.symm
        (R0P.HvzkModel.totalHelper pub (SRep lam) (SRep chi) A k))) := by
  rw [congrFun (congrFun (s57HelperExact_eq_helperAllSlots23 platform contents reserve72 payment compiled
    hcomp hst g layout hphys) lam) chi]
  exact helperAllSlots23_eq_totalHelper modelPivot g layout hphys SRep _ _ _ pub hidx hvar A hA lam chi

#print axioms helperTermR_eq_totalSlotTerm
#print axioms helperRowR_eq_totalHelperRow
#print axioms helperR_physEquiv_eq_totalHelper
#print axioms helperAllSlots23_eq_totalHelper
#print axioms closure_1_call_once_ok
#print axioms s57HelperExact_eq_totalHelper

end PTOP.R2L.Repair
end
