import R2LAttemptCCoverageClaimModel
import R2LAttemptCCoverageCoordinates

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def coverageScaledClaim (alpha : Array K 10#usize) (points : CoveragePoints)
    (row kind : Usize) (balance : Bool) (beta : K) : Result K := do
  let value ← coverageClaimValue alpha points row kind
  let value1 ← if balance then do
    let dep ← coverageClaimValue alpha points 0#usize kind
    aspis_core.field.QM31.sub value dep
    else ok value
  aspis_core.field.QM31.mul value1 beta

/-- The source balances before scaling; no scalar-return premise is retained. -/
theorem coverage_scaled_claim_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (points : CoveragePoints)
    (hp : aspis_core.state_only_prefix.r0.statement_points alpha=ok points)
    (row kind : Usize) (hr : row.val<1024) (hk : kind.val<4)
    (balance : Bool) (beta : K) (cb : ValueCanonical beta) :
    ∃ out, coverageScaledClaim alpha points row kind balance beta=ok out ∧
      ValueCanonical out ∧ iota (absQM31 out)=
        (PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) ⟨kind.val+1,by omega⟩ ⟨row.val,hr⟩ -
          if balance then PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha)
            ⟨kind.val+1,by omega⟩ 0 else 0) * iota (absQM31 beta) := by
  have same (bound : kind.val<2^System.Platform.numBits) : Usize.ofNatCore kind.val bound=kind :=
    UScalar.eq_of_val_eq rfl
  obtain ⟨v,hv,cv,ev⟩ := coverage_claim_model platform payload alpha ca points hp row hr ⟨kind.val,hk⟩
  obtain ⟨d,hd,cd,ed⟩ := coverage_claim_model platform payload alpha ca points hp 0#usize (by decide) ⟨kind.val,hk⟩
  simp only [same] at hv hd
  cases balance with
  | false =>
    obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines v beta cv cb
    refine ⟨out,?_,co,?_⟩
    · simp only [coverageScaledClaim,hv,Bool.false_eq_true,ite_false,bind_ok,ho]
    · simpa only [eo,map_mul,ev,Bool.false_eq_true,ite_false,sub_zero]
  | true =>
    obtain ⟨s,hs,cs,es⟩ := qm31_sub_refines v d cv cd
    obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines s beta cs cb
    refine ⟨out,?_,co,?_⟩
    · simp only [coverageScaledClaim,hv,hd,ite_true,bind_ok,hs,ho]
    · simp only [eo,es,map_mul,map_sub,ev,ed,ite_true]
      rfl

/-- No arithmetic or write failure is hidden in this factoring equation. -/
theorem coverage_claims_action_scaled (alpha : Array K 10#usize)
    (lane row : Usize) (balance : Bool) (beta : K) (points : CoveragePoints)
    (offset : Usize) (column : CoverageColumn) (kind : Usize) :
    coverageClaimsAction alpha lane row balance beta points offset column kind =
      if lane=28#usize ∧ ¬kind.val<3 then ok column else (do
        let v ← coverageScaledClaim alpha points row kind balance beta
        prover.guard3.coverage_set column
          (Usize.wrapping_add offset (Usize.wrapping_mul 4#usize kind)) v) := by
  simp only [coverageClaimsAction,coverageScaledClaim,guard3_coverage_set_spec,Std.bind_assoc]

theorem coverage_claim_address (platform : PlatformWord64) (offset kind : Usize)
    (ho : offset.val+15<1344) (hk : kind.val<4) :
    (Usize.wrapping_add offset (Usize.wrapping_mul 4#usize kind)).val=offset.val+4*kind.val := by
  have mul := I2.wrap_mul_small platform 4#usize kind (by change 4*kind.val<65536;omega)
  have add := I2.wrap_add_small platform offset (Usize.wrapping_mul 4#usize kind)
    (by rw [mul];change offset.val+4*kind.val<65536;omega)
  simpa only [mul,show (4#usize).val=4 from rfl] using add

/-- The exact source action installs four limbs, or skips claim four on D.
The supplied scaled value is discharged by coverage_scaled_claim_model. -/
theorem coverage_claim_action_readback (platform : PlatformWord64)
    (alpha : Array K 10#usize) (lane row kind offset : Usize) (balance : Bool)
    (beta : K) (points : CoveragePoints) (column : CoverageColumn)
    (ho : offset.val+15<1344) (hk : kind.val<4) (v : K)
    (hv : coverageScaledClaim alpha points row kind balance beta=ok v)
    (cv : ValueCanonical v) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, coverageClaimsAction alpha lane row balance beta points offset column kind=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → coverageRead out k =
        if (lane≠28#usize ∨ kind.val<3) ∧ offset.val+4*kind.val≤k ∧ k<offset.val+4*kind.val+4
        then weightLimb v (k-(offset.val+4*kind.val)) else coverageRead column k) := by
  rw [coverage_claims_action_scaled]
  by_cases skip : lane=28#usize ∧ ¬kind.val<3
  · refine ⟨column,by rw [if_pos skip],cc,?_⟩
    intro k hk
    have no : ¬(lane≠28#usize ∨ kind.val<3) := by simp only [skip.1,ne_eq,not_true_eq_false,false_or];exact skip.2
    rw [if_neg (fun h => no h.1)]
  · let a := Usize.wrapping_add offset (Usize.wrapping_mul 4#usize kind)
    have ea : a.val=offset.val+4*kind.val := coverage_claim_address platform offset kind ho hk
    have ha : a.val+3<1344 := by rw [ea];omega
    refine ⟨coverageInstall column a v,?_,coverage_install_canonical platform column a v ha cc cv,?_⟩
    · rw [if_neg skip,hv,bind_ok]
      exact coverage_install_total platform column a v ha
    · intro k bound
      have yes : lane≠28#usize ∨ kind.val<3 := by tauto
      simpa only [yes,true_and,ea] using coverage_install_readback platform column a v ha k bound

theorem coverage_limb_model (v : K) (s : Fin 4) :
    absM31 (weightLimb v s.val)=PTOP.GuardModel.limb (iota (absQM31 v)) s := by
  fin_cases s <;> rfl

#print axioms coverage_scaled_claim_model
#print axioms coverage_claims_action_scaled
#print axioms coverage_claim_address
#print axioms coverage_claim_action_readback
#print axioms coverage_limb_model
end PTOP.R2L.C
end
