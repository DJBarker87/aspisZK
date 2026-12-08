import R2LAttemptCCoverageClaimsModel

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩
attribute [local instance] Classical.propDecidable

def coverageTowerNative (s : Fin 4) : K :=
  ![aspis_core.field.QM31.ONE,
    {c0 := {a := aspis_core.field.M31.ZERO,b := aspis_core.field.M31.ONE},c1 := aspis_core.field.CM31.ZERO},
    {c0 := aspis_core.field.CM31.ZERO,c1 := aspis_core.field.CM31.ONE},
    {c0 := aspis_core.field.CM31.ZERO,c1 := {a := aspis_core.field.M31.ZERO,b := aspis_core.field.M31.ONE}}] s

/-- Exactly the four source tower choices; no division or inverse is used. -/
theorem coverage_tower_model (s : Fin 4) :
    aspis_core.state_only_hiding.state_only_mask_tower_basis
        (Usize.ofNatCore s.val (by have := s.isLt;scalar_tac))=ok (coverageTowerNative s) ∧
      ValueCanonical (coverageTowerNative s) ∧
      iota (absQM31 (coverageTowerNative s))=PTOP.GuardModel.tower s := by
  have hc : ValueCanonical (coverageTowerNative s) := by
    change CanonQM31 (coverageTowerNative s)
    fin_cases s
    · exact qm31_one_canon
    · exact ⟨⟨m31_zero_canon,m31_one_canon⟩,cm31_zero_canon⟩
    · exact ⟨cm31_zero_canon,cm31_one_canon⟩
    · exact ⟨cm31_zero_canon,⟨m31_zero_canon,m31_one_canon⟩⟩
  refine ⟨?_,hc,?_⟩
  · fin_cases s <;> simp [aspis_core.state_only_hiding.state_only_mask_tower_basis,
      aspis_core.field.CM31.new,coverageTowerNative,bind_ok]
  · fin_cases s <;> simp [coverageTowerNative,PTOP.GuardModel.tower,FieldInstance54.wideU,
      iota,absQM31,absCM31,aspis_core.field.QM31.ONE,aspis_core.field.CM31.ZERO,
      aspis_core.field.CM31.ONE,aspis_core.field.M31.ZERO,aspis_core.field.M31.ONE,absM31] <;> rfl

/-- Direct attachment of the full emitted writer's extension to the named
coverageColumn. The table decode and dynamic-balance binding are explicit
remaining obligations, not substituted by the literal early mask. -/
theorem coverage_claims_tail {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row : Usize)
    (lo : 16≤lane.val) (hi : lane.val≤28) (hr : row.val<1024)
    (cell : Fin 1272) (s : Fin 4)
    (packed : PTOP.GuardModel.coverageCell cell=(lane.val,⟨row.val,hr⟩,s))
    (balance : Bool)
    (balanced : balance=decide (PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨row.val,hr⟩))
    (column : CoverageColumn) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k))
    (zero : ∀ k,1084≤k → k<1272 → absM31 (coverageRead column k)=0) :
    ∃ out, prover.guard3.coverage_claims column alpha lane row balance (coverageTowerNative s)=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ coord : Fin 1272,1084≤coord.val → absM31 (coverageRead out coord.val)=
        PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha) cell coord) ∧
      (∀ k,k<1084 → coverageRead out k=coverageRead column k) := by
  obtain ⟨_,cb,eb⟩ := coverage_tower_model s
  obtain ⟨out,ret,co,frame⟩ := coverage_claims_model platform payload alpha ca lane row lo hi hr
    balance (coverageTowerNative s) cb column cc
  refine ⟨out,ret,co,?_,?_⟩
  · intro coord lower
    rw [frame coord.val (by have := coord.isLt;omega)]
    unfold PTOP.GuardModel.coverageColumn
    rw [packed]
    dsimp only
    rw [dif_neg (by omega : ¬coord.val<1084)]
    have width : 4*coverageClaimCount lane=(if lane.val=28 then 12 else 16) := by
      have eq : lane=28#usize ↔ lane.val=28 := by
        constructor
        · intro h;rw [h];rfl
        · intro h;apply UScalar.eq_of_val_eq;exact h
      simp only [coverageClaimCount,eq]
      split <;> rfl
    simp only [coverageClaimBase,width,coverageClaimModelValue,balanced,decide_eq_true_eq,eb,
      Nat.add_comm,zero coord.val lower coord.isLt]
  · intro k hk
    have base : 1084≤coverageClaimBase lane.val := by unfold coverageClaimBase;omega
    have eq := frame k (by omega)
    rw [if_neg (by omega)] at eq
    exact absM31_injective_on _ _ (co k (by omega)) (cc k (by omega)) eq

#print axioms coverage_tower_model
#print axioms coverage_claims_tail
end PTOP.R2L.C
end
