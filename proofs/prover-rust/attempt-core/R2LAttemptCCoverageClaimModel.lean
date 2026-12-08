import R2LAttemptCCoverageAtModel
import R2LAttemptCCoverageExtraModel
import R2LAttemptCCoverageClaims
import R2LAttemptCEarlyPointBinding

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The four coverage claim values use exactly the same model functionals as
early16. The point-array return premise is discharged by the next theorem. -/
theorem coverage_claim_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (points : CoveragePoints)
    (hp : aspis_core.state_only_prefix.r0.statement_points alpha=ok points)
    (row : Usize) (hr : row.val<1024) (kind : Fin 4) :
    ∃ out, coverageClaimValue alpha points row
        (Usize.ofNatCore kind.val (by have := kind.isLt;scalar_tac))=ok out ∧
      ValueCanonical out ∧ iota (absQM31 out)=
        PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha)
          ⟨kind.val+1,by omega⟩ ⟨row.val,hr⟩ := by
  obtain ⟨cp,model⟩ := statement_points_model platform alpha ca points hp
  have mle (k : Fin 3) : ∃ out,
      prover.guard3.coverage_at points.val[k.val]! row=ok out ∧ ValueCanonical out ∧
      iota (absQM31 out)=PTOP.EarlyRows.mleL
        (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) k)
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1) := by
    obtain ⟨out,ho,co,eo⟩ := coverage_at_mle platform points.val[k.val]! (cp k.val k.isLt) row hr
    exact ⟨out,ho,co,by rw [←model k];exact eo⟩
  fin_cases kind
  · obtain ⟨out,ho,co,eo⟩ := mle 0
    refine ⟨out,?_,co,?_⟩
    · simpa only [coverageClaimValue,Usize.ofNatCore_val_eq,show (0:Nat)<3 from by decide,
        ite_true,Array.getElem!_Nat_eq,show (0:Fin 3).val=0 from rfl] using ho
    · change iota (absQM31 out)=PTOP.EarlyRows.mleL
        (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 0)
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1)
      exact eo
  · obtain ⟨out,ho,co,eo⟩ := mle 1
    refine ⟨out,?_,co,?_⟩
    · simpa only [coverageClaimValue,Usize.ofNatCore_val_eq,show (1:Nat)<3 from by decide,
        ite_true,Array.getElem!_Nat_eq,show (1:Fin 3).val=1 from rfl] using ho
    · change iota (absQM31 out)=PTOP.EarlyRows.mleL
        (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 1)
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1)
      exact eo
  · obtain ⟨out,ho,co,eo⟩ := mle 2
    refine ⟨out,?_,co,?_⟩
    · simpa only [coverageClaimValue,Usize.ofNatCore_val_eq,show (2:Nat)<3 from by decide,
        ite_true,Array.getElem!_Nat_eq,show (2:Fin 3).val=2 from rfl] using ho
    · change iota (absQM31 out)=PTOP.EarlyRows.mleL
        (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 2)
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1)
      exact eo
  · obtain ⟨out,ho,co,eo⟩ := coverage_extra_model platform alpha ca row hr
    refine ⟨out,?_,co,?_⟩
    · simpa only [coverageClaimValue,Usize.ofNatCore_val_eq,show ¬(3:Nat)<3 from by decide,
        ite_false] using ho
    · change iota (absQM31 out)=PTOP.EarlyRows.extraL
        (PTOP.LateRows.extraCoefficients PTOP.TracePhysP.coefficientChart earlyFirst)
        (iota (absQM31 alpha.val[8]!)) (iota (absQM31 alpha.val[9]!))
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1)
      exact eo

/-- Canonical alpha supplies the actual statement points and all four native
claim returns internally. There is no reached-call or model binding premise. -/
theorem coverage_claims_values {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) :
    ∃ points : CoveragePoints,
      aspis_core.state_only_prefix.r0.statement_points alpha=ok points ∧
      ∀ (row : Usize) (hr : row.val<1024) (kind : Fin 4),
        ∃ out, coverageClaimValue alpha points row
          (Usize.ofNatCore kind.val (by have := kind.isLt;scalar_tac))=ok out ∧
          ValueCanonical out ∧ iota (absQM31 out)=
            PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha)
              ⟨kind.val+1,by omega⟩ ⟨row.val,hr⟩ := by
  obtain ⟨points,hp,_,_⟩ := statement_points_decoded platform alpha ca
  exact ⟨points,hp,fun row hr kind => coverage_claim_model platform payload alpha ca points hp row hr kind⟩

#print axioms coverage_claim_model
#print axioms coverage_claims_values
end PTOP.R2L.C
end
