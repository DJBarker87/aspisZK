import R2LAttemptCEarlyPointBinding

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Every one of the four actual native weight kinds is the corresponding
functional of the code-determined issued record, at the physical row. -/
theorem early_model_weight {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (w : weights.Weights)
    (hp : aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points)
    (he : w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!])
    (r : Fin 1024) (kind : Fin 4) :
    iota (earlyRawFormula w (kind.val+1) (PVSim.Guard.inverseRow r.val)) =
      PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) ⟨kind.val+1,by omega⟩ r := by
  obtain ⟨cp,points⟩ := statement_points_model platform alpha ca w.points hp
  fin_cases kind
  · change _ = PTOP.EarlyRows.mleL
      (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 0)
      (Pi.single (PTOP.GuardModel.physicalRow r) 1)
    rw [← points 0]
    exact early_raw_mle platform w cp 1 (by decide) (by decide) r
  · change _ = PTOP.EarlyRows.mleL
      (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 1)
      (Pi.single (PTOP.GuardModel.physicalRow r) 1)
    rw [← points 1]
    exact early_raw_mle platform w cp 2 (by decide) (by decide) r
  · change _ = PTOP.EarlyRows.mleL
      (PTOP.EarlyRows.claimPoints earlyShift (decodedPoint alpha) 2)
      (Pi.single (PTOP.GuardModel.physicalRow r) 1)
    rw [← points 2]
    exact early_raw_mle platform w cp 3 (by decide) (by decide) r
  · have extra := early_raw_extra alpha w he PTOP.TracePhysP.coefficientChart
      ⟨PVSim.Guard.inverseRow r.val,inverseRow_bound r.val⟩
    rw [issued_early_order r] at extra
    exact extra

/-- The sixteen model scalar cells equal the actual decoded native formulas. -/
theorem early_model_cells {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (w : weights.Weights)
    (hp : aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points)
    (he : w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!])
    (r : Fin 1024) (k : Fin 16) :
    PTOP.GuardModel.raw (issuedEarlyRecord payload alpha) r (Fin.castLE (by decide) k) =
      PTOP.GuardModel.limb
        (iota (earlyRawFormula w (k.val/4+1) (PVSim.Guard.inverseRow r.val)))
        ⟨k.val%4,by omega⟩ := by
  rw [PTOP.GuardModel.raw,dif_pos (by change k.val < 24; omega)]
  have weight := early_model_weight platform payload alpha ca w hp he r ⟨k.val/4,by omega⟩
  have same : (⟨1+k.val/4,by omega⟩ : Fin 7)=⟨k.val/4+1,by omega⟩ := Fin.ext (by change 1+k.val/4=k.val/4+1; omega)
  change PTOP.GuardModel.limb
    (PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) ⟨1+k.val/4,by omega⟩ r) _ = _
  rw [same,← weight]
  rfl

#print axioms early_model_weight
#print axioms early_model_cells
end PTOP.R2L.C
end
