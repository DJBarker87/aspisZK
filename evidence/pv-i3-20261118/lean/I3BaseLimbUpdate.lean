import I3LiftM31
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

def replaceBaseLimb (q : aspis_core.field.QM31) (m : aspis_core.field.M31) : aspis_core.field.QM31 :=
  { q with c0:={q.c0 with a:=m} }

theorem replaceBaseLimb_canonical (q : aspis_core.field.QM31) (m : aspis_core.field.M31)
    (cq : CanonQM31 q) (cm : CanonM31 m) : CanonQM31 (replaceBaseLimb q m) :=
  ⟨⟨cm,cq.1.2⟩,cq.2⟩

theorem replaceBaseLimb_decode (q : aspis_core.field.QM31) (c m : aspis_core.field.M31)
    (hm : absM31 m=absM31 q.c0.a+absM31 c) :
    absQM31 (replaceBaseLimb q m)=absQM31 q+baseToQ (absM31 c) := by
  ext <;> simp [replaceBaseLimb,absQM31,absCM31,baseToQ,hm]

#print axioms replaceBaseLimb_canonical
#print axioms replaceBaseLimb_decode
end I3
