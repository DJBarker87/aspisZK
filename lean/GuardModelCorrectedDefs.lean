import GuardModelDefs

/-! Corrected authored-model raw weight zero: weights.rs:223-225 tests inactive
membership once. GuardModelDefs.weightAt 0 used the older zero-pivot functional
on a set already containing zero. GuardModelPivotWeightProbe records the defect.
All other formulas and NonDegenerate are retained. These definitions and the
target are compiled as statements before any corrected-model bridge proof.
LEAD TO CONFIRM naming only: Fixed denotes a source-reading correction, not a
stronger guard or a changed non-degeneracy condition. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EndLink
attribute [local instance] Classical.propDecidable Classical.decEq

def weightAtFixed {Ch : Type} (c : Public Ch) (kind : Fin 7) (row : Fin 10 → Bool) : QM31 :=
  if kind = 0 then
    if row ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) c then 1 else 0
  else weightAt c kind row

def publicWeightFixed {Ch : Type} (c : Public Ch) (j : Fin 1024) : WideE :=
  ∑ kind : Fin 7, c.kappa^kind.val * embed (weightAtFixed c kind (c.order j))

def foldedWeightFixed {Ch : Type} (c : Public Ch) (j : Fin 256) : WideE :=
  ∑ t : Fin 4, publicWeightFixed c ⟨4*j.val+t.val,by omega⟩ *
    c.alpha0^((![0,3,2,1] : Fin 4 → Nat) t) / 4

def tailColumnFixed {Ch : Type} (c : Public Ch) (j : Fin 1024) (k : Fin 21) : WideE :=
  let row := c.order j
  if k.val = 0 then embed (weightAtFixed c 0 row)
  else if h : k.val < 7 then embed (weightAtFixed c ⟨k.val,by omega⟩ row)
  else if k.val < 14 then
    ∑ t : Fin 4, if k.val = 7+j.val%4+((![0,3,2,1] : Fin 4 → Nat) t) then
      publicWeightFixed c ⟨4*(j.val/4)+t.val,by omega⟩ / 4 else 0
  else ∑ t : Fin 4, if k.val = 14+(j.val/4)%4+((![0,3,2,1] : Fin 4 → Nat) t) then
      foldedWeightFixed c ⟨4*(j.val/16)+t.val,by omega⟩ * c.alpha0^(j.val%4) / 4 else 0

def familyTailFixed {Ch : Type} (c : Public Ch) (family : Fin 2) (channel : Fin 3) (d : Nat) :
    Fin 21 → WideE :=
  let ch := channel.val+1
  let scale := (if family = 0 then c.alpha0 else c.alpha1)^ch
  let coord := if family = 0 then 4*d+ch else 16*d+4*ch
  let dep := if family = 0 then 4*d else 16*d
  fun k => tailColumnFixed c ⟨coord%1024,by omega⟩ k -
    scale * tailColumnFixed c ⟨dep%1024,by omega⟩ k

def reducedTailFixed {Ch : Type} (c : Public Ch) (family : Fin 2) (channel : Fin 3) (d : Nat) :
    Fin 21 → WideE :=
  let coeff := (interpolationMatrix c family)⁻¹.mulVec (interpolation c family d)
  familyTailFixed c family channel d - ∑ i : Fin 22,
    (algebraMap M31 WideE (coeff i)) • familyTailFixed c family channel i.val

def matricesFixed {Ch : Type} (c : Public Ch) : GuardMatrices M31 QM31 WideE :=
  { matrices c with
    tails0 := fun channel d => reducedTailFixed c 0 channel (22+d.val)
    tails1 := fun channel d => reducedTailFixed c 1 channel (22+d.val) }

def guard4Fixed {Ch : Type} (c : Public Ch) : Prop :=
  PTOP.EndLinkPivot.Guard4PassAt 0 (matricesFixed c)

def ModelTargetFixed {Ch : Type} (g c : Public Ch) (base : Subfield QM31) : Prop :=
  traceGuard c ∧ guard4Fixed c ∧ NonDegenerate c →
    PTOP.TypedSpecPivot.specPassT (physicalRow 0) base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) g base
        (PTOP.TraceModelP.elig (physicalRow 0) g) (PTOP.TraceModelP.depR (physicalRow 0) g)) c
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) g base
        (PTOP.TraceModelP.elig (physicalRow 0) g) (PTOP.TraceModelP.depR (physicalRow 0) g))

end PTOP.GuardModel
