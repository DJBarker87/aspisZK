import nkwallet.join.ClientRowsNK
import ClientCopies

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction
open V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem copyBoundsNK (i : LinkNK) : fits (edgeNK i) = true := by
  by_cases h : i.val < 138
  · have hi : i = ⟨i.val, by omega⟩ := rfl
    rw [hi, edgeNK_lt ⟨i.val, h⟩]
    exact copyBounds ⟨i.val, h⟩
  · have hi : i = ⟨138, by decide⟩ := Fin.ext (show i.val = 138 by have := i.isLt; omega)
    rw [hi, edgeNK_138]
    decide

def CopiesNK (s : Statement) (t : CTrace) := ∀ i : LinkNK, enabledNK s i = true →
  let e := edgeNK i
  ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start + k)) (Fin.ofNat 1024 e.src.r) =
    actual t (Fin.ofNat 27 (e.dst.start + k)) (Fin.ofNat 1024 e.dst.r)

attribute [local irreducible] edgesNK edgeNK enabledNK Payment.ordered lanesNK madeNK patternNK

theorem pairEqNK (s : Statement) (D : Geometry M F G) (t : CTrace)
    (h : CopiesNK s t) (i : LinkNK) (on : enabledNK s i = true) :
    patternNK (matrix D t) i (edgeNK i).src =
    patternNK (matrix D t) i (edgeNK i).dst := by
  have info := copyBoundsNK i
  unfold fits at info
  have width := (of_decide_eq_true info).2.2.1
  unfold patternNK
  rw [← width]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [endpoint, endpoint, h i on k (Finset.mem_range.mp hk)]

def RemainingLanesNK (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, required (number i).val → ∀ j : Fin 31, lanesNK s (matrix D t) i j = 0

theorem validTraceNK (s : Statement) (D : Geometry M F G) (a : ArgsNK) (h : ValidInputNK a)
    (lanes : RemainingLanesNK s D (madeNK a h)) (pairs : CopiesNK s (madeNK a h)) :
    IOP.Valid (baseNK s D) (logical (actual (madeNK a h))) := by
  simp only [IOP.Valid, baseNK, ← matrix.eq_def]
  constructor
  · intro i j
    by_cases req : required (number i).val
    · exact lanes i req j
    exact outsideLanesNK s D a h i req j
  intro j
  unfold differenceNK
  apply ite_eq_left
  intro i hi
  exact pairEqNK s D _ pairs i hi

theorem airTraceNK (s : Statement) (D : Geometry M F G) (a : ArgsNK) (h : ValidInputNK a)
    (lanes : RemainingLanesNK s D (madeNK a h)) (pairs : CopiesNK s (madeNK a h)) :
    AirNK s D (logical (actual (madeNK a h))) :=
  (exactAirNK s D _).mpr (validTraceNK s D a h lanes pairs)

#print axioms copyBoundsNK
#print axioms pairEqNK
#print axioms validTraceNK
#print axioms airTraceNK
end V2.ClientProof.Construction.NK
