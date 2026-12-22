import ClientRows
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def fits (e : Edge) : Bool := decide
  (e.src.r < 1024 ∧ e.dst.r < 1024 ∧ e.src.width = e.dst.width ∧
    e.src.start + e.src.width ≤ 27 ∧ e.dst.start + e.dst.width ≤ 27)

theorem copyBounds (i : Link3) : fits (Pin3.edge i) = true := by
  have table : Pin3.edges.all fits = true := by decide +kernel
  exact List.all_eq_true.mp table _ (List.getElem_mem _)

def Copies (s : Statement) (t : CTrace) := ∀ i : Link3, Pin3.enabled s i = true →
  let e := Pin3.edge i
  ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start+k)) (Fin.ofNat 1024 e.src.r) =
    actual t (Fin.ofNat 27 (e.dst.start+k)) (Fin.ofNat 1024 e.dst.r)

attribute [local irreducible] Pin3.edges Pin3.edge Pin3.enabled Payment.ordered Pin3.allZero Pin3.lanes made Pin3.pattern

theorem endpoint (D : Geometry M F G) (t : CTrace) (r c : Nat) :
    cell (matrix D t) r c = D.b (actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 r)) := by
  unfold matrix cell Payment.ordered logical
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rfl

theorem pairEq (s : Statement) (D : Geometry M F G) (t : CTrace)
    (h : Copies s t) (i : Link3) (on : Pin3.enabled s i = true) :
    Pin3.pattern (matrix D t) i (Pin3.edge i).src =
    Pin3.pattern (matrix D t) i (Pin3.edge i).dst := by
  have info := copyBounds i
  unfold fits at info
  have width := (of_decide_eq_true info).2.2.1
  unfold Pin3.pattern
  rw [← width]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [endpoint,endpoint,h i on k (Finset.mem_range.mp hk)]

def RemainingLanes (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, required (number i).val → ∀ j : Fin 31, Pin3.lanes s (matrix D t) i j = 0

theorem validTrace (s : Statement) (D : Geometry M F G) (a : Args) (h : ValidInput a)
    (lanes : RemainingLanes s D (made a h)) (pairs : Copies s (made a h)) :
    IOP.Valid (Pin3.relation s D) (logical (actual (made a h))) := by
  simp only [IOP.Valid,Pin3.relation,← matrix.eq_def]
  constructor
  · intro i j
    by_cases req : required (number i).val
    · exact lanes i req j
    exact outsideLanes s D a h i req j
  intro j
  unfold Pin3.allZero
  apply ite_eq_left
  intro i hi
  have on : Pin3.enabled s i = true := by simpa only [Pin3.links,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  exact pairEq s D _ pairs i on

#print axioms copyBounds
#print axioms pairEq
#print axioms validTrace
end V2.ClientProof.Construction
