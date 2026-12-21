import model.Bridge.Air

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

def occupied (e : Endpoint) := e.r < 1024 ∧ e.slot < 2 ∧ inactive (V2.ZK.Concrete.row e.r) = false
def address (e : Endpoint) := 2*e.r+e.slot

set_option maxRecDepth 2048 in
theorem used (i : Link3) : occupied (edge i).src ∧ occupied (edge i).dst := by
  have h : ∀ a ∈ edges, occupied a.src ∧ occupied a.dst := by
    unfold occupied
    decide
  exact h _ (List.getElem_mem _)

def sorted (l : List ℕ) := List.insertionSort (· ≤ ·) l

theorem distinctSlots (l : List ℕ) (h : (sorted l).IsChain (· < ·)) : l.Nodup := by
  have d := h.sortedLT.pairwise.imp (fun lt => ne_of_lt lt)
  exact (List.perm_insertionSort (· ≤ ·) l).nodup_iff.mp d

set_option maxRecDepth 2048 in
theorem srcSlots : (edges.map (address ∘ Edge.src)).Nodup := by
  apply distinctSlots
  decide

set_option maxRecDepth 2048 in
theorem dstSlots : (edges.map (address ∘ Edge.dst)).Nodup := by
  apply distinctSlots
  decide

def Side (f : Edge → Endpoint) := f = Edge.src ∨ f = Edge.dst

theorem usedSide {f} (side : Side f) (i : Link3) : occupied (f (edge i)) := by
  rcases side with rfl|rfl
  · exact (used i).1
  · exact (used i).2

theorem unique {f} (side : Side f) {i j : Link3}
    (h : (f (edge i)).r = (f (edge j)).r) (e : (f (edge i)).slot = (f (edge j)).slot) :
    i = j := by
  have d : (edges.map (address ∘ f)).Nodup := by
    rcases side with rfl|rfl
    · exact srcSlots
    · exact dstSlots
  have eq : address (f (edge i)) = address (f (edge j)) := by rw [address,address,h,e]
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff d
    (hi := by rw [List.length_map,length_edges]; exact i.isLt)
    (hj := by rw [List.length_map,length_edges]; exact j.isLt)).mp
    (by rw [List.getElem_map,List.getElem_map]; exact eq)

set_option maxRecDepth 2048 in
theorem widths (i : Link3) :
    (edge i).src.width ≤ 24 ∧ (edge i).dst.width ≤ 24 := by
  have all : ∀ e ∈ edges, e.src.width ≤ 24 ∧ e.dst.width ≤ 24 := by decide
  exact all _ (List.getElem_mem _)

variable (s : Statement) (a : BaseTrace)

/-- Of the twenty append pairs exactly one endpoint pair per level
has weight zero. All denominators remain in the pole guard. -/
def omitted (j : Fin 20) : Link3 :=
  ⟨21 + 2*j.val + (if s.appendIndex.testBit j.val then 0 else 1), by split <;> omega⟩

theorem omitted_off (j : Fin 20) : enabled s (omitted s j) = false := by
  have pairs : ∀ k : Fin 20,
      let l : Link3 := ⟨21 + 2*k.val, by omega⟩
      let r : Link3 := ⟨21 + 2*k.val + 1, by omega⟩
      (edge l).kind = 3 ∧ (edge l).level = k.val ∧
      (edge r).kind = 4 ∧ (edge r).level = k.val := by decide
  obtain ⟨hl,el,hr,er⟩ := pairs j
  by_cases h : s.appendIndex.testBit j.val = true
  · have eq : omitted s j = ⟨21+2*j.val, by omega⟩ := Fin.ext (by simp [omitted,h])
    rw [eq]
    simp only [enabled,hl,el,h]
    rfl
  · have eq : omitted s j = ⟨21+2*j.val+1, by omega⟩ := Fin.ext (by simp [omitted,h])
    rw [eq]
    simp only [enabled,hr,er]
    exact Bool.eq_false_iff.mpr h

theorem enabledCount : (links s a).enabled.card ≤ 119 := by
  have hinj : Function.Injective (omitted s) := by
    intro i j h
    have e := congrArg Fin.val h
    simp only [omitted] at e
    split_ifs at e <;> omega
  have lo : 20 ≤ ((links s a).enabledᶜ).card := by
    rw [← Fintype.card_fin 20, ← card_univ, ← card_image_of_injective _ hinj]
    apply card_le_card
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [links,omitted_off]
  rw [card_compl,Fintype.card_fin] at lo
  omega

attribute [local irreducible] edge pattern
theorem compareBound (i : Link3) : ((links s a).compare i).natDegree ≤ 2856 := by
  unfold Links3.compare
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => 24) ?_).trans
  · have h := enabledCount s a
    rw [sum_const,smul_eq_mul]
    omega
  intro j _
  exact natDegree_sub_le _ _ |>.trans (max_le
    ((link_degree i a (edge i).src).trans (widths i).1) ((link_degree j a (edge j).dst).trans (widths j).2))

theorem rootsBound (v : Finset F) : (Links3.roots v).natDegree ≤ v.card := by
  unfold Links3.roots
  apply (natDegree_prod_le _ _).trans
  simp

variable (L : Links3 F) (x : F)

variable (cap : L.enabled.card ≤ 119)
include cap
theorem valuesBound (v : Link3 → F[X]) : (L.values x v).card ≤ 119 :=
  card_image_le.trans cap

theorem residuesBound (v : Link3 → F[X]) : (L.residues x v).natDegree ≤ 118 := by
  apply natDegree_sum_le_of_forall_le
  intro y hy
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (rootsBound _).trans
  rw [card_erase_of_mem hy]
  have := valuesBound L x cap v
  omega

theorem numeratorBound : (L.guard x * L.numerator x).natDegree ≤ 516 := by
  have g : (L.guard x).natDegree ≤ 279 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    refine Nat.add_le_add_left (m := 278) ?_ 1
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (g := fun _ => 2) ?_).trans
    · simp
    intro i _
    apply natDegree_mul_le.trans
    simp
  have h (u v : Link3 → F[X]) :
      (L.residues x u * Links3.roots (L.values x v)).natDegree ≤ 237 :=
    natDegree_mul_le.trans (Nat.add_le_add (residuesBound L x cap u)
      ((rootsBound _).trans (valuesBound L x cap v)))
  exact natDegree_mul_le.trans (Nat.add_le_add g
    ((natDegree_sub_le _ _).trans (max_le (h _ _) (h _ _))))

omit cap in
def test (i : Link3) : CopyTrial F :=
  (fun _ => ⟨_,(compareBound s a i).trans (by decide)⟩,
   fun x _ => ⟨_,(numeratorBound (links s a) x (enabledCount s a)).trans (by decide)⟩)

omit cap in
theorem trial (i : Link3) : (links s a).Trial i (test s a i) :=
  ⟨⟨0,rfl⟩,fun _ => ⟨0,rfl⟩⟩

#print axioms srcSlots
#print axioms dstSlots
#print axioms used
#print axioms enabledCount
#print axioms trial
end V2.Sound.IOP.Payment.Pin3
