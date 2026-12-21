import model.Bridge.Schedule

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

section
variable (s : Statement) (D : Geometry M F G) (C : Codes D)
def chooseTest (a : BaseTrace) : CopyTrial F :=
  if h : ∃ i, (links s a).broken i then test s a h.choose else test s a 0

def copies (t : Circle → Fin 27 → M) : Copies F := fun j =>
  let a := fun c => D.read ((projected D C t).choose j c)
  (chooseTest s a,chooseTest s a)

attribute [local irreducible] links test
theorem chosen (a : BaseTrace) (h : ∃ i, (links s a).broken i) :
    (links s a).Trial h.choose (chooseTest s a) := by
  have e : chooseTest s a = test s a h.choose := dite_eq_left h
  exact e ▸ trial s a h.choose

theorem captures (T : Messages M F G) (u : ListWord) (hu : projectedList D T u) :
    let L := links s (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := copies s D C T.base j
      L.Trial i pair.1 ∧ L.Trial i pair.2 := by
  intro L h
  obtain ⟨j,hj⟩ := (projected D C T.base).choose_spec T rfl u hu
  refine ⟨h.choose,h.choose_spec,j,?_⟩
  simp only [copies,hj]
  exact ⟨chosen s _ h,chosen s _ h⟩

end

section
variable (L : Links3 F) (z : F × F)

def reciprocal (v : Link3 → F[X]) :=
  ∑ i ∈ L.enabled, (z.2 - (v i).eval z.1)⁻¹

attribute [local irreducible] Links3.guard Links3.factor
theorem safeAux {K : Type} [Field K] (L : Links3 K) (z : K × K) (s : Finset Link3)
    (h : (X * ∏ j ∈ s, L.factor z.1 j).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i ∈ s, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  rw [eval_mul,eval_X,eval_prod,mul_ne_zero_iff,prod_ne_zero_iff] at h
  refine ⟨h.1,fun i hi => ?_⟩
  simpa only [Links3.factor,eval_mul,eval_sub,eval_X,eval_C,mul_ne_zero_iff] using h.2 i hi

theorem safe (h : (L.guard z.1).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  unfold Links3.guard at h
  obtain ⟨a,b⟩ := safeAux L z univ h
  exact ⟨a,fun i => b i (mem_univ _)⟩

theorem residues (v : Link3 → F[X]) (h : ∀ i, z.2 - (v i).eval z.1 ≠ 0) :
    (L.residues z.1 v).eval z.2 = (Links3.roots (L.values z.1 v)).eval z.2 *
      reciprocal L z v := by
  unfold reciprocal
  rw [← sum_fiberwise_of_maps_to (g := fun i => (v i).eval z.1)
    (t := L.values z.1 v) (fun i hi => mem_image_of_mem _ hi)]
  rw [Links3.residues,eval_finsetSum,Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  have nz : z.2 - x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  have eq : (∑ i ∈ L.enabled.filter (fun i => (v i).eval z.1 = x),
      (z.2 - (v i).eval z.1)⁻¹) = (L.mult z.1 v x : F) * (z.2-x)⁻¹ := by
    apply (sum_congr rfl (g := fun _ => (z.2-x)⁻¹)
      (fun i hi => by rw [(mem_filter.mp hi).2])).trans
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [eq,eval_mul,eval_C,Links3.roots,Links3.roots,← mul_prod_erase _ _ hx,
    eval_mul,eval_sub,eval_X,eval_C]
  field_simp

theorem quotient (h : (L.guard z.1).eval z.2 ≠ 0) :
    (L.numerator z.1).eval z.2 = (L.reduced z.1).eval z.2 *
      (reciprocal L z L.src - reciprocal L z L.dst) := by
  rw [Links3.numerator,Links3.reduced,eval_sub,eval_mul,eval_mul,eval_mul,
    residues _ _ _ (fun i => ((safe L z h).2 i).1),
    residues _ _ _ (fun i => ((safe L z h).2 i).2)]
  ring

end

section
variable (s : Statement) (a : BaseTrace) (z : F × F) {f : Edge → Endpoint}

def term (i : Link3) (f : Edge → Endpoint) :=
  if enabled s i then (z.2 - (pattern a i (f (edge i))).eval z.1)⁻¹ else 0

def share (r : ℕ) (f : Edge → Endpoint) (j : ℕ) :=
  ∑ i : Link3, if (f (edge i)).r = r ∧ (f (edge i)).slot = j then term s a z i f else 0

attribute [local irreducible] pattern edge enabled Links3.guard

theorem slotLaw (h : ((links s a).guard z.1).eval z.2 ≠ 0)
    (side : Side f) (r j : ℕ) :
    (slots s a r f j z).1 ≠ 0 ∧
    (slots s a r f j z).2 = share s a z r f j * (slots s a r f j z).1 := by
  let keys := univ.filter fun i : Link3 => (f (edge i)).r = r ∧ (f (edge i)).slot = j
  have good := safe _ _ h
  have eq : share s a z r f j = ∑ i ∈ keys, term s a z i f := (sum_filter _ _).symm
  rw [eq]
  unfold slots
  change z.2 - (∑ i ∈ keys, _) ≠ 0 ∧ (∑ i ∈ keys, _) =
    _ * (z.2 - (∑ i ∈ keys, _))
  by_cases ne : keys.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have one : keys = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi,fun k hk => ?_⟩
      obtain ⟨e,b⟩ := (mem_filter.mp hk).2
      obtain ⟨c,d⟩ := (mem_filter.mp hi).2
      exact unique side (e.trans c.symm) (b.trans d.symm)
    have nz : z.2 - (pattern a i (f (edge i))).eval z.1 ≠ 0 := by
      rcases side with rfl|rfl
      · exact (good.2 i).1
      · exact (good.2 i).2
    simp only [one,sum_singleton,term]
    refine ⟨nz,?_⟩
    split
    · exact (inv_mul_cancel₀ nz).symm
    · exact (zero_mul _).symm
  · simp only [not_nonempty_iff_eq_empty.mp ne,sum_empty,zero_mul,sub_zero,good.1,ne_eq,
      not_false_eq_true,and_self]

theorem cleared {K : Type} [Field K] {u v x y : K × K} {a b c d h : K}
    (hu : u.1 ≠ 0 ∧ u.2 = a*u.1) (hv : v.1 ≠ 0 ∧ v.2 = b*v.1)
    (hx : x.1 ≠ 0 ∧ x.2 = c*x.1) (hy : y.1 ≠ 0 ∧ y.2 = d*y.1)
    (e : u.1*v.1*(x.1*y.1)*(u.1*v.1*(h*(x.1*y.1)+(x.2*y.1+y.2*x.1))-
      x.1*y.1*(u.2*v.1+v.2*u.1)) = 0) : h = a+b-(c+d) := by
  have nz := mul_ne_zero (mul_ne_zero hu.1 hv.1) (mul_ne_zero hx.1 hy.1)
  have t := (mul_eq_zero.mp e).resolve_left nz
  rw [hu.2,hv.2,hx.2,hy.2] at t
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left nz
  linear_combination t

end

section
variable (s : Statement) (a : BaseTrace) (z : F × F) {f : Edge → Endpoint}

def readRow (i : Row) := (number (perm.symm i)).val
def cut (h : Row → F) (i : Row) := if inactive (number i) then (0:F) else h i
def pair (s : Statement) (a : BaseTrace) (z : F × F) (f : Edge → Endpoint) (i : Row) :=
  share s a z (readRow i) f 0 + share s a z (readRow i) f 1

attribute [local irreducible] edge inactive term perm
theorem sumSlots (side : Side f) (j : ℕ) :
    (∑ i : Row, cut (fun r => share s a z (readRow r) f j) i) =
      ∑ k : Link3, if (f (edge k)).slot = j then term s a z k f else 0 := by
  have dist (b : Bool) (g : Link3 → F) : (if b then 0 else ∑ k, g k) =
      ∑ k, if b then 0 else g k := by cases b <;> simp
  simp only [cut,share,dist]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  obtain ⟨lt,_,active⟩ := usedSide side k
  let r : Fin 1024 := ⟨_,lt⟩
  let i := perm (number.symm r)
  have b : readRow i = (f (edge k)).r := by
    simp only [i,readRow,Equiv.symm_apply_apply,Equiv.apply_symm_apply,r]
  have c : inactive (number i) = false := by
    unfold i; rw [index,Equiv.apply_symm_apply]
    exact active
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [c,Bool.false_eq_true,ite_false,b,true_and]
  · intro l _ ne
    have x : (f (edge k)).r ≠ readRow l := by
      intro h
      have e := number.injective (Fin.ext (b.trans h) :
        number (perm.symm i) = number (perm.symm l))
      exact ne (perm.symm.injective e).symm
    simp [x]

theorem sumPair (side : Side f) :
    (∑ i : Row, cut (pair s a z f) i) = ∑ k : Link3, term s a z k f := by
  have add (u v : Row → F) (i : Row) :
      cut (fun r => u r + v r) i = cut u i + cut v i := by
    unfold cut
    split <;> simp
  unfold pair
  simp only [add]
  rw [Finset.sum_add_distrib,sumSlots s a z side,sumSlots s a z side,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have := (usedSide side k).2.1
  rcases (show (f (edge k)).slot = 0 ∨ (f (edge k)).slot = 1 by omega) with h|h <;> simp [h]

attribute [local irreducible] slots share
theorem summed (h : ((links s a).guard z.1).eval z.2 ≠ 0) (u : Row → F)
    (zero : ∀ i, inactive (number i) = false → copyLane s a (readRow i) z (u i) = 0) :
    (∑ i, cut u i) = reciprocal (links s a) z (links s a).src -
      reciprocal (links s a) z (links s a).dst := by
  have eq (i : Row) : cut u i =
      cut (pair s a z Edge.src) i - cut (pair s a z Edge.dst) i := by
    unfold cut
    split
    · simp
    · rename_i act
      exact cleared (slotLaw s a z h (.inl rfl) (readRow i) 0)
        (slotLaw s a z h (.inl rfl) (readRow i) 1)
        (slotLaw s a z h (.inr rfl) (readRow i) 0)
        (slotLaw s a z h (.inr rfl) (readRow i) 1) (zero i (by simpa using act))
  rw [sum_congr rfl (fun i _ => eq i),sum_sub_distrib,
    sumPair s a z (f := Edge.src) (.inl rfl),sumPair s a z (f := Edge.dst) (.inr rfl)]
  simp only [reciprocal,links,sum_filter,term]

end

section
theorem activeSum (h : Row → F) : (∑ i, h i) -
    (∑ i, if inactive (number i) then h i else 0) = ∑ i, cut h i := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold cut
  split <;> simp

variable (s : Statement) (D : Geometry M F G) (opening : Air F G)
local notation "m" => Record.excluded
variable (w : Coins D m)

attribute [local irreducible] links copyLane perm inactive Links3.guard Links3.reduced
theorem logUp (v : Tuple F) :
    let z : Challenges F := w .copy
    let L := links s (trace D v)
    LogUp3 D (air s opening) m w L z.1 31 0 1 v ∧
      LogUp3 D (air s opening) m w L z.2 32 2 3 v := by
  intro z L
  constructor
  · intro zero h
    rw [quotient L _ h]
    apply congrArg (_ * ·)
    have e : (air s opening).sums (data D v) 0 - (air s opening).sums (data D v) 1 =
        ∑ i, cut (data D v 27) i := by
      simp only [air,sums,show (0 : Fin 4).val % 2 = 0 by decide,
        show (1 : Fin 4).val % 2 ≠ 0 by decide,show (0 : Fin 4).val < 2 by decide,
        show (1 : Fin 4).val < 2 by decide,true_or,false_or,ite_true]
      exact activeSum _
    rw [e]
    refine (summed s (trace D v) z.1 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [air,rows,hi,Bool.false_eq_true,
      ite_false,show (31 : Fin 33).val = 31 by decide,ite_true] at b
    exact b
  · intro zero h
    rw [quotient L _ h]
    apply congrArg (_ * ·)
    have e : (air s opening).sums (data D v) 2 - (air s opening).sums (data D v) 3 =
        ∑ i, cut (data D v 28) i := by
      simp only [air,sums,show (2 : Fin 4).val % 2 = 0 by decide,
        show (3 : Fin 4).val % 2 ≠ 0 by decide,show ¬ (2 : Fin 4).val < 2 by decide,
        show ¬ (3 : Fin 4).val < 2 by decide,true_or,false_or,ite_true,ite_false]
      exact activeSum _
    rw [e]
    refine (summed s (trace D v) z.2 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [air,rows,show ¬ (32 : Fin 33).val < 31 by decide,hi,Bool.false_eq_true,
      ite_false,show (32 : Fin 33).val ≠ 31 by decide] at b
    exact b

theorem copyTests (C : Codes D) (T : Messages M F G) (p : Strategy (Game D m))
    (read : (msg D m w p .copy : Copies F) = copies s D C T.base) :
    CopyTests3 D (air s opening) m T w p (links s) := by
  refine ⟨characteristic,copy_identity s opening,?_,fun v _ _ => logUp s D opening w v⟩
  intro u hu
  rw [read]
  exact captures s D C T u hu

end

#print axioms logUp
#print axioms copyTests
end V2.Sound.IOP.Payment.Pin3
