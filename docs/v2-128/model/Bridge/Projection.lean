import model.Bridge.Air

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

open V2Model
open V2.Redirect (word_eq)
attribute [local irreducible] perm cell links edge pattern
set_option maxHeartbeats 200000

variable {D : Geometry M F G} {s : Statement} {w : Witness M}

private theorem ofFlag (p : Prop) [Decidable p] (e : (if p then (0 : F[X]) else 1) = 0) : p := by
  by_contra hn
  rw [ite_eq_right hn] at e
  exact one_ne_zero e

private theorem unflag (s : Statement) (a : BaseTrace) (e : allZero s a 0 = 0) :
    ∀ i ∈ (links s a).enabled, (links s a).src i = (links s a).dst i := by
  unfold allZero at e
  exact ofFlag _ e

attribute [local irreducible] allZero
theorem linkEquations (h : Valid (relation s D) w) :
    ∀ i ∈ (links s (ordered D w)).enabled,
      (links s (ordered D w)).src i = (links s (ordered D w)).dst i :=
  unflag s (ordered D w) (h.2 0)

def old (i : Link) : Link3 := ⟨i.val, by omega⟩

theorem oldEdge (i : Link) : edge (old i) = Payment.edge i := by
  simp only [edge,old,edges,List.getElem_append_left (show i.val < Payment.edges.length from
    by rw [Payment.length_edges]; exact i.isLt),Payment.edge]

theorem oldPattern (i : Link) (a : BaseTrace) (e : Endpoint) :
    pattern a (old i) e = Payment.pattern a i e := by
  have h (k) : offset (old i) e k = 0 := by
    simp [offset, old, show i.val ≠ 135 by omega, show i.val ≠ 136 by omega]
  simp only [pattern,h,add_zero,Payment.pattern]
  rfl

theorem oldZero (s : Statement) (z y x : State) (i : ℕ) :
    Payment.payment s 1019 z y x i = 0 := by
  simp [Payment.payment, digests, scalar]
  intros
  omega

theorem prior (h : Valid (relation s D) w) : Valid (Payment.relation s D) w := by
  constructor
  · intro i j
    have u := h.1 i j
    simp only [relation,lanes] at u
    simp only [Payment.relation, Payment.lanes]
    by_cases hr : (number i).val = 1019
    · simp only [hr] at u ⊢
      split
      · split at u <;> assumption
      · simp [pack,oldZero]
    · have e (z y x : State) : payment s (number i) z y x = Payment.payment s (number i) z y x :=
        funext fun _ => ite_eq_right hr
      simpa only [e] using u
  · intro i
    change Payment.difference _ _ _ = 0
    unfold Payment.difference
    split
    · rename_i hi
      have en : enabled s (old i) = true := by
        unfold enabled
        rw [oldEdge]
        exact (mem_filter.mp hi).2
      have e := linkEquations h (old i) (by simp [links,en])
      simp only [links,oldEdge,oldPattern] at e
      exact sub_eq_zero.mpr e
    · rfl

theorem coefficient (a : BaseTrace) (i : Link3) (e : Endpoint) (k : ℕ) (hk : k < e.width) :
    (pattern a i e).coeff (k+1) = cell a e.r (e.start+k) + offset i e k := by
  rw [pattern,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,finsetSum_coeff,sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp
  · intro j _ ne
    rw [coeff_C_mul_X_pow]; simp [Ne.symm ne]
  · exact fun hn => (hn (mem_range.mpr hk)).elim


theorem linked (h : Valid (relation s D) w) (i : Link3) (on : enabled s i = true)
    (k : ℕ) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :
    algebraMap M F (traceCellM w (edge i).src.r ((edge i).src.start+k)) +
      offset i (edge i).src k =
    algebraMap M F (traceCellM w (edge i).dst.r ((edge i).dst.start+k)) +
      offset i (edge i).dst k := by
  have e := linkEquations h i (by simp [links,on])
  have u := congrArg (fun p : F[X] => p.coeff (k+1)) e
  simp only [links] at u
  change (pattern (ordered D w) i (edge i).src).coeff (k+1) = (pattern (ordered D w) i (edge i).dst).coeff (k+1) at u
  rw [coefficient _ _ _ _ hs, coefficient _ _ _ _ hd,word_eq,word_eq] at u
  exact u

theorem inverses (h : Valid (relation s D) w) :
    traceCellM w 1019 0 * traceCellM w 1019 1 = 1 ∧
    traceCellM w 1019 2 * traceCellM w 1019 3 = 1 := by
  let z := cell (ordered D w) 1019
  have p : pack (sentinel z) 3 = 0 := by
    have e := h.1 (number.symm ⟨1019,by decide⟩) 10
    simp only [relation,lanes,Equiv.apply_symm_apply] at e
    exact e
  have low (i : Fin 4) : sentinel z (4*3+i.val) ∈ small := by
    unfold sentinel
    split_ifs
    · exact small.sub_mem (small.mul_mem (smallCells D w _ _) (smallCells D w _ _)) small.one_mem
    · exact small.sub_mem (small.mul_mem (smallCells D w _ _) (smallCells D w _ _)) small.one_mem
    · exact small.zero_mem
  have inv (i j : ℕ) (e : z i * z j - 1 = 0) :
      traceCellM w 1019 i * traceCellM w 1019 j = 1 := by
    unfold z at e
    rw [word_eq,word_eq] at e
    apply (algebraMap M F).injective
    rw [map_mul,map_one]
    exact sub_eq_zero.mp e
  exact ⟨inv 0 1 (Payment.unpack _ _ low p 2), inv 2 3 (Payment.unpack _ _ low p 3)⟩

#print axioms prior
#print axioms inverses
end V2.Sound.IOP.Payment.Pin3
