import Priv.P10.Entries

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open Sound Sound.RO
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
theorem reorder (e : Fin orderF ≃ F) (x : Pool) (q : Picked Line₁)
    (h : chooseSet x.1.2 = some q) :
    ∃ π : Equiv.Perm (Fin 21), ∀ j,
      nodes x j = (pointsOf e Domain.node (remaining x)).node (π j) := by
  let f : Fin 21 → ↥q.val := fun i => ⟨sequence x i,(exactSet x q h _).mpr ⟨i,rfl⟩⟩
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨j,hj⟩ := (exactSet x q h z.val).mp z.property
    exact ⟨j,Subtype.ext hj⟩
  let a := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨surj,by rw [Fintype.card_fin,Fintype.card_coe,count]⟩)
  refine ⟨a.trans (IOP.order q).symm,fun j => ?_⟩
  rw [Domain.selected e x q h,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl
#print axioms reorder
end V2.ZK.Honest.Trial.Lines

namespace V2.ZK.Concrete.Fibre
open Sound Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable (π : Equiv.Perm (Fin 21))
def lane (n : ℕ) := 4 * (π ⟨n/4%21,by omega⟩).val + n%4

theorem bounds (n : ℕ) : lane π n < 84 ∧ lane π n%4 = n%4 ∧
    (⟨lane π n/4%21,by omega⟩ : Fin 21) = π ⟨n/4%21,by omega⟩ := by
  unfold lane
  refine ⟨by omega,by omega,Fin.ext ?_⟩
  simp only
  omega

variable (p : Points)
local notation "s" => atNodes p (p.node ∘ π)

theorem moveLeaf (r j : ℕ) : leaf s r j = leaf p (lane π r) j := by
  simp only [leaf,atNodes,Function.comp_apply,(bounds π r).2.1,(bounds π r).2.2]

def shift (a i : ℕ) := if a ≤ i ∧ i < a+84 then a+lane π (i-a) else i

theorem moveTrace (i : Fin 119) (j : ℕ) :
    baseEntry s i.val j = baseEntry p (shift π 35 i.val) j := by
  by_cases h : i.val < 35
  · simp only [shift,if_neg (show ¬(35 ≤ i.val ∧ i.val < 35+84) by omega),
      baseEntry,if_pos h,weights,shifted,atNodes]
  · simp only [shift,if_pos (show 35 ≤ i.val ∧ i.val < 35+84 by omega),baseEntry,
      if_neg h,if_neg (show ¬35+lane π (i.val-35) < 35 by omega),Nat.add_sub_cancel_left,
      moveLeaf]

theorem moveW (i j : ℕ) (hi : i < 92) :
    W s i j = W p (shift π 8 i) j := by
  by_cases h : i < 8
  · simp only [shift,if_neg (show ¬(8 ≤ i ∧ i < 8+84) by omega),W,if_pos h,weights,shifted,atNodes]
  · have a := (bounds π (i-8)).1
    simp only [shift,if_pos (show 8 ≤ i ∧ i < 8+84 by omega),W,if_neg h,
      if_neg (show i ≠ 0 by omega),if_neg (show 8+lane π (i-8) ≠ 0 by omega),
      if_neg (show ¬8+lane π (i-8) < 8 by omega),Nat.add_sub_cancel_left,moveLeaf]

theorem moveL (i j : ℕ) : L s i j = L p (shift π 64 i) j := by
  by_cases h : i < 64
  · simp only [shift,if_neg (show ¬(64 ≤ i ∧ i < 64+84) by omega),L,if_pos h,atNodes]
  by_cases g : i < 148
  · obtain ⟨a,b,c⟩ := bounds π (i-64)
    simp only [shift,if_pos (show 64 ≤ i ∧ i < 64+84 by omega),L,if_neg h,if_pos g,
      if_neg (show ¬64+lane π (i-64) < 64 by omega),
      if_pos (show 64+lane π (i-64) < 148 by omega),Nat.add_sub_cancel_left,b,c,
      atNodes,Function.comp_apply]
  · simp only [shift,if_neg (show ¬(64 ≤ i ∧ i < 64+84) by omega),L,if_neg h,if_neg g,
      dual,dualSame]
    rfl

theorem rowBound (a i n : ℕ) (h : a+84 ≤ n) (lt : i < n) : shift π a i < n := by
  have := (bounds π (i-a)).1
  unfold shift; split <;> omega

def reindexH (i : Fin 254) : Fin 254 :=
  if i.val < 92 then ⟨shift π 8 i, rowBound π _ _ _ (by decide) i.isLt⟩
  else ⟨92 + shift π 64 (i.val-92),by
    have := rowBound π 64 (i.val-92) 162 (by decide) (by omega)
    omega⟩

theorem moveHelper (i : Fin 254) (j : Fin 817) :
    helperMatrix s i j = helperMatrix p (reindexH π i) j := by
  by_cases h : i.val < 92
  · simp only [helperMatrix,reindexH,if_pos h,if_pos (rowBound π 8 _ 92 (by decide) h),
      moveW π p _ _ h]
  · simp only [helperMatrix,reindexH,if_neg h,if_neg (show ¬92+shift π 64 (i.val-92)<92 by omega),
      Nat.add_sub_cancel_left,moveL]

theorem moveMinor {K : Type} [Field K] {n m r : ℕ} {A B : Matrix (Fin n) (Fin m) K}
    (u : Fin n → Fin n) (h : ∀ i j, A i j = B (u i) j) (ok : Minor A r) : Minor B r := by
  obtain ⟨i,j,d⟩ := ok
  have eq : A.submatrix i j = B.submatrix (u ∘ i) j := Matrix.ext fun _ _ => h _ _
  exact ⟨u ∘ i,j,eq ▸ d⟩

attribute [local irreducible] column spareIndex
theorem transfer (h : Honest.Trial.minors s) : Honest.Trial.minors p := by
  refine ⟨moveMinor (fun i => ⟨shift π 35 i.val,rowBound π _ _ _ (by decide) i.isLt⟩) ?_ h.1,
    moveMinor _ (moveHelper π p) h.2.1,
    moveMinor (fun i => ⟨shift π 8 i.val,rowBound π _ _ _ (by decide) i.isLt⟩) ?_ h.2.2⟩
  · intro i j
    simp only [traceMatrix,moveTrace]
  · intro i j
    exact moveW π p i.val _ i.isLt

#print axioms bounds
#print axioms moveLeaf
#print axioms moveTrace
#print axioms moveW
#print axioms moveL
#print axioms moveHelper
#print axioms transfer
end V2.ZK.Concrete.Fibre
