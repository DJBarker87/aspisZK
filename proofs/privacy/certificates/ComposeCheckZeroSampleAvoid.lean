import ComposeCheckZeroSampler

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem sample_avoiding (q : Q4) (used : Finset State) (room : used.card < 2^128) :
    ∃ w : State, Semantic.sample w = q ∧ w ∉ used := by
  by_contra h
  have all : ∀ k : Fin (2^128), challengeState q k ∈ used := by
    intro k
    by_contra hk
    exact h ⟨challengeState q k,sample_challengeState q k,hk⟩
  let f : Fin (2^128) → ↥used := fun k => ⟨challengeState q k,all k⟩
  have inj : Function.Injective f := by
    intro i j he
    exact challengeState_injective q (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at hc
  omega

/-- A finite sequence of arbitrary challenges has pairwise distinct sampled
states outside a displayed forbidden set. No challenge law is assumed. -/
theorem samples_avoiding : ∀ (n : Nat) (q : Fin n → Q4) (used : Finset State),
    used.card + n < 2^128 →
    ∃ a : Fin n → State, Function.Injective a ∧
      (∀ i, Semantic.sample (a i) = q i) ∧ (∀ i, a i ∉ used) := by
  intro n
  induction n with
  | zero =>
    intro q used _
    exact ⟨Fin.elim0,(by intro i; exact Fin.elim0 i),(by intro i; exact Fin.elim0 i),
      (by intro i; exact Fin.elim0 i)⟩
  | succ n ih =>
    intro q used room
    obtain ⟨a,inj,hs,ha⟩ := ih (fun i => q i.succ) used (by omega)
    let banned := (Finset.univ.image a) ∪ used
    have count : banned.card < 2^128 := by
      change ((Finset.univ.image a) ∪ used).card < 2^128
      have hc := Finset.card_union_le (Finset.univ.image a) used
      have hi := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a)
      simp only [Finset.card_univ,Fintype.card_fin] at hi
      omega
    obtain ⟨w,hw,hnot⟩ := sample_avoiding (q 0) banned count
    have hwa : ∀ i, w ≠ a i := by
      intro i he
      apply hnot
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩
    refine ⟨Fin.cons w a,?_,?_,?_⟩
    · intro i j he
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact (hwa j (by simpa only [Fin.cons_zero,Fin.cons_succ] using he)).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hwa i (by simpa only [Fin.cons_zero,Fin.cons_succ] using he.symm)).elim
        | succ j => exact congrArg Fin.succ (inj (by simpa only [Fin.cons_succ] using he))
    · intro i
      cases i using Fin.cases with
      | zero => exact hw
      | succ i => exact hs i
    · intro i
      cases i using Fin.cases with
      | zero => exact fun h => hnot (Finset.mem_union_right _ h)
      | succ i => exact ha i

#print axioms sample_avoiding
#print axioms samples_avoiding
end PTOP.ComposeCheckZero
end
