import AspisRR150Path

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R : Type} [DecidableEq I]

/-- Two-alphabet fresh Hit theorem at one fixed rest. The original
independent blocks are retained; only class contributions are split. -/
theorem fresh_hit_two_kind_bound {C K L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (B₁ B₂ W₁ W₂ P : Nat) (coins : L → Set C) (slots : L → Set Nat)
    (ci : ((Fin B₁ → A) × (Fin B₂ → K)) → C → K)
    (ti : ((Fin B₁ → A) × (Fin B₂ → K)) → Nat → A)
    (g : ((Fin B₁ → A) × (Fin B₂ → K)) → L) (count : (classes g).card ≤ P)
    (split : ∀ v w, g v = g w →
      Round141.SameRest (coins (g v)) (slots (g v)) (ci v) (ci w) (ti v) (ti w))
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnlyWithin (fun (_ : Unit) => coins) (fun (_ : Unit) => slots)
      (fun (_ : Unit) => ci) (fun (_ : Unit) => ti) (fun (_ : Unit) => g) S (fun _ => H) p)
    (det : Option O → I → Option A) (post : Option O → Program I A R)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ q i, Round139.Hidden S det (run S H (ti q) (p (ci q))).2
      (Round139.freshCache S (run S H (ti q) (p (ci q))).1) i →
      (∃ k, q.1 k ∈ windows₁ i) ∨ (∃ k, q.2 k ∈ windows₂ i))
    (budget₁ : ∀ q, ((eval (Round139.programmed det (run S H (ti q) (p (ci q))).2 H)
      (post (run S H (ti q) (p (ci q))).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ q, ((eval (Round139.programmed det (run S H (ti q) (p (ci q))).2 H)
      (post (run S H (ti q) (p (ci q))).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
      if ¬Round146.Alias S H (ti q) (p (ci q)) ∧ Hit S det H
        (run S H (ti q) (p (ci q))) (post (run S H (ti q) (p (ci q))).2) then (1:ℚ) else 0) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
        (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) := by
  let safe := fun q => ¬Round146.Alias S H (ti q) (p (ci q))
  let r := fun q => run S H (ti q) (p (ci q))
  let sim := fun q => eval (Round139.programmed det (r q).2 H) (post (r q).2)
  let ref := fun l => Round148.representative (fun q => g q = l ∧ safe q)
  have blind (q) (hq : safe q) : sim q = sim (ref (g q)) := by
    have hr := Round148.representative_safe (fun w => g w = g q ∧ safe w) q ⟨rfl,hq⟩
    have pub := (ao.1 () q (ref (g q)) hr.1.symm (split q _ hr.1.symm) hq hr.2).1
    dsimp only [sim,r]; rw [pub]
  have denom₁ : (W₁:ℚ) < Fintype.card A := by exact_mod_cast range₁
  have denom₂ : (W₂:ℚ) < Fintype.card K := by exact_mod_cast range₂
  have b := class_sum_bound g (fun q => safe q ∧ Hit S det H (r q) (post (r q).2)) P
    ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)))
    (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr denom₁.le))
      (div_nonneg (by positivity) (sub_nonneg.mpr denom₂.le))) count (by
      intro l _
      have h := Round141.two_kind_window_bound B₁ B₂ W₁ W₂ (sim (ref l))
        (fun v w i => g (v,w) = l ∧ safe (v,w) ∧
          Round139.Hidden S det (r (v,w)).2 (Round139.freshCache S (r (v,w)).1) i)
        windows₁ windows₂ (fun v w i hi => mapCarrier (v,w) i hi.2.2)
        (budget₁ (ref l)) (budget₂ (ref l)) range₁ range₂
      rw [← mean_prod] at h
      convert h using 1
      apply mean_congr; intro q
      rw [Hit,Round141.touched_log]
      by_cases hg : g q = l
      · by_cases hs : safe q
        · have eq : sim q = sim (ref l) := by rw [blind q hs,hg]
          change (if g q = l ∧ safe q ∧ ∃ i a, (i,a) ∈ (sim q).1 ∧ _ then (1:ℚ) else 0) = _
          simp only [hg,hs,true_and,eq]
        · simp only [hs,false_and,and_false,exists_const,exists_false,ite_false]
      · simp only [hg,false_and,and_false,exists_const,exists_false,ite_false])
  convert b using 1
  apply mean_congr; intro q; dsimp only [safe,r]; split_ifs <;> rfl

#print axioms fresh_hit_two_kind_bound
end AspisRR.Round150
