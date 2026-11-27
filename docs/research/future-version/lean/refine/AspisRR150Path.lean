import AspisRR150Guessing
import AspisRR148Hit

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R : Type} [DecidableEq I]

/-- Minimum public path shape: successful ask count and ORIGINAL mode
sequence. A class may refine this, and may depend on rest without restriction. -/
def pathShape (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Round146.Code I A O) : Nat × List Round146.Mode :=
  ((run S H u p).1.length,(trace S H u p (fun _ => none) 0).map Prod.fst)

/-- Class-local structural observations. The physical carrier sets may
depend on rest AND class. No position set is fixed globally. Consumption is
checked on the actual class of this run, including stopping runs. The block
law belongs to the sampling/placement interface, not to this predicate. -/
def AddressOnlyWithin {X T C K L : Type}
    (coins : X → L → Set C) (slots : X → L → Set Nat)
    (ci : X → T → C → K) (ti : X → T → Nat → A)
    (g : X → T → L) (S : I → Prop) (H : X → I → A)
    (p : (C → K) → Round146.Code I A O) : Prop :=
  (∀ x v w, g x v = g x w →
    Round141.SameRest (coins x (g x v)) (slots x (g x v)) (ci x v) (ci x w) (ti x v) (ti x w) →
    ¬Round146.Alias S (H x) (ti x v) (p (ci x v)) →
    ¬Round146.Alias S (H x) (ti x w) (p (ci x w)) →
    let r := run S (H x) (ti x v) (p (ci x v))
    let s := run S (H x) (ti x w) (p (ci x w))
    r.2 = s.2 ∧
    pathShape S (H x) (ti x v) (p (ci x v)) = pathShape S (H x) (ti x w) (p (ci x w)) ∧
    r.1.map (fun a => decide (S a.1)) = s.1.map (fun a => decide (S a.1)) ∧
    (∀ j, j ∉ slots x (g x v) → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd)) ∧
  (∀ x v j, j ∈ slots x (g x v) →
    ((trace S (H x) (ti x v) (p (ci x v)) (fun _ => none) 0)[j]?).map Prod.snd = some true)

/-- Round148 is the constant-class, constant-selection instance. -/
theorem offAlias_within {X T C K : Type}
    (coins : Set C) (slots : Set Nat) (ci : X → T → C → K) (ti : X → T → Nat → A)
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : ∀ x, Round148.AddressOnlyOffAlias coins slots S (H x) p) :
    AddressOnlyWithin (fun (_ : X) (_ : Unit) => coins) (fun (_ : X) (_ : Unit) => slots)
      ci ti (fun _ _ => ()) S H p := by
  constructor
  · intro x v w _ rest hv hw
    obtain ⟨pub,len,sh,ans,modes⟩ := (ao x).1 _ _ _ _ rest hv hw
    exact ⟨pub,Prod.ext len modes,sh,ans⟩
  · intro x v j hj
    exact (ao x).2 _ _ j hj

/-- Fresh Hit against programmed, restricted to non-Alias runs. Rest-dependent
placement is retained from round141. The ONLY added loss is P on the Hit term.
No global product bijection or assumption of suffix blindness is used. -/
theorem fresh_hit_bound {X C K L : Type} [Fintype X]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W P : Nat)
    (coins : X → L → Set C) (slots : X → L → Set Nat)
    (ci : X → (Fin B → A) → C → K) (ti : X → (Fin B → A) → Nat → A)
    (g : X → (Fin B → A) → L) (count : ∀ x, (classes (g x)).card ≤ P)
    (split : ∀ x v w, g x v = g x w →
      Round141.SameRest (coins x (g x v)) (slots x (g x v)) (ci x v) (ci x w) (ti x v) (ti x w))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnlyWithin coins slots ci ti g S H p)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : I → List A)
    (mapCarrier : ∀ x v i,
      Round139.Hidden S det (run S (H x) (ti x v) (p (ci x v))).2
        (Round139.freshCache S (run S (H x) (ti x v) (p (ci x v))).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x v, ((eval
      (Round139.programmed det (run S (H x) (ti x v) (p (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (p (ci x v))).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if ¬Round146.Alias S (H x) (ti x v) (p (ci x v)) ∧
        Round139.touched (Round139.Hidden S det (run S (H x) (ti x v) (p (ci x v))).2
          (Round139.freshCache S (run S (H x) (ti x v) (p (ci x v))).1))
        (Round139.programmed det (run S (H x) (ti x v) (p (ci x v))).2 (H x))
        (post x (run S (H x) (ti x v) (p (ci x v))).2) then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
  let safe := fun x v => ¬Round146.Alias S (H x) (ti x v) (p (ci x v))
  let r := fun x v => run S (H x) (ti x v) (p (ci x v))
  let sim := fun x v => eval (Round139.programmed det (r x v).2 (H x)) (post x (r x v).2)
  let ref := fun x l => Round148.representative (fun v => g x v = l ∧ safe x v)
  have blind : ∀ x v, safe x v → sim x v = sim x (ref x (g x v)) := by
    intro x v hv
    have hr := Round148.representative_safe (fun w => g x w = g x v ∧ safe x w) v ⟨rfl,hv⟩
    have pub := (ao.1 x v (ref x (g x v)) hr.1.symm
      (split x v _ hr.1.symm) hv hr.2).1
    dsimp only [sim,r]
    rw [pub]
  have denom : (W:ℚ) < Fintype.card A := by exact_mod_cast range
  have one (x : X) := class_sum_bound (g x)
    (fun v => safe x v ∧ Round139.touched
      (Round139.Hidden S det (r x v).2 (Round139.freshCache S (r x v).1))
      (Round139.programmed det (r x v).2 (H x)) (post x (r x v).2))
    P ((W:ℚ)*B/(Fintype.card A-(W:ℚ)))
    (div_nonneg (by positivity) (sub_nonneg.mpr denom.le)) (count x) (by
      intro l _
      calc
        _ ≤ mean (fun v : Fin B → A =>
            if ∃ k, v k ∈ (sim x (ref x l)).1.flatMap (fun a => windows a.1) then (1:ℚ) else 0) := by
          apply Round149.mean_mono; intro v
          by_cases h : g x v = l ∧ safe x v ∧ Round139.touched
              (Round139.Hidden S det (r x v).2 (Round139.freshCache S (r x v).1))
              (Round139.programmed det (r x v).2 (H x)) (post x (r x v).2)
          · obtain ⟨i,a,hi,hh⟩ := (Round141.touched_log _ _ _).mp h.2.2
            obtain ⟨k,hk⟩ := mapCarrier x v i hh
            have eq : sim x v = sim x (ref x l) := by rw [blind x v h.2.1,h.1]
            have mem : (i,a) ∈ (sim x (ref x l)).1 := by rw [← eq]; exact hi
            have he : ∃ k, v k ∈ (sim x (ref x l)).1.flatMap (fun a => windows a.1) :=
              ⟨k,List.mem_flatMap.mpr ⟨(i,a),mem,hk⟩⟩
            simp only [h,he,ite_true,and_self,le_refl]
          · simp only [h,ite_false]; split_ifs <;> norm_num
        _ ≤ _ := Round141.window_list_bound B W _ (budget x (ref x l)) range)
  calc
    _ ≤ ∑ x, weight x * ((P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ)))) := by
      apply Finset.sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (positive x)
      convert one x using 1
      apply mean_congr; intro v; dsimp only [safe,r]; split_ifs <;> rfl
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

#print axioms offAlias_within
#print axioms fresh_hit_bound
end AspisRR.Round150
