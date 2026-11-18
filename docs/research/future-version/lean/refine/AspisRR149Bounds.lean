import AspisRR149Addressing

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149
open Round147 Round148
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O R Z C K V : Type} [DecidableEq I] [DecidableEq C]

/-- Composed actual-game MODEL bound with the fresh union discharged. -/
theorem actual_hidden_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (addressing : Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) +
      ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K) := by
  have old := Round148.actual_hidden_bound S default n B W pre p post det bounded valid coverage e H baseline coins slots split ao windows mapCarrier budget range
  have b := bad_bound S default pre p aa ap ka kp addressing
  have b' : mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) ≤ ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K) := by
    simpa only [mass,Round146.score,Round146.Core.score] using b
  exact old.trans (add_le_add (le_refl _) b')

/-- Composed actual-game MODEL bound with the fresh union discharged. -/
theorem actual_hidden_two_kind_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (n B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × ((Fin B₁ → A) × (Fin B₂ → K))) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      (∃ k, v.1 k ∈ windows₁ i) ∨ (∃ k, v.2 k ∈ windows₂ i))
    (budget₁ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (addressing : Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K) := by
  have old := Round148.actual_hidden_two_kind_bound S default n B₁ B₂ W₁ W₂ pre p post det bounded valid coverage e H baseline coins slots split ao windows₁ windows₂ mapCarrier budget₁ budget₂ range₁ range₂
  have b := bad_bound S default pre p aa ap ka kp addressing
  have b' : mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) ≤ ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K) := by
    simpa only [mass,Round146.score,Round146.Core.score] using b
  exact old.trans (add_le_add (le_refl _) b')

#print axioms actual_hidden_bound
#print axioms actual_hidden_two_kind_bound
end AspisRR.Round149
