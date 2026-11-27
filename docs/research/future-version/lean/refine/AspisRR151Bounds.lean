import AspisRR151Path
import AspisRR151Inventory
import AspisRR149Addressing

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]

/-- Reindex every test while retaining the caller's coordinate equality instances. -/
theorem placement_law (n : Nat)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n)
    (f : Round149.Space I A C K n → ℚ) :
    mean (fun x => mean (fun u => f (e (x,u)))) =
      mean (fun c => mean (fun H => mean (fun u => f (c,H,u)))) := by
  rw [← mean_prod,mean_equiv e f]
  exact (mean_prod (fun c q => f (c,q))).trans
    (mean_congr (fun c => mean_prod (fun H u => f (c,H,u))))

/-- Expanded structural premises of the selected-coordinate theorem.
This definition contains no probability inequality. The product equivalence
and baseline equality are separate arguments of the actual-game theorem. -/
def PathCertificate (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat) : Prop :=
  (∀ c, Round146.Bounded n (p c)) ∧
  (∀ c, Round146.Valid (p c) (fun _ => False)) ∧
  (∀ c h, Coverage S det (p c) h) ∧
  (∀ x u, (e (x,u)).2.1 = H x) ∧
  (∀ x, (Round150.classes (g x)).card ≤ P) ∧
  (∀ x l, Stable (ext x l)) ∧
  (∀ x u, ext x (g x u) u = actual x u) ∧
  (∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
    Round141.SameRest (coins x u) (slots x u) (e (x,u)).1 (e (x,v)).1
      (Round141.extend default (e (x,u)).2.2) (Round141.extend default (e (x,v)).2.2)) ∧
  AddressOnly coins slots (fun x u => (e (x,u)).1)
    (fun x u => Round141.extend default (e (x,u)).2.2) g S H p ∧
  (∀ x u i, Round139.Hidden S det
    (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
    (Round139.freshCache S (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).1) i →
      ∃ j ∈ actual x u, u j ∈ windows j i) ∧
  (∀ x u j, ((eval (Round139.programmed det
    (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 (H x))
    (post (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
      (eval (H x) pre).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j) ∧
  (∀ j, W j < Fintype.card (Alph j))

/-- Actual-game MODEL theorem. Exactly one unchanged Bad union is added,
on the original uniform coins/baseline/tape sample space. -/
theorem actual_hidden_bound
    (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows W)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*d + Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  obtain ⟨bounded,valid,coverage,baseline,count,stable,agree,split,ao,mapCarrier,budget,range⟩ := cert
  have transfer := Round149.mean_mono _ _ (fun c =>
    Round148.actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
  simp only [Round150.mean_add] at transfer
  have hit := fresh_hit_bound g P count actual ext stable agree coins slots
    (fun x u => (e (x,u)).1) (fun x u => Round141.extend default (e (x,u)).2.2)
    split S H p ao det (fun x pi => post pi (eval (H x) pre).2)
    windows W mapCarrier budget range d nonneg inventory
  let f := fun q : Round149.Space I A C K n =>
    if ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
      Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
        (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
      then (1:ℚ) else 0
  have law := placement_law n e f
  have hb : mean (fun x => mean (fun u => f (e (x,u)))) ≤ (P:ℚ)*d := by
    simpa only [f,baseline] using hit
  rw [law] at hb
  exact transfer.trans (add_le_add hb (le_refl _))

/-- B₁ and B₂ bound only the actual inventory. They may be chosen as
maximumInventory over (rest,sample); no cap on an extension off its class. -/
theorem actual_hidden_two_kind_bound
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  exact actual_hidden_bound S default n P pre p post det e H g actual ext coins slots windows
    (widths W₁ W₂) cert _
    (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast range₁.le)))
      (div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast range₂.le))))
    (fun x u => inventory_two (actual x u) B₁ B₂ W₁ W₂ (cap₁ x u) (cap₂ x u) range₁ range₂)

/-- Every term explicit, with P on Hit only and one Alias-or-PreAny union.
The addressing certificate is evaluated on exactly the same original law. -/
theorem composed_hidden_two_kind_bound
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K := by
  have old := actual_hidden_two_kind_bound S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext coins slots windows cert cap₁ cap₂ range₁ range₂
  have bad := Round149.bad_bound S default pre p aa ap ka kp addressing
  have result := old.trans (add_le_add (le_refl _) bad)
  convert result using 1 <;> ring

/-- The budget constants are defined to be the largest ACTUAL inventories.
This is the same actual-game bound with no extension-size premise. -/
theorem actual_hidden_maximum_bound
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    let B₁ := maximumInventory (fun z : X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) => actual z.1 z.2) true
    let B₂ := maximumInventory (fun z : X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) => actual z.1 z.2) false
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  dsimp only
  exact actual_hidden_two_kind_bound S default n P _ _ W₁ W₂ pre p post det e H g actual ext
    coins slots windows cert
    (fun x u => (actual_le_maximum (fun z => actual z.1 z.2) (x,u)).1)
    (fun x u => (actual_le_maximum (fun z => actual z.1 z.2) (x,u)).2) range₁ range₂

#print axioms placement_law
#print axioms actual_hidden_bound
#print axioms actual_hidden_two_kind_bound
#print axioms composed_hidden_two_kind_bound
#print axioms actual_hidden_maximum_bound
end AspisRR.Round151
