import AspisRR153Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]


/-- The producer's label-window instance with literal honest answers. The
selection attachment is structural and includes every unshown eligible answer.
The original address first-touch cover remains explicit inside cert. -/
theorem composed_label_window_bound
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
    (candidates : I → List A) (publication : Option O → Nat → List A)
    (candidateWindows : ∀ (j : J₁) i, windows (.inl j) i = candidates i)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (ownership : ∀ x u k label,
      label ∈ (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).1.map Prod.snd →
      label ∉ publication (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 k →
      ∃ j : J₁, Sum.inl j ∈ actual x u ∧ u (.inl j) = label)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HonestLabelWindow candidates publication) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K := by
  apply composed_event_two_kind_bound S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext coins slots
    windows (HonestLabelWindow candidates publication) cert _ cap₁ cap₂ range₁ range₂ aa ap ka kp addressing
  intro x u event
  obtain ⟨k,i,a,label,read,owned,unseen,window⟩ := event
  obtain ⟨j,hj,eq⟩ := ownership x u k label owned unseen
  refine ⟨i,a,List.mem_of_getElem? read,.inl j,hj,?_⟩
  rw [candidateWindows j i,eq]
  exact window

#print axioms composed_label_window_bound
end AspisRR.Round153
