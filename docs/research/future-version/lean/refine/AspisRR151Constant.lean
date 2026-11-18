import AspisRR151Bounds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable

/-- Exact reindexing of the round148/149 two-block product. -/
def blockEquiv {A K J₁ J₂ : Type} :
    ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) ≃ ((J₁ → A) × (J₂ → K)) where
  toFun v := (fun j => v (.inl j),fun j => v (.inr j))
  invFun v j := match j with | .inl j => v.1 j | .inr j => v.2 j
  left_inv v := by funext j; cases j <;> rfl
  right_inv v := rfl

def kindWindows {A K J₁ J₂ I : Type} (wa : I → List A) (wk : I → List K)
    (j : J₁ ⊕ J₂) : I → List (Alphabet A K J₁ J₂ j) :=
  match j with | .inl _ => wa | .inr _ => wk

theorem block_window_map {A K J₁ J₂ I : Type}
    (v : (j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) (wa : I → List A) (wk : I → List K) (i : I)
    (h : (∃ j, (blockEquiv v).1 j ∈ wa i) ∨ (∃ j, (blockEquiv v).2 j ∈ wk i)) :
    ∃ j, v j ∈ kindWindows wa wk j i := by
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ⟨.inl j,hj⟩
  · exact ⟨.inr j,hj⟩

/-- Constant selection, arbitrary dependent alphabets: this is P=1 before
choosing a one-block or two-block presentation. The only observations and
consumption assumptions are exactly round148's off-Alias predicate. -/
theorem constant_certificate {I A O R Z C K X J : Type} [DecidableEq I]
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c h, Coverage S det (p c) h)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (baseline : ∀ x u, (e (x,u)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x u v, Round141.SameRest coins slots (e (x,u)).1 (e (x,v)).1
      (Round141.extend default (e (x,u)).2.2) (Round141.extend default (e (x,v)).2.2))
    (ao : ∀ x, Round148.AddressOnlyOffAlias coins slots S (H x) p)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (mapCarrier : ∀ x u i, Round139.Hidden S det
      (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
      (Round139.freshCache S (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).1) i →
      ∃ j, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval (Round139.programmed det
      (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 (H x))
      (post (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
        (eval (H x) pre).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j)) :
    PathCertificate S default n 1 pre p post det e H (fun _ _ => ())
      (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
      (fun _ _ => coins) (fun _ _ => slots) windows W := by
  refine ⟨bounded,valid,coverage,baseline,?_,?_,?_,?_,?_,?_,budget,range⟩
  · intro x; exact (Finset.card_le_univ _).trans (by decide)
  · intro x l u j hj a; rfl
  · intros; rfl
  · intro x u v _; exact split x u v
  · exact within_addressOnly (fun _ _ => coins) (fun _ _ => slots)
      (fun x u => (e (x,u)).1) (fun x u => Round141.extend default (e (x,u)).2.2)
      (fun _ _ => ()) S H p (Round150.offAlias_within coins slots _ _ S H p ao)
  · intro x u i hi
    obtain ⟨j,hj⟩ := mapCarrier x u i hi
    exact ⟨j,Finset.mem_univ _,hj⟩

#print axioms blockEquiv
#print axioms block_window_map
#print axioms constant_certificate
end AspisRR.Round151
