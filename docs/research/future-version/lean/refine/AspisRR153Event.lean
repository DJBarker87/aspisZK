import AspisRR151Bounds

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


/-- Complete fresh-cache view, including retained prefix and suffix result. -/
def freshView (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) : Round146.CompleteView I A R O Z :=
  let r := run S H u p
  (eval H pre,r,eval (complete (Round139.freshCache S r.1) H) (post r.2 (eval H pre).2))

private theorem fresh_D (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Round146.Core.Code I A O) (own D F : Table I A) (j : Nat) :
    Round146.Core.fresh S H D u p own j = Round146.Core.fresh S H F u p own j := by
  induction p generalizing own j with
  | done o => rfl
  | ask m i k ih =>
    cases m with
    | renew =>
      simpa only [Round146.Core.fresh,Round146.Core.run,Bool.false_eq_true,ite_false] using
        congrArg (fun r : View I A (Option O) => ((i,if S i then H i else u j)::r.1,r.2))
          (ih _ (put own i (if S i then H i else u j)) (j+1))
    | cache =>
      cases hc : own i with
      | none => simp [Round146.Core.fresh,Round146.Core.run,hc]
      | some a =>
        simpa only [Round146.Core.fresh,Round146.Core.run,hc] using
          congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2)) (ih a own (j+1))

/-- Off the original union, the retained-cache experiment is this full view. -/
theorem off_bad_view (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (safe : ¬Round146.Bad S H u pre p) :
    Round146.cachedGame S H u pre p post = freshView S H u pre p post := by
  have eq := Round146.Core.off_bad S H u pre (Round146.emptyCode p) post safe
  change Round146.cachedGame S H u pre p post = Round146.freshGame S H u pre p post at eq
  rw [eq]
  have fd := fresh_D S H u (Round146.emptyCode p) (fun _ => none)
    (Round139.cache (eval H pre).1) (fun _ => none) 0
  have oracle := prefix_oracle S H u pre p (fun h => safe (Or.inr h))
  simp only [Round146.freshGame,Round146.Core.freshGame,fd]
  change (eval H pre,run S H u p,eval
    (fun i => if Round139.cache (eval H pre).1 i = none then
      complete (Round139.freshCache S (run S H u p).1) H i
      else (Round139.cache (eval H pre).1 i).getD (H i))
    (post (run S H u p).2 (eval H pre).2)) = _
  rw [oracle]
  rfl

/-- Corrected event-generic bound. The original first-touch cover is retained;
the extra event cover is evaluated on the full fresh-cache view. No mass
inequality is a premise. A first touch and the event use one selected-window
union, hence one P and one unchanged Bad term. -/
theorem actual_event_bound
    (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows W)
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*d + Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  obtain ⟨bounded,valid,coverage,baseline,count,stable,agree,split,ao,mapCarrier,budget,range⟩ := cert
  let test := fun q : Round149.Space I A C K n =>
    let r := run S q.2.1 (Round141.extend default q.2.2) (p q.1)
    let log := (eval (Round139.programmed det r.2 q.2.1) (post r.2 (eval q.2.1 pre).2)).1
    ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
      ∃ i a, (i,a) ∈ log ∧ ∃ j ∈ actual (e.symm q).1 (e.symm q).2,
        (e.symm q).2 j ∈ windows j i
  have point (q : Round149.Space I A C K n) :
      Round146.score E (Round146.cachedGame S q.2.1 (Round141.extend default q.2.2) pre (p q.1) post) ≤
        (if test q then (1:ℚ) else 0) +
          Round146.score (fun _ : Unit => Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) () := by
    by_cases bad : Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)
    · unfold Round146.score Round146.Core.score; split_ifs <;> norm_num
    have na : ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) := fun h => bad (Or.inl h)
    have incl : E (Round146.cachedGame S q.2.1 (Round141.extend default q.2.2) pre (p q.1) post) → test q := by
      intro he
      rw [off_bad_view S q.2.1 _ pre (p q.1) post bad] at he
      have first := first_touch_hit_alias S q.2.1 det (p q.1) (coverage q.1 q.2.1)
        (Round141.extend default q.2.2)
        (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
      have base : H (e.symm q).1 = q.2.1 := by
        have b := baseline (e.symm q).1 (e.symm q).2
        simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using b.symm
      rcases first with same | hit | ha
      · obtain ⟨i,a,hi,j,hj,hm⟩ := eventCover (e.symm q).1 (e.symm q).2 (by
          simpa only [Prod.mk.eta,Equiv.apply_symm_apply,base] using he)
        refine ⟨na,i,a,?_,j,hj,hm⟩
        simpa only [Prod.mk.eta,Equiv.apply_symm_apply,base,freshView,same] using hi
      · obtain ⟨i,a,hi,hh⟩ := (Round141.touched_log _ _ _).mp hit
        obtain ⟨j,hj,hm⟩ := mapCarrier (e.symm q).1 (e.symm q).2 i (by
          simpa only [Prod.mk.eta,Equiv.apply_symm_apply,base] using hh)
        exact ⟨na,i,a,hi,j,hj,hm⟩
      · exact False.elim (na ha)
    unfold Round146.score Round146.Core.score
    simp only [bad,ite_false,add_zero]
    by_cases he : E (Round146.cachedGame S q.2.1 (Round141.extend default q.2.2) pre (p q.1) post)
    · rw [if_pos he,if_pos (incl he)]
    · rw [if_neg he]; split_ifs <;> norm_num
  have one (c : C → K) :
      mean (fun h : I → A => Round146.score E (Round146.actual h pre (p c) post)) ≤
      mean (fun h : I → A => mean (fun u : Fin n → A =>
        (if test (c,h,u) then (1:ℚ) else 0) +
          Round146.score (fun _ : Unit => Round146.Bad S h (Round141.extend default u) pre (p c)) ())) := by
    rw [Round146.retained_sampling S default n pre (p c) post (bounded c) (valid c)]
    exact Round149.mean_mono _ _ (fun h => Round149.mean_mono _ _ (fun u => point (c,h,u)))
  have transfer := Round149.mean_mono _ _ one
  simp only [Round150.mean_add] at transfer
  have bound : mean (fun x => mean (fun u => if test (e (x,u)) then (1:ℚ) else 0)) ≤ (P:ℚ)*d := by
    refine (Round149.mean_mono _ (fun _ : X => (P:ℚ)*d) ?_).trans (le_of_eq (mean_const _))
    intro x
    let r := fun u => run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)
    have b := selected_windows (g x) P (count x) (actual x) (ext x) (stable x) (agree x)
      (fun u => ¬Round146.Alias S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1))
      (fun u => (r u).2)
      (by
        intro u v hg hc hu hv
        exact (ao.1 x u v hg (split x u v (by simpa only [agree] using hc.2)) hu hv).1)
      (fun pi => (eval (Round139.programmed det pi (H x)) (post pi (eval (H x) pre).2)).1.map Prod.fst)
      windows W (by
        intro u j; simpa only [r,List.flatMap_map,Function.comp_def] using budget x u j)
      range d nonneg (inventory x)
    convert b using 1
    apply mean_congr; intro u
    simp only [test,Equiv.symm_apply_apply,baseline]
    congr 1
    apply propext
    constructor
    · rintro ⟨safe,i,a,hi,j,hj,hm⟩
      exact ⟨safe,j,hj,List.mem_flatMap.mpr ⟨i,List.mem_map.mpr ⟨(i,a),hi,rfl⟩,hm⟩⟩
    · rintro ⟨safe,j,hj,hm⟩
      obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨ia,hia,eq⟩ := List.mem_map.mp hi
      rcases ia with ⟨b,a⟩
      change b = i at eq
      subst i
      exact ⟨safe,b,a,hia,j,hj,hm⟩
  rw [Round151.placement_law n e (fun q => if test q then (1:ℚ) else 0)] at bound
  exact transfer.trans (add_le_add bound (le_refl _))

/-- B₁ and B₂ bound only the actual inventory. They may be chosen as
maximumInventory over (rest,sample); no cap on an extension off its class. -/
theorem actual_event_two_kind_bound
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
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1)) := by
  exact actual_event_bound S default n P pre p post det e H g actual ext coins slots windows
    (widths W₁ W₂) E cert eventCover _
    (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast range₁.le)))
      (div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast range₂.le))))
    (fun x u => inventory_two (actual x u) B₁ B₂ W₁ W₂ (cap₁ x u) (cap₂ x u) range₁ range₂)

/-- Every term explicit, with P on Hit only and one Alias-or-PreAny union.
The addressing certificate is evaluated on exactly the same original law. -/
theorem composed_event_two_kind_bound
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
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K := by
  have old := actual_event_two_kind_bound S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext coins slots windows E cert eventCover cap₁ cap₂ range₁ range₂
  have bad := Round149.bad_bound S default pre p aa ap ka kp addressing
  have result := old.trans (add_le_add (le_refl _) bad)
  convert result using 1 <;> ring


#print axioms off_bad_view
#print axioms actual_event_bound
#print axioms actual_event_two_kind_bound
#print axioms composed_event_two_kind_bound
end AspisRR.Round153
