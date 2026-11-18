import AspisRR151Cells
import AspisRR150PathTwo

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R : Type} [DecidableEq I]

/-- Round150's observations, with physical selection allowed to depend on
cell rest as well as class. Consumption is evaluated on this actual run. -/
def AddressOnly {X T C K L : Type}
    (coins : X → T → Set C) (slots : X → T → Set Nat)
    (ci : X → T → C → K) (ti : X → T → Nat → A)
    (g : X → T → L) (S : I → Prop) (H : X → I → A)
    (p : (C → K) → Round146.Code I A O) : Prop :=
  (∀ x u v, g x u = g x v →
    Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v) →
    ¬Round146.Alias S (H x) (ti x u) (p (ci x u)) →
    ¬Round146.Alias S (H x) (ti x v) (p (ci x v)) →
    let r := run S (H x) (ti x u) (p (ci x u))
    let s := run S (H x) (ti x v) (p (ci x v))
    r.2 = s.2 ∧ Round150.pathShape S (H x) (ti x u) (p (ci x u)) =
      Round150.pathShape S (H x) (ti x v) (p (ci x v)) ∧
    r.1.map (fun a => decide (S a.1)) = s.1.map (fun a => decide (S a.1)) ∧
    (∀ j, j ∉ slots x u → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd)) ∧
  (∀ x u j, j ∈ slots x u →
    ((trace S (H x) (ti x u) (p (ci x u)) (fun _ => none) 0)[j]?).map Prod.snd = some true)

theorem within_addressOnly {X T C K L : Type}
    (coins : X → L → Set C) (slots : X → L → Set Nat)
    (ci : X → T → C → K) (ti : X → T → Nat → A)
    (g : X → T → L) (S : I → Prop) (H : X → I → A)
    (p : (C → K) → Round146.Code I A O)
    (ao : Round150.AddressOnlyWithin coins slots ci ti g S H p) :
    AddressOnly (fun x u => coins x (g x u)) (fun x u => slots x (g x u)) ci ti g S H p := ao

/-- General dependent-coordinate fresh MODEL theorem. The coordinate cost
budget below is arithmetic over the actual selected inventory, not a Hit
estimate. Stable extension cells, their weights and their window estimates
are discharged by selected_windows. -/
theorem fresh_hit_bound {X C K L J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count : ∀ x, (Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, Stable (ext x l)) (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnly coins slots ci ti g S H p)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (mapCarrier : ∀ x u i,
      Round139.Hidden S det (run S (H x) (ti x u) (p (ci x u))).2
        (Round139.freshCache S (run S (H x) (ti x u) (p (ci x u))).1) i →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval
      (Round139.programmed det (run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun x => mean (fun u =>
      if ¬Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        Hit S det (H x) (run S (H x) (ti x u) (p (ci x u)))
          (post x (run S (H x) (ti x u) (p (ci x u))).2) then (1:ℚ) else 0)) ≤ (P:ℚ)*d := by
  refine (Round149.mean_mono _ (fun _ : X => (P:ℚ)*d) ?_).trans (le_of_eq (mean_const _))
  intro x
  let r := fun u => run S (H x) (ti x u) (p (ci x u))
  let safe := fun u => ¬Round146.Alias S (H x) (ti x u) (p (ci x u))
  let obs := fun u => (r u).2
  let log := fun pi => (eval (Round139.programmed det pi (H x)) (post x pi)).1.map Prod.fst
  have blind : ∀ u v, g x u = g x v → Cell (ext x (g x u)) u v →
      safe u → safe v → obs u = obs v := by
    intro u v hg hc hu hv
    exact (ao.1 x u v hg (split x u v (by simpa only [agree] using hc.2)) hu hv).1
  have b := selected_windows (g x) P (count x) (actual x) (ext x) (stable x) (agree x)
    safe obs blind log windows W
    (by intro u j; simpa only [log,obs,r,List.flatMap_map,Function.comp_def] using budget x u j)
    range d nonneg (inventory x)
  refine (Round149.mean_mono _ _ ?_).trans b
  intro u
  by_cases hit : safe u ∧ Hit S det (H x) (r u) (post x (r u).2)
  · obtain ⟨i,a,hi,hh⟩ := (Round141.touched_log _ _ _).mp hit.2
    obtain ⟨j,hj,hm⟩ := mapCarrier x u i hh
    have he : safe u ∧ ∃ j ∈ actual x u, u j ∈ (log (obs u)).flatMap (windows j) := by
      refine ⟨hit.1,j,hj,List.mem_flatMap.mpr ⟨i,?_,hm⟩⟩
      exact List.mem_map.mpr ⟨(i,a),hi,rfl⟩
    simpa only [r,safe,hit,he,ite_true] using (le_refl (1:ℚ))
  · have hz : (if ¬Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        Hit S det (H x) (run S (H x) (ti x u) (p (ci x u)))
          (post x (run S (H x) (ti x u) (p (ci x u))).2) then (1:ℚ) else 0) = 0 := if_neg hit
    rw [hz]; split_ifs <;> norm_num

#print axioms within_addressOnly
#print axioms fresh_hit_bound
end AspisRR.Round151
