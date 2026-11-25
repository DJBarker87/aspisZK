import AspisPrivacyCertificate63_65a

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR AspisRR.Round147 AspisRR.Round150.StableSelection
open PTOP.Weighted55P PTOP.AspisPrivacyCertificate55bP PTOP.AspisPrivacyCertificate39P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] mean

/-- Restricted weighted Hit: cells remain full products, but agreement,
output blindness and hidden cover are required only on the good set.
All generic mathematical antecedents are named ADDED. -/
theorem fresh_hit_good65 {I A O R X C K L J : Type} [DecidableEq I]
    [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (G : X → ((j : J) → Alph j) → Prop)
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count_added : ∀ x, (Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable_added : ∀ x l, Stable (ext x l))
    (agree_added : ∀ x u, G x u → ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split_added : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao_output_added : ∀ x u v, G x u → G x v → g x u = g x v →
      Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v) →
      (run S (H x) (ti x u) (p (ci x u))).2 = (run S (H x) (ti x v) (p (ci x v))).2)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cover_added : ∀ x u, G x u → ∀ i,
      Round139.Hidden S det (run S (H x) (ti x u) (p (ci x u))).2
        (Round139.freshCache S (run S (H x) (ti x u) (p (ci x u))).1) i →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget_added : ∀ x u j, ((eval
      (Round139.programmed det (run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (nu : ∀ j, Alph j → ℚ) (nonneg_added : ∀ j a, 0 ≤ nu j a)
    (total_added : ∀ j, ∑ a, nu j a = 1)
    (pp : J → ℚ) (pp_nonneg_added : ∀ j, 0 ≤ pp j) (atom_added : ∀ j a, nu j a ≤ pp j)
    (d : ℚ) (d_nonneg_added : 0 ≤ d)
    (inventory_added : ∀ x u, (∑ j ∈ ext x (g x u) u, (W j : ℚ) * pp j) ≤ d) :
    mean (fun x => ∑ u, (if G x u ∧ Hit S det (H x)
      (run S (H x) (ti x u) (p (ci x u)))
      (post x (run S (H x) (ti x u) (p (ci x u))).2) then pw nu u else 0)) ≤ (P : ℚ) * d := by
  refine (Round149.mean_mono _ (fun _ : X => (P : ℚ) * d) ?_).trans (le_of_eq (mean_const _))
  intro x
  let r := fun u => run S (H x) (ti x u) (p (ci x u))
  let obs := fun u => (r u).2
  let log := fun pi => (eval (Round139.programmed det pi (H x)) (post x pi)).1.map Prod.fst
  let act := fun u => ext x (g x u) u
  have blind : ∀ u v, g x u = g x v → Cell (ext x (g x u)) u v →
      G x u → G x v → obs u = obs v := by
    intro u v hg hc hu hv
    exact ao_output_added x u v hu hv hg (split_added x u v (by
      simpa only [agree_added x u hu] using hc.2))
  have b := selected_windows_w55 (g x) P (count_added x) act (ext x) (stable_added x)
    (fun _ => rfl) (G x) obs blind log windows W
    (by intro u j; simpa only [log,obs,r,List.flatMap_map,Function.comp_def] using budget_added x u j)
    nu nonneg_added total_added pp pp_nonneg_added atom_added d d_nonneg_added (inventory_added x)
  refine le_trans (Finset.sum_le_sum (fun u _ => ?_)) b
  by_cases hit : G x u ∧ Hit S det (H x) (r u) (post x (r u).2)
  · obtain ⟨i,a,hi,hh⟩ := (Round141.touched_log _ _ _).mp hit.2
    obtain ⟨j,hj,hm⟩ := cover_added x u hit.1 i hh
    have he : G x u ∧ ∃ j ∈ act u, u j ∈ (log (obs u)).flatMap (windows j) := by
      refine ⟨hit.1,j,?_,List.mem_flatMap.mpr ⟨i,?_,hm⟩⟩
      · simpa only [act,agree_added x u hit.1] using hj
      · exact List.mem_map.mpr ⟨(i,a),hi,rfl⟩
    rw [if_pos hit,if_pos he]
  · rw [if_neg hit]
    split_ifs
    · exact pw_nonneg nu nonneg_added u
    · exact le_rfl

#print axioms fresh_hit_good65
end PTOP.AspisPrivacyCertificate62
