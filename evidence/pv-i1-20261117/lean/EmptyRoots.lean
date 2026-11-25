import RoundCases
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def TreeParentClosure : Prop :=
  ∀ left right out, CanonDigest left → CanonDigest right →
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right = ok out → CanonDigest out

def EmptyRootsClosure : Prop :=
  ∀ roots, pair_empty_roots = ok roots → ∀ d ∈ roots.val, CanonDigest d

theorem array_index_preserves {α : Type} {n : Usize} (P : α → Prop)
    (a : Array α n) (ha : ∀ x ∈ a.val, P x) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) : P x := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by simpa only [Array.getElem?_Usize_eq] using he
    have hm : y ∈ a.val := by grind
    have hy := ha y hm
    have heq := Result.ok_injective h
    rwa [← heq]

theorem array_repeat_preserves {α : Type} (P : α → Prop) (n : Usize) (x : α) (hx : P x) :
    ∀ y ∈ (Array.repeat n x).val, P y := by
  intro y hy
  simp only [Array.repeat_val] at hy
  have he := List.eq_of_mem_replicate hy
  rwa [he]

/-- Symbolic recurrence transport only. The source parent closure remains explicit. -/
theorem empty_roots_of_parent (parent : TreeParentClosure) : EmptyRootsClosure := by
  have hloop : ∀ iter roots, (∀ d ∈ roots.val, CanonDigest d) →
      Returns (fun out => ∀ d ∈ out.val, CanonDigest d) (pair_empty_roots_loop iter roots) := by
    intro iter roots hroots
    apply loop_return_invariant
      (fun p => pair_empty_roots_loop.body p.1 p.2)
      (fun p => ∀ d ∈ p.2.val, CanonDigest d)
      (fun out => ∀ d ∈ out.val, CanonDigest d) ?_ (iter, roots) hroots
    rintro ⟨iter, roots⟩ hroots r hr
    unfold pair_empty_roots_loop.body at hr
    obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
    cases o with
    | none =>
      have he := Result.ok_injective hr
      subst r
      exact hroots
    | some level =>
      obtain ⟨a, ha, hr⟩ := bind_returns _ _ _ hr
      have hca := array_index_preserves CanonDigest roots hroots level a ha
      obtain ⟨a1, hp, hr⟩ := bind_returns _ _ _ hr
      have hpa := parent a a a1 hca hca hp
      simp only [lift, bind_ok] at hr
      obtain ⟨out, hu, hr⟩ := bind_returns _ _ _ hr
      have hout := array_update_preserves CanonDigest roots hroots _ a1 hpa out hu
      have he := Result.ok_injective hr
      subst r
      exact hout
  intro roots h
  unfold pair_empty_roots at h
  obtain ⟨a, hp, h⟩ := bind_returns _ _ _ h
  have hz : CanonDigest (Array.repeat 8#usize aspis_core.field.M31.ZERO) := by
    intro x hx
    simp only [Array.repeat_val] at hx
    have he : x = aspis_core.field.M31.ZERO := List.eq_of_mem_replicate hx
    rw [he]
    simp [CanonM, aspis_core.field.M31.ZERO]
  have hpa := parent _ _ a hz hz hp
  obtain ⟨seed, hu, h⟩ := bind_returns _ _ _ h
  have hseed := array_update_preserves CanonDigest _
    (array_repeat_preserves CanonDigest _ _ hz) _ a hpa seed hu
  exact hloop _ seed hseed roots h

#print axioms array_index_preserves
#print axioms empty_roots_of_parent
end I1
