import ParentPieces
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem parent_loop0_loop0_return (iter : core.ops.range.Range Usize)
    (a b : Array U32 16#usize) (constants : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 iter a constants = ok b) : CanonArray b := by
  apply loop_return_invariant
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants p.1 p.2)
    (fun p => CanonArray p.2) CanonArray ?_ (iter, a) ha b h
  rintro ⟨iter, state⟩ hs r hr
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact hs
  | some index =>
    obtain ⟨m, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨c, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨s, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨v, hv, hr⟩ := bind_returns _ _ _ hr
    have cv := parent_pow5_return _ _ hv
    obtain ⟨state', hu, hr⟩ := bind_returns _ _ _ hr
    have cs := update_return_canonical _ _ hs _ _ cv hu
    have he := Result.ok_injective hr
    subst r
    exact cs

theorem parent_loop2_loop0_return (iter : core.ops.range.Range Usize)
    (a b : Array U32 16#usize) (constants : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 iter a constants = ok b) : CanonArray b := by
  apply loop_return_invariant
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body constants p.1 p.2)
    (fun p => CanonArray p.2) CanonArray ?_ (iter, a) ha b h
  rintro ⟨iter, state⟩ hs r hr
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact hs
  | some index =>
    obtain ⟨m, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨c, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨s, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨v, hv, hr⟩ := bind_returns _ _ _ hr
    have cv := parent_pow5_return _ _ hv
    obtain ⟨state', hu, hr⟩ := bind_returns _ _ _ hr
    have cs := update_return_canonical _ _ hs _ _ cv hu
    have he := Result.ok_injective hr
    subst r
    exact cs

theorem parent_loop0_return (iter : core.ops.range.Range Usize)
    (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0 iter a = ok b) : CanonArray b := by
  apply loop_return_invariant
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop0.body p.1 p.2)
    (fun p => CanonArray p.2) CanonArray ?_ (iter, a) ha b h
  rintro ⟨iter, state⟩ hs r hr
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact hs
  | some index =>
    obtain ⟨c, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨state', hl, hr⟩ := bind_returns _ _ _ hr
    have cs' := parent_loop0_loop0_return _ _ _ _ hs hl
    obtain ⟨state'', hl, hr⟩ := bind_returns _ _ _ hr
    have cs := parent_external_linear_lazy_return _ _ cs' hl
    have he := Result.ok_injective hr
    subst r
    exact cs

theorem parent_loop1_return (iter : core.ops.range.Range Usize)
    (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop1 iter a = ok b) : CanonArray b := by
  apply loop_return_invariant
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop1.body p.1 p.2)
    (fun p => CanonArray p.2) CanonArray ?_ (iter, a) ha b h
  rintro ⟨iter, state⟩ hs r hr
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact hs
  | some index =>
    obtain ⟨m, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨c, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨s, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨v, hv, hr⟩ := bind_returns _ _ _ hr
    have cv := parent_pow5_return _ _ hv
    obtain ⟨state', hu, hr⟩ := bind_returns _ _ _ hr
    have cs' := update_return_canonical _ _ hs _ _ cv hu
    obtain ⟨state'', hl, hr⟩ := bind_returns _ _ _ hr
    have cs := parent_internal_linear_lazy_return _ _ cs' hl
    have he := Result.ok_injective hr
    subst r
    exact cs

theorem parent_loop2_return (iter : core.ops.range.Range Usize)
    (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop2 iter a = ok b) : CanonArray b := by
  apply loop_return_invariant
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop2.body p.1 p.2)
    (fun p => CanonArray p.2) CanonArray ?_ (iter, a) ha b h
  rintro ⟨iter, state⟩ hs r hr
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact hs
  | some index =>
    obtain ⟨c, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨state', hl, hr⟩ := bind_returns _ _ _ hr
    have cs' := parent_loop2_loop0_return _ _ _ _ hs hl
    obtain ⟨state'', hl, hr⟩ := bind_returns _ _ _ hr
    have cs := parent_external_linear_lazy_return _ _ cs' hl
    have he := Result.ok_injective hr
    subst r
    exact cs

theorem parent_permute_return (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.permute_optimized_untraced a = ok b) : CanonArray b := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced at h
  simp only [lift, bind_ok] at h
  obtain ⟨a1, h1, h⟩ := bind_returns _ _ _ h
  have c1 := parent_external_linear_lazy_return _ _ ha h1
  obtain ⟨a2, h2, h⟩ := bind_returns _ _ _ h
  have c2 := parent_loop0_return _ _ _ c1 h2
  obtain ⟨a3, h3, h⟩ := bind_returns _ _ _ h
  have c3 := parent_loop1_return _ _ _ c2 h3
  exact parent_loop2_return _ _ _ c3 h

#print axioms parent_loop0_loop0_return
#print axioms parent_loop2_loop0_return
#print axioms parent_loop0_return
#print axioms parent_loop1_return
#print axioms parent_loop2_return
#print axioms parent_permute_return
end I1
