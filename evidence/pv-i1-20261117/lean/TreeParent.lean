import ParentSlices
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem merkle_node_return (left right out : Array M31 8#usize)
    (hl : CanonDigest left) (hr : CanonDigest right)
    (h : aspis_statement.poseidon2.merkle_node_compress_v3 left right = ok out) :
    CanonDigest out := by
  unfold aspis_statement.poseidon2.merkle_node_compress_v3 at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨s, back⟩, hs, h⟩ := bind_returns _ _ _ h
  have hz : CanonArray (Array.repeat 16#usize aspis_core.field.M31.ZERO) :=
    array_repeat_canonical _ _ (by simp [CanonM, aspis_core.field.M31.ZERO])
  have hb := index_mut_to_preserves _ _ _ _ hz hs
  obtain ⟨s2, hc, h⟩ := bind_returns _ _ _ h
  have c2 := copy_slice_preserves _ left.to_slice _ (by simpa [Array.to_slice, CanonDigest] using hl) hc
  have ca := hb s2 c2
  obtain ⟨⟨s3, back1⟩, hs3, h⟩ := bind_returns _ _ _ h
  have hb1 := index_mut_from_preserves _ _ _ _ ca hs3
  obtain ⟨s5, hc5, h⟩ := bind_returns _ _ _ h
  have c5 := copy_slice_preserves _ right.to_slice _ (by simpa [Array.to_slice, CanonDigest] using hr) hc5
  have ca1 := hb1 s5 c5
  obtain ⟨m, hm, h⟩ := bind_returns _ _ _ h
  have cm := array_index_preserves CanonM _ ca1 _ _ hm
  obtain ⟨m1, hm1, h⟩ := bind_returns _ _ _ h
  have ct : CanonM aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    simp [CanonM, aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
  have cm1 := field_add_canonical _ _ _ cm ct hm1
  obtain ⟨a3, ha3, h⟩ := bind_returns _ _ _ h
  have ca3 := update_return_canonical _ _ ca1 _ _ cm1 ha3
  obtain ⟨a4, ha4, h⟩ := bind_returns _ _ _ h
  have ca4 := parent_permute_return _ _ ca3 ha4
  obtain ⟨x0, hx0, h⟩ := bind_returns _ _ _ h
  have cx0 := array_index_preserves CanonM _ ca4 _ _ hx0
  obtain ⟨x1, hx1, h⟩ := bind_returns _ _ _ h
  have cx1 := array_index_preserves CanonM _ ca4 _ _ hx1
  obtain ⟨x2, hx2, h⟩ := bind_returns _ _ _ h
  have cx2 := array_index_preserves CanonM _ ca4 _ _ hx2
  obtain ⟨x3, hx3, h⟩ := bind_returns _ _ _ h
  have cx3 := array_index_preserves CanonM _ ca4 _ _ hx3
  obtain ⟨x4, hx4, h⟩ := bind_returns _ _ _ h
  have cx4 := array_index_preserves CanonM _ ca4 _ _ hx4
  obtain ⟨x5, hx5, h⟩ := bind_returns _ _ _ h
  have cx5 := array_index_preserves CanonM _ ca4 _ _ hx5
  obtain ⟨x6, hx6, h⟩ := bind_returns _ _ _ h
  have cx6 := array_index_preserves CanonM _ ca4 _ _ hx6
  obtain ⟨x7, hx7, h⟩ := bind_returns _ _ _ h
  have cx7 := array_index_preserves CanonM _ ca4 _ _ hx7
  have he := Result.ok_injective h
  rw [← he]
  intro x hx
  simp only [Array.make_val, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with hx0 | hx1 | hx2 | hx3 | hx4 | hx5 | hx6 | hx7 <;> subst x <;> assumption

theorem tree_parent_closure : TreeParentClosure := by
  intro left right out hl hr h
  exact merkle_node_return left right out hl hr h

theorem empty_roots_closure : EmptyRootsClosure :=
  empty_roots_of_parent tree_parent_closure

#print axioms merkle_node_return
#print axioms tree_parent_closure
#print axioms empty_roots_closure
end I1
