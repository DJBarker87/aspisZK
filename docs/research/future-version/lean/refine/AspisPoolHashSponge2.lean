import AspisPoolHashAbsorb2

/-! Conditional on an unadopted proposition. Projection supplies chunk
contents and progress; restricted totality supplies successful opaque calls. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open AspisContracts.CoreSliceIteratorModel

 def SpongeInv2 (view : FieldView2)
    (s : core.slice.iter.Chunks aspis_core.field.M31 × State) : Prop :=
  (view s.1).2 = 8 ∧ (view s.1).1.length < 2147483647 ∧
  (∀ x ∈ (view s.1).1, Canon x) ∧ CanonicalWords11 s.2

 theorem sponge_loop (view : FieldView2) (projection : FieldProjection2 view)
    (totality : FieldTotal8_2 view)
    (iter : core.slice.iter.Chunks aspis_core.field.M31) (state : State)
    (hi : SpongeInv2 view (iter,state)) :
    aspis_statement.poseidon2.hash_fields_loop0 iter state ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.hash_fields_loop0
  apply loop.spec_decr_nat (fun s => (view s.1).1.length) (SpongeInv2 view) CanonicalWords11
  · rintro ⟨it,st⟩ ⟨hsize,hlen,hwords,hstate⟩
    dsimp only at hsize hlen hwords hstate
    -- Only this line needs next totality.
    obtain ⟨answer,next,he⟩ := totality.2 it hsize hlen hwords
    -- Only projection is used for contents, canonicality and termination.
    obtain ⟨hdrop,hsizeNext,hanswer⟩ := projection.2 it answer next (by omega) he
    unfold aspis_statement.poseidon2.hash_fields_loop0.body
    dsimp only
    rw [he,bind_ok]
    cases answer with
    | none =>
      step*
    | some chunk =>
      obtain ⟨hne,hchunk⟩ := hanswer
      have chunkLen : chunk.val.length ≤ 8 := by rw [hchunk,hsize]; simp
      have chunkCanon : ∀ x ∈ chunk.val, Canon x := by
        intro x hx
        rw [hchunk] at hx
        exact hwords x (List.mem_of_mem_take hx)
      have nextSize : (view next).2 = 8 := hsizeNext.trans hsize
      have nextLen : (view next).1.length < 2147483647 := by rw [hdrop]; simp; omega
      have nextCanon : ∀ x ∈ (view next).1, Canon x := by
        intro x hx
        rw [hdrop] at hx
        exact hwords x (List.mem_of_mem_drop hx)
      have decreases : (view next).1.length < (view it).1.length := by
        rw [hdrop,hsize,List.length_drop]
        have pos : 0 < (view it).1.length := List.length_pos_iff.mpr hne
        omega
      simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
      apply spec_bind (absorb_loop _ st ⟨chunkLen,rfl,by scalar_tac,chunkCanon,hstate⟩)
      intro absorbed ha
      apply spec_bind (permutation_spec absorbed ha)
      intro out ho
      simp only [spec_ok]
      exact ⟨⟨nextSize,nextLen,nextCanon,ho⟩,decreases⟩
  · exact hi

#print axioms sponge_loop
end AspisRefine.PoolHash2
end
