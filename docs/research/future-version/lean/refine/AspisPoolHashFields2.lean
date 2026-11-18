import AspisPoolHashSponge2

/-! Hash success conditional on an unadopted proposition, in both its full
round-12 form and its weaker RATE=8 form. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open AspisContracts.CoreSliceIteratorModel

 theorem canon_set {N : Usize} (xs : Array U32 N) (i : Usize) (x : U32)
    (hc : CanonicalWords11 xs) (hx : Canon x) : CanonicalWords11 (xs.set i x) := by
  intro y hy
  simp only [Array.set_val_eq] at hy
  rcases List.mem_or_eq_of_mem_set hy with hm | rfl
  · exact hc y hm
  · exact hx

 theorem hash_fields_spec (row : poolChunks8_2)
    (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31)
    (hd : Canon domain) (hl : input.val.length < 2147483647)
    (hc : ∀ x ∈ input.val, Canon x) :
    aspis_statement.poseidon2.hash_fields domain input ⦃ CanonicalWords11 ⦄ := by
  obtain ⟨view,projection,totality⟩ := row
  have zero : CanonicalWords11 (Array.repeat 16#usize aspis_core.field.M31.ZERO) := by
    intro x hx
    have he : x = 0#u32 := by simpa [Array.repeat,aspis_core.field.M31.ZERO] using hx
    subst x
    decide
  have chunksSpec (hn : input.val ≠ []) :
      core.slice.Slice.chunks input 8#usize ⦃ fun it => view it = (input.val,8) ⦄ := by
    obtain ⟨it,he⟩ := totality.1 input hn hl hc
    rw [he,spec_ok]
    exact projection.1 input 8#usize it (by scalar_tac) he
  have loopSpec (it : core.slice.iter.Chunks aspis_core.field.M31) (st : State)
      (hi : SpongeInv2 view (it,st)) :
      aspis_statement.poseidon2.hash_fields_loop0 it st ⦃ CanonicalWords11 ⦄ :=
    sponge_loop view projection totality it st hi
  have nine : (Usize.wrapping_add 8#usize 1#usize).val = 9 := by
    rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · have hs := (9#usize).hSize
      scalar_tac
  have lengthCanon : Canon (UScalar.cast .U32 input.len) := by
    have hm := Nat.mod_le input.val.length 4294967296
    scalar_tac
  unfold aspis_statement.poseidon2.hash_fields aspis_statement.poseidon2.RATE
  step*
  case hbound => scalar_tac
  case hc =>
    rw [index_mut_back_post]
    exact canon_set _ _ _ state1_post (by rw [i1_post]; exact lengthCanon)
  case hi =>
    unfold SpongeInv2
    dsimp only
    rw [iter_post]
    refine ⟨rfl,hl,hc,?_⟩
    rw [index_mut_back_post]
    exact canon_set _ _ _ state1_post (by rw [i1_post]; exact lengthCanon)
  all_goals
    intro x hx
    change x ∈ [_,_,_,_,_,_,_,_] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

 theorem hash_fields_success_weaker (row : poolChunks8_2) :
    ∀ (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31),
      domain.val < 2147483647 → input.val.length < 2147483647 →
      (∀ x ∈ input.val, x.val < 2147483647) →
      ∃ out : Digest12, aspis_statement.poseidon2.hash_fields domain input = .ok out ∧
        CanonicalWords11 out := by
  intro domain input hd hl hc
  exact spec_result (hash_fields_spec row domain input hd hl hc)

/-- Conditional on an unadopted proposition; exact unchanged round-12 target. -/
 theorem hash_fields_success : HashFieldsGoal12 := by
  intro row
  exact hash_fields_success_weaker (full_implies_eight2 row)

#print axioms hash_fields_spec
#print axioms hash_fields_success_weaker
#print axioms hash_fields_success
end AspisRefine.PoolHash2
end
