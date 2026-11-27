import AspisPoolHashFields2

/-! Note commitment conditional on an unadopted proposition. Eighteen input
words are assembled symbolically; the hash output is never evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open AspisContracts.CoreSliceIteratorModel

@[step] theorem append_digest_spec (output : alloc.vec.Vec aspis_core.field.M31)
    (digest : Digest12) (hl : output.val.length ≤ 10) :
    aspis_statement.spend.append_digest output digest
      ⦃ fun out => out.val = output.val ++ digest.val ⦄ := by
  unfold aspis_statement.spend.append_digest
  simp only [lift,bind_ok]
  unfold alloc.vec.Vec.extend_from_slice
  split_ifs with h
  · apply spec_bind (List.clone_spec (fun _ _ => rfl))
    intro cloned he
    simp only [spec_ok,he.1]
    simp
  · exfalso
    apply h
    have hm := (18#usize).hSize
    simp [Array.to_slice,Slice.length]
    scalar_tac

 theorem note_commitment_success_weaker (row : poolChunks8_2) :
    ∀ (owner salt : Digest12) (amount asset : U32),
      CanonicalWords11 owner → CanonicalWords11 salt →
      amount.val < 2147483647 → asset.val < 2147483647 →
      ∃ out : Digest12,
        aspis_statement.pool_v1.format.pool_v1_note_commitment owner amount asset salt = .ok out ∧
        CanonicalWords11 out := by
  intro owner salt amount asset ho hs ha ht
  apply spec_result
  have hashSpec (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31)
      (hd : Canon domain) (hl : input.val.length < 2147483647)
      (hc : ∀ x ∈ input.val, Canon x) :
      aspis_statement.poseidon2.hash_fields domain input ⦃ CanonicalWords11 ⦄ :=
    hash_fields_spec row domain input hd hl hc
  unfold aspis_statement.pool_v1.format.pool_v1_note_commitment aspis_statement.spend.note_commitment
  step*
  case hd =>
    unfold aspis_statement.spend.DOMAIN_NOTE
    decide
  all_goals simp_all [alloc.vec.Vec.with_capacity,alloc.vec.Vec.deref,CanonicalWords11,Canon]
  all_goals first
    | scalar_tac
    | (intro x hx
       rcases hx with hm | rfl | rfl | hm
       · exact ho x hm
       · exact ha
       · exact ht
       · exact hs x hm)

/-- Conditional on an unadopted proposition; exact unchanged round-12 target. -/
 theorem note_commitment_success : NoteCommitmentGoal12 := by
  intro row
  exact note_commitment_success_weaker (full_implies_eight2 row)

#print axioms append_digest_spec
#print axioms note_commitment_success_weaker
#print axioms note_commitment_success
end AspisRefine.PoolHash2
end
