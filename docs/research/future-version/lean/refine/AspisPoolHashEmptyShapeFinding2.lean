import AspisPoolHashNote2

/-! A counterexample to inferring empty-table recurrence from canonicality.
This is not a counterexample to the full append target: later compression
might identify two different intermediate nodes. No root is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

def oneDigest2 : Digest12 := Array.repeat 8#usize (1#u32)

theorem one_canonical2 : CanonicalWords11 oneDigest2 := by
  intro x hx
  have he : x = 1#u32 := by simpa [oneDigest2,Array.repeat] using hx
  subst x
  decide

theorem zero_ne_one2 : zeroDigest ≠ oneDigest2 := by
  intro he
  have hh := congrArg (fun d : Digest12 => d.val[0]?) he
  have bad : (0#u32) = (1#u32) := by
    simpa [zeroDigest,oneDigest2,Array.repeat,aspis_core.field.M31.ZERO] using hh
  have hv := congrArg UScalar.val bad
  norm_num at hv

/-- Canonical nodes alone do not establish even the first recurrence step. -/
theorem canonical_table_does_not_imply_first_step2 :
    ∃ (empty : EmptyRoots12) (parent : Digest12),
      CanonicalNodes12 empty ∧
      empty.val[0]? = some zeroDigest ∧
      aspis_statement.pool_v1.format.pool_v1_tree_parent zeroDigest zeroDigest = .ok parent ∧
      empty.val[1]? ≠ some parent := by
  obtain ⟨parent,he,hp⟩ := tree_parent_success zeroDigest zeroDigest zero_canonical zero_canonical
  have different : ∃ other : Digest12, CanonicalWords11 other ∧ other ≠ parent := by
    by_cases hz : parent = zeroDigest
    · exact ⟨oneDigest2,one_canonical2,by intro h; exact zero_ne_one2 (hz.symm.trans h.symm)⟩
    · exact ⟨zeroDigest,zero_canonical,Ne.symm hz⟩
  obtain ⟨other,ho,hn⟩ := different
  let table : EmptyRoots12 := Array.make 21#usize (zeroDigest :: other :: List.replicate 19 zeroDigest)
  refine ⟨table,parent,?_,?_,he,?_⟩
  · intro node hm
    have hm' : node = zeroDigest ∨ node = other := by
      simpa [table,Array.make] using hm
    rcases hm' with rfl | rfl
    · exact zero_canonical
    · exact ho
  · rfl
  · simpa [table,Array.make] using hn

#print axioms one_canonical2
#print axioms zero_ne_one2
#print axioms canonical_table_does_not_imply_first_step2
end AspisRefine.PoolHash2
end
