import F2NightOwnerKey

/-! Ordered refinement of the extracted field sponge on the domain and
key-then-salt preimage used by the Pool nullifier helper. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisE2E.PoolPoseidonBridge AspisE2E.PoseidonBridge
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation absorb spongeInit digestOf)

attribute [local irreducible] R0P.poseidonPermutation

theorem nullifierHashQ_trace (F : Perm M31Exact) (nk salt : Key) :
    qs F (nullifierHashQ nk salt) =
      let first := absorb (spongeInit 0x4153_0002 16) nk
      [first, absorb (F first) salt] := rfl

theorem nullifierHashQ_run (F : Perm M31Exact) (nk salt : Key) :
    run F (nullifierHashQ nk salt) =
      digestOf (F (absorb (F (absorb (spongeInit 0x4153_0002 16) nk)) salt)) := rfl

private theorem fullChunk (d : Digest12) : sourceChunk d.val = absDigest d := by
  funext i
  have ht : d.val.take 8 = d.val := List.take_of_length_le (by simp)
  simp [sourceChunk, ht]
  rfl

private theorem digestOf_source (out : Digest12) (st : State)
    (h : out.val = st.val.take 8) :
    absDigest out = digestOf (stateToM31 st) := by
  funext i
  change m31ToExact (out.val[i.val]'(by simp)) = _
  simp only [digestOf, stateToM31]
  congr 1
  have he := congrArg (fun xs : List U32 => xs[i.val]?) h
  have hi : i.val < (st.val.take 8).length := by simp
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hi,
    List.getElem_take] at he
  exact Option.some.inj he

/-- Recover the two source permutation inputs and their intermediate and final
outputs, with equality of the eight returned canonical words. -/
theorem sourceNullifier_refines (view : FieldView2) (proj : FieldProjection2 view)
    (nk salt out : Digest12) (input : Slice U32) (hInput : input.val = nk.val ++ salt.val)
    (hnk : CanonicalWords11 nk) (hs : CanonicalWords11 salt)
    (h : aspis_statement.poseidon2.hash_fields 0x4153_0002#u32 input = .ok out) :
    CanonicalWords11 out ∧
    run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) = absDigest out ∧
    AspisE2E.F2Fac.wordsOf (run poseidonPermutation
      (nullifierHashQ (absDigest nk) (absDigest salt))) = out ∧
    ∃ q1 s1 q2 s2 : State,
      aspis_statement.poseidon2.permute_optimized_untraced q1 = .ok s1 ∧
      aspis_statement.poseidon2.permute_optimized_untraced q2 = .ok s2 ∧
      out.val = s2.val.take 8 ∧
      qs poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) =
        [stateToM31 q1, stateToM31 q2] := by
  have hLen : input.val.length = 16 := by rw [hInput]; simp
  have hNonempty : input.val ≠ [] := by intro e; simp [e] at hLen
  have hSaltNonempty : salt.val ≠ [] := by
    intro e
    have hl := congrArg List.length e
    simp at hl
  have hCan : ∀ x ∈ input.val, Canon x := by
    rw [hInput]
    intro x hx
    exact (List.mem_append.mp hx).elim (hnk x) (hs x)
  obtain ⟨it, start, final, hView, hStartCan, hStart, hLoop, hOut⟩ :=
    sourceSponge_start view proj 0x4153_0002#u32 16#u32 input out
      (by decide) (by decide) hNonempty hLen h
  obtain ⟨it1, s1, hView1, hCan1, q1, _, hQ1, hPerm1, hState1, hTail1⟩ :=
    sourceSponge_step view proj final it start input.val hNonempty hView hCan hStartCan hLoop
  have hDrop : input.val.drop 8 = salt.val := by
    rw [hInput]
    exact List.drop_left' (by simp)
  rw [hDrop] at hView1
  obtain ⟨it2, s2, hView2, hCan2, q2, _, hQ2, hPerm2, hState2, hTail2⟩ :=
    sourceSponge_step view proj final it1 s1 salt.val hSaltNonempty hView1 hs hCan1 hTail1
  rw [List.drop_eq_nil_iff.mpr (by simp : salt.val.length ≤ 8)] at hView2
  have hFinal : s2 = final := sourceSponge_done view proj it2 s2 final hView2 hTail2
  subst final
  have hOutCan : CanonicalWords11 out := fun x hx =>
    hCan2 x (List.mem_of_mem_take (hOut ▸ hx))
  have hChunk : sourceChunk input.val = absDigest nk := by
    have ht : input.val.take 8 = nk.val := by
      rw [hInput]
      exact List.take_left' (by simp)
    have ht' : input.val.take 8 = nk.val.take 8 :=
      ht.trans (List.take_of_length_le (by simp)).symm
    rw [← fullChunk nk]
    exact congrArg (fun xs : List U32 => fun i : Fin 8 =>
      if hi : i.val < xs.length then m31ToExact (xs[i.val]'hi) else 0) ht'
  let first := absorb (spongeInit 0x4153_0002 16) (absDigest nk)
  have hInit : stateToM31 start = spongeInit 0x4153_0002 16 := by rw [hStart]; rfl
  have hFirst : stateToM31 q1 = first := by
    rw [hQ1, hChunk, hInit]
    rfl
  have hSecond : stateToM31 q2 = absorb (poseidonPermutation first) (absDigest salt) := by
    rw [hQ2, fullChunk, hState1, hFirst]
    rfl
  have hr : run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) =
      absDigest out := by
    rw [nullifierHashQ_run]
    change digestOf (poseidonPermutation (absorb (poseidonPermutation first) (absDigest salt))) = _
    rw [← hSecond, ← hState2, ← digestOf_source out s2 hOut]
  refine ⟨hOutCan, hr, ?_, q1, s1, q2, s2, hPerm1, hPerm2, hOut, ?_⟩
  · rw [hr, wordsOf_absDigest out hOutCan]
  · rw [nullifierHashQ_trace]
    change [first, absorb (poseidonPermutation first) (absDigest salt)] = _
    rw [hFirst, hSecond]

theorem sourceNullifier_returns (row : poolChunks8_2) (nk salt : Digest12)
    (input : Slice U32) (hInput : input.val = nk.val ++ salt.val)
    (hnk : CanonicalWords11 nk) (hs : CanonicalWords11 salt) :
    ∃ out, aspis_statement.poseidon2.hash_fields 0x4153_0002#u32 input = .ok out ∧
      CanonicalWords11 out := by
  apply spec_result (hash_fields_spec row 0x4153_0002#u32 input (by decide) ?_ ?_)
  · rw [hInput]; simp
  · rw [hInput]
    intro x hx
    exact (List.mem_append.mp hx).elim (hnk x) (hs x)

#print axioms nullifierHashQ_trace
#print axioms nullifierHashQ_run
#print axioms sourceNullifier_refines
#print axioms sourceNullifier_returns

end AspisE2E.F2Night
