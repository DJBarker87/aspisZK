import F2NightSourceSponge
import F2NightDelivery20

/-! Owner-key words and ordered query prefix for the depth-20 Pool input.
The Rust owner-key helper calls the extracted field sponge with domain
0x4153_0001 and the eight input nullifier-key words. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisE2E.PoolPoseidonBridge AspisE2E.PoseidonBridge
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind qs_bind)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

def sourceOwnerKey (nk : Digest12) : Result Digest12 :=
  aspis_statement.poseidon2.hash_fields 0x4153_0001#u32 nk.to_slice

theorem ownerKeyQ_trace (F : Perm M31Exact) (nk : Key) :
    qs F (ownerKeyQ nk) = [R0P.absorb (R0P.spongeInit 0x4153_0001 8) nk] := rfl

private theorem ownerKeyQ_run (F : Perm M31Exact) (nk : Key) :
    run F (ownerKeyQ nk) = R0P.digestOf (F (R0P.absorb (R0P.spongeInit 0x4153_0001 8) nk)) :=
  rfl

theorem sourceOwnerKey_refines (view : FieldView2) (proj : FieldProjection2 view)
    (nk owner : Digest12) (hnk : CanonicalWords11 nk)
    (h : sourceOwnerKey nk = .ok owner) :
    CanonicalWords11 owner ∧
    run poseidonPermutation (ownerKeyQ (absDigest nk)) = absDigest owner ∧
    AspisE2E.F2Fac.wordsOf (run poseidonPermutation (ownerKeyQ (absDigest nk))) = owner ∧
    ∃ q st : State,
      aspis_statement.poseidon2.permute_optimized_untraced q = .ok st ∧
      owner.val = st.val.take 8 ∧
      qs poseidonPermutation (ownerKeyQ (absDigest nk)) = [stateToM31 q] := by
  have hInput : nk.to_slice.val = nk.val := by simp [Array.to_slice]
  have hNonempty : nk.val ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp at hl
  obtain ⟨it, start, final, hView, hStartCan, hStart, hLoop, hOwner⟩ :=
    sourceSponge_start view proj 0x4153_0001#u32 8#u32 nk.to_slice owner
      (by decide) (by decide) (hInput.symm ▸ hNonempty) (by simp [hInput]) h
  rw [hInput] at hView
  obtain ⟨next, st, hNext, hStCan, q, _, hQuery, hPerm, hSt, hTail⟩ :=
    sourceSponge_step view proj final it start nk.val hNonempty hView hnk hStartCan hLoop
  have hEmpty : nk.val.drop 8 = [] := List.drop_eq_nil_iff.mpr (by simp)
  rw [hEmpty] at hNext
  have hFinal : st = final := sourceSponge_done view proj next st final hNext hTail
  subst final
  have hOwnerCan : CanonicalWords11 owner := by
    intro x hx
    exact hStCan x (List.mem_of_mem_take (hOwner ▸ hx))
  have hChunk : sourceChunk nk.val = absDigest nk := by
    funext i
    have ht : nk.val.take 8 = nk.val := List.take_of_length_le (by simp)
    simp [sourceChunk, ht]
    rfl
  have hInit : stateToM31 start = R0P.spongeInit 0x4153_0001 8 := by
    rw [hStart]
    rfl
  have hQuery' : stateToM31 q = R0P.absorb (R0P.spongeInit 0x4153_0001 8) (absDigest nk) := by
    rw [hQuery, hChunk, hInit]
    rfl
  have hWords : absDigest owner = R0P.digestOf (stateToM31 st) := by
    funext i
    change m31ToExact (owner.val[i.val]'(by simp)) = _
    simp only [R0P.digestOf, stateToM31]
    congr 1
    have he := congrArg (fun xs : List U32 => xs[i.val]?) hOwner
    have hi : i.val < (st.val.take 8).length := by simp
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hi,
      List.getElem_take] at he
    exact Option.some.inj he
  have hr : run poseidonPermutation (ownerKeyQ (absDigest nk)) = absDigest owner := by
    rw [ownerKeyQ_run, ← hQuery', ← hSt, ← hWords]
  refine ⟨hOwnerCan, hr, ?_, q, st, hPerm, hOwner, ?_⟩
  · rw [hr, wordsOf_absDigest owner hOwnerCan]
  · rw [ownerKeyQ_trace, hQuery']

theorem sourceOwnerKey_returns (row : poolChunks8_2) (nk : Digest12)
    (hnk : CanonicalWords11 nk) :
    ∃ owner, sourceOwnerKey nk = .ok owner ∧ CanonicalWords11 owner := by
  exact spec_result (hash_fields_spec row 0x4153_0001#u32 nk.to_slice
    (by decide) (by simp [Array.to_slice]) (by simpa [Array.to_slice, CanonicalWords11, Canon] using hnk))

def ownerInputMembership20 (nk : Key) (value asset : M31Exact) (salt : Key)
    (index : U32) (siblings : Fin 20 → Key) : PermQ M31Exact (Option (Key × Key)) :=
  if index.val < 2 ^ 20 then
    (ownerKeyQ nk).bind fun owner => inputMembership20 owner value asset salt index siblings
  else .ret none

theorem ownerInputMembership20_count (F : Perm M31Exact) (nk : Key) (value asset : M31Exact)
    (salt : Key) (index : U32) (siblings : Fin 20 → Key) :
    (qs F (ownerInputMembership20 nk value asset salt index siblings)).length =
      if index.val < 2 ^ 20 then 24 else 0 := by
  unfold ownerInputMembership20
  split
  · rw [qs_bind, List.length_append, ownerKeyQ_trace, inputMembership20_count, ite_eq_left ‹_›]
    rfl
  · rfl

theorem ownerInputMembership20_out_of_range (F : Perm M31Exact) (nk : Key)
    (value asset : M31Exact) (salt : Key) (index : U32) (siblings : Fin 20 → Key)
    (hi : 2 ^ 20 ≤ index.val) :
    run F (ownerInputMembership20 nk value asset salt index siblings) = none ∧
    qs F (ownerInputMembership20 nk value asset salt index siblings) = [] := by
  rw [ownerInputMembership20, ite_eq_right (Nat.not_lt.mpr hi)]
  exact ⟨rfl, rfl⟩

/-- Same nullifier key, same extracted leaf and mirrored root. The owner-key
query precedes every leaf query and every parent query. -/
theorem ownerInputMembership20_refines (view : FieldView2) (proj : FieldProjection2 view)
    (nk owner salt leaf : Digest12) (value asset index : U32) (siblings : Fin 20 → Digest12)
    (hnk : CanonicalWords11 nk) (hs : CanonicalWords11 salt)
    (hv : Canon value) (ha : Canon asset) (hi : index.val < 2 ^ 20)
    (hpath : ∀ i, CanonicalWords11 (siblings i))
    (howner : sourceOwnerKey nk = .ok owner)
    (hleaf : aspis_statement.pool_v1.format.pool_v1_note_commitment
      owner value asset salt = .ok leaf) :
    let p := ownerInputMembership20 (absDigest nk) (absM31 value) (absM31 asset)
      (absDigest salt) index (absDigest ∘ siblings)
    ∃ root trace q,
      membershipSource index siblings leaf = .ok (.root root trace) ∧
      CanonicalWords11 root ∧
      run poseidonPermutation p = some (absDigest leaf, absDigest root) ∧
      qs poseidonPermutation p = stateToM31 q ::
        (qs poseidonPermutation (noteCommitmentQ (absDigest owner) (absM31 value)
          (absM31 asset) (absDigest salt)) ++ trace.map absState16) := by
  dsimp only
  obtain ⟨ho, hRun, _, q, _, _, _, hTrace⟩ :=
    sourceOwnerKey_refines view proj nk owner hnk howner
  obtain ⟨root, trace, hSource, hCanon, hPathRun, hPathTrace⟩ :=
    inputMembership20_refines view proj owner salt leaf value asset index siblings
      ho hs hv ha hi hpath hleaf
  refine ⟨root, trace, q, hSource, hCanon, ?_, ?_⟩
  · rw [ownerInputMembership20, ite_eq_left hi, run_bind, hRun, hPathRun]
  · rw [ownerInputMembership20, ite_eq_left hi, qs_bind, hRun, hTrace, hPathTrace]
    rfl

#print axioms ownerKeyQ_trace
#print axioms sourceOwnerKey_refines
#print axioms sourceOwnerKey_returns
#print axioms ownerInputMembership20_count
#print axioms ownerInputMembership20_out_of_range
#print axioms ownerInputMembership20_refines

end AspisE2E.F2Night
