# Reused privacy commitment-history statements

Source reuse only; no imported client-emission object in the OLD RR path.

## lean/C5SourceLeafStep.lean

```lean
import ProverAspis.Funs

/- Authored association statements. The imported emission is never edited.
Pin: 3df10bfced17a0b4a4ef65c638c03291e0d46cc5.
This file isolates the common salted-leaf step, not the caller loops. -/
open Aeneas Aeneas.Std Result ProverAspis
namespace C56.SourceLeaf

abbrev Label := Aeneas.Std.Array U8 32#usize

-- A specification of the three borrowed digest parts, not a replacement body.
def parts (tag : U8) (payload : Slice U8) (salt : Label) : Slice (Slice U8) :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize
    [Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [16#u8, tag]),
     payload, Aeneas.Std.Array.to_slice salt])

theorem emitted_call {H : Type} (D : aspis_core.digest.Digest32 H) (hash : H)
    (tag : U8) (payload : Slice U8) (salt : Label) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      D hash tag payload salt = D.digest hash (parts tag payload salt) := by
  unfold aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
    aspis_core.state_only_private_merkle.DOM_LEAF parts
  simp [lift]

-- The emission supplies no totality law for this external. This named
-- hypothesis belongs to the privacy statement's shared-oracle reading.
def HostHashvReadsOracle (oracle : List U8 → Label) : Prop :=
  ∀ p : Slice (Slice U8), aspis_prover.host_hashv p =
    ok (oracle (p.val.flatMap (fun s => s.val)))

theorem host_leaf_ok (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle)
    (tag : U8) (payload : Slice U8) (salt : Label) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 () tag payload salt =
      ok (oracle ([16#u8, tag] ++ payload.val ++ salt.val)) := by
  rw [emitted_call]
  change aspis_prover.host_hashv (parts tag payload salt) = _
  rw [sharedOracle]
  simp [parts]

-- The exact tape-vector coordinate selected by BOTH caller bodies.
theorem salt_get (salts : host_commitment.PrivateSalts) (u : Usize)
    (bound : u.val < salts.val.length) :
    host_commitment.PrivateSalts.get salts u = ok salts.val[u.val] := by
  simp only [alloc.vec.Vec.val] at bound ⊢
  simp [host_commitment.PrivateSalts.get, alloc.vec.Vec.index,
    core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index,
    Slice.index_usize, bound]

theorem salt_get_oob (salts : host_commitment.PrivateSalts) (u : Usize)
    (bound : salts.val.length ≤ u.val) :
    host_commitment.PrivateSalts.get salts u = fail .arrayOutOfBounds := by
  simp only [alloc.vec.Vec.val] at bound ⊢
  simp [host_commitment.PrivateSalts.get, alloc.vec.Vec.index,
    core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index,
    Slice.index_usize, bound]

#print axioms emitted_call
#print axioms host_leaf_ok
#print axioms salt_get
#print axioms salt_get_oob
end C56.SourceLeaf
```

## lean/C5SourceLeafGrammar.lean

```lean
import C5SourceLeafStep
import C5ForestGrammar

/- Byte representation bridge for the unchanged pin emission. Payload encoding
is an input to this shared hash step; caller encoding loops are separate. -/
open Aeneas Aeneas.Std Result ProverAspis
namespace C56.SourceLeaf

def byte (b : U8) : C56.Byte := ⟨b.val, by scalar_tac⟩
def bytes (b : List U8) : C56.Bytes := b.map byte
def word (s : Label) : C56.Word := ⟨bytes s.val, by simp [bytes]⟩
def point (tag : U8) (v : Slice U8) (s : Label) : C56.Bytes :=
  bytes ((parts tag v s).val.flatMap (fun p => p.val))

theorem point_grammar (tag : U8) (v : Slice U8) (s : Label) :
    point tag v s = C56.leaf (byte tag) (bytes v.val) (word s) := by
  simp [point, parts, bytes, word, C56.leaf, byte]

theorem c1_tag : byte 113#u8 = Forest.leafTag 0 := rfl
theorem c2_tag : byte 241#u8 = Forest.leafTag 1 := rfl
theorem folded_tag : byte 114#u8 = Forest.leafTag 2 := rfl

theorem forest_point (t : Fin 3) (tag : U8) (v : Slice U8) (s : Label)
    (tagShape : byte tag = Forest.leafTag t)
    (width : v.val.length = Forest.leafWidth t) :
    point tag v s = Forest.leafPoint t
      ⟨bytes v.val, by simpa [bytes] using width⟩ (word s) := by
  rw [point_grammar, tagShape]
  rfl

-- Named hypothesis for the source reading of the privacy statement. It is
-- quantified over ALL parts, so the same oracle must serve the other roles.
def HostHashvReadsModelOracle (oracle : C56.Bytes → Label) : Prop :=
  HostHashvReadsOracle (fun raw => oracle (bytes raw))

theorem host_leaf_model (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle)
    (t : Fin 3) (tag : U8) (v : Slice U8) (s : Label)
    (tagShape : byte tag = Forest.leafTag t)
    (width : v.val.length = Forest.leafWidth t) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 () tag v s =
      ok (oracle (Forest.leafPoint t
        ⟨bytes v.val, by simpa [bytes] using width⟩ (word s))) := by
  have grammar := forest_point t tag v s tagShape width
  have rawPoint : bytes ([16#u8, tag] ++ v.val ++ s.val) =
      Forest.leafPoint t ⟨bytes v.val, by simpa [bytes] using width⟩ (word s) := by
    simpa [point, parts] using grammar
  simpa only [rawPoint] using
    host_leaf_ok (fun raw => oracle (bytes raw)) sharedOracle tag v s

theorem point_size (t : Fin 3) (tag : U8) (v : Slice U8) (s : Label)
    (tagShape : byte tag = Forest.leafTag t)
    (width : v.val.length = Forest.leafWidth t) :
    (point tag v s).length = if t = 0 then 514 else 162 := by
  rw [forest_point t tag v s tagShape width]
  exact Forest.leaf_size _ _ _

-- Exact salt suffix, at a public payload-width offset. There is no extra
-- output component carrying the salt; host_leaf_ok returns only the hash.
theorem salt_suffix (tag : U8) (v : Slice U8) (s : Label) :
    (point tag v s).drop (2 + v.val.length) = (word s).val := by
  rw [point_grammar]
  simp [C56.leaf, word, bytes, List.drop_append]

theorem role_disjoint (t : Fin 3) (tag : U8) (v : Slice U8) (s : Label)
    (tagShape : byte tag = Forest.leafTag t)
    (width : v.val.length = Forest.leafWidth t)
    (a : C56.Bytes) (role : Forest.Separated a) : a ≠ point tag v s := by
  rw [forest_point t tag v s tagShape width]
  exact Forest.separated_not_leaf _ role _ _ _

-- F1 leaf-support premise is the existing forest role lemma, applied to
-- source bytes. Raw unframed public hashing is intentionally excluded.
theorem f1_role_fixed (pi : C56.Bytes → C56.Bytes) (moved : C56.Bytes → Prop)
    (support : ∀ a, ¬ moved a → pi a = a)
    (leafSupport : ∀ a, moved a → ∃ t tag v s,
      byte tag = Forest.leafTag t ∧ v.val.length = Forest.leafWidth t ∧
      a = point tag v s)
    (a : C56.Bytes) (role : Forest.Separated a) : pi a = a := by
  apply Forest.separated_fixed pi moved support
  · intro b hb
    obtain ⟨t,tag,v,s,ht,hv,eq⟩ := leafSupport b hb
    exact ⟨t,⟨bytes v.val, by simpa [bytes] using hv⟩,word s,
      eq.trans (forest_point t tag v s ht hv)⟩
  · exact role

#print axioms point_grammar
#print axioms c1_tag
#print axioms c2_tag
#print axioms folded_tag
#print axioms forest_point
#print axioms host_leaf_model
#print axioms point_size
#print axioms salt_suffix
#print axioms role_disjoint
#print axioms f1_role_fixed
end C56.SourceLeaf
```

## lean/assoc1/C5SourceReadEntryReaders.lean

```lean
import C5SourceReadStagedSafe

open Aeneas Aeneas.Std Result ProverAspis
namespace C56.SourceNode
open C56.SourceLeaf Recorded

 def entryRole : ReadRole := .leaf 0#u8 0
 noncomputable def sourceTreeReader (leaves : alloc.vec.Vec Label) : Recorded (Option multiproof.BinaryTree) :=
  recorded_ProverAspis_multiproof_BinaryTree_new entryRole () leaves

 noncomputable def modelEntryProgram {α : Type} (entry : LeafEntry α) : Forest.Program Nat (Result α) :=
  recordedCausal (readEntry true modelBatch modelTreeAction entry)

 theorem concrete_entry_join (platform : PlatformWord64) (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle) {α : Type} (entry : LeafEntry α) :
    HistoryJoin oracle (readEntry false (sourceBatch entryRole) sourceTreeReader entry)
      (readEntry true modelBatch modelTreeAction entry) := by
  exact staged_entry_join oracle (sourceBatch entryRole) modelBatch sourceTreeReader modelTreeAction
    (fun batch => batch_history_join platform oracle entryRole batch)
    (fun leaves => tree_entry_history_join platform oracle sharedOracle entryRole leaves) entry

 theorem concrete_entry_causal (platform : PlatformWord64) (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle) {α : Type} (entry : LeafEntry α) :
    ∃ reads result, Observes oracle (readEntry false (sourceBatch entryRole) sourceTreeReader entry) reads result ∧
      Forest.run (entryAddresses entry) (fun address => word (oracle address)) (modelEntryProgram entry) =
        (result,reads.map OrderedRead.call) := by
  obtain ⟨reads,result,source,model⟩ := concrete_entry_join platform oracle sharedOracle entry
  refine ⟨reads,result,source,?_⟩
  exact causal_observation oracle (entryAddresses entry) model
    (staged_entry_finite modelBatch modelTreeAction model_batch_finite model_tree_action_finite entry)
    (observation_addresses oracle (entryAddresses entry) model (model_entry_safe oracle entry))

#print axioms concrete_entry_join
#print axioms concrete_entry_causal
end C56.SourceNode
```

## lean/assoc1/C5SourceReadCommitmentEntry.lean

```lean
import C5SourceReadStageSource

open Aeneas Aeneas.Std Result ProverAspis
namespace C56.SourceNode
open C56.SourceLeaf Recorded

 noncomputable def commitmentEntryAddresses (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts) : Nat → C56.Bytes :=
  entryAddresses (stagedCommitmentEntry domain time messages variant salts)

 noncomputable def commitmentEntryProgram (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts) :
    Forest.Program Nat (Result (core.result.Result host_commitment.Commitment aspis_core.r0.Error)) :=
  modelEntryProgram (stagedCommitmentEntry domain time messages variant salts)

-- CommitmentTime is the emitted C1/C2 enumeration. This statement retains
-- native preprocessing rejection, leaf rejection and all already-issued reads.
 theorem commitment_entry_ordered_history (platform : PlatformWord64) (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle) (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts) :
    ∃ reads result,
      Observes oracle (recorded_ProverAspis_host_commitment_Commitment_new_salted
        entryRole () domain time messages variant salts) reads result ∧
      host_commitment.Commitment.new_salted prover.HostSha256.Insts.Aspis_coreDigestDigest32
        () domain time messages variant salts = result ∧
      Forest.run (commitmentEntryAddresses domain time messages variant salts)
        (fun address => word (oracle address)) (commitmentEntryProgram domain time messages variant salts) =
          (result,reads.map OrderedRead.call) := by
  obtain ⟨reads,result,source,model⟩ := concrete_entry_causal platform oracle sharedOracle
    (stagedCommitmentEntry domain time messages variant salts)
  rw [staged_commitment_recover] at source
  refine ⟨reads,result,source,?_,model⟩
  rw [← recorded_ProverAspis_host_commitment_Commitment_new_salted_erase entryRole ()]
  exact recorded_observation_returns oracle sharedOracle source

 theorem commitment_observed_history_exact (platform : PlatformWord64) (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle) (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts)
    (reads : List OrderedRead) (result : Result (core.result.Result host_commitment.Commitment aspis_core.r0.Error))
    (observation : Observes oracle (recorded_ProverAspis_host_commitment_Commitment_new_salted
      entryRole () domain time messages variant salts) reads result) :
    Forest.run (commitmentEntryAddresses domain time messages variant salts)
      (fun address => word (oracle address)) (commitmentEntryProgram domain time messages variant salts) =
        (result,reads.map OrderedRead.call) := by
  obtain ⟨before,out,source,_,model⟩ := commitment_entry_ordered_history platform oracle sharedOracle
    domain time messages variant salts
  obtain ⟨sameReads,sameResult⟩ := observed_history_unique oracle source observation
  simpa only [sameReads,sameResult] using model

#print axioms commitment_entry_ordered_history
#print axioms commitment_observed_history_exact
end C56.SourceNode
```

## lean/assoc1/C5SourceReadFoldedEntry.lean

```lean
import C5SourceReadEntryReaders
import C5SourceFoldedEntry

open Aeneas Aeneas.Std Result ProverAspis
namespace C56.SourceNode
open C56.SourceLeaf Recorded

 def stagedFoldedEntry (input : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) : LeafEntry (Option multiproof.BinaryTree) :=
  .leaves (.folded input salts) (fun leaves => .tree leaves)

 noncomputable def recordedFoldedEntry (input : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) : Recorded (Option multiproof.BinaryTree) :=
  .bind (recorded_ProverAspis_prover_folded_leaves entryRole () input salts)
    (fun leaves => recorded_ProverAspis_multiproof_BinaryTree_new entryRole () leaves)

 theorem staged_folded_recover (input : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    readEntry false (sourceBatch entryRole) sourceTreeReader (stagedFoldedEntry input salts) =
      recordedFoldedEntry input salts := rfl

 theorem folded_recorded_erase (input : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    erase (recordedFoldedEntry input salts) = foldedTreeEntry input salts := by
  simp only [recordedFoldedEntry,erase_bind,
    recorded_ProverAspis_prover_folded_leaves_erase,
    recorded_ProverAspis_multiproof_BinaryTree_new_erase,folded_entry_recover,bind_tc_eq]

 theorem folded_entry_ordered_history (platform : PlatformWord64) (oracle : C56.Bytes → Label)
    (sharedOracle : HostHashvReadsModelOracle oracle)
    (input : Slice aspis_core.field.wide_exact.WideExact) (salts : host_commitment.PrivateSalts) :
    ∃ reads result, Observes oracle (recordedFoldedEntry input salts) reads result ∧
      foldedTreeEntry input salts = result ∧
      Forest.run (entryAddresses (stagedFoldedEntry input salts)) (fun address => word (oracle address))
        (modelEntryProgram (stagedFoldedEntry input salts)) = (result,reads.map OrderedRead.call) := by
  obtain ⟨reads,result,source,model⟩ := concrete_entry_causal platform oracle sharedOracle (stagedFoldedEntry input salts)
  rw [staged_folded_recover] at source
  refine ⟨reads,result,source,?_,model⟩
  rw [← folded_recorded_erase]
  exact recorded_observation_returns oracle sharedOracle source

#print axioms staged_folded_recover
#print axioms folded_recorded_erase
#print axioms folded_entry_ordered_history
end C56.SourceNode
```
