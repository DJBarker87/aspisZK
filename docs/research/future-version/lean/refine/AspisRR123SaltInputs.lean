import AspisRR122SeedGuessDiagnostic
import AspisRR95InstancePerCall

/-! Byte-layout facts mirrored from CarrierFacts at 4c8cb2045cb, not imported.
Distinctness concerns logical salt coordinates, with cached re-reads retained.
No nonce filesystem or client execution refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round123
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open FS FS2 AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

private theorem le_succ (n k : Nat) :
    (List.range (k+1)).map (fun j => (⟨n / 256^j % 256, by omega⟩ : Fin 256)) =
    ⟨n % 256, by omega⟩ :: (List.range k).map
      (fun j => (⟨(n/256) / 256^j % 256, by omega⟩ : Fin 256)) := by
  simp [List.range_succ_eq_map, List.map_map, Nat.pow_succ,
    Nat.div_div_eq_div_mul, Nat.mul_comm]

private theorem le_injective (k n m : Nat) (hn : n < 256^k) (hm : m < 256^k)
    (h : (List.range k).map (fun j => (⟨n / 256^j % 256, by omega⟩ : Fin 256)) =
      (List.range k).map (fun j => (⟨m / 256^j % 256, by omega⟩ : Fin 256))) : n = m := by
  induction k generalizing n m with
  | zero => simp at hn hm; omega
  | succ k ih =>
    rw [le_succ,le_succ] at h
    have hd := congrArg Fin.val (List.cons.inj h).1
    change n % 256 = m % 256 at hd
    have hn' : n/256 < 256^k := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      simpa [Nat.pow_succ,Nat.mul_comm] using hn
    have hm' : m/256 < 256^k := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      simpa [Nat.pow_succ,Nat.mul_comm] using hm
    have hq := ih _ _ hn' hm' (List.cons.inj h).2
    have := Nat.div_add_mod n 256
    have := Nat.div_add_mod m 256
    omega

theorem le32_injective : Function.Injective Round121.le32 := by
  intro i j h
  apply Fin.ext
  exact le_injective 4 i.val j.val (by simpa using i.isLt) (by simpa using j.isLt) h

/-- All fixed-width fields, not merely the last seed, are recoverable. -/
theorem salt_fields (a n b m s t : State) (tag other : Fin 256)
    (i j : Fin (2^32))
    (h : Round121.saltFrame a n tag i s = Round121.saltFrame b m other j t) :
    a = b ∧ n = m ∧ tag = other ∧ i = j ∧ s = t := by
  have body : bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s =
      bytes b ++ bytes m ++ [other] ++ Round121.le32 j ++ bytes t := by
    apply List.append_cancel_left (by simpa only [Round121.saltFrame,List.append_assoc] using h)
  have ab := congrArg (fun l : Bytes => l.take 32) body
  have nm := congrArg (fun l : Bytes => (l.drop 32).take 32) body
  have tags := congrArg (fun l : Bytes => (l.drop 64).head?) body
  have ij := congrArg (fun l : Bytes => (l.drop 65).take 4) body
  have st := congrArg (fun l : Bytes => l.drop 69) body
  have len : ∀ i, (Round121.le32 i).length = 4 := fun _ => by simp [Round121.le32]
  simp [List.append_assoc,bytes_length,List.drop_append,len] at ab nm tags ij st
  exact ⟨ReadScope.bytes_injective ab,ReadScope.bytes_injective nm,
    tags,le32_injective ij,ReadScope.bytes_injective st⟩

theorem salt_seed_injective (a n : State) (tag : Fin 256) (i : Fin (2^32)) :
    Function.Injective (Round121.saltFrame a n tag i) := by
  intro s t h
  exact (salt_fields a n a n s t tag tag i i h).2.2.2.2

theorem salt_index_injective (a n s : State) (tag : Fin 256) :
    Function.Injective (fun i => Round121.saltFrame a n tag i s) := by
  intro i j h
  exact (salt_fields a n a n s s tag tag i j h).2.2.2.1

/-- Symbolic conversion avoids reducing a nested byte-array loop for each
literal byte. This is a Lean library helper, not an external contract. -/
theorem byteArray_list_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  have aux : ∀ n i r, bs.size-i = n →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i r measure
      rw [ByteArray.toList.loop]
      split
      · rename_i lt
        rw [ih (bs.size-(i+1)) (by omega) (i+1) (bs.get! i::r) rfl]
        have hi : i < bs.data.toList.length := by simpa using lt
        rw [List.drop_eq_getElem_cons hi]
        have get : bs.get! i = bs.data.toList[i] := by
          cases bs with
          | mk data =>
            change i < data.size at lt
            simpa only [ByteArray.get!,Array.getElem_toList] using getElem!_pos data i lt
        simp [List.reverse_cons,List.append_assoc,get]
      · rename_i ge
        have nil : bs.data.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_gt ge)
        simp [nil]
  simpa only [ByteArray.toList,List.reverse_nil,List.nil_append,List.drop_zero] using
    aux bs.size 0 [] (by omega)

theorem salt_domain : Round121.ascii "aspis:state-only:private-leaf-salt:v1" =
    Round84.privateTag 6 := by
  unfold Round121.ascii
  rw [String.toUTF8_eq_toByteArray,← String.utf8Encode_toList]
  norm_num [Round84.privateTag,List.utf8Encode,String.utf8EncodeChar,
    byteArray_list_data,List.toList_data_toByteArray]

/-- Salt domain 6 has the exact production total width 138. -/
theorem salt_frame (x : Public) (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
    Round84.Frame x .tagged (Round121.saltFrame a n tag i s) := by
  have domain := salt_domain
  simp only [Round121.saltFrame,domain,List.append_assoc]
  change Round84.Frame x .tagged (Round84.privateTag 6 ++
    (bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s))
  apply Round84.Frame.tagged
  simp [Round84.privateTag,Round84.privateTotal,bytes_length,Round121.le32]

/-- Every other private tag, including repeated attempt-binding reads. -/
theorem salt_other_tag (a n s : State) (tag : Fin 256) (i : Fin (2^32))
    (k : Fin 8) (tail : Bytes) (different : k ≠ 6) :
    Round121.saltFrame a n tag i s ≠ Round84.privateTag k ++ tail := by
  have domain := salt_domain
  simpa only [Round121.saltFrame,domain,List.append_assoc] using
    Round84.private_tags_separate 6 k (bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s) tail (Ne.symm different)

/-- The two parts needed for presampling a run's coordinate inventory. -/
def SaltInputsDistinct {c : Nat} (address : Fin c → Bytes) (otherReads : List Bytes) : Prop :=
  Function.Injective address ∧ ∀ i q, q ∈ otherReads → address i ≠ q

/-- Layout/count source attachment: coordinates are (attempt, tree tag, u32
index). A repeated logical read uses the same coordinate, not a new salt.
This Prop contains no address-distinctness or probability conclusion. -/
def CoordinateInventory {a c : Nat} (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32)) : Prop :=
  Function.Injective (fun i => (owner i,tag i,index i))

theorem inventory_satisfier {a : Nat} :
    CoordinateInventory (fun i : Fin a => i) (fun _ => 0) (fun _ => 0) := by
  intro i j h
  exact congrArg Prod.fst h

theorem inventory_violator :
    ¬ CoordinateInventory (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) := by
  intro h
  have bad := congrArg Fin.val (h (a₁ := 0) (a₂ := 1) rfl)
  norm_num at bad

/-- Remaining frame-source attachment. All other honest reads have either
another kind or another private domain. It is a syntax/width census, not
an oracle independence assumption. -/
def OtherHonestFrames (x : Public) (reads : List Bytes) : Prop :=
  ∀ q ∈ reads, (∃ k, k ≠ Round84.Kind.tagged ∧ Round84.Frame x k q) ∨
    ∃ k tail, k ≠ (6 : Fin 8) ∧ q = Round84.privateTag k ++ tail

theorem other_frames_satisfier (x : Public) (s : State) :
    OtherHonestFrames x [Fixed.challengeInput s] := by
  intro q h
  have eq := List.mem_singleton.mp h
  subst q
  exact Or.inl ⟨.squeeze,(by intro h; cases h),Round84.Frame.squeeze s⟩

theorem salt_inputs_distinct {a c : Nat} (x : Public)
    (binding nonce seed : Fin a → State) (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (inventory : CoordinateInventory owner tag index)
    (reserved : Function.Injective nonce) (otherReads : List Bytes)
    (frames : OtherHonestFrames x otherReads) :
    SaltInputsDistinct (fun i => Round121.saltFrame (binding (owner i))
      (nonce (owner i)) (tag i) (index i) (seed (owner i))) otherReads := by
  constructor
  · intro i j h
    have fields := salt_fields _ _ _ _ _ _ _ _ _ _ h
    apply inventory
    change (owner i,tag i,index i) = (owner j,tag j,index j)
    rw [reserved fields.2.1,fields.2.2.1,fields.2.2.2.1]
  · intro i q mem
    rcases frames q mem with ⟨k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
    · exact Round84.frames_separate (salt_frame x _ _ _ _ _) frame (Ne.symm ne)
    · rw [eq]
      exact salt_other_tag _ _ _ _ _ k tail ne

/-- Nonce-as-instance source attachment to round95's existing ledger. It
only records occurrence, carried id, nonce encoding and call indexing. -/
def NonceAttachment {a : Nat} (calls : List (Invocation SRun))
    (nonce : Fin a → State) (nonceId : State → Nat) (callIndex : Fin a → Nat)
    (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId) : Prop :=
  Function.Injective callIndex ∧ ∀ i,
    calls[callIndex i]? = some (inv i) ∧
    Round95.Carries (inv i).call.privateRun (id i) ∧
    (id i).attempt = nonceId (nonce i)

theorem nonce_distinct {a : Nat} (calls : List (Invocation SRun))
    (nonce : Fin a → State) (nonceId : State → Nat) (callIndex : Fin a → Nat)
    (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
    (ledger : Round95.InstancePerCall calls)
    (attach : NonceAttachment calls nonce nonceId callIndex inv id) :
    Function.Injective nonce := by
  intro i j eq
  by_contra ne
  exact ledger _ _ _ _ _ _ (attach.2 i).1 (attach.2 j).1
    (attach.2 i).2.1 (attach.2 j).2.1 (fun h => ne (attach.1 h))
    (by rw [(attach.2 i).2.2,(attach.2 j).2.2,eq])

/-- A production-width salt cannot be misclassified as an OTHER read. -/
theorem other_frames_violator (x : Public) (a n s : State)
    (tag : Fin 256) (i : Fin (2^32)) :
    ¬ OtherHonestFrames x [Round121.saltFrame a n tag i s] := by
  intro h
  rcases h (Round121.saltFrame a n tag i s) (by simp) with ⟨k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
  · exact Round84.frames_separate (salt_frame x a n s tag i) frame (Ne.symm ne) rfl
  · exact salt_other_tag a n s tag i k tail ne eq

/-- Nonempty witness on round95's actual singleton occurrence ledger. The
encoding is a model parameter; no byte-to-Nat implementation is asserted. -/
theorem nonce_attachment_satisfier (x : Public) (l : Leaf) (s : State) :
    NonceAttachment [Round56.hidden x l] (fun _ : Fin 1 => s)
      (fun _ => l.instanceId.attempt) (fun _ => 0)
      (fun _ => Round56.hidden x l) (fun _ => l.instanceId) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
  intro i
  refine ⟨rfl,?_,rfl⟩
  exact Round95.saved_carries _ .C1 l
    ⟨l.label,false,false,(l.label,[]),by simp [Round56.hidden,Round47.replay]⟩

/-- Mismatched nonce identity violates the source attachment even for one
otherwise valid honest call. -/
theorem nonce_attachment_violator (x : Public) (l : Leaf) (s : State) :
    ¬ NonceAttachment [Round56.hidden x l] (fun _ : Fin 1 => s)
      (fun _ => l.instanceId.attempt+1) (fun _ => 0)
      (fun _ => Round56.hidden x l) (fun _ => l.instanceId) := by
  intro h
  have bad := (h.2 0).2.2
  change l.instanceId.attempt = l.instanceId.attempt+1 at bad
  omega

#print axioms other_frames_violator
#print axioms nonce_attachment_satisfier
#print axioms nonce_attachment_violator
#print axioms byteArray_list_data
#print axioms salt_domain
#print axioms le32_injective
#print axioms salt_fields
#print axioms salt_seed_injective
#print axioms salt_index_injective
#print axioms salt_frame
#print axioms salt_other_tag
#print axioms inventory_satisfier
#print axioms inventory_violator
#print axioms other_frames_satisfier
#print axioms salt_inputs_distinct
#print axioms nonce_distinct
end AspisRR.Round123
end
