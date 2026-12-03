import AspisRRRealCaseR
import R1LiteralByteSampler

/-! Generic root-branch infrastructure. No fixture or honest-statement restriction.
The receipt is a plain-oracle log receipt: transporting a programmed execution
into that log remains a separate provider obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2c
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner
attribute [local instance] Classical.propDecidable

/-- The actual model absorb has the shared opening frame whenever its row-31
message is the canonical 2048-byte opening payload. Contents are unrestricted. -/
theorem query_absorb_framed (x : AspisRR.Public) (s : State)
    (m : SelectedTranscriptParams.Message) (raw : Bytes)
    (encoding : m.val = RawTranscriptFrameBytes.lengthBytes 2048 ++ raw)
    (width : raw.length = 2048) :
    Round84.Frame x .opening
      (absorbA SelectedTranscriptParams.params s
        (SelectedTranscriptParams.params.lbl 31)
        (SelectedTranscriptParams.params.enc m)
        (SelectedTranscriptParams.params.encLen m)).toBytes := by
  rw [← RawTranscriptFrameBytes.absorb_eq, encoding]
  simpa only [Fixed.openingAbsorbAddress, width] using
    (Round84.Frame.opening (x := x) s 31 2048 raw rfl width)

/-- Every squeeze's first read is AFTER the absorb's first read, even if the
adversary prequeried the squeeze. Such a prequery before its state producer is
already in the existing lane collision/prediction event. -/
theorem absorb_before_squeezes {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (absorb : Bytes) (states blocks : Fin 8 → State)
    (receipt : ChainReceipt absorb states blocks v) :
    ∀ i, Before v.1 absorb (Fixed.challengeInput (states i)) := by
  have take_bytes (s : State) : (bytes s).take 32 = bytes s := by
    rw [← bytes_length s]
    exact List.take_length
  have ar : Read v.1 absorb := List.mem_map.mpr ⟨_, receipt.1, rfl⟩
  have vr (i : Fin 7) : Read v.1 (Fixed.advanceInput (states i.castSucc)) :=
    List.mem_map.mpr ⟨_, receipt.2.1 i, rfl⟩
  have sr (i : Fin 8) : Read v.1 (Fixed.challengeInput (states i)) :=
    List.mem_map.mpr ⟨_, receipt.2.2 i, rfl⟩
  have init : states 0 = H absorb := consistent _ receipt.1
  have step (i : Fin 7) : states i.succ = H (Fixed.advanceInput (states i.castSucc)) :=
    consistent _ (receipt.2.1 i)
  have producer (n : Nat) (hn : n < 7) :
      Before v.1 absorb (Fixed.advanceInput (states ⟨n, by omega⟩)) := by
    induction n with
    | zero =>
      apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
        consistent budget clean _ _ ar (vr ⟨0, by omega⟩)
      simp only [Fixed.advanceInput, List.take_append, bytes_length,
        take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
      convert congrArg bytes init using 1 <;> rfl
    | succ n ih =>
      apply before_trans v.1 (ih (by omega))
      apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
        consistent budget clean _ _ (vr ⟨n, by omega⟩) (vr ⟨n+1, hn⟩)
      simp only [Fixed.advanceInput, List.take_append, bytes_length,
        take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
      convert congrArg bytes (step ⟨n, by omega⟩) using 1 <;> rfl
  intro i
  rcases i with ⟨n, hn⟩
  cases n with
  | zero =>
    apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
      consistent budget clean _ _ ar (sr ⟨0, hn⟩)
    simp only [Fixed.challengeInput, List.take_append, bytes_length,
      take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
    convert congrArg bytes init using 1 <;> rfl
  | succ n =>
    apply before_trans v.1 (producer n (by omega))
    apply BinRawByteCollisionTargets.duplex_state_before_frame iv H v.1 Q
      consistent budget clean _ _ (vr ⟨n, by omega⟩) (sr ⟨n+1, hn⟩)
    simp only [Fixed.challengeInput, List.take_append, bytes_length,
      take_bytes, Nat.sub_self, List.take_zero, List.append_nil]
    convert congrArg bytes (step ⟨n, by omega⟩) using 1 <;> rfl

/-- One reused tree constrains ALL query positions; the other trees need not
reuse roots. For the folded tree this retains the four-element fibres. -/
theorem one_tree_contains_queries (q : Fin 22 → Fin 262144) (kind : Nat)
    (opened : Finset Nat)
    (paths : ∀ pos : Fin 22, OraclePortSelectedDraft.index q kind pos.val ∈ opened) :
    Round70.choice q ⊆ Round70.pullback kind opened :=
  (Round70.subset_exact q kind opened).mpr paths

/-- A conservative inventory for three per-tree opened sets. -/
def callInventory (opened : Fin 3 → Finset Nat) : Finset (Fin (2^18)) :=
  Round70.pullback 0 (opened 0) ∪ Round70.pullback 1 (opened 1) ∪
    Round70.pullback 2 (opened 2)

theorem callInventory_cap (opened : Fin 3 → Finset Nat)
    (cap : ∀ i, (opened i).card ≤ 22) : (callInventory opened).card ≤ 264 := by
  have a := inventory_le_88 0 (opened 0) (cap 0)
  have b := inventory_le_88 1 (opened 1) (cap 1)
  have c := inventory_le_88 2 (opened 2) (cap 2)
  have ab := Finset.card_union_le (Round70.pullback 0 (opened 0))
    (Round70.pullback 1 (opened 1))
  have abc := Finset.card_union_le
    (Round70.pullback 0 (opened 0) ∪ Round70.pullback 1 (opened 1))
    (Round70.pullback 2 (opened 2))
  unfold callInventory
  omega

#check @query_absorb_framed
#print axioms query_absorb_framed
#check @absorb_before_squeezes
#print axioms absorb_before_squeezes
#check @one_tree_contains_queries
#print axioms one_tree_contains_queries
#check @callInventory_cap
#print axioms callInventory_cap
end AspisRR.BlitzB2c
end
