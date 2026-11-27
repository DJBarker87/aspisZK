import AspisRR133HiddenLabelQuery

/-! Conservative all-input MODEL verifier compression bound. The transcript
uses bounded Addr 131072; Merkle leaves have at most 514 bytes and parents
65. Issued reads, including cached reads and rejection prefixes, are charged.
No emitted-code or client refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round133
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1 AspisOneTx
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

/-- Conservative maximum address length, from SelectedTranscriptParams.L. -/
def verifierMaxBytes : Nat := 131072
/-- 2049 compression calls at that maximum length. -/
def verifierMaxBlocks : Nat := Round132.compressionCalls verifierMaxBytes
/-- A proved upper bound, rather than an exact cost of each verification. -/
def C_V : Nat := 1111 * verifierMaxBlocks

def ReadBound {O : Type} (H : Bytes → State) (p : Program Bytes State O) : Prop :=
  ∀ av ∈ (eval H p).1, av.1.length ≤ verifierMaxBytes

theorem bound_done {O : Type} (H : Bytes → State) (o : O) : ReadBound H (.done o) := by
  simp [ReadBound,eval]

theorem bound_bind {O R : Type} (H : Bytes → State) (p : Program Bytes State O)
    (f : O → Program Bytes State R) (hp : ReadBound H p) (hf : ∀ o, ReadBound H (f o)) :
    ReadBound H (bind p f) := by
  intro av mem
  rw [eval_bind] at mem
  rcases List.mem_append.mp mem with h | h
  · exact hp av h
  · exact hf _ av h

theorem bound_ask {O : Type} (H : Bytes → State) (a : Bytes)
    (f : State → Program Bytes State O) (ha : a.length ≤ verifierMaxBytes)
    (hf : ∀ v, ReadBound H (f v)) : ReadBound H (.ask a f) := by
  intro av mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact ha
  · exact hf _ av h

theorem addr_length {L : Nat} (a : Addr L) : a.toBytes.length ≤ L := by
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem sampler_bound (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) : ReadBound H (LiteralByteSampler.samp i P m).toProgram := by
  intro av mem
  rw [LiteralByteSampler.eval_eq] at mem
  obtain ⟨a,_,same⟩ := List.mem_map.mp mem
  subst av
  exact addr_length a.1

theorem rows_bound (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (s : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (P : LiteralTranscript.Prefix) :
    ReadBound H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) s pf n i P) := by
  induction n generalizing i P with
  | zero => exact bound_done H P
  | succ n ih =>
    apply bound_bind
    · exact sampler_bound H i P _
    · intro c; exact ih (i+1) _

theorem leaf_length (p : Parsed) (kind pos : Nat) :
    (leaf p kind pos).length ≤ verifierMaxBytes := by
  simp only [leaf,BinMerkle32Leaf.leafInput]
  split <;> (try split) <;>
    simp only [List.length_cons,List.length_append,List.length_take,slice,List.length_drop] <;>
    unfold verifierMaxBytes <;> omega

theorem leaves_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (ps : List Nat) (live : Live) : ReadBound H (hashLeaves p q kind ps live) := by
  induction ps generalizing live with
  | nil => exact bound_done H _
  | cons pos rest ih =>
    apply bound_ask H _ _ (leaf_length p kind pos)
    intro d
    cases live with
    | nil => exact ih _
    | cons j tail =>
      dsimp only
      split
      · split
        · exact ih _
        · exact bound_done H _
      · exact ih _

theorem level_bound (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    ReadBound H (runLevel fuel live nodes) := by
  induction fuel generalizing live nodes with
  | zero => exact bound_done H _
  | succ fuel ih =>
    cases live with
    | nil => exact bound_done H _
    | cons iv rest =>
      cases rest with
      | nil =>
        simp only [runLevel,Bool.false_eq_true,ite_false]
        split
        · exact bound_done H _
        · apply bound_ask
          · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
          · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
      | cons j tail =>
        simp only [runLevel]
        split
        · apply bound_ask
          · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
          · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
        · split
          · exact bound_done H _
          · apply bound_ask
            · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
            · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)

theorem levels_bound (H : Bytes → State) (n : Nat) (live : Live) (nodes : Bytes) :
    ReadBound H (runLevels n live nodes) := by
  induction n generalizing live nodes with
  | zero => exact bound_done H _
  | succ n ih =>
    apply bound_bind H _ _ (level_bound H _ _ _)
    intro o
    cases o with
    | none => exact bound_done H _
    | some pair => exact ih pair.1 pair.2

theorem inPlace_bound (H : Bytes → State) (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
    ReadBound H (verifyInPlaceB n root live nodes) := by
  unfold verifyInPlaceB
  split
  · exact bound_bind H _ _ (levels_bound H _ _ _) (fun _ => bound_done H _)
  · exact bound_done H _

theorem tail_bound (H : Bytes → State) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
    ReadBound H (tailB n cap start p kind live) := by
  simp only [tailB]
  split
  · split
    · exact inPlace_bound H _ _ _ _
    · exact bound_done H _
  · exact bound_done H _

theorem slot_bound (H : Bytes → State) (n cap start : Nat) (ps : List Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ReadBound H (slotB n cap start ps p q kind) := by
  apply bound_bind H _ _ (leaves_bound H p q kind ps [])
  intro o
  cases o with
  | none => exact bound_done H _
  | some live => exact tail_bound H n cap start p kind live

theorem short_bound (H : Bytes → State) (ps : List (Program Bytes State Bool))
    (each : ∀ p ∈ ps, ReadBound H p) : ReadBound H (OraclePortShortCircuit.short ps) := by
  induction ps with
  | nil => exact bound_done H _
  | cons p ps ih =>
    apply bound_bind H _ _ (each p (by simp))
    intro ok
    cases ok with
    | false => exact bound_done H _
    | true => exact ih (fun p hp => each p (by simp [hp]))

theorem merged_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) :
    ReadBound H (verifyMergedAll p q) := by
  apply short_bound
  intro prog mem
  obtain ⟨kind,_,rfl⟩ := List.mem_map.mp mem
  exact slot_bound H _ _ _ _ p q kind

theorem decision_bound (H : Bytes → State) (s : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage) :
    ReadBound H (AspisR33.dV_aspisR33 s tr m) := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · exact bound_bind H _ _ (merged_bound H _ _) (fun _ => bound_done H _)
    · exact bound_done H _
  · exact bound_done H _

theorem verifier_bound (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    ReadBound H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf) := by
  apply bound_bind
  · exact rows_bound D _ s H pf 40 0 _
  · intro P; exact decision_bound H s _ _

/-- General list cost bound, independent of the verifier structure. -/
theorem compression_sum_bound (reads : List (Bytes × State))
    (lengths : ∀ av ∈ reads, av.1.length ≤ verifierMaxBytes) :
    (reads.map (fun av => Round132.compressionCalls av.1.length)).sum ≤
      reads.length * verifierMaxBlocks := by
  induction reads with
  | nil => simp
  | cons av rest ih =>
    have head := lengths av (by simp)
    have blocks : Round132.compressionCalls av.1.length ≤ verifierMaxBlocks := by
      simp only [verifierMaxBlocks,verifierMaxBytes,Round132.compressionCalls] at *
      omega
    have tail := ih (fun a ha => lengths a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

/-- All-input verifier bound; no new hypothesis about reads or input lengths. -/
theorem verifier_compressions (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    (((eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).1).map
      (fun av => Round132.compressionCalls av.1.length)).sum ≤ C_V := by
  apply (compression_sum_bound _ (verifier_bound D s H pub pf)).trans
  exact Nat.mul_le_mul_right verifierMaxBlocks (AspisR33.verifier_issued D s H pub pf)

theorem C_V_value : C_V = 2276439 := by norm_num [C_V,verifierMaxBlocks,verifierMaxBytes,Round132.compressionCalls]

#print axioms addr_length
#print axioms sampler_bound
#print axioms rows_bound
#print axioms leaf_length
#print axioms leaves_bound
#print axioms level_bound
#print axioms levels_bound
#print axioms inPlace_bound
#print axioms tail_bound
#print axioms slot_bound
#print axioms short_bound
#print axioms merged_bound
#print axioms decision_bound
#print axioms verifier_bound
#print axioms compression_sum_bound
#print axioms verifier_compressions
#print axioms C_V_value
end AspisRR.Round133
