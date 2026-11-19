import AspisRR165Accepted
import AspisRR158Witness

/-! Conservative all-input MODEL verifier compression bound. The transcript
uses bounded Addr 131072; Merkle leaves have at most 514 bytes and parents
65. Issued reads, including cached reads and rejection prefixes, are charged.
No emitted-code or client refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.Routing
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1 AspisOneTx
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

def ReadBound {O : Type} (H : Bytes → State) (p : Program Bytes State O) : Prop :=
  ∀ av ∈ (eval H p).1, av.1.length ≤ 4096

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
    (f : State → Program Bytes State O) (ha : a.length ≤ 4096)
    (hf : ∀ v, ReadBound H (f v)) : ReadBound H (.ask a f) := by
  intro av mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact ha
  · exact hf _ av h


/-- A syntactic address bound, used only to inspect the existing sampler. -/
def Short {C : Type} : Sampler (Addr SelectedTranscriptParams.L) State C → Prop
  | .done _ => True
  | .ask a k => a.toBytes.length ≤ 4096 ∧ ∀ s, Short (k s)
  | .multi _ _ _ _ => False

private theorem short_eval {C : Type} (H : Addr SelectedTranscriptParams.L → State)
    (s : Sampler (Addr SelectedTranscriptParams.L) State C) (h : Short s) :
    ∀ av ∈ (eval H s.toProgram).1, av.1.toBytes.length ≤ 4096 := by
  induction s with
  | done c => simp [Sampler.toProgram,eval]
  | ask a k ih =>
    intro av mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact ih _ (h.2 _) av mem
  | multi _ _ _ _ _ => exact False.elim h

private theorem squeeze_length (s : State) :
    (squeezeA SelectedTranscriptParams.params s).toBytes.length = 33 := by
  simp [squeezeA,Addr.toBytes_ofBytes,squeeze,bytes_length]

private theorem advance_length (s : State) :
    (advanceA SelectedTranscriptParams.params s).toBytes.length = 33 := by
  simp [advanceA,Addr.toBytes_ofBytes,advance,bytes_length]

private theorem absorb_length (s : State) (m : SelectedTranscriptParams.Message) (l : AspisV8R19.DuplexFrames.Byte) :
    (absorbA SelectedTranscriptParams.params s l m.val m.property).toBytes.length ≤ 4096 := by
  have h := m.property
  simp only [absorbA,Addr.toBytes_ofBytes,absorb,List.length_append,bytes_length,
    List.length_cons,List.length_nil]
  dsimp only [SelectedTranscriptParams.D] at h
  omega

private theorem short_chain {C : Type} (out : List State → List State → C)
    (n : Nat) (s : State) (bs xs : List State) :
    Short (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs) := by
  induction n generalizing s bs xs with
  | zero => trivial
  | succ n ih =>
    simp only [QuerySampler.chain,Short,squeeze_length,advance_length]
    exact ⟨by omega,fun _ => ⟨by omega,fun _ => ih _ _ _⟩⟩

private theorem short_sampler (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    Short (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)) := by
  cases i with
  | zero =>
    cases hm : LiteralTranscript.erase m with
    | initial root =>
      simp only [UnifiedSampler.samp,DuplexSamplers.initial,Short]
      refine ⟨?_,fun s => ⟨?_,fun t => ⟨?_,fun _ => ⟨?_,fun _ => trivial⟩⟩⟩⟩
      · rw [PublicInitFrame.addr,Addr.toBytes_ofBytes,PublicInitFrame.frame_length]
        exact pub
      · rw [PublicInitFrame.row0_bytes]
        simp [bytes_length]
      · rw [squeeze_length]; omega
      · rw [advance_length]; omega
    | payload msg =>
      simp [UnifiedSampler.samp,UnifiedSampler.invalid,Short,squeeze_length]
  | succ i =>
    cases hm : LiteralTranscript.erase m with
    | initial root =>
      simp [UnifiedSampler.samp,UnifiedSampler.invalid,Short,squeeze_length]
    | payload msg =>
      have absorbBound : (UnifiedSampler.absorb SelectedTranscriptParams.params (i+1)
          (LiteralTranscript.erasePrefix P) msg).toBytes.length ≤ 4096 :=
        absorb_length _ msg _
      simp only [UnifiedSampler.samp]
      split
      · simp only [DuplexSamplers.reseeded,Short,squeeze_length,advance_length]
        refine ⟨absorbBound,fun _ => ⟨by omega,fun _ => ⟨by omega,fun _ => ⟨?_,fun _ => trivial⟩⟩⟩⟩
        rw [OpeningReseedFrame.addr_length]; omega
      · split
        · exact ⟨absorbBound,fun _ => short_chain _ _ _ _ _⟩
        · simp only [DuplexSamplers.plain,Short,squeeze_length,advance_length]
          exact ⟨absorbBound,fun _ => ⟨by omega,fun _ => ⟨by omega,fun _ => trivial⟩⟩⟩

theorem sampler_bound (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    ReadBound H (LiteralByteSampler.samp i P m).toProgram := by
  intro av mem
  rw [LiteralByteSampler.eval_eq] at mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact short_eval _ _ (short_sampler i P m pub) a ha

theorem rows_bound (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (s : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (P : LiteralTranscript.Prefix)
    (pub : 75 + P.statement.pubBytes.length ≤ 4096) :
    ReadBound H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) s pf n i P) := by
  induction n generalizing i P with
  | zero => exact bound_done H P
  | succ n ih =>
    apply bound_bind
    · exact sampler_bound H i P _ pub
    · intro c; exact ih (i+1) _ pub

theorem leaf_length (p : Parsed) (kind pos : Nat) :
    (leaf p kind pos).length ≤ 4096 := by
  simp only [leaf,BinMerkle32Leaf.leafInput]
  split <;> (try split) <;>
    simp only [List.length_cons,List.length_append,List.length_take,slice,List.length_drop] <;>
    omega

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
          · rw [BinMerkle32Path.nodeInput_length]; omega
          · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
      | cons j tail =>
        simp only [runLevel]
        split
        · apply bound_ask
          · rw [BinMerkle32Path.nodeInput_length]; omega
          · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
        · split
          · exact bound_done H _
          · apply bound_ask
            · rw [BinMerkle32Path.nodeInput_length]; omega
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
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (size : 75 + pub.pubBytes.length ≤ 4096) :
    ReadBound H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf) := by
  apply bound_bind
  · exact rows_bound D _ s H pf 40 0 _ size
  · intro P; exact decision_bound H s _ _


/-- The accepted witness disproves issuance of the whole stored wire, even
as a contiguous part of a larger input. This statement does not settle
routing of each individual 32-byte window of that wire. -/
theorem accepted_no_whole_stored (D : LiteralByteProtocol.Decoder) :
    AspisRefine.Transport.ModelAccepts D AspisRefine.HonestCausalSchedule.H (Round158.acceptedInput D) ∧
    ∀ av ∈ (eval AspisRefine.HonestCausalSchedule.H
      (AspisR33.Decision.verifier D (Round158.acceptedInput D).stored
        (AspisR33.dV_aspisR33 (Round158.acceptedInput D).stored)
        (Round158.acceptedInput D).statement (Round158.acceptedInput D).proof)).1,
      ¬ ∃ pre post : Bytes, av.1 = pre ++ (Round158.acceptedInput D).stored ++ post := by
  refine ⟨Round158.acceptedInput_accepts D,?_⟩
  obtain ⟨p,parsed,_⟩ := Round158.acceptedInput_parse D
  have len : (Round158.acceptedInput D).stored.length = 55815 := by
    rw [← (parseSummed_header _ _ parsed).2]
    exact parsedSummed_length _ _ parsed
  have size : 75 + (Round158.acceptedInput D).statement.pubBytes.length ≤ 4096 := by
    change 75 + (AspisRefine.HonestPublic.protocolPublic AspisRefine.HonestSpend.explicitData).pubBytes.length ≤ 4096
    rw [AspisRefine.HonestPublic.protocolPublic_bytes,AspisRefine.HonestPublic.bytes_length]
    omega
  intro av mem ⟨pre,post,eq⟩
  have bound := verifier_bound D _ AspisRefine.HonestCausalSchedule.H _ _ size av mem
  rw [eq,List.length_append,List.length_append,len] at bound
  omega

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
#print axioms accepted_no_whole_stored
end AspisRR.Round165.Routing
end
