import AspisRR132WindowBudget
import AspisRR64MissingLabelSHA2

/-! The old preimage arm supplies a hidden label in the INPUT of its first
terminal parent read, not in its salted-leaf input. Target-instance visibility
is retained exactly; this is not a global inventory/source-history attachment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round132
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
open BinMerkle32Path OraclePortCompactDraft OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

/-- Symbolic enumeration only. No State-sized list is evaluated. Visibility
is the OLD event's exact same-instance KnownLabel, including every root. -/
def shownFor (calls : List (Invocation SRun)) (id : CommitmentId) : List State :=
  (Finset.univ.toList : List State).filter (Round59.KnownLabel calls id)

theorem mem_shownFor (calls : List (Invocation SRun)) (id : CommitmentId) (l : State) :
    l ∈ shownFor calls id ↔ Round59.KnownLabel calls id l := by
  simp [shownFor]

/-- Both child-major slots are literal, in-bounds byte windows. -/
theorem parent_contains (children : Children) (slot : Fin 2) :
    Round56.SuppliedLabel (nodeInput children) (children slot) := by
  have eta : (![children 0,children 1] : Children) = children := by
    funext i; fin_cases i <;> rfl
  rw [← eta,Round51.node_address]
  fin_cases slot
  · refine ⟨1,?_,?_⟩
    · simp [Fixed.nodeAddress,bytes_length]
    · simp [Fixed.nodeAddress,bytes_length]
  · refine ⟨33,?_,?_⟩
    · simp [Fixed.nodeAddress,bytes_length]
    · simp [Fixed.nodeAddress,bytes_length,List.drop_append]

/-- A nonempty authenticated path queries a parent input containing the
starting digest. No assumption about that digest being in the proof bytes. -/
theorem path_parent_window (H : Bytes → State) (log : List (Bytes × State))
    (a : Bytes) (label : State) {ss : List (Fin 2)} (path : Path ss)
    (nonempty : ss ≠ []) (answer : H a = label)
    (recorded : RecordedInputs H log (BinMerkle32Leaf.fullTrace H path a)) :
    ∃ input value, (input,value) ∈ log ∧ Round56.SuppliedLabel input label := by
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | @cons slot slots siblings tail =>
    let input := nodeInput (fillChild slot siblings (H a))
    refine ⟨input,H input,recorded input (by
      simp [BinMerkle32Leaf.fullTrace,inputTrace,input]),?_⟩
    have hit := parent_contains (fillChild slot siblings (H a)) slot
    simpa [input,fillChild,answer] using hit

/-- Exact deterministic old-arm routing to a verifier parent window. This
retains the same parsed proof, owning LeafRead, instance, and visibility test.
The HiddenLabelQuery inventories here are explicitly TARGET-INSTANCE scoped;
they are not claimed to be the full chronological campaign inventory. -/
theorem preimage_terminal_hidden_query (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (candidate : Round56.Candidate D z p q kind k v)
    (preimage : Round64.PreimageAt D z p kind v id t) :
    ∃ event l, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      Round131.HiddenLabelQuery
        ((Round64.terminal D z).1.map (fun av => (.verifier,av.1)))
        (fun _ => [l.label]) (fun _ => shownFor z.2.2.2 id) := by
  obtain ⟨_,accepted,pos,event,l,bound,read,hi,_,address,mem,unseen⟩ := preimage
  obtain ⟨p',q',parsed,paths⟩ := Round51.accepted_paths D (.done z.2.1.1)
    (Round56.oracle z) accepted
  have same : p' = p := Option.some.inj (parsed.symm.trans candidate.1)
  subst p'
  obtain ⟨path,_,recorded⟩ := paths kind candidate.2.2.1 pos bound
  have answer : Round56.oracle z (leaf p kind pos) = l.label := by
    exact (FS.eval_consistent (Round56.oracle z) _ _ mem).symm
  have nonempty : BinMultiproof.slots 18 (index q' kind pos) ≠ [] := by
    simp [BinMultiproof.slots]
  obtain ⟨input,value,logged,window⟩ := path_parent_window
    (Round56.oracle z) (Round64.terminal D z).1 (leaf p kind pos) l.label
    path nonempty answer recorded
  have mapped : (Origin.verifier,input) ∈
      (Round64.terminal D z).1.map (fun av => (Origin.verifier,av.1)) :=
    List.mem_map.mpr ⟨(input,value),logged,rfl⟩
  obtain ⟨offset,hat⟩ := List.mem_iff_getElem?.mp mapped
  refine ⟨event,l,read,hi,offset,.verifier,input,l.label,hat,?_,by simp,?_,window⟩
  · simp [Round80.NonHonest]
  · exact fun shown => unseen ((mem_shownFor _ _ _).mp shown)

#print axioms mem_shownFor
#print axioms parent_contains
#print axioms path_parent_window
#print axioms preimage_terminal_hidden_query
end AspisRR.Round132
