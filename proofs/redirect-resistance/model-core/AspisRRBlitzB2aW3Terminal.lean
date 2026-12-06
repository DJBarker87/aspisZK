import AspisRRBlitzB2aW2Final
import AspisRRKS15Trace

/-! The terminal suffix is the Merkle-opening decision, not a sampler row.
Its read shapes are derived from the model. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS5
open AspisRR.BlitzB2a AspisRR.RealKSBridge
attribute [local instance] Classical.propDecidable

/-- Exactly the two kinds of reads in the final decision. The leaf carries
its parser's length/scan receipt; arbitrary byte strings are not admitted. -/
def TerminalAddress (a : Bytes) : Prop :=
  (∃ p : Parsed, p.wire.length = 55815 ∧ scan p.wire ∧
    ∃ kind pos : Nat, pos < 22 ∧ a = leaf p kind pos) ∨
  (∃ l r : State, a = separatedNode (children l r))

theorem inPlace_address (H : Bytes → State) (n : Nat) (root : State) (live : Live) (nodes : Bytes)
    (x : Bytes × State) (hx : x ∈ (eval H (inPlace separatedNode n root live nodes)).1) :
    TerminalAddress x.1 := by
  unfold inPlace at hx
  split at hx
  · simp only [eval_bind,eval,List.append_nil] at hx
    exact Or.inr (AspisRR.RoundKS15.levels_addr separatedNode H 18 live nodes x hx)
  · simp [eval] at hx

theorem tail_address (H : Bytes → State) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live)
    (x : Bytes × State) (hx : x ∈ (eval H (tail separatedNode n cap start p kind live)).1) :
    TerminalAddress x.1 := by
  unfold tail at hx
  dsimp only at hx
  split at hx
  · split at hx
    · exact inPlace_address H _ _ _ _ x hx
    · simp [eval] at hx
  · simp [eval] at hx

theorem merged_address (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (x : Bytes × State) (hx : x ∈ (eval H (merged separatedNode p q kind)).1) :
    TerminalAddress x.1 := by
  simp only [merged,eval_bind,List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨pos,hpos,he⟩ := hashLeaves_addr H p q kind _ [] x hx
    have hp : pos < 22 := by
      simpa only [sortedAll,List.mem_mergeSort,List.mem_range] using hpos
    exact Or.inl ⟨p,hlen,hscan,kind,pos,hp,he⟩
  · cases h : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
    | none => simp [h,eval] at hx
    | some live => exact tail_address H _ _ _ _ _ _ x (by simpa only [h] using hx)

theorem short_address (H : Bytes → State) (ps : List (Program Bytes State Bool))
    (h : ∀ p ∈ ps, ∀ x ∈ (eval H p).1, TerminalAddress x.1) :
    ∀ x ∈ (eval H (OraclePortShortCircuit.short ps)).1, TerminalAddress x.1 := by
  induction ps with
  | nil => intro x hx; simp [OraclePortShortCircuit.short,eval] at hx
  | cons p ps ih =>
    intro x hx
    simp only [OraclePortShortCircuit.short,eval_bind,List.mem_append] at hx
    rcases hx with hx | hx
    · exact h p (List.mem_cons_self ..) x hx
    · cases hp : (eval H p).2 with
      | false => simp [hp,eval] at hx
      | true =>
        exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) x (by simpa [hp] using hx)

theorem decision_address (H : Bytes → State) (stored : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (x : Bytes × State) (hx : x ∈ (eval H (decision separatedNode stored tr m)).1) :
    TerminalAddress x.1 := by
  unfold AspisRR.RoundKS14.decision at hx
  split at hx
  · split at hx
    · rename_i p q hp hq
      obtain ⟨hps,_,_⟩ := parsedS stored tr p hp
      have hlen := parsedSummed_length stored p hps
      have hscan := parseSummed_scan stored p hps
      simp only [eval_bind,eval,List.append_nil] at hx
      apply short_address H _ _ x hx
      intro prog hprog y hy
      obtain ⟨kind,_,rfl⟩ := List.mem_map.mp hprog
      exact merged_address H p q kind hlen hscan y hy
    · simp [eval] at hx
  · simp [eval] at hx

/-- A read outside the sampler-row log is a decision read, with the exact
leaf or separated-node provenance above. Acceptance is not needed. -/
theorem terminal_contact (D : Decoder) (H : Bytes → State) (i : OraclePortStoredExperimentC4.Input)
    (a : Bytes) (read : a ∈ (verifierLog D H i).map Prod.fst)
    (outside : a ∉ (rowsLog D H i).map Prod.fst) : TerminalAddress a := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp read
  unfold verifierLog AspisR33.HitMass.verifier AspisR33.Decision.verifier at hz
  rw [eval_bind] at hz
  rcases List.mem_append.mp hz with hrow | htail
  · exact (outside (List.mem_map.mpr ⟨z,hrow,eq⟩)).elim
  · rw [← eq]
    exact decision_address H _ _ _ z htail

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.inPlace_address
#print axioms AspisRR.BlitzB2aW3.inPlace_address
#check AspisRR.BlitzB2aW3.tail_address
#print axioms AspisRR.BlitzB2aW3.tail_address
#check AspisRR.BlitzB2aW3.merged_address
#print axioms AspisRR.BlitzB2aW3.merged_address
#check AspisRR.BlitzB2aW3.short_address
#print axioms AspisRR.BlitzB2aW3.short_address
#check AspisRR.BlitzB2aW3.decision_address
#print axioms AspisRR.BlitzB2aW3.decision_address
#check AspisRR.BlitzB2aW3.terminal_contact
#print axioms AspisRR.BlitzB2aW3.terminal_contact
