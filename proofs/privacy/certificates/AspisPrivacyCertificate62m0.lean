import AspisPrivacyCertificate62l1
import AspisPrivacyCertificate62k1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The output selector accepts only a faithful reconstruction whose pairs
already occur in the internal trace. This is a definition, not an adopted row. -/
def Candidate62 (es : Trace62) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (answers : List State) : Prop :=
  ∀ e ∈ reconstructReads62 (traceHash62 es) x p variant pv nonce answers,
    traceHash62 es e.1 = e.2 ∧ e ∈ es.map (fun ev => (ev.1.2,ev.2))

/-- A pure internal selector. The fallback emits an empty decoder list. -/
def selectReads62 (es : Trace62) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) : List (Bytes × State) :=
  if existsCandidate : ∃ answers, Candidate62 es x p variant pv nonce answers then
    reconstructReads62 (traceHash62 es) x p variant pv nonce (Classical.choose existsCandidate)
  else []

/-- No selected replay pair introduces an address or answer absent from the
original internal trace. No extra hypothesis is required. -/
theorem selectReads_sub62 (es : Trace62) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) :
    ∀ e ∈ selectReads62 es x p variant pv nonce, e ∈ es.map (fun ev => (ev.1.2,ev.2)) := by
  unfold selectReads62
  split_ifs with existsCandidate
  · intro e he
    exact (Classical.choose_spec existsCandidate e he).2
  · simp only [List.not_mem_nil,false_implies,implies_true]

/-- ADDED named premise `candidate_added` supplies one faithful reconstruction.
Uniqueness discharges dependence on the selector's classical choice. -/
theorem selectReads_eq62 (es : Trace62) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (answers : List State)
    (candidate_added : Candidate62 es x p variant pv nonce answers) :
    selectReads62 es x p variant pv nonce =
      reconstructReads62 (traceHash62 es) x p variant pv nonce answers := by
  have existsCandidate : ∃ ans, Candidate62 es x p variant pv nonce ans := ⟨answers,candidate_added⟩
  rw [selectReads62,dif_pos existsCandidate]
  have other := Classical.choose_spec existsCandidate
  have transcriptEq := transcript_unique62 (traceHash62 es) x p (Classical.choose existsCandidate) answers
    (fun e he => (other e (by
      simp only [reconstructReads62,List.mem_append]; tauto)).1)
    (fun e he => (candidate_added e (by
      simp only [reconstructReads62,List.mem_append]; tauto)).1)
  simp only [reconstructReads62,transcriptEq,leafReads10]

/-- The call's observable result, with its replay selected from its own
internal trace. Publication indices and terminal tags are retained. -/
def emit62 {C D Pi : Type} (s : CallInputs21 C D) (publish0 : Publication → Pi)
    (r : Trace62 × CallResult21) : Observation31 (Pi × List (Bytes × State)) :=
  match r.2.outcome with
  | .terminal tag => .inl tag
  | .published k p => if hk : k < CallLawPivot.K then
      .inr (some (⟨k,hk⟩,(publish0 p,selectReads62 r.1 s.publicInput p s.variant
        (traceHash62 r.1 s.publicInput.pubBytes) (s.data k).coins.1))) else .inr none
  | _ => .inr none

/-- Every decoder-visible pair is an original read, including all replay asks. -/
theorem emit_reads_sub62 {C D Pi : Type} (s : CallInputs21 C D) (publish0 : Publication → Pi)
    (r : Trace62 × CallResult21) :
    ∀ e ∈ outputReads62 (emit62 s publish0 r), e ∈ r.1.map (fun ev => (ev.1.2,ev.2)) := by
  unfold emit62
  cases r.2.outcome <;> simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]
  split_ifs
  · exact selectReads_sub62 _ _ _ _ _ _
  · simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]

#print axioms selectReads_sub62
#print axioms selectReads_eq62
#print axioms emit_reads_sub62
end PTOP.AspisPrivacyCertificate62
