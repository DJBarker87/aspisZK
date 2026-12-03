import RplPremFixBPredDraw

/-! Adapter-level `DeliveredTranscriptPred` lemma for `ManySpend.Rpl.adapterProgram`. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.FixB
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisR1
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.RplPrem ManySpend.RplPrem.B2a ManySpend.RplPrem.Grammar ManySpend.RplPrem.Labels
open PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

private theorem toInput_wire_statement (serialize : PVSim.Causal.Serializer8)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (x : AspisRR.Public) (pub : PVSim.Causal.Publication) (nonce : State) :
    (toInput parse (ManySpend2.AspisPublication.wire serialize x pub nonce)).statement = x := rfl

private theorem allOut_iff_returns {R : Type} (p : HonestCall.Program Bytes State R) (P : R → Prop) :
    AllOut P p ↔ ∀ r, AspisRR.RealDelivered.returns p r → P r := by
  induction p with
  | done r =>
    constructor
    · intro h r' hr'; cases hr'; exact h
    · intro h; exact h r rfl
  | ask q next ih =>
    constructor
    · intro h r ⟨a, ha⟩; exact (ih a).mp (h a) r ha
    · intro h a; exact (ih a).mpr (fun r hr => h r ⟨a, hr⟩)

private theorem returns_readTasks_bind {R : Type} (tasks : List Task)
    (f : TreeReader → HonestCall.Program Bytes State R)
    (P : R → Prop) (hf : ∀ tr r, AspisRR.RealDelivered.returns (f tr) r → P r)
    (tr : TreeReader) (r : R)
    (h : AspisRR.RealDelivered.returns ((readTasks tasks tr).bind f) r) : P r := by
  induction tasks generalizing tr with
  | nil => exact hf tr r h
  | cons task rest ih =>
    obtain ⟨a, ha⟩ := h
    exact ih (setLabel tr task.target a) ha

section AdapterPred
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions finiteReader publicTCReader

private theorem mem_attemptLabels_of_transcript
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) {s : State}
    (hs : s ∈ transcriptAnswersX (publicTCReader (tape j).tc)) :
    s ∈ attemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape j := by
  unfold attemptLabels
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hs)))

theorem adapter_transcript_pred
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (x : AspisRR.Public) (ss : WalletStore) (pc : PC50)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    AllOut (fun w : (HonestCall.Reply Wire × Patch Bytes State) × WalletStore =>
      match w.1.1 with
      | some pub => ∀ qa ∈ w.1.2,
          TranscriptFrame40 (toInput parse pub).statement qa.1 →
          ¬ HeadShape BindingShape qa.1 →
          ¬ (∃ root, qa.1 = AspisRR.Fixed.semanticStartAddress (toInput parse pub).statement root) →
          ∀ s, duplexPred qa.1 = some s →
            s ∈ allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape
      | none => True)
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss pc tape dig) := by
  rw [allOut_iff_returns]
  intro w hw
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x ss) pc dig id tape with
  | inl tag =>
    have hfail := (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x ss pc tape dig
      (fun j p l h => by rw [ho] at h; cases h) w hw).1
    rw [hfail]; trivial
  | inr op =>
    cases op with
    | none =>
      have hfail := (adapter_failed_empty_patch pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss pc tape dig
        (fun j p l h => by rw [ho] at h; cases h) w hw).1
      rw [hfail]; trivial
    | some z =>
      obtain ⟨j, pub, replay⟩ := z
      unfold adapterProgram at hw
      dsimp only at hw
      rw [ho] at hw
      obtain ⟨hacc, hrec⟩ := callDraw_records_and_accepted pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 (adapterView variant available x ss)
        pc dig tape j pub replay ho
      refine returns_readTasks_bind (treeTasks pub) _
        (fun w : (HonestCall.Reply Wire × Patch Bytes State) × WalletStore =>
          match w.1.1 with
          | some pub' => ∀ qa ∈ w.1.2,
              TranscriptFrame40 (toInput parse pub').statement qa.1 →
              ¬ HeadShape BindingShape qa.1 →
              ¬ (∃ root, qa.1 = AspisRR.Fixed.semanticStartAddress (toInput parse pub').statement root) →
              ∀ s, duplexPred qa.1 = some s →
                s ∈ allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint tape
          | none => True)
        (fun tr' w' hw' => ?_) _ w hw
      cases hw'
      dsimp only [toInput_wire_statement]
      intro qa hqa htf hnohead hnostart s hs
      simp only [List.mem_append] at hqa
      rcases hqa with (htr | hhd) | htop
      · have hmem_tc := transcriptLogX_duplexPred x (replacePublication tr' pub)
          (publicTCReader (tape j).tc) hrec hacc htr hnostart hs
        exact mem_allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint
          tape j (mem_attemptLabels_of_transcript pivot g base words layout tower ext terminal
            queryPoint foldPoint tape j hmem_tc)
      · exact False.elim (hnohead (head_classified x (adapterView variant available x ss).variant
          dig (publicCoins pc j.val).1 tr' qa hhd))
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp htop
        exact False.elim (nodeAddress_not_transcriptFrame40 x _ _ htf)

end AdapterPred
end ManySpend.RplPrem.FixB
end
#print axioms ManySpend.RplPrem.FixB.adapter_transcript_pred
