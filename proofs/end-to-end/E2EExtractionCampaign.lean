import E2EExtractionRestated
import E2ENativeDebitsJoin

/-!
# E2EExtractionCampaign — the restated extraction premise on the M-F1-3 event

Eighth pass.  The extraction premise of a terminal root (`ExtractedCtx` at its forward context) is
exactly the M-F1-3 event "not `rustFails`" for a campaign submission whose context is that
terminal's verifier context: `AspisE2E.Verifier.not_rustFails_extracts_valid` gives the decoded public
and `Rspend` witness at `callerImage d c`, and `stage2_entry`-side acceptance gives
`EntryImage c (callerImage d c)`.  The failure mass is bounded by `rustCampaignMass`, then by the
same two bounds as `native_debits_backed_unaided{,_with_kappa}`; no second event.

Alignment (`TerminalCampaignAligned`, a premise of the same kind as `NativeCampaignAligned`): each
terminal verifier context is the context of some campaign submission, with verdict true, at the same oracle `H`.
That alignment is NOT derived here from the M-F1-6 sequence; see the Eighth pass section of `E2E-F16-RESULT.md`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ExtractionCampaign

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-- Every terminal verifier context in `cs` is the context of a campaign submission in `runs`,
and the Rust verdict at the oracle `H` is true on it. -/
def TerminalCampaignAligned (H : Bytes → State) (cs : List EntryContext)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ∀ c ∈ cs, ∃ r ∈ runs, r.context = c ∧ rustVerdict H c = true

private theorem shadow_reply_eq'
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

/-- On `(H, coins)` avoiding `rustFails` (the M-F1-3 event), every aligned terminal context carries the
extractor output: the premise `ExtractedCtx` of the restated support. -/
theorem extractedCtx_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input) (H : Bytes → State)
    (cs : List EntryContext) (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hAl : TerminalCampaignAligned H cs runs)
    (hRep : ∀ r ∈ runs, r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins) :
    ∀ c ∈ cs, ExtractedCtx c := by
  intro c hc
  obtain ⟨r, hr, hrc, hv⟩ := hAl c hc
  subst hrc
  have hacc : r.reply = true := (hRep r hr).trans hv
  obtain ⟨decoded, w, hd, hrs⟩ := AspisE2E.Verifier.not_rustFails_extracts_valid D d runs coins hno r hr hacc
  have hFilt : callerFilter r.context = false := by
    cases hS : callerFilter r.context with
    | false => rfl
    | true =>
      have hf := callerFilter_verdict_false r.context hS H
      rw [hv] at hf
      cases hf
  exact ⟨callerImage d r.context, decoded, w, callerImage_spec d r.context hFilt, hd, hrs⟩

/-- Failure event at `(H, coins)`: some aligned terminal context lacks the extractor output. -/
def extractionBad (ctxs : (Bytes → State) → List EntryContext)
    (H : Bytes → State) (_coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ ∀ c ∈ ctxs H, ExtractedCtx c

/-- Exact failure mass over the uniform oracle on `embDomainF` (extended by `g`) and the extractor coins:
same space as `e2eNativeDebitsFailureMass`. -/
def extractionFailureMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ctxs : (Bytes → State) → List EntryContext) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (extractionBad ctxs
        (extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g) coins)))

theorem extraction_failure_le_rustCampaignMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ctxs : (Bytes → State) → List EntryContext)
    (hAligned : ∀ H, TerminalCampaignAligned H (ctxs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    extractionFailureMass D d adv k ctxs g ≤ AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  unfold extractionFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
  refine mean_mono fun h => mean_mono fun coins => ?_
  set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
  have hImp : extractionBad ctxs H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
    intro hBad
    by_contra hNo
    apply hBad
    exact extractedCtx_of_not_rustFails D d H (ctxs H) (campaignRuns D d adv k H) coins (hAligned H)
      (fun r hr => shadow_reply_eq' _ _ adv H k [] [] [] r hr) hNo
  unfold indicator
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (hImp h1) h2
  · exact zero_le_one
  · exact le_refl 0

/-- Absorbed bound: except with probability `(Q + k) / 2^100` (the M-F1-3 bound), every aligned terminal
context carries the extractor output. -/
theorem terminal_extraction_except_prob
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ctxs : (Bytes → State) → List EntryContext)
    (hAligned : ∀ H, TerminalCampaignAligned H (ctxs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    extractionFailureMass D d adv k ctxs g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 :=
  le_trans (extraction_failure_le_rustCampaignMass D d adv k ctxs hAligned g)
    (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)

/-- Unabsorbed form: `(Q + k) / 2^100 + kappa (Q + 1111 k)`, i.e. `+ 6 (Q + 1111 k)^2 / 2^256`. -/
theorem terminal_extraction_except_prob_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ctxs : (Bytes → State) → List EntryContext)
    (hAligned : ∀ H, TerminalCampaignAligned H (ctxs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    extractionFailureMass D d adv k ctxs g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) :=
  le_trans (extraction_failure_le_rustCampaignMass D d adv k ctxs hAligned g)
    (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve adv k Q hk budget g)

/-- Composition with the restated per-root premise: if the forward context of a terminal root is one of
the aligned contexts, the extraction half of `TerminalRootAcceptanceSupportF` holds for it whenever the
event avoids `extractionBad`. -/
theorem extractedCtx_forward_of_not_bad
    (ctxs : (Bytes → State) → List EntryContext) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (hOk : ¬ extractionBad ctxs H coins)
    (c : EntryContext) (hc : c ∈ ctxs H) : ExtractedCtx c := by
  unfold extractionBad at hOk
  exact (not_not.mp hOk) c hc

#print axioms extractedCtx_of_not_rustFails
#print axioms extraction_failure_le_rustCampaignMass
#print axioms terminal_extraction_except_prob
#print axioms terminal_extraction_except_prob_with_kappa

end AspisE2E.ExtractionCampaign
end
