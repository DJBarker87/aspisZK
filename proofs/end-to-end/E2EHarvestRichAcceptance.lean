import E2EPortHG1MorningLabelledPreciseGap
import E2EHarvestRichNovel
import E2EPortHG1MorningLabelledGap

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std
open FS FS2 AspisRefine AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad
open AspisE2E.PortH.G1.ReplyCut

attribute [local irreducible] R0C.V3.hitsChain3

private theorem retained_sourceLabel
    (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat) (h : History Bytes State EntryContext FeedbackSymbol)
    (r : Record Bytes State EntryContext FeedbackSymbol)
    (member : r ∈ (eval H (simulate V sourceLabel adv n h)).2) :
    r.reply.2 = sourceLabel r.context r.log r.reply.1 := by
  induction n generalizing h with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | later
    · subst r
      rfl
    · exact ih _ later


open AspisRR.RoundKS2
open AspisBlitzRustEmb (rustRunView rustFails)
local notation "Row" => Submission Bytes State EntryContext Bool
local notation "Bank" => GSConcreteByteDecoderBank.RawCoins

/-- The comparison concerns inputs to extraction, before decoder coins are drawn. -/
def sameInputs (D : LiteralByteProtocol.Decoder) (d : Input) (x y : Row) : Prop :=
  let X := view (rustRunView d x)
  let Y := view (rustRunView d y)
  X.2.2 = Y.2.2 ∧ X.2.1.1 = Y.2.1.1 ∧
    AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D X =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D Y

theorem node_transfer (D : LiteralByteProtocol.Decoder) (d : Input) (x y : Row)
    (same : sameInputs D d x y) (coins : Bank)
    (failed : AspisRR.RoundKSC2.nodeFails D (rustRunView d x) coins) :
    AspisRR.RoundKSC2.nodeFails D (rustRunView d y) coins := by
  obtain ⟨bit,key,words⟩ := same
  unfold AspisRR.RoundKSC2.nodeFails at failed
  rw [bit,key,words] at failed
  exact failed

def newAcceptance (D : LiteralByteProtocol.Decoder) (d : Input) (B : Nat)
    (actual : List Row) (H : Oracle)
    (model : List (Record Bytes State EntryContext FeedbackSymbol)) : Prop :=
  ∃ prior r rest tail,
    model = prior ++ r :: rest ∧
    actual = prior.map Record.verdict ++ r.verdict :: tail ∧
    r ∈ model.take (B-1) ∧ negativeObservationGap H [r] ∧
    ∃ x ∈ tail, x.reply = true ∧ ∀ y ∈ model.map Record.verdict, ¬ sameInputs D d x y

theorem new_or_covered
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat) (coins : Bank) :
    let actual := (shadow V (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H n History.empty).map Record.verdict
    let model := (eval H (simulate V sourceLabel adv n History.empty)).2
    rustFails D d actual coins →
    rustFails D d (model.map Record.verdict) coins ∨
      (∃ r ∈ model, rustVerdict H r.context ≠ r.reply.1) ∨
      newAcceptance D d n actual H model := by
  intro actual model hit
  obtain ⟨x,mem,failed⟩ := hit
  by_cases covered : ∃ y ∈ model.map Record.verdict, sameInputs D d x y
  · obtain ⟨y,hy,agree⟩ := covered
    exact .inl ⟨y,hy,node_transfer D d x y agree coins failed⟩
  have absent : x ∉ model.map Record.verdict := fun hx => covered ⟨x,hx,rfl,rfl,rfl⟩
  rcases fork_before_row V sourceLabel (fun c => encodeFeedback (translatedFeedback H c))
    (fun symbol => decide (symbol = 1)) adv H n History.empty x mem absent with
    ⟨r,member,bad⟩ | ⟨prior,r,rest,tail,m,a,early,sameBit,diff,later⟩
  · have actualBit := sourceFeedbackProgram_verdict D d ContractAny H r.context
    rw [(sourceFeedbackProgram_exact H r.context).1] at actualBit
    exact .inr (.inl ⟨r,member,fun eq => bad (actualBit.trans eq)⟩)
  have member : r ∈ model := List.mem_of_mem_take early
  have consistent := submission_log_consistent V sourceLabel adv H n History.empty
    (fun _ absent => False.elim (List.not_mem_nil absent)) r member
  have label := retained_sourceLabel V adv H n History.empty r member
  have gap : encodeFeedback (translatedFeedback H r.context) ≠ sourceLabel r.context r.log r.reply.1 :=
    fun equal => diff (equal.trans label.symm)
  have actualBit := sourceFeedbackProgram_verdict D d ContractAny H r.context
  rw [(sourceFeedbackProgram_exact H r.context).1] at actualBit
  have agrees := actualBit.symm.trans sameBit
  obtain ⟨negative, cut, address⟩ := sourceLabel_same_verdict_gap D d ContractAny H r.context
    r.log r.reply.1 consistent agrees gap
  have sourceNegative := agrees.trans negative
  rw [negative] at gap
  exact .inr (.inr ⟨prior,r,rest,tail,m,a,early,
    ⟨r,List.mem_cons_self,sourceNegative,negative,cut,address,diff,
      negative_gap_requires_outer_stop D d ContractAny H r.context r.log sourceNegative gap⟩,
    x,later,failed.1,fun y hy same => covered ⟨y,hy,same⟩⟩)

#print axioms new_or_covered
end AspisE2E.PortH.G1.Labelled
