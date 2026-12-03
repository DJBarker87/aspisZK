import AspisRRBlitzB2cPrefix
import AspisRRRealReuseKS

/-! A checked strict-prefix selector and an explicit reduction of hRt.
The four residuals below are OPEN, independent deterministic obligations, not
assumptions packaged into a provider structure. RootData contains data only.
No claim is made that an arbitrary ProgProvider satisfies them. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2c
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisR1.OraclePortStoredExperimentC4 (Input)
attribute [local instance] Classical.propDecidable

/-- This function has no oracle-answer or suffix argument. Invalid proposals
are discarded, so validity is unconditional; completeness is a separate issue. -/
def checkedSelector (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) : Option Req :=
  (raw log a).bind fun g => if ValidReq 264 log g then some g else none

theorem checkedSelector_valid (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) (g : Req)
    (chosen : checkedSelector raw log a = some g) : ValidReq 264 log g := by
  unfold checkedSelector at chosen
  cases h : raw log a with
  | none => simp only [h, Option.bind_none] at chosen; contradiction
  | some r =>
    simp only [h, Option.bind_some] at chosen
    split at chosen
    · rename_i valid
      cases chosen
      exact valid
    · contradiction

theorem checkedSelector_preserves (raw : List (Bytes × State) → Bytes → Option Req)
    (log : List (Bytes × State)) (a : Bytes) (g : Req)
    (chosen : raw log a = some g) (valid : ValidReq 264 log g) :
    checkedSelector raw log a = some g := by
  simp only [checkedSelector, chosen, Option.bind_some, if_pos valid]

/-- A candidate witness, not a proof-carrying interface or selector. -/
structure RootData where
  cut : Nat
  read : Bytes × State
  req : Req
  states : Fin 8 → State
  blocks : Fin 8 → State

/-- Exact log receipt without any inventory/coverage assertion. -/
def RootTrace {O : Type} (v : View Bytes State O) (w : RootData) : Prop :=
  v.1[w.cut]? = some w.read ∧ ChainReceipt w.req.absorb w.states w.blocks v

/-- No squeeze has been answered in the selected strict prefix. -/
def FreshCut {O : Type} (v : View Bytes State O) (w : RootData) : Prop :=
  ∀ i, RealCaseR.prefixTable (v.1.take w.cut) (Fixed.challengeInput (w.states i)) = none

/-- The proposal identifies the same absorb and inventory using the prefix only.
Framing, prior absorb read and cardinality are explicit, not assumed from shape. -/
def PrefixProposal {O : Type} (raw : List (Bytes × State) → Bytes → Option Req)
    (v : View Bytes State O) (w : RootData) : Prop :=
  raw (v.1.take w.cut) w.read.1 = some w.req ∧ ValidReq 264 (v.1.take w.cut) w.req

/-- Deterministic assembly into precisely the event consumed by caseR_union. -/
theorem eventAt_of_parts {O : Type} (raw : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (v : View Bytes State O) (w : RootData)
    (tr : RootTrace v w) (fresh : FreshCut v w) (proposal : PrefixProposal raw v w)
    (inside : Round102.RawScannerInside w.req.inv w.blocks)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v) :
    EventAt (checkedSelector raw) iv Q [] w.cut v := by
  refine ⟨w.read, w.req, tr.1, ?_, ?_⟩
  · simpa only [List.nil_append] using
      checkedSelector_preserves raw _ _ _ proposal.1 proposal.2
  · change ∃ states blocks,
      ChainReceipt w.req.absorb states blocks
        (([] ++ v.1.take w.cut) ++ v.1.drop w.cut, v.2) ∧
      (∀ i, RealCaseR.prefixTable ([] ++ v.1.take w.cut)
        (Fixed.challengeInput (states i)) = none) ∧
      firstReads emptyTable (([] ++ v.1.take w.cut) ++ v.1.drop w.cut) ≤ Q ∧
      ¬ BinCombinedMerkleCollision.Coll iv Q
        ((([] ++ v.1.take w.cut) ++ v.1.drop w.cut, v.2) : View Bytes State O) ∧
      Round102.RawScannerInside w.req.inv blocks
    simpa only [List.nil_append, List.take_append_drop, Prod.mk.eta] using
      (show ∃ states blocks, ChainReceipt w.req.absorb states blocks v ∧
        (∀ i, RealCaseR.prefixTable (v.1.take w.cut)
          (Fixed.challengeInput (states i)) = none) ∧
        firstReads emptyTable v.1 ≤ Q ∧ ¬ BinCombinedMerkleCollision.Coll iv Q v ∧
        Round102.RawScannerInside w.req.inv blocks from
          ⟨w.states, w.blocks, tr.2, fresh, budget, clean, inside⟩)

section Lane
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
variable (data : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → RootData)
variable (raw : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)

/-- Common scope of each named residual: only clean root-branch failures.
Honest statements are chosen by the arbitrary campaign C. -/
def OnCleanRoot (claim : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → Prop) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extF D c) cls .root
      (simJournal RPL E ctx C {d with oracle := H}) →
    ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (prog d)) →
    ¬ TargetHit (tgt d) (eval H (prog d)) → claim d c H

/-- OPEN: transport the actual model query receipt into the unpatched lane log. -/
def RootTraceResidual : Prop :=
  OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => RootTrace (eval H (prog d)) (data d c H))

/-- OPEN: path provenance, root closure, and scanner correspondence. This is the
remaining mathematical inventory obligation; no probability law is inside it. -/
def RootInventoryResidual : Prop :=
  OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => Round102.RawScannerInside (data d c H).req.inv (data d c H).blocks)

/-- OPEN: select the earliest of all eight global squeeze occurrences. The model
absorb-order issue is discharged separately by accepted_query_frame_order. -/
def RootFreshCutResidual : Prop :=
  OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => FreshCut (eval H (prog d)) (data d c H))

/-- OPEN: decode a delivered root and its bounded, already fixed inventory from
that prefix. No future call, current answer, or post-selected inventory is allowed. -/
def RootPrefixResidual : Prop :=
  OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => PrefixProposal (raw d) (eval H (prog d)) (data d c H))

/-- hvalid of rr_delivered_generic_final_reuse is discharged for this selector. -/
theorem root_hvalid : ∀ d log a g,
    checkedSelector (raw d) log a = some g → ValidReq 264 log g := by
  intro d log a g h
  exact checkedSelector_valid (raw d) log a g h

/-- hRt is reduced to four smaller named deterministic residuals. They are NOT
proved by this theorem. Together with root_hvalid this plugs into existing root_le. -/
theorem rootInclusion_of_residuals
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (trace : RootTraceResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (inventory : RootInventoryResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (fresh : RootFreshCutResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (prefixOK : RootPrefixResidual RPL E V ctx D law C cls prog iv Q tgt data raw) :
    RootInclusion RPL E V ctx D law C cls prog (fun d => checkedSelector (raw d)) iv Q tgt := by
  intro d hd H c failure
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (prog d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (prog d))
  · exact Or.inr (Or.inr hit)
  exact Or.inl ⟨(data d c H).cut, eventAt_of_parts (raw d) iv Q _ _
    (trace d hd H c failure coll hit) (fresh d hd H c failure coll hit)
    (prefixOK d hd H c failure coll hit) (inventory d hd H c failure coll hit)
    (count d hd H) coll⟩

end Lane

#check @checkedSelector_valid
#print axioms checkedSelector_valid
#check @checkedSelector_preserves
#print axioms checkedSelector_preserves
#check @eventAt_of_parts
#print axioms eventAt_of_parts
#check @root_hvalid
#print axioms root_hvalid
#check @rootInclusion_of_residuals
#print axioms rootInclusion_of_residuals
#print RootTraceResidual
#print RootInventoryResidual
#print RootFreshCutResidual
#print RootPrefixResidual
end AspisRR.BlitzB2c
end
