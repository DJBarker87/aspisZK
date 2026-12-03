import AspisRRBlitzBoundaryReuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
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
open AspisRR.BlitzB2c
attribute [local instance] Classical.propDecidable

variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
variable (data : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → RootData)
variable (raw : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)

/-- Common scope of each named residual: only clean root-branch failures.
Honest statements are chosen by the arbitrary campaign C. -/
def OnCleanRoot (claim : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → Prop) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extPub toIn D c) cls .root
      (simJournal RPL E ctx C {d with oracle := H}) →
    ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (prog d)) →
    ¬ TargetHit (tgt d) (eval H (prog d)) → claim d c H


/-- The same three deterministic root obligations, on the full source journal. -/
def RootChainResidual : Prop :=
  OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
    ChainReceipt (data d c H).req.absorb (data d c H).states (data d c H).blocks (eval H (prog d)))

def RootInventoryResidual : Prop :=
  OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt
    (fun d c H => Round102.RawScannerInside (data d c H).req.inv (data d c H).blocks)

def RootPrefixResidual : Prop :=
  OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt
    (fun d c H => PrefixProposal (raw d) (eval H (prog d)) (data d c H))

theorem rootInclusion_of_canonical
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (chain : RootChainResidual RPL E V ctx D toIn law C cls prog iv Q tgt data)
    (inventory : RootInventoryResidual RPL E V ctx D toIn law C cls prog iv Q tgt data)
    (prefixOK : RootPrefixResidual RPL E V ctx D toIn law C cls prog iv Q tgt
      (fun d c H => canonicalCut (eval H (prog d)) (data d c H)) raw) :
    RootInclusion RPL E V ctx D toIn law C cls prog (fun d => checkedSelector (raw d)) iv Q tgt := by
  intro d hd H c failure
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (prog d))
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit (tgt d) (eval H (prog d))
  · exact Or.inr (Or.inr hit)
  exact Or.inl ⟨(canonicalCut (eval H (prog d)) (data d c H)).cut,
    eventAt_of_parts (raw d) iv Q _ _
      (canonicalCut_trace _ _ (chain d hd H c failure coll hit))
      (canonicalCut_fresh _ _) (prefixOK d hd H c failure coll hit)
      (inventory d hd H c failure coll hit) (count d hd H) coll⟩

#check @rootInclusion_of_canonical
#print axioms rootInclusion_of_canonical
end AspisRR.BlitzBoundary
end
