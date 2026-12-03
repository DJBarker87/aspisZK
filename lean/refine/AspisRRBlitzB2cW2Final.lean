import AspisRRBlitzB2cW2Bridge

/-! Exact hRt interface after the second-wave object-local reduction.
Concrete source/refinement/provider/decoder premises remain open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
attribute [local instance] Classical.propDecidable

section Lane
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
variable (source : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → RootSource)
variable (raw : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)

theorem rootInclusion_of_source_checks
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H, firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (accept : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      (eval (source d c H).programmed
        (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).2.2 = true))
    (queryReads : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      VerifierQueryReadResidual
        (eval (source d c H).programmed
          (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).1
        (eval H (prog d)).1))
    (pathCheck : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      VerifierRootCheckResidual D (source d c H).prover (source d c H).programmed
        (eval H (prog d)).1 (source d c H).kind (node (source d c H).left.root (source d c H).right.root)))
    (onlyOwn : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      Opening.ProviderReadsOwnPaths node H (source d c H).ownPaths ((source d c H).auxiliary.map Prod.fst)))
    (auxConsistent : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      ∀ av ∈ (source d c H).auxiliary, av.2 = H av.1))
    (ownLogged : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      ∀ p ∈ (source d c H).ownPaths, ∀ a ∈ p.reads node H, (a, H a) ∈ (eval H (prog d)).1))
    (provider : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      ProviderFrontierResidual (source d c H).left (source d c H).right (source d c H).auxiliary (tgt d)))
    (ownership : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      ProviderOpenedPositionsResidual (source d c H).root (source d c H).left
        (source d c H).right (source d c H).opened))
    (cap : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      (source d c H).opened.card ≤ 22))
    (decode : OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
      PrefixDecodeResidual (raw d) (eval H (prog d)) ((source d c H).witness D))) :
    RootInclusion RPL E V ctx D law C cls prog (fun d => checkedSelector (raw d)) iv Q tgt := by
  obtain ⟨chain, inventory, proposal⟩ := source_residuals RPL E V ctx D law C cls prog iv Q tgt
    source raw count accept queryReads pathCheck onlyOwn auxConsistent ownLogged provider ownership cap decode
  exact rootInclusion_of_canonical RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => (source d c H).witness D) raw count chain inventory proposal

end Lane
#check @rootInclusion_of_source_checks
#print axioms rootInclusion_of_source_checks
end AspisRR.BlitzB2cW2
end
