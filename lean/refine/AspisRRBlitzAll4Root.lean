import AspisRRBlitzBoundaryRoot
import AspisRRBlitzB2cW2Final

/-! Fourth integration: the second-wave root reduction (source checks -> RootInclusion)
for an arbitrary publication type.  The proofs of the Input-level theorems only pass the
failure hypothesis through `OnCleanRoot`; they never inspect the publication, so the
statements are re-issued at `AspisRR.BlitzBoundary.OnCleanRoot ... toIn`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll4
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open AspisRR.RealReuseKS
open OraclePortStoredExperimentC4 OraclePortSelectedDraft AspisRR.RoundKS14
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse
attribute [local instance] Classical.propDecidable

section Lane
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
variable (source : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → RootSource)
variable (raw : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)

theorem source_residuals_pub
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H, firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (accept : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      (eval (source d c H).programmed
        (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).2.2 = true))
    (queryReads : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      VerifierQueryReadResidual
        (eval (source d c H).programmed
          (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).1
        (eval H (prog d)).1))
    (pathCheck : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      VerifierRootCheckResidual D (source d c H).prover (source d c H).programmed
        (eval H (prog d)).1 (source d c H).kind (node (source d c H).left.root (source d c H).right.root)))
    (onlyOwn : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      Opening.ProviderReadsOwnPaths node H (source d c H).ownPaths ((source d c H).auxiliary.map Prod.fst)))
    (auxConsistent : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ∀ av ∈ (source d c H).auxiliary, av.2 = H av.1))
    (ownLogged : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ∀ p ∈ (source d c H).ownPaths, ∀ a ∈ p.reads node H, (a, H a) ∈ (eval H (prog d)).1))
    (provider : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ProviderFrontierResidual (source d c H).left (source d c H).right (source d c H).auxiliary (tgt d)))
    (ownership : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ProviderOpenedPositionsResidual (source d c H).root (source d c H).left
        (source d c H).right (source d c H).opened))
    (cap : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      (source d c H).opened.card ≤ 22))
    (decode : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      PrefixDecodeResidual (raw d) (eval H (prog d)) ((source d c H).witness D))) :
    AspisRR.BlitzBoundary.RootChainResidual RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H => (source d c H).witness D) ∧
    AspisRR.BlitzBoundary.RootInventoryResidual RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H => (source d c H).witness D) ∧
    AspisRR.BlitzBoundary.RootPrefixResidual RPL E V ctx D toIn law C cls prog iv Q tgt
      (fun d c H => canonicalCut (eval H (prog d)) ((source d c H).witness D)) raw := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd H c fail coll hit
    exact (model_data_chain D _ _ (eval H (prog d)) _
      (accept d hd H c fail coll hit) (queryReads d hd H c fail coll hit)).choose_spec.2
  · intro d hd H c fail coll hit
    apply model_data_inventory D _ _ _ _ (accept d hd H c fail coll hit)
    have checked := checked_positions D (source d c H).prover (source d c H).programmed H
      (eval H (prog d)) iv Q (tgt d) (source d c H).kind (source d c H).root
      (source d c H).left (source d c H).right (source d c H).auxiliary (source d c H).ownPaths
      (pathCheck d hd H c fail coll hit) (onlyOwn d hd H c fail coll hit)
      (auxConsistent d hd H c fail coll hit) (ownLogged d hd H c fail coll hit)
      (provider d hd H c fail coll hit) (FS.eval_consistent H _) (count d hd H) coll hit
    intro q hq pos
    exact ownership d hd H c fail coll hit _ (List.mem_toFinset.mp (checked q hq pos))
  · intro d hd H c fail coll hit
    have cap88 := inventory_le_88 (source d c H).kind (source d c H).opened
      (cap d hd H c fail coll hit)
    have cap264 : (source d c H).inventory.card ≤ 264 := cap88.trans (by omega)
    exact model_data_prefix D _ _ H (eval H (prog d)) iv Q _ (raw d)
      (accept d hd H c fail coll hit) (queryReads d hd H c fail coll hit)
      (FS.eval_consistent H _) (count d hd H) coll cap264
      (decode d hd H c fail coll hit)


theorem rootInclusion_of_source_checks_pub
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H, firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (accept : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      (eval (source d c H).programmed
        (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).2.2 = true))
    (queryReads : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      VerifierQueryReadResidual
        (eval (source d c H).programmed
          (AspisR33.HitMass.original D (decision separatedNode) (source d c H).prover)).1
        (eval H (prog d)).1))
    (pathCheck : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      VerifierRootCheckResidual D (source d c H).prover (source d c H).programmed
        (eval H (prog d)).1 (source d c H).kind (node (source d c H).left.root (source d c H).right.root)))
    (onlyOwn : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      Opening.ProviderReadsOwnPaths node H (source d c H).ownPaths ((source d c H).auxiliary.map Prod.fst)))
    (auxConsistent : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ∀ av ∈ (source d c H).auxiliary, av.2 = H av.1))
    (ownLogged : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ∀ p ∈ (source d c H).ownPaths, ∀ a ∈ p.reads node H, (a, H a) ∈ (eval H (prog d)).1))
    (provider : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ProviderFrontierResidual (source d c H).left (source d c H).right (source d c H).auxiliary (tgt d)))
    (ownership : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      ProviderOpenedPositionsResidual (source d c H).root (source d c H).left
        (source d c H).right (source d c H).opened))
    (cap : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      (source d c H).opened.card ≤ 22))
    (decode : AspisRR.BlitzBoundary.OnCleanRoot RPL E V ctx D toIn law C cls prog iv Q tgt (fun d c H =>
      PrefixDecodeResidual (raw d) (eval H (prog d)) ((source d c H).witness D))) :
    AspisRR.BlitzBoundary.RootInclusion RPL E V ctx D toIn law C cls prog (fun d => checkedSelector (raw d)) iv Q tgt := by
  obtain ⟨chain, inventory, proposal⟩ := source_residuals_pub RPL E V ctx D toIn law C cls prog iv Q tgt
    source raw count accept queryReads pathCheck onlyOwn auxConsistent ownLogged provider ownership cap decode
  exact AspisRR.BlitzBoundary.rootInclusion_of_canonical RPL E V ctx D toIn law C cls prog iv Q tgt
    (fun d c H => (source d c H).witness D) raw count chain inventory proposal

end Lane
end AspisRR.BlitzAll4
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.rootInclusion_of_source_checks_pub
#print axioms AspisRR.BlitzAll4.rootInclusion_of_source_checks_pub
end
