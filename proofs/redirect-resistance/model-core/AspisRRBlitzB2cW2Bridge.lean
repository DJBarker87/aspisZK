import AspisRRBlitzB2cW2Model

/-! Exact first-wave residual interfaces, instantiated with one model witness.
All remaining assumptions are execution/read-set/construction facts; none is a
RootInclusion, TopNodeOnly, RawScannerInside, or PrefixProposal assumption. -/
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

theorem checked_positions {O : Type}
    (D : LiteralByteProtocol.Decoder) (P : Prover) (K H : Bytes → State)
    (lane : View Bytes State O) (iv : State) (Q : Nat) (targets : List State)
    (kind : Nat) (root : State) (l r : PartialTree State 17)
    (auxLog : List (Bytes × State)) (own : List (Opening Bytes State 17))
    (pathCheck : VerifierRootCheckResidual D P K lane.1 kind (node l.root r.root))
    (onlyOwn : Opening.ProviderReadsOwnPaths node H own (auxLog.map Prod.fst))
    (auxConsistent : ∀ av ∈ auxLog, av.2 = H av.1)
    (ownLogged : ∀ p ∈ own, ∀ a ∈ p.reads node H, (a, H a) ∈ lane.1)
    (provider : ProviderFrontierResidual l r auxLog targets)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q lane)
    (hit : ¬ TargetHit targets lane) :
    ∀ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q →
      ∀ pos : Fin 22, index q kind pos.val ∈ (Opening.positions (.branch root l r)).toFinset := by
  intro q hq pos
  obtain ⟨path, position, top, below⟩ := pathCheck q hq pos
  have agree : ∀ a ∈ (path.reads node K).tail, H a = K a :=
    fun a ha => (consistent _ (below a ha)).symm
  obtain ⟨addressEq, readsEq⟩ := Opening.top_address_congr node K H path agree
  have logged : ∀ a ∈ (path.reads node H).tail, (a, H a) ∈ lane.1 := by
    intro a ha
    rw [readsEq] at ha
    rw [agree a ha]
    exact below a ha
  have result := below_programmed_top iv Q H lane targets root l r path consistent budget
    (provider_recorded_on_lane l H auxLog lane.1 own onlyOwn auxConsistent ownLogged provider.1)
    (provider_recorded_on_lane r H auxLog lane.1 own onlyOwn auxConsistent ownLogged provider.2.1)
    logged provider.2.2 (addressEq.trans top)
  rcases result with inside | bad
  · exact List.mem_toFinset.mpr (position ▸ inside)
  · exact (bad.elim coll hit).elim

/-- OPEN, one provider tree construction: every expanded leaf is one of this
provider call's recorded opened positions. No verifier or scanner occurs here. -/
def ProviderOpenedPositionsResidual (root : State) (l r : PartialTree State 17)
    (opened : Finset Nat) : Prop :=
  ∀ i ∈ Opening.positions (.branch root l r), i ∈ opened

/-- Data only. Its connection to an actual failing submission is still owed by
coupling/model refinement. Honest statements are chosen by the campaign. -/
structure RootSource where
  prover : Prover
  programmed : Bytes → State
  kind : Nat
  root : State
  left : PartialTree State 17
  right : PartialTree State 17
  auxiliary : List (Bytes × State)
  ownPaths : List (Opening Bytes State 17)
  opened : Finset Nat

def RootSource.inventory (s : RootSource) : Finset (Fin (2^18)) :=
  AspisRR.Round70.pullback s.kind s.opened

def RootSource.witness (s : RootSource) (D : LiteralByteProtocol.Decoder) : RootData :=
  modelRootData D s.prover s.programmed s.inventory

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

/-- The EXACT three first-wave residuals, using explicit object-local premises.
No claim is made here that a concrete auxiliary provider satisfies them. -/
theorem source_residuals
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
    RootChainResidual RPL E V ctx D law C cls prog iv Q tgt (fun d c H => (source d c H).witness D) ∧
    RootInventoryResidual RPL E V ctx D law C cls prog iv Q tgt (fun d c H => (source d c H).witness D) ∧
    RootPrefixResidual RPL E V ctx D law C cls prog iv Q tgt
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

end Lane
#check @checked_positions
#print axioms checked_positions
#print ProviderOpenedPositionsResidual
#check @source_residuals
#print axioms source_residuals
end AspisRR.BlitzB2cW2
end
