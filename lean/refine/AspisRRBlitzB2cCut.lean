import AspisRRBlitzB2cList
import AspisRRBlitzB2cBridge

/-! Earliest of ALL eight squeezes, not necessarily block zero. The canonical
witness is allowed to inspect the run; the actual checkedSelector still sees
only the strict prefix and current address. PrefixProposal is the explicit
obligation connecting them. -/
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

def IsSqueeze (states : Fin 8 → State) (av : Bytes × State) : Prop :=
  ∃ i, av.1 = Fixed.challengeInput (states i)

def canonicalCut {O : Type} (v : View Bytes State O) (w : RootData) : RootData :=
  let j := firstWhere (IsSqueeze w.states) v.1
  { w with cut := j, read := v.1[j]?.getD w.read }

private theorem prefixTable_absent (log : List (Bytes × State)) (a : Bytes)
    (absent : ∀ value, (a, value) ∉ log) : RealCaseR.prefixTable log a = none := by
  have fold : ∀ (xs : List (Bytes × State)) (t : Table Bytes State),
      (∀ value, (a, value) ∉ xs) → t a = none →
      xs.foldl (fun t av => put t av.1 av.2) t a = none := by
    intro xs
    induction xs with
    | nil => intro t _ ht; exact ht
    | cons av xs ih =>
      intro t no ht
      apply ih (put t av.1 av.2) (fun v h => no v (List.mem_cons_of_mem _ h))
      have ne : a ≠ av.1 := by
        intro eq
        exact no av.2 (by rw [eq]; exact List.mem_cons_self)
      simp only [put, if_neg ne, ht]
  exact fold log emptyTable absent rfl

/-- The known prefix contains none of the eight coordinates, unconditionally. -/
theorem canonicalCut_fresh {O : Type} (v : View Bytes State O) (w : RootData) :
    FreshCut v (canonicalCut v w) := by
  intro i
  apply prefixTable_absent
  intro value mem
  exact firstWhere_absent (IsSqueeze w.states) v.1 _ mem ⟨i, rfl⟩

/-- A full receipt makes the earliest cut an actual read, with unchanged chain. -/
theorem canonicalCut_trace {O : Type} (v : View Bytes State O) (w : RootData)
    (receipt : ChainReceipt w.req.absorb w.states w.blocks v) :
    RootTrace v (canonicalCut v w) := by
  refine ⟨?_, receipt⟩
  obtain ⟨av, hit, _⟩ := firstWhere_hit (IsSqueeze w.states) v.1
    ⟨(Fixed.challengeInput (w.states 0), w.blocks 0), receipt.2.2 0, 0, rfl⟩
  change v.1[firstWhere (IsSqueeze w.states) v.1]? =
    some ((v.1[firstWhere (IsSqueeze w.states) v.1]?).getD w.read)
  rw [hit]
  rfl

/-- Concrete instantiation of the existing InventoryCap from per-tree budgets. -/
theorem inventoryCap_of_treeCaps {Secrets Seed : Type}
    (opened : Draw Secrets Bytes State Seed → Nat → Fin 3 → Finset Nat)
    (cap : ∀ d k i, (opened d k i).card ≤ 22) :
    InventoryCap (fun d k => callInventory (opened d k)) := by
  intro d k
  exact callInventory_cap (opened d k) (cap d k)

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

/-- OPEN: only chain transport, with no cut, freshness, coverage or selection. -/
def RootChainResidual : Prop :=
  OnCleanRoot RPL E V ctx D law C cls prog iv Q tgt (fun d c H =>
    ChainReceipt (data d c H).req.absorb (data d c H).states (data d c H).blocks (eval H (prog d)))

/-- The final reduction has THREE open residuals. The first-read cut and its
all-eight freshness have been constructed, rather than assumed. -/
theorem rootInclusion_of_canonical
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H,
      firstReads emptyTable (eval H (prog d)).1 ≤ Q)
    (chain : RootChainResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (inventory : RootInventoryResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (prefixOK : RootPrefixResidual RPL E V ctx D law C cls prog iv Q tgt
      (fun d c H => canonicalCut (eval H (prog d)) (data d c H)) raw) :
    RootInclusion RPL E V ctx D law C cls prog (fun d => checkedSelector (raw d)) iv Q tgt := by
  apply rootInclusion_of_residuals RPL E V ctx D law C cls prog iv Q tgt
    (fun d c H => canonicalCut (eval H (prog d)) (data d c H)) raw count
  · intro d hd H c failure coll hit
    exact canonicalCut_trace _ _ (chain d hd H c failure coll hit)
  · intro d hd H c failure coll hit
    exact inventory d hd H c failure coll hit
  · intro d _ H c _ _ _
    exact canonicalCut_fresh _ _
  · exact prefixOK

/-- The existing root_le bound, now with hvalid closed and hRt replaced by
three named residuals. No claim of a security result while those are open. -/
theorem root_bound_of_canonical (olaw : HonestCall.Law (Bytes → State)) (beta : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H, (eval H (prog d)).1.length ≤ Q)
    (hTgt : TargetHitBound law prog tgt beta)
    (chain : RootChainResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (inventory : RootInventoryResidual RPL E V ctx D law C cls prog iv Q tgt data)
    (prefixOK : RootPrefixResidual RPL E V ctx D law C cls prog iv Q tgt
      (fun d c H => canonicalCut (eval H (prog d)) (data d c H)) raw) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extF D c) cls .root (simJournal RPL E ctx C d))) ≤
      (Q : ℚ) * kernelC 264 + BinCombinedMerkleCollision.kappa Q + beta := by
  exact root_le RPL E V ctx D law C cls olaw prog (fun d => checkedSelector (raw d))
    iv Q tgt beta hI hG count (root_hvalid raw) hTgt
    (rootInclusion_of_canonical RPL E V ctx D law C cls prog iv Q tgt data raw
      (fun d hd H => (firstReads_le_len emptyTable _).trans (count d hd H))
      chain inventory prefixOK)

end Lane
#check @canonicalCut_fresh
#print axioms canonicalCut_fresh
#check @canonicalCut_trace
#print axioms canonicalCut_trace
#check @inventoryCap_of_treeCaps
#print axioms inventoryCap_of_treeCaps
#check @rootInclusion_of_canonical
#print axioms rootInclusion_of_canonical
#check @root_bound_of_canonical
#print axioms root_bound_of_canonical
#print RootChainResidual
end AspisRR.BlitzB2c
end
