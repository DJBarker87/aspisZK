import E2EHarvestBilling
import E2EHarvestReplay
import E2EPortHM2Src
import E2EPortHM2TermTree
import E2EPortH3Bound
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F16BoundCorollary.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.LeafProvenance
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
open AspisE2E.CheckpointRoots.PortS AspisE2E.LeafProvenance AspisE2E.LeafProvenance.PortS
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS
variable {sp : TerminalSpec}

open Aeneas.Data.Coinductive
def asTree {X : Type} (r : Result X) : ITree RustEffect X := by unfold Result at r; exact r

def answer {X : Type} (r : Result X) : Option X :=
  match ITree.unfold (asTree r) with
  | .ret x => some x
  | _ => none

theorem answer_ok {X : Type} (x : X) : answer (.ok x) = some x := by
  change (match ITree.unfold (ITree.ret (E := RustEffect) x) with | .ret v => some v | _ => none) = some x
  simp

theorem answer_eq {X : Type} (r : Result X) (x : X) : answer r = some x ↔ r = .ok x := by
  constructor
  · unfold answer
    cases h : ITree.unfold (asTree r) with
    | ret v =>
      intro e
      cases e
      unfold Result.ok
      unfold Result
      exact (ITree.unfold_fold (asTree r)).symm.trans (congrArg ITree.fold h)
    | _ => simp
  · intro e
    rw [e, answer_ok]

def slotOne (t : ObservedTransaction13) : Option solana_pubkey.Pubkey :=
  match t.1.instructions with
  | .call _ infos _ _ _ _ _ :: _ =>
    match answer (Slice.index_usize infos 1#usize) with
    | some a => some a.key
    | _ => none
  | _ => none

def headerTest (mb : Array U8 32#usize) (sl : Slice U8) : Bool :=
  match answer (rangeSlice2 sl 40#usize 72#usize) with
  | some b => decide (sl.val.length = 768 ∧ sl.val[2]? = some 76#u8 ∧ b.val = (Array.to_slice mb).val)
  | _ => false

theorem header_exact (mb : Array U8 32#usize) (sl : Slice U8) :
    headerTest mb sl = true ↔ HasMasterLaneHeader mb sl := by
  unfold headerTest HasMasterLaneHeader
  rw [← answer_eq]
  cases answer (rangeSlice2 sl 40#usize 72#usize) with
  | some b =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨Slice.ext _ _, fun h => congrArg (fun x => x.val) h⟩
  | none => simp

def laneSeen (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (st : PhysicalAccountState) (key : solana_pubkey.Pubkey) : Bool :=
  (answer (solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq (st key).copied_owner pool)).getD false && headerTest mb (st key).copied_data.deref

def lastPassing {X : Type} (test : X → Bool) : List X → List X
  | [] => []
  | x :: xs =>
    match lastPassing test xs with
    | [] => if test x then x :: xs else []
    | y :: ys => y :: ys

theorem lastPassing_exact {X : Type} (test : X → Bool) (pre : List X) (x : X) (xs : List X)
    (yes : test x = true) (no : ∀ y ∈ xs, test y = false) :
    lastPassing test (pre ++ x :: xs) = x :: xs := by
  have tail : lastPassing test xs = [] := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [lastPassing, ih (fun z hz => no z (List.mem_cons_of_mem _ hz))]
      simp [no y List.mem_cons_self]
  induction pre with
  | nil => simp [lastPassing, tail, yes]
  | cons a pre ih => rw [List.cons_append, lastPassing, ih]

def laneSuffix (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) : List ObservedTransaction13 :=
  let keys := ts.filterMap slotOne
  lastPassing (fun t => !(keys.any (laneSeen pool mb t.1.before))) ts

theorem laneSuffix_exact {pool mb} (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (pre : List ObservedTransaction13) (x : ObservedTransaction13)
    (xs : List ObservedTransaction13) (clean : PreInitClean pool mb x.1.before)
    (live : ∀ t ∈ xs, ∃ key, slotOne x = some key ∧ laneSeen pool mb t.1.before key = true) :
    laneSuffix pool mb (pre ++ x :: xs) = x :: xs := by
  apply lastPassing_exact
  · simp only [Bool.not_eq_true', List.any_eq_false, laneSeen]
    classical
    intro k _
    rw [eqRow, answer_ok, Option.getD_some]
    intro seen
    obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp seen
    exact clean.2 k (of_decide_eq_true h) ((header_exact _ _).mp he)
  · intro t mem
    obtain ⟨k, eq, active⟩ := live t mem
    simp only [Bool.not_eq_false', List.any_eq_true]
    exact ⟨k, List.mem_filterMap.mpr ⟨x, by simp, eq⟩, active⟩

#print axioms header_exact
#print axioms laneSuffix_exact
end AspisE2E.F16BoundCorollary.PortS
