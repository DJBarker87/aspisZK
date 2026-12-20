import AspisTxPreimage42
import E2EHarvestRoot
open AspisE2E.FaithfulJoin
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.State.Fold8 AspisX2.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.FaithfulVaultEffect AspisE2E.PortH.G2

open AspisE2E.PortH.Accept AspisE2E.PortH.G4

variable {pool token system vault master : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {cells : PoolCellBytes} {lamports : PoolCellLamports}
  {cells1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
  {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
  {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports}
  {masterBytes : Array U8 32#usize} {initTx t : ObservedTransaction13} {rest : List ObservedTransaction13}
  {before after : PhysicalAccountState} {e : Execution21}


open AspisRefine.BorrowFix42

/-- Transaction observation independent of the selected vault list. No
restriction on the nonce key is needed for the balance projection. -/
def feeImage (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) : Prop :=
  ∃ payer prior nonce, t.1.before = Preimage42 t.1.entry payer prior nonce ∧
    (t.1.entry payer).copied_owner = system

theorem feeImage_lamports (distinct : pool ≠ system)
    (image : feeImage system t) (shape : NativeVaultShape pool (t.1.before vault)) :
    (t.1.entry vault).copied_lamports = (t.1.before vault).copied_lamports := by
  obtain ⟨payer, prior, nonce, pre, owner⟩ := image
  have ne : vault ≠ payer := by
    intro eq
    apply distinct
    have owned := shape.1
    rw [pre, eq] at owned
    exact owned.symm.trans owner
  rw [pre]
  simp only [Preimage42, if_neg ne]

/-- Invert the balance and data writes of the existing fee/nonce
transform, allowing the nonce and fee payer to coincide. -/
theorem feeImage_of_update (payer : solana_pubkey.Pubkey) (balance : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (owner : (t.1.before payer).copied_owner = system)
    (update : t.1.entry = FeeRollback43 t.1.before payer balance nonce) :
    feeImage system t := by
  refine ⟨payer, (t.1.before payer).copied_lamports,
    nonce.map (fun nd => (nd.1, (t.1.before nd.1).copied_data)), ?_, ?_⟩
  · rw [update]
    funext key
    cases nonce with
    | none =>
      by_cases hp : key = payer <;> simp [Preimage42, FeeRollback43, hp]
    | some nd =>
      obtain ⟨nk, bytes⟩ := nd
      by_cases hp : key = payer <;> by_cases hn : key = nk
      all_goals subst_vars
      all_goals simp_all only [Preimage42, FeeRollback43, Option.map_some, ↓reduceIte]
  · rw [update]
    exact owner

#print axioms feeImage_lamports
#print axioms feeImage_of_update
end AspisE2E.PortH.RuntimeNP
