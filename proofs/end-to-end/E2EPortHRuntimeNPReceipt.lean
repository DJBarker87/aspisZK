import E2EPortHRuntimeNPShape

/-! Every physical debit in the suffix matches a successful submission of its public amount and destinations. -/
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

def gain (vault : solana_pubkey.Pubkey) (root : Execution21) : Nat :=
  (root.post vault).copied_lamports.val - (root.pre vault).copied_lamports.val

def loss (vault : solana_pubkey.Pubkey) (root : Execution21) : Nat :=
  (root.pre vault).copied_lamports.val - (root.post vault).copied_lamports.val

def units (vault : solana_pubkey.Pubkey) (root : Execution21) : Nat :=
  loss vault root / NATIVE_SOL_UNIT

def publicUnits (inputs : pair_forest.TerminalInputsV1) : Nat :=
  match inputs.request.public with
  | .Withdrawal pub => pub.amount.val + pub.fee_amount.val
  | .PrivateTransfer pub => pub.fee_amount.val

theorem paid_units {inputs : pair_forest.TerminalInputsV1} (hp : paid e vault inputs) :
    loss vault e = publicUnits inputs * NATIVE_SOL_UNIT ∧ units vault e = publicUnits inputs := by
  have hExact : exactDebit e vault (publicUnits inputs) := by
    unfold publicUnits
    rcases hp with ⟨pub, _, he, hd, _⟩ | ⟨pub, _, he, hd, _⟩ <;> rw [he] <;> exact hd
  unfold exactDebit at hExact
  have heq : loss vault e = publicUnits inputs * NATIVE_SOL_UNIT := by
    unfold loss
    omega
  refine ⟨heq, ?_⟩
  rw [units, heq]
  exact Nat.mul_div_cancel _ (by decide : 0 < NATIVE_SOL_UNIT)

/-- Require a single compatible rent witness only for terminal roots.
The entrypoint is for the same physical root and shared interpretation. -/
def invocationRent (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (rentMin : Nat) (root : Execution21) : Prop :=
  terminalRoot pool root →
    ∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cells lamports
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root ∧
      ClusterRentMinAt env rentMin

/-- Neither the physical credit nor its public amount is conditional here.
The logged context is from the campaign invocation. No equality of that
environment with an independently chosen rent witness is needed. -/
def receipt (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool vault : solana_pubkey.Pubkey) (runs : List (Submission Bytes State EntryContext Bool))
    (root : Execution21) : Prop :=
  match root with
  | .call ix accounts _ _ _ _ _ =>
    ∃ env, processAt7V (oracleSpec dc lc H).host env pool accounts ix.data.slice = .ok (.Ok ()) ∧
      ∃ r ∈ runs, RootCallCtx dc lc H env pool accounts ix.data.slice r.context ∧
        ∃ inputs req bytes,
          pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
            inputs.request = .ok (.Ok req) ∧
          r.context.data.val = req.val ∧
          AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
            r.context.program_id r.context.accounts r.context.data r.context.current_slot = .ok (.Ok bytes) ∧
          AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
          paid root vault inputs ∧ units vault root = publicUnits inputs
  | _ => False

def accounted (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool vault : solana_pubkey.Pubkey) (runs : List (Submission Bytes State EntryContext Bool))
    (root : Execution21) : Prop :=
  NativeVaultShape pool (root.pre vault) ∧ NativeVaultShape pool (root.post vault) ∧
  loss vault root = units vault root * NATIVE_SOL_UNIT ∧
  (0 < loss vault root → terminalRoot pool root ∧ receipt dc lc H pool vault runs root)

theorem account_root {rentMin : Nat}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 (oracleSpec dc lc H) pool cells lamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hRent : invocationRent rows rentMin e)
    (hPay : (e.post vault).copied_lamports.val < (e.pre vault).copied_lamports.val →
      submittedPayment dc lc H pool vault runs e)
    (hShape : NativeVaultShape pool (e.pre vault)) :
    accounted dc lc H pool vault runs e := by
  by_cases hm : terminalRoot pool e
  · have hSucc : e.RootSuccess := by
      cases hRoot with
      | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hm.1)
      | poolRoot _ _ hs _ _ => exact hs
    obtain ⟨env, hEp, hr⟩ := hRent hm
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith _ hOwner hData hLamports =>
      subst hEq
      have hb := bundle (vault := vault) rows hFaith hOwner hData hLamports hr (fun hd =>
        False.elim ((by decide :
          [65#u8, 83#u8, 81#u8, 56#u8] ≠ [65#u8, 83#u8, 56#u8, 68#u8])
          (hasPoolMagic_eq (asq8_magic hm.2) hd)))
      refine ⟨hShape, terminal_preserves_shape env pool vault rentMin infos ix.data.slice _
        hSucc hProc hb hm.2 hShape, ?_⟩
      by_cases hDebit : ((Execution21.call ix infos sg b a ok body).post vault).copied_lamports.val <
          ((Execution21.call ix infos sg b a ok body).pre vault).copied_lamports.val
      · obtain ⟨env', hProc', r, hr', hc, inputs, req, bytes, hLoad, hReq, hBytes, hAccept, _⟩ :=
          hPay hDebit
        obtain ⟨inp, hLoad', hNat, hp⟩ := terminal_debit_paid env pool vault rentMin infos ix.data.slice _
          hSucc hProc hb hm.2 hShape hDebit
        have : inp = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
        subst inp
        obtain ⟨he, hu⟩ := paid_units hp
        exact ⟨by rw [hu]; exact he, fun _ => ⟨hm, env', hProc', r, hr', hc, inputs, req, bytes,
          hLoad, hReq, hBytes, hAccept, hNat, hp, hu⟩⟩
      · have hZero : loss vault (.call ix infos sg b a ok body) = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hDebit)
        simp [units, hZero]
  · obtain ⟨hs, hLe⟩ := nonterminal_preserves rows hRoot hm hShape
    have hZero : loss vault e = 0 := Nat.sub_eq_zero_of_le hLe
    exact ⟨hShape, hs, by simp [units, hZero]⟩

#print axioms paid_units
#print axioms account_root
end AspisE2E.PortH.RuntimeNP
