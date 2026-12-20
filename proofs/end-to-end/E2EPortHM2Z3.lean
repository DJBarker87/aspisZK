import E2EPortHM2Z2
import E2EPortHFinal

/-!
# E2EPortHM2Z3: `E2EPortHFinal`: `F16SequenceHypsHZ`, `MasterLedgerHZ`, `master_terminals_acceptedZ` without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment AspisRefine.Pool
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary

/-! ## 1. The real-host premise bundle is the `solanaSpec` instance -/

/-- M-F1-6's premise bundle at world `H`. -/
abbrev F16SequenceHypsHZ (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :=
  AspisE2E.F16BoundCorollary.PortS.F16SequenceHypsSZ (oracleSpec dc lc H)

/-- A master's ledger record with its M-F1-6 premise bundle at every world `H`. -/
abbrev MasterLedgerHZ (dc : DataCells) (lc : LamportCells) :=
  AspisE2E.AsmGlue.PortS.MasterLedgerSZ (oracleSpec dc lc)

/-- **Acceptance half, derived.**  For a master whose M-F1-6 premise holds at world `H`, every committed
Pool terminal root of its sequence makes an accepted world-`H` verifier call that carries its request. -/
theorem master_terminals_acceptedZ {dc : DataCells} {lc : LamportCells}
    {pool token system : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerHZ dc lc pool token system cellBytes cellLamports)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    ∀ t ∈ L.initTx H :: L.rest H, t.1.committed = true →
      ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
        ix.program_id = pool →
        ∀ inputs : pair_forest.TerminalInputsV1,
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          ∃ c, AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  intro t ht hC ix infos sg b a ok body hmem hProg inputs hL
  have h := L.hF16 H
  rcases List.mem_cons.mp ht with rfl | htr
  · rw [h.hInitInsts] at hmem
    rcases List.mem_cons.mp hmem with hEq | hTail
    · exfalso
      have hIx : ix = h.initIx := by
        have := h.hInitEq.symm.trans hEq.symm
        cases this; rfl
      have hMagT := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL
      rw [hIx, h.hInitMagic] at hMagT
      have hByte2 := congrArg (fun l => l[2]?) hMagT
      simp at hByte2
    · exact rootClass_terminal_accepted (h.hInitTailRoots _ hTail) hProg hL
  · cases h.hRestClass t htr with
    | failed hF _ => rw [hF] at hC; cases hC
    | committed _ _ _ hRoots => exact rootClass_terminal_accepted (hRoots _ hmem) hProg hL

/-! ## 3. Satisfiability of the new boundary fields at world `H` -/

end AspisE2E.PortH

