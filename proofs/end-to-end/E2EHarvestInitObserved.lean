import E2EHarvestInitOccurrence
import E2EHarvestRefreshReadback
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig



open AspisRefine.BorrowFix1


open AspisE2E.PortH.L5.Sat


theorem copy_at_of_refresh
    {children : List Execution21} {i : Nat} {child : Execution21}
    {key : solana_pubkey.Pubkey} {record : CallRecord RS}
    {copy : account_write.AccountCopyV1}
    (source : InitCopyRecord key copy record)
    (seen : ObservedInitRefresh key record child.post) :
    CopyAtInit children i child key record := by
  have same := produced_copy_eq_post source seen
  obtain ⟨b, a, instr, infos, seeds, owner, rfl, raw, _⟩ := source
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pa, dest, sys, _, args, _, _, eq, _⟩ := seen
  have idx : Slice.index_usize infos 1#usize = .ok dest := by
    simp [Slice.index_usize, args]
  refine ⟨⟨dest, idx, eq⟩, ?_⟩
  intro _ o cp account ret atSlot
  have copyEq := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective (raw.symm.trans ret)))).2
  have accEq := Result.ok_injective (atSlot.symm.trans idx)
  rw [accEq, eq, ← copyEq, same]

theorem readback_of_child_refresh
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {atom invoke} {ix accounts signers before after success body}
    (log : List (Entry Unit))
    (valid : (Execution21.call ix accounts signers before after success body).Valid atom invoke)
    (order : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (matched : List.Forall₂ (initChild rows.unsigned rows.signed) (invokes log) (directCalls22 body))
    (copyAt : ∀ earlier record later key copy child,
      log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
      InitCopyRecord key copy record →
      ReachedCall (directCalls22 body) earlier.length record.instruction record.infos child →
      ObservedInitRefresh key record child.post) :
    ProducerReadback rows before log := by
  apply readback_of_reached_occurrences rows log valid order matched
  intro earlier record later key copy child split source reached
  exact copy_at_of_refresh source (copyAt earlier record later key copy child split source reached)

#print axioms copy_at_of_refresh
#print axioms readback_of_child_refresh
end AspisE2E.PortH.L5
