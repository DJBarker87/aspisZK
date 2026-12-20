import E2EHarvestInitSteps
import E2EHarvestInitObserved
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


/-- Direct execution evidence at a particular initializer. The atom
condition stops at the last CPI and does not constrain final data writes. -/
def initBodyRows (u : InvocationPostState) (s : SignedInvocationPostState)
    (before : PhysicalAccountState) (body : Execution21) (log : List (Entry Unit)) : Prop :=
  Thread21 (directSteps body) before body.post ∧
  priorAtomsUnchanged (directSteps body) ∧
  List.Forall₂ (initChild u s) (invokes log) (directCalls22 body) ∧
  ∀ earlier record later key copy child,
    log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
    InitCopyRecord key copy record →
    ReachedCall (directCalls22 body) earlier.length record.instruction record.infos child →
    CopyAtInit (directCalls22 body) earlier.length child key record

theorem readback_of_init_body
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {before : PhysicalAccountState} {body : Execution21} {log : List (Entry Unit)}
    (observed : initBodyRows rows.unsigned rows.signed before body log) :
    ProducerReadback rows before log := by
  obtain ⟨steps, neutral, matched, copies⟩ := observed
  obtain ⟨middle, thread⟩ := thread_of_prior_atoms steps neutral
  rw [directSteps_calls] at thread
  exact readback_of_thread rows log thread matched copies

theorem init_body_of_refresh
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {atom invoke} {ix accounts signers before after success body}
    {log : List (Entry Unit)}
    (valid : (Execution21.call ix accounts signers before after success body).Valid atom invoke)
    (neutral : priorAtomsUnchanged (directSteps body))
    (matched : List.Forall₂ (initChild u s) (invokes log) (directCalls22 body))
    (observed : ∀ earlier record later key copy child,
      log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
      InitCopyRecord key copy record →
      ReachedCall (directCalls22 body) earlier.length record.instruction record.infos child →
      ObservedInitRefresh key record child.post) :
    initBodyRows u s before body log := by
  have steps := directSteps_thread valid.2.1
  rw [valid.2.2.1] at steps
  refine ⟨steps, neutral, matched, ?_⟩
  intro earlier record later key copy child split source reached
  exact copy_at_of_refresh source (observed earlier record later key copy child split source reached)

#print axioms readback_of_init_body
#print axioms init_body_of_refresh
end AspisE2E.PortH.L5
