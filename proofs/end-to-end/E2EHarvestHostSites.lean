import E2EHarvestCallSites
import E2EHarvestAnySlot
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
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

open AspisE2E.LeafTreeCore AspisRefine.Pool.Combined30 AspisRefine.State.MarkerFold33 AspisE2E.PortH
def traceSites {R : Type} (log : List (Entry R)) :=
  log.filterMap fun
    | .verifier (.invoke_for_return_data _ _ ix infos _) => some (ix, infos)
    | _ => none

theorem traceSites_verifiers {R : Type} (initial : List (Entry R)) (xs : List (VerifierRecord Unit)) :
    traceSites (initial ++ xs.map Entry.verifier) = traceSites initial ++ callSites xs := by
  unfold traceSites callSites
  rw [List.filterMap_append]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [List.map_cons, List.filterMap_cons, ih]

theorem host_slot_sites {sp dest : TerminalSpec} {R : Type}
    (self : pair_forest.SolanaPairForestTerminalHostV1)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (other : U64) (otherAnswer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (otherOut : List (Entry R))
    (ha : hostVerifyS sp self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok ((.Ok answer, hostOut), out))
    (hb : hostVerifyS dest self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request other initial = .ok ((.Ok otherAnswer, hostOut), otherOut)) :
    traceSites out = traceSites otherOut := by
  have a := dispatch_of_host (h := ha)
  have b := dispatch_of_host (h := hb)
  obtain ⟨x,hx,ax⟩ := stage_of_dispatch (h := a)
  obtain ⟨y,hy,ay⟩ := stage_of_dispatch (h := b)
  have same := plan_slot_unique (hp := hx) (hq := hy)
  subst y
  unfold verifierStageS at ax ay
  obtain ⟨xs, hxs, lx⟩ := collect_inv _ Entry.verifier _ _ _ _ ax
  obtain ⟨ys, hys, ly⟩ := collect_inv _ Entry.verifier _ _ _ _ ay
  have eq := dispatch_call_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxs hys
  rw [lx, ly, traceSites_verifiers, traceSites_verifiers, eq]

#print axioms host_slot_sites
end AspisE2E.PortH.RuntimeNP
