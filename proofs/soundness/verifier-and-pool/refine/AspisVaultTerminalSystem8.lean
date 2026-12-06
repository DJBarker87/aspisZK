import AspisVaultTerminalWrite7
import contracts.RuntimeCpi_poolSystem
import AspisVaultSignedCopySuccess8

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.MarkerSize32
open AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

macro "raw_success8" h:ident : tactic => `(tactic|
  (obtain ⟨answer,ha,he⟩ := bind_ok_inv _ _ _ $h
   have he := congrArg Prod.fst (Result.ok_injective he)
   simp only at he
   rw [he] at ha
   exact ha))

theorem raw_signed8 (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds = .ok (.Ok (),s)) :
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at h
  raw_success8 h

theorem raw_unsigned8 (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos = .ok (.Ok (),s)) :
    solana_program.program.invoke ix infos = .ok (.Ok ()) := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at h
  raw_success8 h

theorem raw_copy_one8 (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds index copy)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds index = .ok (.Ok copy,s)) :
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  apply row.1 ix infos seeds index copy
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at h
  raw_success8 h

theorem raw_copy_two8 (row : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (r s : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds first second copies)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 r ix infos seeds first second = .ok (.Ok copies,s)) :
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) := by
  apply row.2 ix infos seeds first second copies
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at h
  raw_success8 h

/-- Only builder provenance and actual invoke success are the intermediate
list premises. The source-facing marker theorem below discharges both. -/
theorem system_log8 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (row : AspisContracts.RuntimeCpi.poolSystem u s)
    (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (before : PhysicalAccountState) (calls : List (CallRecord R))
    (provenance : ∀ c ∈ calls, ∃ payer target config debit,
      systemCall5 (instruction c) payer target config debit ∧ System5.success c)
    (owner : (before key).copied_owner ≠ system) :
    systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
  induction calls generalizing before with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨payer,target,config,debit,built,ok⟩ := provenance c List.mem_cons_self
    have step := (System5.occurrence_vault u s row c before system payer target key config debit systemId built ok owner).1
    have nextOwner : (poolEffect u s before c key).copied_owner ≠ system := by
      rw [show (poolEffect u s before c key).copied_owner = (before key).copied_owner from congrArg Prod.fst step]
      exact owner
    exact (ih (poolEffect u s before c) (fun c hc => provenance c (List.mem_cons_of_mem _ hc)) nextOwner).trans step

theorem seed_system8 (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (row : AspisContracts.RuntimeCpi.poolSystem u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (before : PhysicalAccountState)
    (payer account base systemAccount : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (r after : processor.SolanaPoolCpiRuntimeV1) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base systemAccount seed size owner seeds r copy after calls)
    (notSystem : (before key).copied_owner ≠ system) :
    systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
  apply system_log8 u s v w row system key systemId before calls _ notSystem
  cases trace with
  | create r out amount ix builder call =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_,_,_,_,.createSeed _ _ _ _ _ _ _ builder,raw_copy_one8 copySuccess _ _ _ _ _ _ _ call⟩
  | allocate r middle out al ass ab sb ac sc =>
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_,_,_,_,.allocateSeed _ _ _ _ _ ab,raw_signed8 _ _ _ _ _ ac⟩
    · exact ⟨_,_,_,_,.assignSeed _ _ _ _ sb,raw_copy_one8 copySuccess _ _ _ _ _ _ _ sc⟩
  | fundAllocate r funded allocated out amount tr al ass tb ab sb tc ac sc =>
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨_,_,_,_,.transfer _ _ _ tb,raw_unsigned8 _ _ _ _ tc⟩
    · exact ⟨_,_,_,_,.allocateSeed _ _ _ _ _ ab,raw_signed8 _ _ _ _ _ ac⟩
    · exact ⟨_,_,_,_,.assignSeed _ _ _ _ sb,raw_copy_one8 copySuccess _ _ _ _ _ _ _ sc⟩

theorem marker_system8
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (row : AspisContracts.RuntimeCpi.poolSystem u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (system key : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (before : PhysicalAccountState) (r after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey) (master account payer systemAccount : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (r,[]) program master seeds account payer systemAccount planned rent = .ok (.Ok (ready,created),(after,calls)))
    (notSystem : (before key).copied_owner ≠ system) :
    systemConfig5 (fold u s v w before (calls.map Entry.pool) key) = systemConfig5 (before key) := by
  obtain ⟨_,hn | ⟨seed,copy,hcall,rest⟩⟩ := marker_creation_result (logged solana)
    (r,[]) (after,calls) program master account payer systemAccount seeds planned ready rent created h
  · have hl := congrArg Prod.snd hn.2
    dsimp only at hl
    rw [hl]
    rfl
  · obtain ⟨recorded,he,trace⟩ := seed_creation_log solana clone payer account master systemAccount seed
      _ program seeds rent (r,[]) (after,calls) copy hcall
    simp only [List.nil_append] at he
    rw [he]
    exact seed_system8 u s v w row copySuccess system key systemId before payer account master
      systemAccount seed _ program seeds r after copy recorded trace notSystem

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @raw_signed8
#print axioms raw_signed8
#check @raw_unsigned8
#print axioms raw_unsigned8
#check @raw_copy_one8
#print axioms raw_copy_one8
#check @raw_copy_two8
#print axioms raw_copy_two8
#check @system_log8
#print axioms system_log8
#check @seed_system8
#print axioms seed_system8
#check @marker_system8
#print axioms marker_system8
end AspisRefine.Pool.VaultConfig.Prefix8
end
