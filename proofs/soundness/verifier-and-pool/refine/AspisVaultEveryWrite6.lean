import AspisVaultWriteInitializeHandler6
import AspisVaultWriteCheckpoint6
import AspisVaultWriteDeposit6
import AspisVaultWriteTerminal6

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

inductive HandlerKind where
  | initialize | checkpoint | deposit | terminal

inductive DataRole where
  | master | lane | checkpoint | marker | page

/-- Roles are tied to the source's account positions. Checkpoint is its own
192-byte format, not a root-history page. -/
def RoleIndex : HandlerKind → DataRole → Usize → Prop
  | .initialize, .master, i => i.val = 0
  | .initialize, .lane, i => 1 ≤ i.val ∧ i.val ≤ 8
  | .checkpoint, .master, i => i.val = 0
  | .checkpoint, .checkpoint, i => i.val = 9
  | .deposit, .lane, i => i.val = 1
  | .deposit, .page, i => i.val = 2 ∨ i.val = 3
  | .terminal, .lane, i => i.val = 2
  | .terminal, .page, i => i.val = 3 ∨ i.val = 4
  | .terminal, .marker, i => i.val = 4 ∨ i.val = 5
  | _, _, _ => False

/-- The adopted fold domain is a successful root. Each constructor stores
only an equation of a computed source log, never a WRITE property. -/
inductive SourceLog {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) :
    HandlerKind → List (Entry R) → Prop where
  | initialize (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
      (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
      SourceLog inst program accounts .initialize log
  | checkpoint (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
      (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
      SourceLog inst program accounts .checkpoint log
  | deposit (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
      (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
      SourceLog inst program accounts .deposit log
  | terminal (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
      (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
      SourceLog inst program accounts .terminal log

/-- Source facts for EVERY WRITE constructor in each successful computed
handler log. Bounds use the source-observed/created length; exact length
provenance is retained by the four handler-specific theorems. -/
theorem every_write_source {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (kind : HandlerKind) (log : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (source : SourceLog inst program accounts kind log)
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (member : .WRITE a start stop bytes answer ∈ log) :
    ∃ (index len : Usize) (role : DataRole),
      RoleIndex kind role index ∧ Slice.index_usize accounts index = .ok a ∧
      (a.owner = program ∨ a.owner = system) ∧ Checked len start stop bytes ∧
      answer = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  cases source with
  | «initialize» data rent r s log h =>
    obtain ⟨created,master,lanes,pre,writes,_,_,logEq,facts⟩ :=
      initialize_source_facts eqRow inst program system accounts data rent r s log systemId h
    rw [logEq] at member
    rcases List.mem_append.mp member with old | write
    · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
      cases bad
    · obtain ⟨slot,index,len,bound,hidx,input,owner,_,range,answerEq,success⟩ :=
        facts a start stop bytes answer write
      have same : index = slot := Result.ok_injective (hidx.symm.trans (initialize_index slot bound))
      have values := congrArg UScalar.val same
      by_cases zero : slot.val = 0
      · exact ⟨index,len,.master,by dsimp only [RoleIndex]; omega,input,owner,range,answerEq,success⟩
      · exact ⟨index,len,.lane,by dsimp only [RoleIndex]; omega,input,owner,range,answerEq,success⟩
  | checkpoint data rent r s log h =>
    obtain ⟨ma,ca,cs,ms,ci,mi,pre,masterInput,checkpointInput,masterOwner,checkpointOwner,
      _,rc,rm,logEq,wc,wm⟩ := checkpoint_source_facts eqRow inst program system accounts data rent r s log systemId h
    rw [logEq] at member
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old | checkpoint | master
    · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
      cases bad
    · cases checkpoint
      exact ⟨pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX,cs,.checkpoint,
        by simp [RoleIndex,pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX],checkpointInput,checkpointOwner,rc,rfl,wc⟩
    · cases master
      exact ⟨pair_forest.FOREST_MASTER_ACCOUNT_INDEX,ms,.master,
        by simp [RoleIndex,pair_forest.FOREST_MASTER_ACCOUNT_INDEX],masterInput,Or.inl masterOwner,rm,rfl,wm⟩
  | deposit data rent r s log h =>
    obtain ⟨la,pa,pi,ll,pl,created,laneInput,pageInput,pageIndices,laneOwner,pageOwner,_,_,facts⟩ :=
      deposit_source_facts eqRow inst program system accounts data rent r s log systemId h
    obtain ⟨which,answerEq,success⟩ := facts a start stop bytes answer member
    rcases which with ⟨rfl,range⟩ | ⟨rfl,range⟩
    · exact ⟨pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,ll,.lane,
        by simp [RoleIndex,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX],laneInput,Or.inl laneOwner,range,answerEq,success⟩
    · exact ⟨pi,pl,.page,pageIndices,pageInput,pageOwner,range,answerEq,success⟩
  | terminal data slot rent r s log h =>
    obtain ⟨la,pa,ma,pi,mi,ll,pl,ml,created,laneInput,pageInput,markerInput,pageIndices,markerIndices,
      laneOwner,pageOwner,markerOwner,_,_,_,facts⟩ :=
      terminal_source_facts eqRow inst program system accounts data slot rent r s log systemId h
    obtain ⟨which,answerEq,success⟩ := facts a start stop bytes answer member
    rcases which with ⟨rfl,range⟩ | ⟨rfl,range⟩ | ⟨rfl,range⟩
    · exact ⟨2#usize,ll,.lane,rfl,laneInput,Or.inl laneOwner,range,answerEq,success⟩
    · exact ⟨pi,pl,.page,pageIndices,pageInput,Or.inl pageOwner,range,answerEq,success⟩
    · exact ⟨mi,ml,.marker,markerIndices,markerInput,markerOwner,range,answerEq,success⟩

/-- The named entry-owner clause remains pending exactly as P1-ACC round 34.
Canonical Pool/System/Token identities are distinct target-program facts.
No prefix, endpoint or configuration-preservation premise is used. -/
theorem every_write_ne_vault {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system token vault : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (kind : HandlerKind) (log : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (source : SourceLog inst program accounts kind log)
    (root : AspisRefine.Payment.Execution21) (entryOwner : Primitive3.EntryOwner accounts root)
    (vaultOwner : (root.pre vault).copied_owner = token)
    (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (member : .WRITE a start stop bytes answer ∈ log) : a.key ≠ vault := by
  obtain ⟨index,len,role,_,input,owner,_,_,_⟩ :=
    every_write_source eqRow inst program system accounts kind log systemId source a start stop bytes answer member
  exact admitted_input_ne_vault accounts root entryOwner index a input program system token vault
    vaultOwner poolDistinct systemDistinct owner

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @every_write_source
#check @every_write_ne_vault
#print axioms every_write_source
#print axioms every_write_ne_vault
end AspisRefine.Pool.VaultConfig.Write6
end
