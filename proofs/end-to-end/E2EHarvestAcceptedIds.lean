import E2EPortHG1ReplayReply
import AspisAdapterPoolIdentity
set_option autoImplicit false
noncomputable section
namespace AspisE2E.ReleaseIds
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Adapter AspisRefine.Stage2
open AspisRefine.Payment AspisE2E.NativeJoin AspisE2E.PortH.G1
open Aeneas.Std.Result

abbrev Id32 := Array U8 32#usize

def Binds (p r : Id32) : Prop :=
  r1_pool_adapter.pool_program_id = .ok p ∧
  r1_pool_adapter.registry_program_id = .ok r

theorem unique {p r p' r' : Id32} (x : Binds p r) (y : Binds p' r') :
    p = p' ∧ r = r' :=
  ⟨Result.ok_injective (x.1.symm.trans y.1), Result.ok_injective (x.2.symm.trans y.2)⟩

private theorem validation {α : Type}
    (next : Statement → Join.Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) (out : α)
    (h : entry next program_id accounts data slot = .ok (.Ok out)) :
    ∃ v, r1_pool_adapter.owned.validate_asq8 program_id accounts data slot = .ok (.Ok v) := by
  unfold entry at h
  dsimp only at h
  split at h
  · simp at h
  ·
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨bad,hbad,h⟩ := h
    split at h
    · simp at h
    ·
      rw [AspisRefine.Parser.bind_eq_ok_iff] at h
      obtain ⟨validated,hvalidated,h⟩ := h
      cases validated with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
      | Ok val => exact ⟨val,hvalidated⟩

def Authenticated (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (p r : Id32) : Prop :=
  ∃ ma ra mb master pool registryProgram,
    Slice.index_usize accounts 1#usize = .ok ma ∧
    Slice.index_usize accounts 4#usize = .ok ra ∧
    r1_pool_adapter.owned.OwnedAccount.data ma = .ok (.Ok mb) ∧
    r1_pool_adapter.decode_master_box mb = .ok (.Ok master) ∧
    r1_pool_adapter.owned.require_readonly_account ma pool = .ok (.Ok ()) ∧
    solana_pubkey.Pubkey.to_bytes pool = .ok p ∧
    master.verifier_policy.registry_program = r ∧
    solana_pubkey.Pubkey.new_from_array r = .ok registryProgram ∧
    r1_pool_adapter.owned.require_readonly_account ra registryProgram = .ok (.Ok ())

theorem entry_authenticates {α : Type}
    (next : Statement → Join.Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) (out : α)
    (h : entry next program accounts data slot = .ok (.Ok out)) :
    ∃ p r, Binds p r ∧ Authenticated accounts p r := by
  obtain ⟨v,hv⟩ := validation _ _ _ _ _ _ h
  obtain ⟨request,a,pool,lane,current,candidate,_,_,_,ha,_⟩ :=
    validated_authentication program accounts data slot v hv
  obtain ⟨ma,ca,la,ra,ea,mb,cb,lb,hma,_,_,hra,_,hmb,hdecode,hregistry,_,_,_,_,_,_,hro,_⟩ :=
    authenticate_source program pool accounts lane current a ha
  obtain ⟨p,r,rp,hp,hbytes,hr,hnew,hpolicy,_,_,_,hreg,_⟩ :=
    invariant_registry_success program pool ma ra ea a.master current hregistry
  exact ⟨p,r,⟨hp,hr⟩,ma,ra,mb,a.master,pool,rp,hma,hra,hmb,hdecode,hro,hbytes,hpolicy,hnew,hreg⟩

#print axioms unique
#print axioms entry_authenticates
end AspisE2E.ReleaseIds
