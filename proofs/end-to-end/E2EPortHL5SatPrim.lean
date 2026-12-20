import E2EPortHL5SatDone
/-! Native all-create branch. Tie the raw copy to the actual payer, slot, System account and signer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Fold8 AspisSequenceInvariants.NativeBounds32
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
abbrev AI := solana_account_info.AccountInfo
abbrev PK := solana_pubkey.Pubkey
abbrev Signer := Slice (Slice U8)

def accountArgs (pa a sy : AI) : Infos := (Array.make 3#usize [pa, a, sy]).to_slice

def seedArgs (seed : Signer) : Seeds := (Array.make 1#usize [seed]).to_slice

structure Payer (sys : PK) (pa sy : AI) : Prop where
  eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq
  id : solana_sdk_ids.system_program.id = .ok sys
  loader : solana_sdk_ids.native_loader.id = .ok sy.owner
  paOwn : pa.owner = sys
  paSig : pa.is_signer = true
  paWr : pa.is_writable = true
  paEx : pa.executable = false
  syKey : sy.key = sys
  syEx : sy.executable = true
  sySig : sy.is_signer = false
  syWr : sy.is_writable = false

theorem Payer.valid {sys : PK} {pa sy : AI} (h : Payer sys pa sy) :
    processor.require_payer_owner_and_system_program_v1 pa sys sy = .ok (.Ok ()) := by
  have he := h.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at he
  simp [processor.require_payer_owner_and_system_program_v1, h.id, h.loader, h.paSig, h.paWr,
    h.paEx, h.syKey, h.syEx, h.sySig, h.syWr, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,
    he, Aeneas.Std.bind_tc_eq, bind_ok]

def RentAmount (rent : solana_rent.Rent) (nb : Usize) (lam : U64) : Prop :=
  ∃ r, solana_rent.Rent.minimum_balance rent nb = .ok r ∧
    core.cmp.impls.OrdU64.max r 1#u64 = lam

theorem fresh_amount {sys : PK} {pa sy a : AI} (p : Payer sys pa sy)
    {nb : Usize} {rent : solana_rent.Rent} {lam : U64} (hmin : RentAmount rent nb lam)
    (ho : a.owner = sys) (he : solana_account_info.AccountInfo.data_is_empty a = .ok true)
    (hz : solana_account_info.AccountInfo.impl.lamports a = .ok 0#u64) :
    processor.fresh_account_creation_amounts_v1 pa sys a sy nb rent = .ok (.Ok (lam, 0#u64)) := by
  obtain ⟨r, hm, rfl⟩ := hmin
  have hEq := p.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at hEq
  simp [processor.fresh_account_creation_amounts_v1, p.valid, p.id, ho, he, hz, hm, hEq,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]

def Clones (a : AI) : Prop :=
  ∃ back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a = .ok (a, back)

theorem clones_of_success (hc : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {a : AI} (h : ∃ x, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a = .ok x) :
    Clones a := by
  obtain ⟨⟨a', back⟩, hx⟩ := h
  obtain rfl := hc a a' back hx
  exact ⟨_, hx⟩

theorem invoke_copy {ix : solana_instruction.Instruction} {a : Infos} {s : Seeds}
    {own : PK} {cp : account_write.AccountCopyV1}
    (h : account_write.invoke_signed_copy_owner_and_account_v1 ix a s 0#usize 1#usize = .ok (.Ok (own, cp)))
    (L : List (CallRecord RS)) :
    (logged solana).invoke_signed_copy_owner_and_account_v1 ((), L) ix a s 0#usize 1#usize =
      .ok (.Ok (own, cp), ((), L ++ [.invoke_signed_copy_owner_and_account_v1 () () ix a s
        0#usize 1#usize (.Ok (own, cp))])) := by
  simp [logged, appendCall,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1,
    h, bind_ok]

theorem primitive {pa a sy : AI} {sys pool : PK} {seed : Signer} {rent : solana_rent.Rent}
    {f : Fixture} {nb : Usize} {b : Batch}
    (hs : f.sys = sys) (hp : f.pool = pool) (hpk : pa.key = f.payer) (hk : a.key = f.key)
    (hn : UScalar.cast UScalarTy.U64 nb = f.space)
    (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (ham : processor.fresh_account_creation_amounts_v1 pa sys a sy nb rent = .ok (.Ok (f.funding, 0#u64)))
    (hpa : Clones pa) (ha : Clones a) (hsy : Clones sy)
    (hi : b.infos f = accountArgs pa a sy) (hh : b.seeds f = seedArgs seed)
    (hf : f ∈ b.jobs) {decode} (hc : b.Checks decode) (L : List (CallRecord RS)) :
    processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana)
      ((), L) pa sys a sy nb pool seed =
      .ok (.Ok (sys, f.fresh), ((), L ++ [f.recOA (b.infos f) (b.seeds f)])) := by
  obtain ⟨bp, hpa⟩ := hpa
  obtain ⟨ba, ha⟩ := ha
  obtain ⟨bs, hsy⟩ := hsy
  have hcall := invoke_copy (hc.copy f hf) L
  rw [hi, hh] at hcall ⊢
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1
  simp only [hRent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ham,
    hpa, ha, hsy, Aeneas.Std.uncurry, ↓reduceIte, lift, hn, hpk, hk, ← hp, hc.build f hf]
  rw [← hs]
  exact hcall

#print axioms primitive
#print axioms fresh_amount
end AspisE2E.PortH.L5.Sat
