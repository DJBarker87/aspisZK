import compose5.Binding
import compose5.Forward
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "v" => readonlyInfo s h
def seven := Array.make 7#usize [v 10,v 0,v 1,v 2,v 7,v 8,v 17]

theorem distinctSeven (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow) :
    require_distinct_accounts (seven s h) = .ok (.Ok ()) := by
  have ne (i j : Slot) (d : i ≠ j) :
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq (v i).key (v j).key = .ok false := by
    rw [← e.pubkey_eq_eq]
    obtain ⟨b,r,f⟩ := eq (keyAt s i) (keyAt s j)
    cases b
    · exact r
    · exact False.elim (d (injective s (f.mp rfl)))
  have i0 : Array.index_usize (seven s h) 0#usize = .ok (v 10) := rfl
  have i1 : Array.index_usize (seven s h) 1#usize = .ok (v 0) := rfl
  have i2 : Array.index_usize (seven s h) 2#usize = .ok (v 1) := rfl
  have i3 : Array.index_usize (seven s h) 3#usize = .ok (v 2) := rfl
  have i4 : Array.index_usize (seven s h) 4#usize = .ok (v 7) := rfl
  have i5 : Array.index_usize (seven s h) 5#usize = .ok (v 8) := rfl
  have i6 : Array.index_usize (seven s h) 6#usize = .ok (v 17) := rfl
  unfold require_distinct_accounts
  simp only [i0,i1,i2,i3,i4,i5,i6,bind_ok,Bool.false_eq_true,↓reduceIte,
    ne 10 0 (by decide),
    ne 10 1 (by decide),
    ne 10 2 (by decide),
    ne 10 7 (by decide),
    ne 10 8 (by decide),
    ne 10 17 (by decide),
    ne 0 1 (by decide),
    ne 0 2 (by decide),
    ne 0 7 (by decide),
    ne 0 8 (by decide),
    ne 0 17 (by decide),
    ne 1 2 (by decide),
    ne 1 7 (by decide),
    ne 1 8 (by decide),
    ne 1 17 (by decide),
    ne 2 7 (by decide),
    ne 2 8 (by decide),
    ne 2 17 (by decide),
    ne 7 8 (by decide),
    ne 7 17 (by decide),
    ne 8 17 (by decide)]

theorem commonKey (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (x : solana_pubkey.Pubkey) :
    core.cmp.impls.PartialEqShared.ne
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x = .ok false := by
  obtain ⟨b,r,f⟩ := eq x x
  rw [f.mpr rfl,e.pubkey_eq_eq] at r
  unfold core.cmp.impls.PartialEqShared.ne
  change core.cmp.PartialEq.ne.default _ x x = _
  unfold core.cmp.PartialEq.ne.default
  simp [r,Bind.bind]

theorem owned (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (i : Slot) (own : (v i).owner = pk s program) (flag : (v i).executable = false) :
    require_readonly_account (v i) (pk s program) = .ok (.Ok ()) := by
  unfold require_readonly_account
  rw [own,commonKey e eq,bind_ok,flag]
  rfl

theorem bufferFlags : require_readonly_buffer (v 10) = .ok (.Ok ()) := by rfl

theorem checkpointFlags (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (length : solana_account_info.AccountInfo.try_data_len (v 17) = .ok (.Ok 1768#usize)) :
    require_verifier_checkpoint (v 17) (keyAt s 9) = .ok (.Ok ()) := by
  unfold require_verifier_checkpoint
  rw [show (v 17).owner = keyAt s 9 from rfl,commonKey e eq,bind_ok]
  simp only [show (v 17).is_signer = false from rfl,show (v 17).is_writable = false from rfl,
    show (v 17).executable = false from rfl,Bool.false_eq_true,↓reduceIte,length,bind_ok,
    try_branch_ok,checkpoints, bne_self_eq_false]

#print axioms distinctSeven
#print axioms checkpointFlags
end V2.Compose.Step3.Capture
