import compose5.Frozen
import compose5.Guards
import compose5.Request
import compose5.Slices
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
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

def Read (i : Slot) (x : Slice U8) : Prop :=
  ∃ r back, solana_account_info.AccountInfo.try_borrow_data (v i) = .ok (.Ok r,back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok x

structure VerifierInputs (clk : solana_clock.Clock) : Prop where
  pool : _root_.r1_pool_adapter_w24.pool_program_id = .ok program
  time : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clk)
  length : solana_account_info.AccountInfo.try_data_len (v 17) = .ok (.Ok 1768#usize)
  proof : Read s h 10 staged.to_slice
  lane : Read s h 2 data2.to_slice
  hash : digestRow
  decoded : PairForestTerminalRequest24.decode request.to_slice = .ok (.Ok req)
  auth : auth_master_and_registry_w24 (keyAt s 9) (pk s program) req (v 0) (v 7) (v 8)
    clk.slot = .ok (.Ok domain)
  checkpoint : check_checkpoint_w24 (pk s program) req (v 0).key domain (v 1) = .ok (.Ok ())
  build : build_stmt_boxed_w24 (pk s program) req (v 0).key domain (v 2) data2.to_slice
    staged.to_slice = .ok (.Ok (fixturePub,1#u64))

theorem adapter_run {clk} (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (x : VerifierInputs s h clk) (acceptedProof : signedCall.actual) : adapter s h := by
  obtain ⟨r0,b0,t0,d0⟩ := x.proof
  obtain ⟨r2,b2,t2,d2⟩ := x.lane
  have key : solana_pubkey.Pubkey.new_from_array program = .ok (pk s program) :=
    (e.pubkey_new_from_array_eq _).symm.trans (mk s _)
  have len : (forwarded s h).len = 7#usize := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change (seven s h).to_slice.val.length = _
    rw [Array.val_to_slice,Array.property]
  have i0 : Slice.index_usize (forwarded s h) 0#usize = .ok (v 10) := rfl
  have i1 : Slice.index_usize (forwarded s h) 1#usize = .ok (v 0) := rfl
  have i2 : Slice.index_usize (forwarded s h) 2#usize = .ok (v 1) := rfl
  have i3 : Slice.index_usize (forwarded s h) 3#usize = .ok (v 2) := rfl
  have i4 : Slice.index_usize (forwarded s h) 4#usize = .ok (v 7) := rfl
  have i5 : Slice.index_usize (forwarded s h) 5#usize = .ok (v 8) := rfl
  have i6 : Slice.index_usize (forwarded s h) 6#usize = .ok (v 17) := rfl
  have distinct := distinctSeven s h e eq
  unfold seven at distinct
  have plus : Usize.wrapping_add 113#usize PAYMENT_STATEMENT_24_BYTES = 429#usize := by
    unfold PAYMENT_STATEMENT_24_BYTES
    apply UScalar.val_eq_imp
    exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
  have total : Usize.wrapping_add 848#usize 65372#usize = 66220#usize := by
    apply UScalar.val_eq_imp
    exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
  have result : f5w24_one_tx.verify_unobserved_with_slices
      SolanaDigest.Insts.Aspis_coreDigestDigest32 fixturePub
      (some ⟨payBytes.to_slice,fixtureSlices.live_tree_bytes,candidate.to_slice⟩)
      fixtureProof () = .ok (.Ok ()) := by
    rw [payment_input,after_input]
    exact acceptedProof
  unfold adapter process_w24
  simp only [len,i0,i1,i2,i3,i4,i5,i6,bind_ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    sizeOfArray,requestLength,x.decoded,core.result.Result.map_err,try_branch_ok]
  simp only [show req.verifier_profile = profile from rfl,show req.verifier_release = release from rfl,
    show req.pool = program from rfl, ← profile_eq, ← release_eq,equal32,bind_ok,Bool.false_eq_true,
    ↓reduceIte,x.pool,nullifier,laneChoice,try_branch_ok,
    show req.output_lane = 3#u8 from rfl,bne_self_eq_false,anchor,show req.checkpoint_sequence = 1#u64 from rfl]
  simp only [key,bufferFlags,checkpointFlags s h e eq x.length,
    owned s h e eq 0 rfl rfl,owned s h e eq 1 rfl rfl,owned s h e eq 2 rfl rfl,
    distinct,x.time,x.auth,x.checkpoint,t0,t2,d2,d0,x.build,bind_ok,try_branch_ok,Aeneas.Std.uncurry]
  simp only [lift,plus,suffix316,array316,bind_ok,try_branch_ok,
    live848,tree,first848,V2.Refine.proof_size,total,suffix65372,result]
  exact encoded e x.hash
#print axioms adapter_run
end V2.Compose.Step3.Capture
