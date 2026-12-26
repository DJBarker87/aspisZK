import compose4.Tag

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose.Step3.Linked.Withdrawal

theorem TaggedReturn.cpi {a req layout ret} (tag : TaggedReturn a req layout ret) :
    TerminalVerifierCpiReturn24 a req layout ret := by
  obtain ⟨a0,a1,a2,a6,a7,a8,a9,a10,m0,m1,m2,m3,m4,m5,m6,v,c0,c1,c2,c3,c4,c5,c6,c7,p,b,
    h0,h1,h2,h6,h7,h8,h9,h10,g0,g1,g2,g3,g4,g5,g6,hv,r0,r1,r2,r3,r4,r5,r6,r7,call,_,bytes⟩ := tag
  exact ⟨a0,a1,a2,a6,a7,a8,a9,a10,m0,m1,m2,m3,m4,m5,m6,v,c0,c1,c2,c3,c4,c5,c6,c7,p,b,
    h0,h1,h2,h6,h7,h8,h9,h10,g0,g1,g2,g3,g4,g5,g6,hv,r0,r1,r2,r3,r4,r5,r6,r7,call,bytes⟩

macro "nextCall " h:term : tactic =>
  `(tactic| (apply (std_bind_eq_ok_iff _ _ _).mpr; refine ⟨_, $h, ?_⟩))

theorem handler {p a clk rent k} (x : Checks p a clk rent k)
    (eq : PoolPubkeyEqRow)
    (tag : TaggedReturn a request.to_slice x.layout response.to_slice)
    (settle : settle_custody_w24 a x.m x.layout.token_start true (withdrawal k).withdrawal
      (withdrawal k).fee = .ok (.Ok ()))
    (writes : write_terminal_state_w24 a x.lane.tree.root laneImage Pool.next_root 2#u64
      x.layout.page serialBytes x.layout.marker_index x.len = .ok (.Ok ()))
    (publish : solana_program.program.set_return_data response.to_slice = .ok ()) :
    process_pair_forest_terminal_w24 rt p a instruction clk.slot rent () = .ok (.Ok (),()) := by
  obtain ⟨a0,a1,a2,a6,a7,a8,a9,a10,m0,m1,m2,m3,m4,m5,m6,v,c0,c1,c2,c3,c4,c5,c6,c7,id,b,
    h0,h1,h2,h6,h7,h8,h9,h10,g0,g1,g2,g3,g4,g5,g6,hv,r0,r1,r2,r3,r4,r5,r6,r7,call,pid,bytes⟩ := tag
  have same := Result.ok_injective (h0.symm.trans x.masterAt)
  subst a0
  have length : Slice.len instruction = Usize.wrapping_add 429#usize W24_BUMP_HINTS_BYTES := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val,show instruction.length = 433 from instruction_size,Usize.wrapping_add_val_eq]
    unfold W24_BUMP_HINTS_BYTES
    exact (Nat.mod_eq_of_lt (UScalar.hSize 433#usize)).symm
  unfold process_pair_forest_terminal_w24
  rw [terminal_request_24_bytes_eq,bind_ok,lift,bind_ok,ite_eq_right (by simp [length]),
    prefix429,bind_ok,suffix4,bind_ok]
  nextCall (show Slice.index_usize bumps 0#usize = .ok 255#u8 from by simp [bumps,Slice.index_usize])
  nextCall (show Slice.index_usize bumps 1#usize = .ok 0#u8 from by simp [bumps,Slice.index_usize])
  nextCall (show Slice.index_usize bumps 2#usize = .ok 254#u8 from by simp [bumps,Slice.index_usize])
  nextCall (show Slice.index_usize bumps 3#usize = .ok 253#u8 from by simp [bumps,Slice.index_usize])
  rw [x.decoded,bind_ok,core.result.Result.map_err]
  have expiryLift : lift (UScalar.cast .U64 x.expiry) = .ok (UScalar.cast .U64 x.expiry) := rfl
  have notExpired : ¬ (clk.slot > UScalar.cast .U64 x.expiry) := by
    intro hgt
    have hv : (UScalar.cast .U64 x.expiry).val = x.expiry.val := by
      rw [UScalar.cast_val_eq]
      have hx : x.expiry.val < 2 ^ 32 := by
        have h := x.expiry.hBounds
        first | exact h | simpa [UScalarTy.numBits] using h
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx (by decide))
    have hlt : (UScalar.cast .U64 x.expiry).val < clk.slot.val := hgt
    have := x.live
    omega
  simp only [bind_ok,try_branch_ok,x.inputs,x.expiryAt,x.wd,x.fee,fee_hints,expiryLift,notExpired,↓reduceIte]
  nextCall x.splOnly
  nextCall x.layoutOk
  nextCall (try_branch_ok _)
  nextCall x.masterAt
  nextCall h1
  nextCall h2
  nextCall x.markerAt
  nextCall x.payerAt
  nextCall x.systemAt
  nextCall h6
  nextCall (result_lift_eq_ok _)
  nextCall h7
  nextCall h8
  nextCall h9
  nextCall h10
  nextCall x.sysvarAt
  simp only [x.payerOk,bind_ok,try_branch_ok,x.digest,x.delivery,x.planned,x.serial,serial_encoding,x.prepared,
    lift,x.registry,x.proofAccounts _ _ _ h8 h9 h10]
  nextCall (try_branch_ok _)
  nextCall g0
  nextCall g1
  nextCall g2
  nextCall g3
  nextCall g4
  nextCall g5
  nextCall g6
  nextCall hv
  nextCall r0
  nextCall r1
  nextCall r2
  nextCall r3
  nextCall r4
  nextCall r5
  nextCall r6
  nextCall r7
  nextCall call
  simp only [try_branch_ok,bind_ok,core.option.Option.ok_or,settle]
  nextCall ((pubkey_ne_false_iff eq _ _).mpr pid)
  simp only [Bool.false_eq_true,↓reduceIte,bytes,x.verified,bind_ok,try_branch_ok,publish]
  nextCall writes
  nextCall (try_branch_ok _)
  rfl

#print axioms TaggedReturn.cpi
#print axioms handler
end V2.Compose.Step3
