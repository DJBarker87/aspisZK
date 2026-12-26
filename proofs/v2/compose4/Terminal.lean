import compose4.Dispatch
import compose4.Writes
import compose4.Custody
import compose4.Entry
import compose4.Digests

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose.Step3.Linked.Withdrawal
open Pool

def bumps := (Array.make 4#usize [255#u8,0#u8,254#u8,253#u8]).to_slice

theorem instruction_size : instruction.val.length = 433 := by
  unfold instruction
  rw [Array.val_to_slice,Array.property]
  rfl

private theorem bound : (429#usize).val ≤ instruction.length := by
  change 429 ≤ instruction.val.length
  rw [instruction_size]
  decide

theorem prefix429 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      instruction { «end» := 429#usize } = .ok request.to_slice := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [bound, ↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  rw [Slice.from_val,Array.val_to_slice]
  exact instruction_prefix.2.2

theorem suffix4 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      instruction { start := 429#usize } = .ok bumps := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index
  simp only [bound, ↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  unfold Slice.drop bumps instruction
  simp only [Slice.from_val,Array.val_to_slice,Array.make_val]
  change (request.val ++ [255#u8,0#u8,254#u8,253#u8]).drop (429#usize).val = _
  rw [← request.property,List.drop_left]

theorem fee_hints : validate_terminal_fee_and_hints_w24 true 37#u32 254#u8 253#u8 =
    .ok (.Ok true) := by
  have limit : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT
    rfl
  unfold validate_terminal_fee_and_hints_w24
  rw [limit,bind_ok,ite_eq_right (by decide)]
  rfl

/-- The remaining calls specific to the signed request. Internal checks
in these fields are proof obligations, separate from SDK liveness. -/
structure Checks (p : PK) (a : Slice AI) (clk : solana_clock.Clock) (rent : solana_rent.Rent)
    (k : V2.Funds10.Sample.Keys) where
  req : PairForestTerminalRequest24
  master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  lane : PairForestLaneState24
  layout : SpendLayout24
  m : AI
  mark : AI
  payer : AI
  system : AI
  sysvar : AI
  carrier : Array U8 32#usize
  len : Option Usize
  reg : Slice AI
  decoded : PairForestTerminalRequest24.decode request.to_slice = .ok (.Ok req)
  inputs : decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane))
  wd : is_withdrawal_24 req.payment = .ok true
  fee : PaymentPublic24.fee_amount req.payment = .ok 37#u32
  expiry : U32
  expiryAt : PaymentPublic24.expiry_slot req.payment = .ok expiry
  live : clk.slot.val ≤ expiry.val
  splOnly : vault.is_native_sol_identity_v1 master.identity = .ok false
  layoutOk : plan_spend_layout_w24 p a lane true true false 255#u8 0#u8 = .ok (.Ok layout)
  masterAt : Slice.index_usize a 0#usize = .ok m
  masterKey : m.key = k.master
  markerAt : Slice.index_usize a layout.marker_index = .ok mark
  payerAt : Slice.index_usize a layout.payer_index = .ok payer
  systemAt : Slice.index_usize a layout.system_index = .ok system
  sysvarAt : Slice.index_usize a layout.sysvar_index = .ok sysvar
  payerOk : processor.require_payer_and_system_program payer system = .ok (.Ok ())
  digest : PaymentPublic24.delivery_digest req.payment = .ok carrier
  delivery : validate_delivery_carrier_w24 p sysvar true carrier = .ok (.Ok ())
  planned : plan_custody_transfers_w24 p a m master req layout.token_start
    ⟨254#u8,253#u8⟩ false rent = .ok (.Ok ((withdrawal k).withdrawal,(withdrawal k).fee))
  serial : PaymentPublic24.nullifier req.payment = .ok nf
  prepared : prepare_marker_account_24 rt () p m master.identity.asset_mint master.bump
    serialBytes payer mark system rent = .ok (.Ok len,())
  registry : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
    {start := layout.registry_start, «end» := Usize.wrapping_add layout.registry_start 2#usize} = .ok reg
  proofAccounts : ∀ v b c, Slice.index_usize a layout.verifier_index = .ok v →
    Slice.index_usize a layout.proof_index = .ok b → Slice.index_usize a layout.vcheck_index = .ok c →
    validate_verifier_and_proof_accounts_w24 m master reg v b c req clk.slot = .ok (.Ok ())
  verified : verify_return_data_w24 req m.key lane response.to_slice =
    .ok (.Ok (laneImage,next_root,2#u64))

#print axioms prefix429
#print axioms suffix4
#print axioms fee_hints
end V2.Compose.Step3
