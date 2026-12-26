import compose5.ProofAccounts
import compose5.Page
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open V2.Compose.Step3.Linked.Withdrawal V2.Funds2.MarkerUniqueness24
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


theorem carrier {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (id : solana_sdk_ids.sysvar.instructions.ID = .ok (keyAt s 18)) (rd : readable (a 18))
    (bytes : pair_forest.check_delivery_carrier_bytes_v1 (contents 18) program true payment.delivery_digest =
      .ok (.Ok ())) :
    validate_delivery_carrier_w24 (pk s program) (a 18) true payment.delivery_digest = .ok (.Ok ()) := by
  obtain ⟨_,_,b,d⟩ := readBytes s h sdk.borrowCarried 18 rd
  have eq : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey (a 18).key (keyAt s 18) = .ok false :=
    same sdk.pubkeyEq _
  unfold validate_delivery_carrier_w24
  simp only [id,bind_ok,eq,Bool.false_eq_true,↓reduceIte,
    show (a 18).is_writable = false from rfl,show (a 18).is_signer = false from rfl,
    b,d,Aeneas.Std.uncurry,view s,bytes]

structure Environment : Prop where
  native : solana_sdk_ids.native_loader.id = .ok (pk s (owner 6))
  loader : solana_sdk_ids.bpf_loader_upgradeable.id = .ok (a 9).owner
  other : ∃ k, solana_sdk_ids.bpf_loader.id = .ok k
  instructions : solana_sdk_ids.sysvar.instructions.ID = .ok (keyAt s 18)
  length : solana_account_info.AccountInfo.data_len (a 17) = .ok 1768#usize
  read18 : readable (a 18)
  lookups : Lookup s h
  ops : Operations s h

/-- Each field is an outstanding internal computation. -/
structure Pending (clk : solana_clock.Clock) (rent : solana_rent.Rent) : Prop where
  codecs : Decodes
  page : Page s h
  carrierBytes : pair_forest.check_delivery_carrier_bytes_v1 (contents 18) program true payment.delivery_digest =
    .ok (.Ok ())
  registryAuth : selection s h clk.slot
  plan : plan_custody_transfers_w24 (pk s program) (inputs s h) (a 0) master terminal 11#usize
    ⟨254#u8,253#u8⟩ false rent = .ok (.Ok ((withdrawal (keys s)).withdrawal,(withdrawal (keys s)).fee))
  marker : prepare_marker_account_24 rt () (pk s program) (a 0) pk_mint 254#u8 serialBytes (a 5)
    (a 4) (a 6) rent = .ok (.Ok (some 48#usize),())
  /-- V2-PIN-6: the clock slot does not exceed the statement's `expiry_slot`. -/
  live : clk.slot.val ≤ payment.expiry_slot.val

def checkedInputs {rb clk rent} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (env : Environment s h) (x : Pending s h clk rent) (hash : digestRow) :
    Checks (pk s program) (inputs s h) clk rent (keys s) where
  req := terminal
  master := master
  lane := lane
  layout := layout s
  m := a 0
  mark := a 4
  payer := a 5
  system := a 6
  sysvar := a 18
  carrier := payment.delivery_digest
  len := some 48#usize
  reg := registry s h
  decoded := x.codecs.requestOk
  inputs := accounts s h sdk x.codecs env.lookups env.ops
  wd := rfl
  fee := rfl
  expiry := payment.expiry_slot
  expiryAt := rfl
  live := x.live
  splOnly := spl s
  layoutOk := layoutOk s h sdk x.page env.ops
  masterAt := position s h 0 _ rfl
  masterKey := rfl
  markerAt := position s h 4 _ rfl
  payerAt := position s h 5 _ rfl
  systemAt := position s h 6 _ rfl
  sysvarAt := position s h 18 _ rfl
  payerOk := payer s h sdk.pubkeyEq sdk.systemId env.native
  digest := rfl
  delivery := carrier s h sdk env.instructions env.read18 x.carrierBytes
  planned := x.plan
  serial := rfl
  prepared := x.marker
  registry := reg s h
  proofAccounts := by
    intro v b c hv hb hc
    cases Result.ok_injective (hv.symm.trans (position s h 9 _ rfl))
    cases Result.ok_injective (hb.symm.trans (position s h 10 _ rfl))
    cases Result.ok_injective (hc.symm.trans (position s h 17 _ rfl))
    obtain ⟨_,other⟩ := env.other
    exact proofAccounts s h sdk.pubkeyEq env.loader other env.length x.registryAuth
  verified := checkReturn s x.codecs hash

#print axioms checkedInputs
end V2.Compose.Step3.Capture
