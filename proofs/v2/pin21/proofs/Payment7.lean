import Terminal7

noncomputable section
namespace V2.Pin7.Payment
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Pin7.Writes V2.Pin7.Custody V2.Pin7.Legs V2.Pin7.Terminal V2.Pin7.Payout
set_option autoImplicit false

def Amounts (req : PairForestTerminalRequest24) (wd fee : Option CustodyPlan24) : Prop :=
  match req.payment with
  | .PrivateTransfer pt =>
      paid wd = 0 ∧ ∀ scale, paid fee = pt.fee_amount.val * planUnitScale scale fee
  | .Withdrawal w =>
      (∀ scale, paid wd = w.amount.val * planUnitScale scale wd) ∧
      (∀ scale, paid fee = w.fee_amount.val * planUnitScale scale fee)

def Outcome (p : PK) (a : Slice AI) (ix : Slice U8) (slot : U64)
    (leg : AI → Slice U8 → vault.VaultBumpHintsV1 → Option CustodyPlan24 → Prop) : Prop :=
  ∃ n bytes req expiry ai s m lane hints w f reg verifier,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok bytes ∧
    PairForestTerminalRequest24.decode bytes = .ok (.Ok req) ∧
    PaymentPublic24.expiry_slot req.payment = .ok expiry ∧
    ¬ slot > UScalar.cast .U64 expiry ∧
    Slice.index_usize a 0#usize = .ok ai ∧ Registry.Read ai s ∧
    decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok m) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (m,lane)) ∧
    Authenticated ai m reg verifier req slot ∧ Verified ai verifier req lane ∧
    Amounts req w f ∧ leg ai s hints w ∧ leg ai s hints f

def Checked (p : PK) (ai : AI) (s : Slice U8) (hints : vault.VaultBumpHintsV1)
    (leg : Option CustodyPlan24) : Prop :=
  Sent ai leg ∧ ∀ canonical b, vault.pool_v1_vault_authority_address p ai.key = .ok (canonical,b) →
    AtBump s b → SearchCreates p → Settled ai canonical hints b leg

variable {p : PK} {a : Slice AI} {ix : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    (eq : PoolPubkeyEqRow) (lamp : PoolLamportsCarried24 cl) (empty : DataIsEmptyLinkRow24 cb)

include eq lamp empty in
theorem terminal (h : process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ())) :
    Outcome p a ix slot (Checked p) := by
  obtain ⟨n,bytes,req,expiry,ai,s,m,lane,native,wd,i,hints,w,f,reg,verifier,
    hb,hd,he,hl,hai,hr,hm,hi,_,_,ha,hv,hp,hs⟩ := terminal_calls eq h
  obtain ⟨hw,hf⟩ := sent hs
  obtain ⟨aw,af⟩ := authorities eq hp
  have check : ∀ leg, Sent ai leg → Authority p ai.key hints m.vault_authority_bump leg →
      Checked p ai s hints leg := by
    intro leg call auth
    refine ⟨call,?_⟩
    intro canonical b search invariant sdk
    rw [Result.ok_injective ((Master.decode_bump hm).symm.trans invariant)] at auth
    exact settled sdk search auth call
  exact ⟨n,bytes,req,expiry,ai,s,m,lane,hints,w,f,reg,verifier,hb,hd,he,hl,hai,hr,hm,hi,
    ha,hv,plan_custody_transfers_w24_payout_eq eq lamp empty hp,check w hw aw,check f hf af⟩

/-- Link reads to the initial write for the same account across checkpoint updates. -/
def ReadsFrom (a : Slice AI) (master : PK) (image : Image) : Prop :=
  ∀ ai s, Slice.index_usize a 0#usize = .ok ai → Registry.Read ai s →
    ai.key = master ∧ Images image.to_slice s

include eq lamp empty in
theorem from_initialisation {initAccounts init mint v payer sys initRent} (sdk : SearchCreates p)
    (start : finalize_initialize_w24 rt p initAccounts init mint false v payer sys initRent () =
      .ok (.Ok (), ())) :
    ∃ plan created image lanes,
      pair_forest.pool_v1_pair_forest_master_address p mint =
        .ok (plan.expected_master, plan.master_bump) ∧
      vault.pool_v1_vault_authority_address p plan.expected_master =
        .ok (plan.vault_authority, plan.vault_authority_bump) ∧
      create_initialize_accounts_24 rt p initAccounts plan mint false v payer sys initRent () =
        .ok (.Ok created, ()) ∧
      write_initialize_accounts_24 initAccounts created image lanes = .ok (.Ok ()) ∧
      ∀ a ix slot rent, ReadsFrom a plan.expected_master image →
        process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ()) →
        Outcome p a ix slot (fun ai _ hints => Settled ai plan.vault_authority hints
          plan.vault_authority_bump) := by
  obtain ⟨plan,created,image,lanes,hm,ha,hc,hw,hist⟩ := initial_spl start
  refine ⟨plan,created,image,lanes,hm,ha,hc,hw,?_⟩
  intro a ix slot rent reads h
  obtain ⟨n,bytes,req,expiry,ai,s,m,lane,hints,w,f,reg,verifier,
    hb,hd,he,hl,hai,hr,hmast,hi,har,hv,amounts,cw,cf⟩ := terminal eq lamp empty h
  obtain ⟨hk,chain⟩ := reads ai s hai hr
  rw [← hk] at ha
  exact ⟨n,bytes,req,expiry,ai,s,m,lane,hints,w,f,reg,verifier,hb,hd,he,hl,hai,hr,hmast,
    hi,har,hv,amounts,cw.2 _ _ ha (hist s chain) sdk,cf.2 _ _ ha (hist s chain) sdk⟩

#print axioms terminal
#print axioms from_initialisation
end V2.Pin7.Payment
