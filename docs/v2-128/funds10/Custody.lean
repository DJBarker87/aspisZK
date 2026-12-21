import Readback

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace V2.Funds10
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P

structure Vault where
  key : PK
  native : Bool

def cash (v : Vault) (s : State) : Nat :=
  if v.native then (s v.key).copied_lamports.val else balance (s v.key)

def credits (amt : U32) : DepositTransferPlan24 → Nat
  | .Native _ => amt.val * V2.Funds2.VaultCustody24.NATIVE_SOL_UNIT
  | .Spl x => amt.val * splUnitScale x.decimals

def five (a : Slice AI) (i : Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
    { start := i, «end» := Usize.wrapping_add i 5#usize }

-- Only the destination copy of the unsigned CPI is needed. The state t
-- denotes the instant after this call and before the lane and page writes.
def DepositLink (p : PK) (v : Vault) (s t : State) (a : Slice AI) (i : Usize)
    (plan : DepositTransferPlan24) : Prop :=
  match plan with
  | .Native x =>
    v.native = true ∧ x.vault = v.key ∧ x.vault_before.val = cash v s ∧
    ∀ part, nativeRange a i = .ok part →
      (∀ arr back, vault.exact_native_deposit_transfer_account_infos_v1 part = .ok (.Ok arr,back) →
        UnsignedCopyTwoCallReadbackProposed24 p a i (.Native x) x.instruction
          (Array.to_slice arr) 0#usize 1#usize t) ∧
      (∀ k, Slice.index_usize part 1#usize = .ok k → k.key = x.vault) ∧
      (∀ k, Slice.index_usize part 1#usize = .ok k → InstructionAccountWritable24 x.instruction k)
  | .Spl x =>
    v.native = false ∧ x.vault = v.key ∧ x.vault_before.val = cash v s ∧
    (∀ part arr back, five a i = .ok part →
      vault.exact_transfer_account_infos_v1 part = .ok (.Ok arr,back) →
      UnsignedCopyTwoCallReadbackProposed24 p a i (.Spl x) x.instruction
        (Array.to_slice arr) 0#usize 2#usize t) ∧
    (∀ part k, five a i = .ok part → Slice.index_usize part 3#usize = .ok k → k.key = x.vault) ∧
    (∀ part k, five a i = .ok part → Slice.index_usize part 3#usize = .ok k →
      InstructionAccountWritable24 x.instruction k)

variable {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {v : Vault} {s t : State} {a : Slice AI}

theorem credit {i inputs expected native rent pl updated adj}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (plan : plan_deposit_transfer_24 p a inputs i expected native rent = .ok (.Ok pl))
    (adjust : adjust_deposit_transfer_plan_24 pl updated = .ok (.Ok adj))
    (settle : settle_deposit_transfer_24 rt p () a i adj = .ok (.Ok (), ()))
    (link : DepositLink p v s t a i adj) :
    cash v t = cash v s + credits inputs.amount adj := by
  cases native with
  | true =>
    obtain ⟨m,part,x,_,hr,hp,rfl⟩ := native_plan plan
    obtain ⟨y,rfl,_,amt,bef,aft⟩ := adjust_deposit_transfer_plan_native_preserves_vault _ _ _ adjust
    obtain ⟨_,_,_,_,_,_,_,size,_,add⟩ := plan_native_deposit_transfer_sound
      sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty _ _ _ _ _ _ _ hp
    obtain ⟨kind,key,pre,guards⟩ := link
    obtain ⟨row,keys,w⟩ := guards _ hr
    have read := nativeCopy_of_proposed_unsigned_readback sdk.pubkeyEq sdk.accountClone hr settle row keys w
    unfold settle_deposit_transfer_24 at settle
    dsimp only at settle
    rw [result_lift_eq_ok,bind_ok] at settle
    takeCall settle z hz
    cases Result.ok_injective (hr.symm.trans hz)
    takeCall settle pair he
    obtain ⟨r,back⟩ := pair
    rcases r with infos | err
    case Err => cases Result.ok_injective settle
    takeCall settle ss hs
    cases Result.ok_injective hs
    takeTryPair settle copies hc
    obtain ⟨src,dest⟩ := copies
    takeCall settle result hv
    rw [read _ _ _ _ he hc, (Prod.mk.inj (Result.ok_injective settle)).1] at hv
    have eq := (validate_exact_native_deposit_delta_sound sdk.pubkeyEq _ _ _ _ _ hv).1
    rw [← pre, cash, ite_eq_left kind, ← key, eq, aft, add, ← bef, size]
    rfl
  | false =>
    unfold plan_deposit_transfer_24 at plan
    tryValue plan count hcount
    tryValue plan unique hu
    dsimp only at plan
    rw [result_lift_eq_ok,bind_ok] at plan
    takeCall plan part hr
    takeCall plan tok ht
    takeCall plan token htoken
    tryValue plan valid hv
    takeCall plan m hm
    tryValue plan x hx
    cases core.result.Result.Ok.inj (Result.ok_injective plan)
    cases core.result.Result.Ok.inj (Result.ok_injective adjust)
    obtain ⟨kind,key,pre,row,keys,w⟩ := link
    have read := creditReadback_of_proposed_unsigned_readback sdk.pubkeyEq sdk.accountClone settle row keys w
    have eq := unsigned_balance hx settle read
    rw [← pre, cash, ite_eq_right (by simp [kind]), ← key, eq]
    rfl

def paid : Option CustodyPlan24 → Nat
  | none => 0
  | some (.Native x) => x.amount.val
  | some (.Spl x) => x.amount.val

-- The two legs are ordered. For SPL legs, SignedReadback embeds
-- SliceDistinctKeys24 (discharged via exact_five_withdrawal_accounts),
-- InstructionAccountWritable24, and ai.executable = false.
def Leg (p : PK) (m : AI) (v : Vault) (s t : State) : Option CustodyPlan24 → Prop
  | none => s = t
  | some (.Native x) => v.native = true ∧
    ∃ src dst, src.key = v.key ∧ dst.key = x.destination ∧
      account_write.transfer_lamports_v1 src dst x.amount = .ok (.Ok ()) ∧
      TransferLamportsEffect24 s t src dst x.amount
  | some (.Spl x) => v.native = false ∧ AtomPoolOwnerWriteRow24 p s t ∧
    ∃ part amt,
      (∀ ai, Slice.index_usize part 1#usize = .ok ai → ai.key = v.key) ∧
      (∀ ai, Slice.index_usize part 1#usize = .ok ai → InstructionAccountWritable24 x.instruction ai) ∧
      (∀ ai, Slice.index_usize part 1#usize = .ok ai → ai.executable = false) ∧
      SignedReadback m part x t ∧ settle_spl_plan_w24 m part x = .ok (.Ok ()) ∧
      x.vault_before.val = cash v s ∧
      vault.withdrawal_plan_from_checked_values_v1 x.mint v.key x.destination x.authority
        amt x.vault_before x.destination_before x.decimals x.authority_bump = .ok (.Ok x)

def Keeps (p : PK) (s t : State) := ∀ k, MarkerOccupied24 p s k → MarkerOccupied24 p t k

theorem debit {m x} (hEq : PoolPubkeyEqRow) (clone : PoolAccountInfoCloneRow24)
    (h : Leg p m v s t x) :
    cash v t + paid x = cash v s ∧ Keeps p s t := by
  rcases x with _ | (spl | nat)
  · change s = t at h
    subst t
    exact ⟨rfl, fun _ hk => hk⟩
  · obtain ⟨kind,atom,part,amt,src,w,ne,read,call,bef,plan⟩ := h
    have eq := signed_balance hEq clone read src w ne plan call
    have sz := (withdrawal_plan_from_checked_values_v1_sound _ _ _ _ _ _ _ _ _ _ plan).2.1
    refine ⟨?_,fun _ hk => markerOccupied_preserved_nonPool atom hk⟩
    rw [← bef,cash,ite_eq_right (by simp [kind]),paid,sz]
    exact eq
  · obtain ⟨kind,src,dst,key,_,_,step⟩ := h
    refine ⟨?_,fun _ hk => markerOccupied_preserved_transfer_lamports step hk⟩
    simp only [cash,kind,↓reduceIte,paid,← key]
    exact step.2.2.2.2.1

#print axioms credit
#print axioms debit
end V2.Funds10
