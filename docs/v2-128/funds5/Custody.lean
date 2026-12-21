import funds5.Credit
import funds5.Selection
import funds5.Forest
import funds4.NativePoolHandlers24
import funds5.Salt
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

open V2.Funds3.SplVaultCustody24

-- Raw custody projection of AspisVaultCustodyBytes11.lean:30-36,80-92
-- and E2ESplRows.lean:125-198 in archive/e2e-spl2.
def config (c : Copy) :=
  (c.copied_owner, c.copied_data.deref.val.take 64 ++
   (c.copied_data.deref.val.drop 72).take 36 ++ c.copied_data.deref.val.drop 109)

def live (c : Copy) :=
  (c.copied_data.deref.val.drop 108).head? = some 1#u8 ∨
  (c.copied_data.deref.val.drop 108).head? = some 2#u8

structure Tracking where
  pool : PK
  token : PK
  system : PK
  sv : SplVaultSpec24
  initial : Copy
  distinct : pool ≠ token
  sysDistinct : system ≠ token
  initialOwner : initial.copied_owner = token
  tokenID : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token
  clean : ∃ parsed, vault.parse_legacy_token_account_v1 initial.copied_data.deref = .ok (.Ok parsed) ∧
    parsed.mint = sv.mintKey ∧ parsed.authority = sv.authorityKey ∧ parsed.is_native = false ∧
    parsed.has_delegate = false ∧ parsed.delegated_amount = 0#u64 ∧ parsed.has_close_authority = false
  canonical : ∃ key bump, vault.pool_v1_vault_authority_address pool key = .ok (sv.authorityKey,bump)
  nonSystem : sv.authorityKey ≠ system
  nonIncinerator : ∀ inc, solana_pubkey.Pubkey.from_str_const
    (toStr "1nc1nerator11111111111111111111111111111111") = .ok inc → sv.authorityKey ≠ inc

variable {v : Tracking} {s t : State}

def safeOwner (v : Tracking) (s : State) :=
  ((s v.sv.authorityKey).copied_owner = v.system ∨
   (s v.sv.authorityKey).copied_owner = v.pool ∨ (s v.sv.authorityKey).copied_owner = v.token) ∧
  NotTokenMultisig24 v.token s v.sv.authorityKey

def shape (v : Tracking) (s : State) :=
  (s v.sv.vaultKey).copied_owner = v.token ∧ config (s v.sv.vaultKey) = config v.initial ∧
  live (s v.sv.vaultKey) ∧ safeOwner v s

def funds (v : Tracking) (s : State) := balance (s v.sv.vaultKey)

def nonDebit (v : Tracking) (s t : State) :=
  shape v s → shape v t ∧ funds v s ≤ funds v t

theorem preserve (same : shape v s →
    (t v.sv.vaultKey).copied_owner = (s v.sv.vaultKey).copied_owner ∧
    (t v.sv.vaultKey).copied_data = (s v.sv.vaultKey).copied_data)
    (auth : safeOwner v s → safeOwner v t) : nonDebit v s t := by
  intro hs
  obtain ⟨o,b⟩ := same hs
  refine ⟨⟨o.trans hs.1,?_,?_,auth hs.2.2.2⟩,?_⟩
  · unfold config; rw [o,b]; exact hs.2.1
  · unfold live; rw [b]; exact hs.2.2.1
  · unfold funds balance; rw [b]

theorem safe_transport (own : ∀ k, (t k).copied_owner = (s k).copied_owner)
    (len : ∀ k, (t k).copied_data.val.length = (s k).copied_data.val.length)
    (h : safeOwner v s) : safeOwner v t := by
  unfold safeOwner NotTokenMultisig24
  rw [own,len]; exact h

theorem pool_write {ai : AI} {lo hi b} (owner : (s ai.key).copied_owner = v.pool)
    (w : WriteAccountDataEffect24 s t ai lo hi b) : nonDebit v s t := by
  obtain ⟨ord,fit,count,own,_,bytes,frame⟩ := w
  apply preserve
  · intro hs
    have ne : v.sv.vaultKey ≠ ai.key := by
      intro e
      exact v.distinct (owner.symm.trans (e ▸ hs.1))
    rw [frame _ ne]; exact ⟨rfl,rfl⟩
  · apply safe_transport
    · intro k; by_cases e : k = ai.key
      · subst k; exact own
      · rw [frame k e]
    · intro k; by_cases e : k = ai.key
      · subst k; rw [bytes,spliceBytes_length (by omega)]
      · rw [frame k e]

-- One occurrence of each projected row, after its program, ownership,
-- instruction tag and account conditions have been established. See
-- E2ESplRows.lean:781-802,878-911,999-1004,1084-1092.
def NoSigner (v : Tracking) (infos : Slice AI) :=
  ∀ ai ∈ infos.val, ai.key = v.sv.authorityKey → ai.is_signer = false

inductive CustodyAction (v : Tracking) (s t : State) : Nat → Nat → Prop where
  | unchanged (same : ∀ k, (t k).copied_owner = (s k).copied_owner ∧
      (t k).copied_data = (s k).copied_data) : CustodyAction v s t 0 0
  | write {ai : AI} {lo hi b} (owner : (s ai.key).copied_owner = v.pool)
      (w : WriteAccountDataEffect24 s t ai lo hi b) : CustodyAction v s t 0 0
  | systemOrInit (frame : shape v s →
      (t v.sv.vaultKey).copied_owner = (s v.sv.vaultKey).copied_owner ∧
      (t v.sv.vaultKey).copied_data = (s v.sv.vaultKey).copied_data)
      (auth : safeOwner v s → safeOwner v t) : CustodyAction v s t 0 0
  | outside (r4 : nonDebit v s t) : CustodyAction v s t 0 0
  | otherSource (r3 : nonDebit v s t) : CustodyAction v s t 0 0
  | signed {m a plan dst amount other bump} {before : U64}
      (clones : PoolAccountInfoCloneRow24) (r1 : SignedReadback m a plan t)
      (r3 : shape v s → shape v t)
      (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = v.sv.vaultKey)
      (start : before.val = funds v s)
      (planned : vault.withdrawal_plan_from_checked_values_v1 v.sv.mintKey v.sv.vaultKey dst
        v.sv.authorityKey amount before other v.sv.decimals bump = .ok (.Ok plan))
      (settled : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
      CustodyAction v s t 0 amount.val
  | credit {key identity amount plan slice a i} {infos : Slice AI}
      (planned : vault.plan_legacy_deposit_transfer_from_identity_v1 v.pool key identity slice amount =
        .ok (.Ok plan))
      (settled : settle_deposit_transfer_24 rt v.pool () a i (.Spl plan) = .ok (.Ok (), ()))
      (start : plan.vault_before.val = funds v s) (keyEq : plan.vault = v.sv.vaultKey)
      (dec : plan.decimals = v.sv.decimals)
      (readback : CreditReadback a i plan t)
      (r5 : NoSigner v a) (subset : ∀ ai ∈ infos.val, ai ∈ a.val)
      (r3 : NoSigner v infos → nonDebit v s t) : CustodyAction v s t amount.val 0

theorem custody_step {d w} (a : CustodyAction v s t d w) (hs : shape v s) :
    shape v t ∧ funds v s + d * splUnitScale v.sv.decimals ≤
      funds v t + w * splUnitScale v.sv.decimals := by
  cases a with
  | unchanged same =>
    have eq : nonDebit v s t := preserve (fun _ => same _)
      (safe_transport (fun k => (same k).1) (fun k => by rw [(same k).2]))
    simpa using eq hs
  | write own e => simpa using pool_write own e hs
  | systemOrInit frame auth => simpa using preserve frame auth hs
  | outside nd | otherSource nd => simpa using nd hs
  | signed clones r1 r3 source start planned settled =>
    have eq := signed_balance clones r1 source planned settled
    rw [start] at eq
    exact ⟨r3 hs,by rw [Nat.zero_mul,Nat.add_zero]; exact eq.symm.le⟩
  | credit planned settled start keyEq dec readback r5 subset r3 =>
    have eq := unsigned_balance planned settled readback
    rw [keyEq,start,dec] at eq
    exact ⟨(r3 (fun ai mem => r5 ai (subset ai mem)) hs).1,
      by rw [Nat.zero_mul,Nat.add_zero]; exact eq.symm.le⟩

inductive CustodyTrace (v : Tracking) : State → State → Nat → Nat → Prop where
  | nil (s : State) : CustodyTrace v s s 0 0
  | cons {s u t : State} {d w ds ws : Nat} (head : CustodyAction v s u d w) (tail : CustodyTrace v u t ds ws) :
      CustodyTrace v s t (d + ds) (w + ws)

theorem SplVaultCustody24 {d w} (trace : CustodyTrace v s t d w) (initial : shape v s) :
    shape v t ∧ funds v s + d * splUnitScale v.sv.decimals ≤
      funds v t + w * splUnitScale v.sv.decimals := by
  induction trace with
  | nil => exact ⟨initial,le_rfl⟩
  | cons head _ ih =>
    obtain ⟨mid,first⟩ := custody_step head initial
    obtain ⟨last,rest⟩ := ih mid
    exact ⟨last,by rw [Nat.add_mul,Nat.add_mul]; omega⟩

#print axioms pool_write
#print axioms custody_step
#print axioms SplVaultCustody24
end V2.Funds5
