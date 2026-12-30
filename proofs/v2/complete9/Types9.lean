import AspisV2Pool.Funs
import AspisV2Pool.JointAliases
import AspisV2Pin8.Funs
import AspisV2ProverPin8.Funs
import AspisV2ClientPin8.Funs
import AspisTree16.Funs
import Vault7
import funds.MerkleForest24
import funds.BoundedCollision
import funds.UtxoConservation24
import keysproof.KeyTreePrf
import P8.Poseidon
import P7.Validation

/-!
# V2-PIN-8 Reachable Honest Wallet and Pool State (`complete9/Types9`)

Defines the exact V2-PIN-8 split-key primitives (`authDigest`, `splitOwner`, `nullifierNK`,
`d1NK`, `pairHash`, `b3Fold`, `depositSalt`), the R16 `AspisTree16` key hierarchy under
`"aspis:v2:split:1"` scoped to `(pool, domain)`, and the inductive transition system
`Reachable9` covering arbitrary finite histories of `AS2D` deposits, `AS2C` checkpoints,
and `ASQ2` transfers and withdrawals on both native SOL and legacy SPL V2-PIN-8 pools
(master format v5, stored byte-50 `vault_authority_bump`, verifier `AspisV2Pin8` `a99cc563`,
Pool `AspisV2Pool` `25c09b9f`, client `AspisV2ClientPin8` `d9787e0d`, key tree `AspisTree16`
`69a40d87`).

Compiled directly against the pinned PIN-7/PIN-8 crates with zero PIN-6 translations.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std Finset
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.KeysProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. Symbolic width-24 Poseidon2 over `M = ZMod (2^31 - 1)` -/

/-- Base-field state vector over `M31` (`24` active lanes, `0` outside). -/
abbrev StateM9 := ℕ → M

/-- Width-24 Poseidon2 external linear layer over `M`. -/
def externalM9 (z : StateM9) : StateM9 :=
  let mixed := fun i =>
    let j := 4 * (i / 4)
    let a := z j
    let b := z (j + 1)
    let c := z (j + 2)
    let d := z (j + 3)
    match i % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  fun i => mixed i + ∑ g : Fin 6, mixed (4 * g.val + i % 4)

/-- Width-24 Poseidon2 full round `r` over `M`. -/
def fullM9 (r : ℕ) (z : StateM9) : StateM9 :=
  externalM9 fun i =>
    (z i + (((Payment.fullConstants[r]?.getD [])[i]?.getD 0 : ℕ) : M)) ^ 5

/-- Width-24 Poseidon2 partial round `r` over `M`. -/
def partialRoundM9 (r : ℕ) (z : StateM9) (u : M) : StateM9 :=
  let y := fun i =>
    if i = 0 then (u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s - 2 * y 0 else s + 2 ^ (i - 1) * y i

attribute [local irreducible] externalM9 fullM9 partialRoundM9

def quadNext9 (r0 : ℕ) (s : StateM9) : StateM9 :=
  let u := partialRoundM9 r0 s (s 0)
  let v := partialRoundM9 (r0 + 1) u (u 0)
  let w := partialRoundM9 (r0 + 2) v (v 0)
  partialRoundM9 (r0 + 3) w (w 0)

def pairNext9 (r0 : ℕ) (s : StateM9) : StateM9 :=
  let u := partialRoundM9 r0 s (s 0)
  partialRoundM9 (r0 + 1) u (u 0)

/-- Symbolic 12-row Poseidon2 block state over `M` (matching `V2.ZK.P15.blockState`). -/
def blockState9 (init abs : StateM9) : ℕ → StateM9
  | 0 => init
  | 1 => fullM9 1 (fullM9 0 (externalM9 fun i => if i < 14 then init i + abs i else init i))
  | 2 => fullM9 3 (fullM9 2 (blockState9 init abs 1))
  | 3 => quadNext9 0 (blockState9 init abs 2)
  | 4 => quadNext9 4 (blockState9 init abs 3)
  | 5 => quadNext9 8 (blockState9 init abs 4)
  | 6 => quadNext9 12 (blockState9 init abs 5)
  | 7 => pairNext9 16 (blockState9 init abs 6)
  | 8 => pairNext9 18 (blockState9 init abs 7)
  | 9 => pairNext9 20 (blockState9 init abs 8)
  | 10 => fullM9 5 (fullM9 4 (blockState9 init abs 9))
  | 11 => fullM9 7 (fullM9 6 (blockState9 init abs 10))
  | _ => 0

/-- Output digest (`lanes 0..9`) of a single Poseidon2 block. -/
def blockOut9 (init abs : StateM9) : Digest24 :=
  fun k => blockState9 init abs 11 k.val

def absorb10_9 (d : Digest24) : StateM9 :=
  fun i => if hi : i < 10 then d ⟨i, hi⟩ else 0

/-! ## 2. V2-PIN-8 Split-Key Poseidon2 Primitives and Domain Constants -/

def domainOwnerKey9 : M := 0x41530001
def domainNullifier9 : M := 0x41530002
def domainNoteCommit9 : M := 0x41530003
def domainDepositSalt9 : M := 0x41530006
def domainChangeSalt9 : M := 0x41530007
def domainRecipientSalt9 : M := 0x41530008
def authDomain9 : M := 0x41530009
def nodeTweak9 : M := 0x41531005
def pairTweak9 : M := 0x41531006
def ownerTweak9 : M := 0x41531007

/-- All ten V2-PIN-8 Poseidon2 domain and tweak constants are pairwise distinct in `M`. -/
theorem domain_tags_distinct9 :
    ([domainOwnerKey9, domainNullifier9, domainNoteCommit9, domainDepositSalt9,
      domainChangeSalt9, domainRecipientSalt9, authDomain9,
      nodeTweak9, pairTweak9, ownerTweak9] : List M).Nodup := by
  decide

/-- Authentication digest `ak = H(0x41530009, sk)` (Block 3). -/
def authDigest9 (sk : Digest24) : Digest24 :=
  let init : StateM9 := fun i => if i = 14 then authDomain9 else if i = 15 then (10 : M) else 0
  blockOut9 init (absorb10_9 sk)

/-- Split-key owner compression `owner = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0..10]` (Block 0). -/
def splitOwner9 (ak nk : Digest24) : Digest24 :=
  let init : StateM9 := fun i =>
    if hi : 10 ≤ i ∧ i < 20 then ak ⟨i - 10, by omega⟩
    else if i = 23 then ownerTweak9
    else 0
  blockOut9 init (absorb10_9 nk)

/-- Two-block nullifier sponge state `P(P(init25 + (nk || salt[0..3])) + salt[4..9])` (Blocks 25-26). -/
def nullifierFinalState9 (nk salt : Digest24) : StateM9 :=
  let init25 : StateM9 := fun i => if i = 14 then domainNullifier9 else if i = 15 then (20 : M) else 0
  let msg1 : StateM9 := fun i =>
    if hi : i < 10 then nk ⟨i, hi⟩
    else if hi2 : i < 14 then salt ⟨i - 10, by omega⟩
    else 0
  let msg2 : StateM9 := fun i =>
    if hi : i < 6 then salt ⟨i + 4, by omega⟩ else 0
  blockState9 (blockState9 init25 msg1 11) msg2 11

/-- Split-key nullifier `nf = H(0x41530002, nk || salt)`. -/
def nullifierNK9 (nk salt : Digest24) : Digest24 :=
  fun k => nullifierFinalState9 nk salt k.val

/-- D1 spend-derived output salt (`false` = change `0x41530007`, `true` = recipient `0x41530008`),
matching `extract_packed_salt_24` (lanes `10..13` followed by lanes `0..5`). -/
def d1NK9 (isRecipient : Bool) (nk salt : Digest24) : Digest24 :=
  let dom : M := if isRecipient then domainRecipientSalt9 else domainChangeSalt9
  let out := blockState9 (nullifierFinalState9 nk salt) (fun i => if i = 0 then dom else 0) 11
  fun k => out (if k.val < 4 then k.val + 10 else k.val - 4)

/-- On-chain deposit salt `H(0x41530006, lane || seq_lo || seq_hi)`. -/
def depositSalt9 (lane seq : ℕ) : Digest24 :=
  let init : StateM9 := fun i => if i = 14 then domainDepositSalt9 else if i = 15 then (3 : M) else 0
  let msg : StateM9 := fun i =>
    if i = 0 then (lane : M)
    else if i = 1 then ((seq % 2 ^ 30 : ℕ) : M)
    else if i = 2 then ((seq / 2 ^ 30 : ℕ) : M)
    else 0
  blockOut9 init msg

/-- Note commitment `H(0x41530003, owner || salt || value || asset)` (Blocks 1-2 / 27-28 / 30-31). -/
def noteCommit9 (owner : Digest24) (val : ℕ) (asset : M) (salt : Digest24) : Digest24 :=
  let init : StateM9 := fun i => if i = 14 then domainNoteCommit9 else if i = 15 then (22 : M) else 0
  let msg1 : StateM9 := fun i =>
    if hi : i < 10 then owner ⟨i, hi⟩
    else if hi2 : i < 14 then salt ⟨i - 10, by omega⟩
    else 0
  let msg2 : StateM9 := fun i =>
    if hi : i < 6 then salt ⟨i + 4, by omega⟩
    else if i = 6 then (val : M)
    else if i = 7 then asset
    else 0
  blockOut9 (blockState9 init msg1 11) msg2

/-- Internal Merkle node compression `P(left || right || 0 || 0 || 0 || 0x41531005)[0..10]`. -/
def nodeCompress9 (left right : Digest24) : Digest24 :=
  let init : StateM9 := fun i =>
    if hi : 10 ≤ i ∧ i < 20 then right ⟨i - 10, by omega⟩
    else if i = 23 then nodeTweak9
    else 0
  blockOut9 init (absorb10_9 left)

/-- Option B3 pair-leaf compression with occupancy bit in lane 22 (`0x41531006` in lane 23). -/
def pairHash9 (secondOccupied : Bool) (left right : Digest24) : Digest24 :=
  let occW : M := if secondOccupied then 1 else 0
  let init : StateM9 := fun i =>
    if hi : 10 ≤ i ∧ i < 20 then right ⟨i - 10, by omega⟩
    else if i = 22 then occW
    else if i = 23 then pairTweak9
    else 0
  blockOut9 init (absorb10_9 left)

/-- Concrete `HashOps24` instance matching V2-PIN-8 Poseidon2. -/
def poseidon24Ops9 : HashOps24 where
  ownerKey := fun sk =>
    let init : StateM9 := fun i => if i = 14 then domainOwnerKey9 else if i = 15 then (10 : M) else 0
    blockOut9 init (absorb10_9 sk)
  nullifierHash := nullifierNK9
  noteCommitment := fun o v a s => noteCommit9 o v.val a s
  nodeCompress := nodeCompress9
  pairLeafCompress := fun l r occ => pairHash9 occ l r

/-- 24-level Option B3 Merkle fold (`level 0` uses `pairHash9 secondOccupied`, levels `1..23` use `nodeCompress9`). -/
def b3Fold9 (secondOccupied : Bool) (cm : Digest24) (depth : ℕ) (path : Fin depth → Bool × Digest24) : Digest24 :=
  match depth with
  | 0 => cm
  | d + 1 =>
    let p0 := path ⟨0, Nat.zero_lt_succ d⟩
    let leaf := if p0.1 then pairHash9 secondOccupied p0.2 cm else pairHash9 secondOccupied cm p0.2
    merklePathFold nodeCompress9 leaf d (fun i => path ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Canonical empty-subtree root at height `d` (`emptyNode nodeCompress9 zeroDigest24 d`). -/
def emptyNode9 (d : ℕ) : Digest24 :=
  emptyNode nodeCompress9 zeroDigest24 d

/-! ## 3. Explicit Poseidon2 Collision Predicates (mirroring `nkmodel/HistoryNK`) -/

/-- Collision in the V2-PIN-8 salt family (`depositSalt9` vs `d1NK9`, or distinct `d1NK9` inputs). -/
inductive SaltFamilyCollision9 : Prop
  | depositDeposit (l₁ l₂ s₁ s₂ : ℕ) :
      (l₁, s₁) ≠ (l₂, s₂) → depositSalt9 l₁ s₁ = depositSalt9 l₂ s₂ → SaltFamilyCollision9
  | depositD1 (l s : ℕ) (isRec : Bool) (nk salt : Digest24) :
      depositSalt9 l s = d1NK9 isRec nk salt → SaltFamilyCollision9
  | d1D1 (b₁ b₂ : Bool) (nk₁ salt₁ nk₂ salt₂ : Digest24) :
      (b₁, nk₁, salt₁) ≠ (b₂, nk₂, salt₂) → d1NK9 b₁ nk₁ salt₁ = d1NK9 b₂ nk₂ salt₂ → SaltFamilyCollision9

/-- Collision in the split-key nullifier hash `nullifierNK9`. -/
def NullifierCollision9 (nk₁ salt₁ nk₂ salt₂ : Digest24) : Prop :=
  (nk₁, salt₁) ≠ (nk₂, salt₂) ∧ nullifierNK9 nk₁ salt₁ = nullifierNK9 nk₂ salt₂

/-- Combined collision event whose negation guarantees unspent nullifier freshness across
any reachable history of deposits, transfers, and withdrawals. -/
def HistoryNoCollision9 : Prop :=
  ¬ SaltFamilyCollision9 ∧ ∀ nk₁ s₁ nk₂ s₂, ¬ NullifierCollision9 nk₁ s₁ nk₂ s₂

/-! ## 4. R16 Split-Key Hierarchy (`AspisTree16` ↔ Mathematical Key Tree) -/

abbrev B40 := Fin 40 → Fin 256
def toBytes40_9 (s : B40) : V2.KeysProof.Bytes := List.ofFn fun i => (s i).val
def splitLabel9 : V2.KeysProof.Bytes := ascii "aspis:v2:split:1"
def lAuth9 : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":auth"
def lFull9 : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":full"
def lIncoming9 : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":incoming"
def lXwing9 : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":xwing"
def lChangeAead9 : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":change-aead"
def lDeposit9 (i : ℕ) : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":deposit" ++ u32le i
def lIssue9 (k : ℕ) : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":issue" ++ u32le k
def lChange9 (salt : B40) : V2.KeysProof.Bytes := splitLabel9 ++ ascii ":change" ++ toBytes40_9 salt
def ivkLocalSealSalt9 : V2.KeysProof.Bytes := ascii "aspis:v2:split:1:ivk-local-seal"
def scopeBytes9 (pool domain : B32) : V2.KeysProof.Bytes := toBytes pool ++ toBytes domain
def scopeSalt9 (pool domain : B32) : V2.KeysProof.Bytes := splitLabel9 ++ scopeBytes9 pool domain

/-- Wallet note key derivation source (all three V2-PIN-8 note branches). -/
inductive WalletKeySource9
  | depositAddr (i : Fin (2 ^ 20))
  | issueAddr (k : Fin (2 ^ 20))
  | changeSalt (salt : Digest24)

section KeyTreeOps
variable (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
  (dk : B32 → Digest24) (enc40 : Digest24 → B40)

def splitPrk9 (pool domain account : B32) : B32 := ext H (scopeSalt9 pool domain) account
def authSeed9 (prk : B32) : B32 := exp H prk lAuth9
def fullRoot9 (prk : B32) : B32 := exp H prk lFull9
def walletSk9 (pool domain account : B32) : Digest24 := dk (authSeed9 H (splitPrk9 H pool domain account))
def walletAk9 (pool domain account : B32) : Digest24 := authDigest9 (walletSk9 H dk pool domain account)
def walletFull9 (pool domain account : B32) : B32 := fullRoot9 H (splitPrk9 H pool domain account)

def deriveNk9 (full : B32) : WalletKeySource9 → Digest24
  | .depositAddr i => dk (exp H full (lDeposit9 i.val))
  | .issueAddr k => dk (exp H full (lIssue9 k.val))
  | .changeSalt s => dk (exp H full (lChange9 (enc40 s)))

def deriveOwner9 (pool domain account : B32) (src : WalletKeySource9) : Digest24 :=
  splitOwner9 (walletAk9 H dk pool domain account) (deriveNk9 H dk enc40 (walletFull9 H pool domain account) src)

def copyB32_9 : core.marker.Copy B32 := { cloneInst := { clone := fun x => .ok x } }
def copyDigest9 : core.marker.Copy Digest24 := { cloneInst := { clone := fun x => .ok x } }

/-- Exact `AspisTree16.SplitOps` interpretation matching `KeyTreeCodeNK.tree16Ops`. -/
def tree16Ops9 : AspisTree16.SplitOps Unit B32 Digest24 where
  extract_scope := fun pool domain account => .ok (splitPrk9 H pool domain account)
  expand_auth := fun prk => .ok (authSeed9 H prk)
  expand_full := fun prk => .ok (fullRoot9 H prk)
  expand_incoming := fun full => .ok (exp H full lIncoming9)
  expand_xwing := fun inc => .ok (exp H inc lXwing9)
  expand_change_aead := fun full => .ok (exp H full lChangeAead9)
  expand_deposit := fun full i => .ok (exp H full (lDeposit9 i.val))
  expand_issue := fun full k => .ok (exp H full (lIssue9 k.val))
  expand_change := fun full salt => .ok (exp H full (lChange9 (enc40 salt)))
  ivk_local_seal := fun xwing pool domain =>
    .ok (exp H (ext H ivkLocalSealSalt9 xwing) (scopeBytes9 pool domain))
  identity := fun seed => .ok (dk seed)
  auth_digest := fun sk => .ok (authDigest9 sk)
  split_owner := fun ak nk => .ok (splitOwner9 ak nk)
  nullifier := fun nk salt => .ok (nullifierNK9 nk salt)
  digest_eq := fun a b => .ok (decide (a = b))

theorem tree16_auth_key_eq (t : AspisTree16.SplitKeyTree B32) :
    AspisTree16.auth_key (copyB32_9) (copyDigest9) (tree16Ops9 H dk enc40) t =
      .ok (walletAk9 H dk t.pool t.domain t.account) := by
  simp [AspisTree16.auth_key, AspisTree16.auth_secret,
    tree16Ops9, walletAk9, walletSk9, authSeed9, splitPrk9, bind_ok]

private def finToU32_9 (i : Fin (2 ^ 20)) : U32 :=
  U32.ofNat i.val (by have := i.isLt; scalar_tac)

private theorem finToU32_lt_max9 (i : Fin (2 ^ 20)) :
    ¬ (finToU32_9 i ≥ AspisTree16.MAX_ADDRESS_INDEX) := by
  intro h
  have hv : AspisTree16.MAX_ADDRESS_INDEX.val ≤ (finToU32_9 i).val :=
    (UScalar.le_equiv _ _).mp h
  have hmax : AspisTree16.MAX_ADDRESS_INDEX.val = 2 ^ 20 := by
    unfold AspisTree16.MAX_ADDRESS_INDEX; rfl
  have hi : (finToU32_9 i).val = i.val := by simp [finToU32_9]
  omega

theorem tree16_fvk_nk_deposit_eq (t : AspisTree16.SplitKeyTree B32) (i : Fin (2 ^ 20)) :
    let fvk : AspisTree16.SplitFvk B32 Digest24 :=
      ⟨t.pool, t.domain, walletAk9 H dk t.pool t.domain t.account, walletFull9 H t.pool t.domain t.account⟩
    AspisTree16.fvk_nk_deposit copyB32_9 copyDigest9 (tree16Ops9 H dk enc40) fvk (finToU32_9 i) =
      .ok (some (deriveNk9 H dk enc40 (walletFull9 H t.pool t.domain t.account) (.depositAddr i))) := by
  intro fvk
  have hlt := finToU32_lt_max9 i
  have hval : (finToU32_9 i).val = i.val := by simp [finToU32_9]
  simp [AspisTree16.fvk_nk_deposit, hlt, tree16Ops9, deriveNk9, fvk, bind_ok, hval]

theorem tree16_fvk_nk_issue_eq (t : AspisTree16.SplitKeyTree B32) (k : Fin (2 ^ 20)) :
    let fvk : AspisTree16.SplitFvk B32 Digest24 :=
      ⟨t.pool, t.domain, walletAk9 H dk t.pool t.domain t.account, walletFull9 H t.pool t.domain t.account⟩
    AspisTree16.fvk_nk_issue copyB32_9 copyDigest9 (tree16Ops9 H dk enc40) fvk (finToU32_9 k) =
      .ok (some (deriveNk9 H dk enc40 (walletFull9 H t.pool t.domain t.account) (.issueAddr k))) := by
  intro fvk
  have hlt := finToU32_lt_max9 k
  have hval : (finToU32_9 k).val = k.val := by simp [finToU32_9]
  simp [AspisTree16.fvk_nk_issue, hlt, tree16Ops9, deriveNk9, fvk, bind_ok, hval]

theorem tree16_fvk_nk_change_eq (t : AspisTree16.SplitKeyTree B32) (salt : Digest24) :
    let fvk : AspisTree16.SplitFvk B32 Digest24 :=
      ⟨t.pool, t.domain, walletAk9 H dk t.pool t.domain t.account, walletFull9 H t.pool t.domain t.account⟩
    AspisTree16.fvk_nk_change copyB32_9 copyDigest9 (tree16Ops9 H dk enc40) fvk salt =
      .ok (deriveNk9 H dk enc40 (walletFull9 H t.pool t.domain t.account) (.changeSalt salt)) := by
  simp [AspisTree16.fvk_nk_change, tree16Ops9, deriveNk9, bind_ok]

end KeyTreeOps

/-! ## 5. Pool Asset Configuration (SOL and Legacy SPL) and Reachable State Machine -/

/-- Native SOL vs legacy SPL pool configuration on V2-PIN-8 (master format v5). -/
inductive AssetMode9
  | nativeSOL
  | legacySPL (mint : Array U8 32#usize) (decimals : U8) (vaultAuthorityBump : U8)

/-- Base-unit scale per shielded value unit (`1,000,000` lamports for SOL;
`10^(decimals - 3)` base units for SPL, matching `V2-PIN-7.md` / `AspisV2Pool`). -/
def AssetMode9.unitScale : AssetMode9 → ℕ
  | .nativeSOL => 1000000
  | .legacySPL _ dec _ => 10 ^ (dec.val - 3)

theorem AssetMode9.unitScale_pos (m : AssetMode9) : 0 < m.unitScale := by
  cases m <;> simp [unitScale]

/-- Stored master byte 50 (`vault_authority_bump`): `0` for native SOL, canonical bump for SPL. -/
def AssetMode9.expectedBump : AssetMode9 → U8
  | .nativeSOL => 0#u8
  | .legacySPL _ _ b => b

def AssetMode9.isNative : AssetMode9 → Bool
  | .nativeSOL => true
  | .legacySPL _ _ _ => false

/-- Immutable deployment configuration of a V2-PIN-8 Pool (native SOL or legacy SPL). -/
structure PoolConfig9 where
  poolBytes : B32
  domainBytes : B32
  assetMode : AssetMode9
  assetId : M
  rentMin : ℕ
  verifierProfile : Array U8 32#usize
  verifierRelease : Array U8 32#usize
  hProfile : verifierProfile = AspisV2Pin8.r1_pool_adapter_w24.PROFILE_BINDING
  hRelease : verifierRelease = AspisV2Pin8.r1_pool_adapter_w24.RELEASE_BINDING
  hPoolNZ : poolBytes ≠ fun _ => ⟨0, by decide⟩
  hDomainNZ : domainBytes ≠ fun _ => ⟨0, by decide⟩

/-- Origin tag for every note created in the Pool ledger. -/
inductive NoteOrigin9
  | deposit (lane : Fin 8) (seq : ℕ)
  | spendOutput (spendIdx : ℕ) (isRec : Bool)
  deriving DecidableEq

/-- A note created in the V2-PIN-8 Pool ledger (from deposit, transfer recipient,
transfer change, or withdrawal change). -/
structure CreatedNote9 where
  origin : NoteOrigin9
  owner : Digest24
  value : Fin (2 ^ 30)
  asset : M
  salt : Digest24
  lane : Fin 8
  leafIdx : ℕ
  slot : Bool
  secondOccupied : Bool
  siblingCm : Digest24
  spent : Bool

def CreatedNote9.commitment (n : CreatedNote9) : Digest24 :=
  noteCommit9 n.owner n.value.val n.asset n.salt

def CreatedNote9.pairLeaf (n : CreatedNote9) : Digest24 :=
  if n.slot then pairHash9 n.secondOccupied n.siblingCm n.commitment
  else pairHash9 n.secondOccupied n.commitment n.siblingCm

/-- A note owned by the honest R16 split-key wallet, tracking its index in `pool.notes`
and its `WalletKeySource9` derivation branch (`deposit`, `issue`, or `change`). -/
structure OwnedNote9 where
  noteIdx : ℕ
  keySrc : WalletKeySource9
  nk : Digest24

/-- Single lane of the 8-lane width-20 pair forest. -/
structure LaneState9 where
  leaves : List Digest24

def LaneState9.appendIndex (l : LaneState9) : ℕ := l.leaves.length

def LaneState9.leafAt (l : LaneState9) (idx : ℕ) : Digest24 :=
  l.leaves[idx]?.getD zeroDigest24

/-- Exact 20-level binary Merkle root of `l.leaves` using `MerkleForest24.subtreeAt`. -/
def LaneState9.root (l : LaneState9) : Digest24 :=
  subtreeAt nodeCompress9 zeroDigest24 20 0 l.leaves

/-- Exact 20-level Merkle frontier at index `n = l.leaves.length`: for each bit `d < 20`,
if bit `d` of `n` is `1`, the completed left sibling subtree at height `d` immediately
preceding `n` (starting at leaf index `((n / 2^d) - 1) * 2^d`); otherwise `emptyNode9 d`. -/
def LaneState9.frontier (l : LaneState9) (d : ℕ) : Digest24 :=
  if l.leaves.length.testBit d then
    subtreeAt nodeCompress9 zeroDigest24 d (((l.leaves.length / 2 ^ d) - 1) * 2 ^ d) l.leaves
  else
    emptyNode9 d

/-- Recorded checkpoint snapshot (8 lane lengths, 8 lane roots, 24-level global root). -/
structure Checkpoint9 where
  seq : ℕ
  laneLeaves : Fin 8 → List Digest24

def Checkpoint9.laneRoot (c : Checkpoint9) (l : Fin 8) : Digest24 :=
  subtreeAt nodeCompress9 zeroDigest24 20 0 (c.laneLeaves l)

def Checkpoint9.globalRoot (c : Checkpoint9) : Digest24 :=
  forestSuperRoot nodeCompress9 c.laneRoot

/-- Settled spend record in the V2-PIN-8 Pool history. -/
structure SpendRecord9 where
  kind : PaymentKind24
  inputNoteIdx : ℕ
  inputNk : Digest24
  inputSalt : Digest24
  inputVal : Fin (2 ^ 30)
  outVal : Fin (2 ^ 30)
  chgVal : Fin (2 ^ 30)
  feeVal : Fin (2 ^ 30)
  nullifier : Digest24
  recSalt : Digest24
  chgSalt : Digest24
  outLane : Fin 8
  outLeafIdx : ℕ

/-- Complete Pool ledger state on V2-PIN-8. -/
structure PoolState9 (cfg : PoolConfig9) where
  masterVersion : U16
  storedBump : U8
  lanes : Fin 8 → LaneState9
  checkpoints : List Checkpoint9
  spentNullifiers : Finset Digest24
  notes : List CreatedNote9
  spends : List SpendRecord9
  vaultBalance : ℕ

/-- Honest R16 split-key wallet state on V2-PIN-8. -/
structure HonestWallet9 where
  accountSeed : B32
  depositNext : ℕ
  issueNext : ℕ
  owned : List OwnedNote9

/-- Joint Pool + Honest Split-Key Wallet state. -/
structure SystemState9 (cfg : PoolConfig9) where
  pool : PoolState9 cfg
  wallet : HonestWallet9

/-- Initial post-`AS2I` state (master format v5, stored `vault_authority_bump`,
empty 8 lanes, genesis checkpoint 0, rent-exempt empty vault, fresh R16 wallet). -/
def initState9 (cfg : PoolConfig9) (accountSeed : B32) : SystemState9 cfg where
  pool :=
    { masterVersion := 5#u16
      storedBump := cfg.assetMode.expectedBump
      lanes := fun _ => ⟨[]⟩
      checkpoints := [⟨0, fun _ => []⟩]
      spentNullifiers := ∅
      notes := []
      spends := []
      vaultBalance := cfg.rentMin }
  wallet :=
    { accountSeed := accountSeed
      depositNext := 0
      issueNext := 0
      owned := [] }

/-- Mark note at index `idx` as spent in `notes`. -/
def markSpent9 (notes : List CreatedNote9) (idx : ℕ) : List CreatedNote9 :=
  notes.mapIdx fun i n => if i = idx then { n with spent := true } else n

/-- Update one lane by appending a pair leaf. -/
def appendLane9 (lanes : Fin 8 → LaneState9) (l : Fin 8) (leaf : Digest24) : Fin 8 → LaneState9 :=
  fun l' => if l' = l then ⟨(lanes l).leaves ++ [leaf]⟩ else lanes l'

/-- Post-state of an `AS2D` deposit step. -/
def depositPostState9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32)
    (S : SystemState9 cfg) (lane : Fin 8) (val : Fin (2 ^ 30))
    (owner : Digest24) (walletDep : Option (Fin (2 ^ 20))) : SystemState9 cfg :=
  let seq := (S.pool.lanes lane).appendIndex
  let slt := depositSalt9 lane.val seq
  let note : CreatedNote9 :=
    ⟨.deposit lane seq, owner, val, cfg.assetId, slt, lane, seq, false, false, zeroDigest24, false⟩
  let leaf := note.pairLeaf
  let newOwned := match walletDep with
    | some i =>
        S.wallet.owned ++ [⟨S.pool.notes.length, .depositAddr i,
          deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) (.depositAddr i)⟩]
    | none => S.wallet.owned
  { pool :=
      { S.pool with
        lanes := appendLane9 S.pool.lanes lane leaf
        notes := S.pool.notes ++ [note]
        vaultBalance := S.pool.vaultBalance + val.val * cfg.assetMode.unitScale }
    wallet :=
      { S.wallet with
        depositNext := match walletDep with
          | some i => max S.wallet.depositNext (i.val + 1)
          | none => S.wallet.depositNext
        owned := newOwned } }

/-- Post-state of an `AS2C` checkpoint step. -/
def checkpointPostState9 {cfg : PoolConfig9} (S : SystemState9 cfg) : SystemState9 cfg :=
  let ckpt : Checkpoint9 := ⟨S.pool.checkpoints.length, fun l => (S.pool.lanes l).leaves⟩
  { pool := { S.pool with checkpoints := S.pool.checkpoints ++ [ckpt] }
    wallet := S.wallet }

/-- Post-state of an `ASQ2` private-transfer step. -/
def transferPostState9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32)
    (S : SystemState9 cfg) (inIdx : Fin S.pool.notes.length)
    (inNk : Digest24) (outVal chgVal feeVal : Fin (2 ^ 30))
    (recOwner chgOwner : Digest24) (outLane : Fin 8)
    (walletRec : Option (Fin (2 ^ 20))) (walletChg : Bool) : SystemState9 cfg :=
  let inNote := S.pool.notes[inIdx.val]
  let nf := nullifierNK9 inNk inNote.salt
  let spIdx := S.pool.spends.length
  let recSlt := d1NK9 true inNk inNote.salt
  let chgSlt := d1NK9 false inNk inNote.salt
  let recCm := noteCommit9 recOwner outVal.val cfg.assetId recSlt
  let chgCm := noteCommit9 chgOwner chgVal.val cfg.assetId chgSlt
  let leafIdx := (S.pool.lanes outLane).appendIndex
  let recNote : CreatedNote9 :=
    ⟨.spendOutput spIdx true, recOwner, outVal, cfg.assetId, recSlt, outLane, leafIdx, false, true, chgCm, false⟩
  let chgNote : CreatedNote9 :=
    ⟨.spendOutput spIdx false, chgOwner, chgVal, cfg.assetId, chgSlt, outLane, leafIdx, true, true, recCm, false⟩
  let leaf := pairHash9 true recCm chgCm
  let recRec : SpendRecord9 :=
    ⟨.privateTransfer, inIdx.val, inNk, inNote.salt, inNote.value, outVal, chgVal, feeVal,
      nf, recSlt, chgSlt, outLane, leafIdx⟩
  let baseLen := S.pool.notes.length
  let full := walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed
  let owned1 := match walletRec with
    | some k => S.wallet.owned ++ [⟨baseLen, .issueAddr k, deriveNk9 H dk enc40 full (.issueAddr k)⟩]
    | none => S.wallet.owned
  let owned2 := if walletChg then
      owned1 ++ [⟨baseLen + 1, .changeSalt chgSlt, deriveNk9 H dk enc40 full (.changeSalt chgSlt)⟩]
    else owned1
  { pool :=
      { S.pool with
        lanes := appendLane9 S.pool.lanes outLane leaf
        spentNullifiers := insert nf S.pool.spentNullifiers
        notes := markSpent9 S.pool.notes inIdx.val ++ [recNote, chgNote]
        spends := S.pool.spends ++ [recRec]
        vaultBalance := S.pool.vaultBalance - feeVal.val * cfg.assetMode.unitScale }
    wallet :=
      { S.wallet with
        issueNext := match walletRec with
          | some k => max S.wallet.issueNext (k.val + 1)
          | none => S.wallet.issueNext
        owned := owned2 } }

/-- Post-state of an `ASQ2` withdrawal step. -/
def withdrawalPostState9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32)
    (S : SystemState9 cfg) (inIdx : Fin S.pool.notes.length)
    (inNk : Digest24) (wdVal chgVal feeVal : Fin (2 ^ 30))
    (chgOwner : Digest24) (outLane : Fin 8)
    (walletChg : Bool) : SystemState9 cfg :=
  let inNote := S.pool.notes[inIdx.val]
  let nf := nullifierNK9 inNk inNote.salt
  let spIdx := S.pool.spends.length
  let chgSlt := d1NK9 false inNk inNote.salt
  let chgCm := noteCommit9 chgOwner chgVal.val cfg.assetId chgSlt
  let leafIdx := (S.pool.lanes outLane).appendIndex
  let chgNote : CreatedNote9 :=
    ⟨.spendOutput spIdx false, chgOwner, chgVal, cfg.assetId, chgSlt, outLane, leafIdx, false, false, zeroDigest24, false⟩
  let leaf := pairHash9 false chgCm zeroDigest24
  let recRec : SpendRecord9 :=
    ⟨.withdrawal, inIdx.val, inNk, inNote.salt, inNote.value, wdVal, chgVal, feeVal,
      nf, zeroDigest24, chgSlt, outLane, leafIdx⟩
  let baseLen := S.pool.notes.length
  let full := walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed
  let owned1 := if walletChg then
      S.wallet.owned ++ [⟨baseLen, .changeSalt chgSlt, deriveNk9 H dk enc40 full (.changeSalt chgSlt)⟩]
    else S.wallet.owned
  { pool :=
      { S.pool with
        lanes := appendLane9 S.pool.lanes outLane leaf
        spentNullifiers := insert nf S.pool.spentNullifiers
        notes := markSpent9 S.pool.notes inIdx.val ++ [chgNote]
        spends := S.pool.spends ++ [recRec]
        vaultBalance := S.pool.vaultBalance - (wdVal.val + feeVal.val) * cfg.assetMode.unitScale }
    wallet :=
      { S.wallet with
        owned := owned1 } }

/-- Inductive step relation `Step9` covering ANY finite history of:
- `deposit` (`AS2D`, SOL or SPL, to our wallet's deposit address `i < 2^20` or an external owner),
- `checkpoint` (`AS2C`, recording the 8 lane roots and global 24-level Merkle root),
- `transfer` (`ASQ2` `PrivateTransfer`, SOL or SPL, fee `0` or `> 0`, external or wallet-owned),
- `withdrawal` (`ASQ2` `Withdrawal`, SOL or SPL, `amount > 0`, fee `0` or `> 0`, external or wallet-owned). -/
inductive Step9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) :
    SystemState9 cfg → SystemState9 cfg → Prop
  | deposit (S : SystemState9 cfg) (lane : Fin 8) (val : Fin (2 ^ 30))
      (owner : Digest24) (walletDep : Option (Fin (2 ^ 20)))
      (hRoom : (S.pool.lanes lane).appendIndex < 2 ^ 20)
      (hWalletOwner : ∀ i, walletDep = some i →
        owner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed (.depositAddr i)) :
      Step9 H dk enc40 cfg accountSeed S
        (depositPostState9 H dk enc40 cfg accountSeed S lane val owner walletDep)
  | checkpoint (S : SystemState9 cfg) :
      Step9 H dk enc40 cfg accountSeed S (checkpointPostState9 S)
  | transfer (S : SystemState9 cfg)
      (inIdx : Fin S.pool.notes.length)
      (inSk inNk : Digest24)
      (outVal chgVal feeVal : Fin (2 ^ 30))
      (recOwner chgOwner : Digest24)
      (walletRec : Option (Fin (2 ^ 20))) (walletChg : Bool)
      (hUnspent : (S.pool.notes[inIdx.val]).spent = false)
      (hOwner : (S.pool.notes[inIdx.val]).owner = splitOwner9 (authDigest9 inSk) inNk)
      (hBal : (S.pool.notes[inIdx.val]).value.val = outVal.val + chgVal.val + feeVal.val)
      (hFresh : nullifierNK9 inNk (S.pool.notes[inIdx.val]).salt ∉ S.pool.spentNullifiers)
      (outLane : Fin 8)
      (hLane : outLane.val = ((nullifierNK9 inNk (S.pool.notes[inIdx.val]).salt) 0).val % 8)
      (hRoom : (S.pool.lanes outLane).appendIndex < 2 ^ 20)
      (hRecOwner : ∀ k, walletRec = some k →
        recOwner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed (.issueAddr k))
      (hChgOwner : walletChg = true →
        chgOwner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed
          (.changeSalt (d1NK9 false inNk (S.pool.notes[inIdx.val]).salt))) :
      Step9 H dk enc40 cfg accountSeed S
        (transferPostState9 H dk enc40 cfg accountSeed S inIdx inNk outVal chgVal feeVal
          recOwner chgOwner outLane walletRec walletChg)
  | withdrawal (S : SystemState9 cfg)
      (inIdx : Fin S.pool.notes.length)
      (inSk inNk : Digest24)
      (wdVal chgVal feeVal : Fin (2 ^ 30))
      (chgOwner : Digest24)
      (walletChg : Bool)
      (hPos : 0 < wdVal.val)
      (hUnspent : (S.pool.notes[inIdx.val]).spent = false)
      (hOwner : (S.pool.notes[inIdx.val]).owner = splitOwner9 (authDigest9 inSk) inNk)
      (hBal : (S.pool.notes[inIdx.val]).value.val = wdVal.val + chgVal.val + feeVal.val)
      (hFresh : nullifierNK9 inNk (S.pool.notes[inIdx.val]).salt ∉ S.pool.spentNullifiers)
      (outLane : Fin 8)
      (hLane : outLane.val = ((nullifierNK9 inNk (S.pool.notes[inIdx.val]).salt) 0).val % 8)
      (hRoom : (S.pool.lanes outLane).appendIndex < 2 ^ 20)
      (hChgOwner : walletChg = true →
        chgOwner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed
          (.changeSalt (d1NK9 false inNk (S.pool.notes[inIdx.val]).salt))) :
      Step9 H dk enc40 cfg accountSeed S
        (withdrawalPostState9 H dk enc40 cfg accountSeed S inIdx inNk wdVal chgVal feeVal
          chgOwner outLane walletChg)

/-- Any reachable honest V2-PIN-8 Pool + Split-Key Wallet state after an arbitrary finite
history of deposits (`AS2D`), checkpoints (`AS2C`), transfers (`ASQ2`), and withdrawals (`ASQ2`)
on native SOL or legacy SPL. -/
def Reachable9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) (S : SystemState9 cfg) : Prop :=
  Relation.ReflTransGen (Step9 H dk enc40 cfg accountSeed) (initState9 cfg accountSeed) S

#print axioms domain_tags_distinct9
#print axioms tree16_auth_key_eq
#print axioms tree16_fvk_nk_deposit_eq
#print axioms tree16_fvk_nk_issue_eq
#print axioms tree16_fvk_nk_change_eq

end V2.Complete9
