import AspisTree16.Funs
import AspisV2ClientPin8.Funs
import nkmodel.KeyTreeNK
import Calculations
import funds11.Poseidon24Ref

/-!
# V2-PIN-8 / Client R16 Key Tree, Poseidon2 Split-Key Primitives, and Viewing-Key Codec Refinement

Connects the Charon/Aeneas-translated R16 key derivation (`AspisTree16`, extracted from
`docs/v2-128/pin24/split_keys_patch.rs`) and the re-emitted V2-PIN-8 client primitives
(`AspisV2ClientPin8`, raw `Funs.lean` SHA-256 `d9787e0d`) directly to `V2Model.NK.KeyTree`
and `V2Model.NK`:

1. **Translated `AspisTree16` ↔ `V2Model.NK.KeyTree` exact equality**:
   - Exact HKDF-SHA256 labels under `L = "aspis:v2:split:1"` scoped to `(pool, domain)`,
     plus distinct IVK local-storage sealing salt `"aspis:v2:split:1:ivk-local-seal"`.
   - Exact equality of `prk_of`, `auth_secret`, `auth_key`, `full_viewing_key`,
     `fvk_incoming`, `fvk_xwing_seed`, `fvk_change_aead_key`, `fvk_viewing_keys`,
     `fvk_nk_deposit`, `fvk_nk_issue`, `fvk_nk_change`, `fvk_owner_deposit`,
     `fvk_owner_issue`, `fvk_owner_change`, `tree_*`, `fvk_resolve`, and
     `fvk_detect_nullifier` with `V2Model.NK.KeyTree` (`splitPrk`, `authSeed`, `fullRoot`,
     `incomingRoot`, `xwingSeedNK`, `changeAeadKey`, `nkSeedDeposit`, `nkSeedIssue`,
     `nkSeedChange`, `ownerDepositNK`, `ownerIssueNK`, `ownerChangeNK`, `resolveNK`,
     and `nullifierNK`).
   - Enforces the `< 2^20` (`MAX_ADDRESS_INDEX = 1,048,576`) index cap on both deposit and
     issue branches, and proves the IVK local-seal salt is disjoint from `scopeSalt` and
     every `fullChildLabel`.
2. **Translated `AspisV2ClientPin8` Poseidon2 split-key primitives ↔ `V2Model.NK`**:
   - Exact constants `AUTH_DOMAIN = 0x41530009` (`authDomain`) and `OWNER_TWEAK = 0x41531007`
     (`ownerTweak`).
   - `derive_auth_key_24_refines`: `AspisV2ClientPin8.aspis_statement.poseidon24.derive_auth_key_24`
     computes canonical `V2Model.NK.authDigest`.
   - `split_owner_refines`: `AspisV2ClientPin8.aspis_statement.poseidon24.split_owner`
     computes canonical `V2Model.NK.splitOwner`.
   - `owner_matches_refines`: `AspisV2ClientPin8.f5w24_prover.client_wallet.owner_matches`
     returns `true` iff `splitOwner (authDigest sk) nk = owner` on canonical inputs.
   - `derive_note_nullifier_24_refines`: `AspisV2ClientPin8.aspis_statement.poseidon24.derive_note_nullifier_24`
     computes canonical `V2Model.NK.nullifierNK`.
3. **V2-PIN-8 binary viewing-key codec (`aspisfvk2:` / `aspisivk2:`, version 3, kind 1 / 0)**:
   - Exact FVK (`142` bytes) and IVK round-trip (`fvk_roundtrip`, `ivk_roundtrip`),
     cross-prefix/kind rejection (`fvk_rejects_ivk_prefix`, `ivk_rejects_fvk_prefix`),
     R13 version-2 rejection (`rejects_v2_version`), checksum rejection
     (`rejects_bad_checksum`), and IVK isolation (`ivk_omits_change_aead`).

Zero `sorry`, zero new axioms (`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section
namespace V2.NKRefine.KeyTree

open Aeneas Aeneas.Std Result
open V2.KeysProof V2.Funds.BoundedCollision V2.Funds11.Poseidon24Ref
open V2Model.NK V2Model.NK.KeyTree
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## 1. Translated `AspisTree16` ↔ `V2Model.NK.KeyTree` exact equality -/

section Tree16Refinement

/-- Pure copy instance for `B32` (32-byte HKDF key material). -/
def copyB32 : core.marker.Copy B32 :=
  { cloneInst := { clone := fun x => .ok x } }

/-- Pure copy instance for `Digest24` (10-word `M31` digest). -/
def copyDigest : core.marker.Copy Digest24 :=
  { cloneInst := { clone := fun x => .ok x } }

/-- Canonical 32-byte to `Bytes` conversion matching `V2.KeysProof.toBytes`. -/
abbrev scopeBytes (pool domain : B32) : V2.KeysProof.Bytes :=
  toBytes pool ++ toBytes domain

/-- IVK local-storage sealing salt `"aspis:v2:split:1:ivk-local-seal"` (V2-PIN-8 §2). -/
def ivkLocalSealSalt : V2.KeysProof.Bytes :=
  ascii "aspis:v2:split:1:ivk-local-seal"

/-- Exact IVK local-storage sealing key derivation matching `SplitIvk::local_seal_key`
in `docs/v2-128/pin24/split_keys_patch.rs`. -/
def ivkLocalSealModel (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (xwingSeed pool domain : B32) : B32 :=
  exp H (ext H ivkLocalSealSalt xwingSeed) (toBytes pool ++ toBytes domain)

/-- Length of `scopeSalt (pool ++ domain)` is `80` bytes (`16 + 32 + 32`). -/
theorem scopeSalt_len (pool domain : B32) :
    (scopeSalt (scopeBytes pool domain)).length = 80 := by
  simp [scopeSalt, splitLabel, scopeBytes, toBytes, ascii]

/-- `ivkLocalSealSalt` has length `31` bytes and never collides with `scopeSalt (pool ++ domain)`. -/
theorem ivkLocalSealSalt_ne_scopeSalt (pool domain : B32) :
    ivkLocalSealSalt ≠ scopeSalt (scopeBytes pool domain) := by
  intro h
  have hlen := congrArg List.length h
  rw [scopeSalt_len] at hlen
  have h31 : ivkLocalSealSalt.length = 31 := by decide
  omega

/-- `ivkLocalSealSalt` never collides with any child label under `full`. -/
theorem ivkLocalSealSalt_ne_fullChild (c : FullChild) :
    ivkLocalSealSalt ≠ fullChildLabel c := by
  intro h
  have hget := congrArg (fun l : List Nat => l[18]?) h
  cases c with
  | incoming => revert hget; decide
  | changeAead => revert hget; decide
  | deposit i =>
    have hl : (splitLabel ++ ascii ":deposit").length = 24 := by decide
    simp only [fullChildLabel, lDeposit, List.append_assoc] at hget
    rw [← List.append_assoc splitLabel (ascii ":deposit") (u32le i.val),
      List.getElem?_append_left (by rw [hl]; omega)] at hget
    revert hget; decide
  | issue k =>
    have hl : (splitLabel ++ ascii ":issue").length = 22 := by decide
    simp only [fullChildLabel, lIssue, List.append_assoc] at hget
    rw [← List.append_assoc splitLabel (ascii ":issue") (u32le k.val),
      List.getElem?_append_left (by rw [hl]; omega)] at hget
    revert hget; decide
  | change s =>
    have hl : (splitLabel ++ ascii ":change").length = 23 := by decide
    simp only [fullChildLabel, lChange, List.append_assoc] at hget
    rw [← List.append_assoc splitLabel (ascii ":change") (toBytes40 s),
      List.getElem?_append_left (by rw [hl]; omega)] at hget
    revert hget; decide

variable (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (encode40 : Digest24 → B40)

/-- Exact mathematical interpretation of `AspisTree16.SplitOps` using the `KeyTreeNK`
HKDF labels and `V2Model.NK` Poseidon2 primitives. -/
def tree16Ops : AspisTree16.SplitOps Unit B32 Digest24 where
  extract_scope := fun pool domain account =>
    .ok (splitPrk H (scopeBytes pool domain) account)
  expand_auth := fun prk => .ok (authSeed H prk)
  expand_full := fun prk => .ok (fullRoot H prk)
  expand_incoming := fun full => .ok (incomingRoot H full)
  expand_xwing := fun inc => .ok (xwingSeedNK H inc)
  expand_change_aead := fun full => .ok (changeAeadKey H full)
  expand_deposit := fun full i => .ok (nkSeedDeposit H full i.val)
  expand_issue := fun full k => .ok (nkSeedIssue H full k.val)
  expand_change := fun full salt => .ok (nkSeedChange H full (encode40 salt))
  ivk_local_seal := fun xwing pool domain => .ok (ivkLocalSealModel H xwing pool domain)
  identity := fun seed => .ok (dk seed)
  auth_digest := fun sk => .ok (authDigest sk)
  split_owner := fun ak nk => .ok (splitOwner ak nk)
  nullifier := fun nk salt => .ok (nullifierNK nk salt)
  digest_eq := fun a b => .ok (decide (a = b))

local notation "ops" => tree16Ops H dk encode40

/-- Translated `prk_of` equals `KeyTreeNK.splitPrk` with scope `pool || domain`. -/
theorem prk_of_eq (t : AspisTree16.SplitKeyTree B32) :
    AspisTree16.prk_of copyB32 copyDigest ops t =
      .ok (splitPrk H (scopeBytes t.pool t.domain) t.account) := rfl

/-- Translated `auth_secret` equals `dk (authSeed (splitPrk ...))`. -/
theorem auth_secret_eq (t : AspisTree16.SplitKeyTree B32) :
    AspisTree16.auth_secret copyB32 copyDigest ops t =
      .ok (dk (authSeed H (splitPrk H (scopeBytes t.pool t.domain) t.account))) := by
  simp [AspisTree16.auth_secret, tree16Ops]

/-- Translated `auth_key` equals `authDigest (dk (authSeed (splitPrk ...)))`. -/
theorem auth_key_eq (t : AspisTree16.SplitKeyTree B32) :
    AspisTree16.auth_key copyB32 copyDigest ops t =
      .ok (authDigest (dk (authSeed H (splitPrk H (scopeBytes t.pool t.domain) t.account)))) := by
  unfold AspisTree16.auth_key
  rw [auth_secret_eq]
  simp only [bind_ok, tree16Ops]

/-- Translated `full_viewing_key` carries `(pool, domain, ak, full)` with `ak = authDigest sk`
and `full = fullRoot prk` (never carrying `account`, `prk`, or `sk`). -/
theorem full_viewing_key_eq (t : AspisTree16.SplitKeyTree B32) :
    let prk := splitPrk H (scopeBytes t.pool t.domain) t.account
    let ak := authDigest (dk (authSeed H prk))
    AspisTree16.full_viewing_key copyB32 copyDigest ops t =
      .ok ⟨t.pool, t.domain, ak, fullRoot H prk⟩ := by
  unfold AspisTree16.full_viewing_key
  rw [auth_key_eq]
  simp only [bind_ok, tree16Ops]

/-- Translated `fvk_incoming`, `fvk_xwing_seed`, `fvk_change_aead_key`, and `fvk_viewing_keys`
equal `KeyTreeNK.{incomingRoot, xwingSeedNK, changeAeadKey}`. -/
theorem fvk_viewing_keys_eq (fvk : AspisTree16.SplitFvk B32 Digest24) :
    AspisTree16.fvk_incoming copyB32 copyDigest ops fvk = .ok (incomingRoot H fvk.full) ∧
    AspisTree16.fvk_xwing_seed copyB32 copyDigest ops fvk =
      .ok (xwingSeedNK H (incomingRoot H fvk.full)) ∧
    AspisTree16.fvk_change_aead_key copyB32 copyDigest ops fvk =
      .ok (changeAeadKey H fvk.full) ∧
    AspisTree16.fvk_viewing_keys copyB32 copyDigest ops fvk =
      .ok (xwingSeedNK H (incomingRoot H fvk.full), changeAeadKey H fvk.full) := by
  simp [AspisTree16.fvk_incoming, AspisTree16.fvk_xwing_seed,
    AspisTree16.fvk_change_aead_key, AspisTree16.fvk_viewing_keys, tree16Ops]

/-- Translated `fvk_nk_deposit` enforces `i < 2^20` (`MAX_ADDRESS_INDEX`) and equals
`dk (nkSeedDeposit H fvk.full i.val)`. -/
theorem fvk_nk_deposit_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (i : U32) :
    AspisTree16.fvk_nk_deposit copyB32 copyDigest ops fvk i =
      .ok (if i.val < 1048576 then some (dk (nkSeedDeposit H fvk.full i.val)) else none) := by
  unfold AspisTree16.fvk_nk_deposit AspisTree16.MAX_ADDRESS_INDEX
  by_cases h : i.val < 1048576
  · have hge : ¬ (i ≥ 1048576#u32) := by
      change ¬ (1048576 ≤ i.val); omega
    simp [h, hge, tree16Ops]
  · have hge : i ≥ 1048576#u32 := by
      change 1048576 ≤ i.val; omega
    simp [h, hge]

/-- Translated `fvk_nk_issue` enforces `k < 2^20` (`MAX_ADDRESS_INDEX`) and equals
`dk (nkSeedIssue H fvk.full k.val)`. -/
theorem fvk_nk_issue_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (k : U32) :
    AspisTree16.fvk_nk_issue copyB32 copyDigest ops fvk k =
      .ok (if k.val < 1048576 then some (dk (nkSeedIssue H fvk.full k.val)) else none) := by
  unfold AspisTree16.fvk_nk_issue AspisTree16.MAX_ADDRESS_INDEX
  by_cases h : k.val < 1048576
  · have hge : ¬ (k ≥ 1048576#u32) := by
      change ¬ (1048576 ≤ k.val); omega
    simp [h, hge, tree16Ops]
  · have hge : k ≥ 1048576#u32 := by
      change 1048576 ≤ k.val; omega
    simp [h, hge]

/-- Translated `fvk_nk_change` equals `dk (nkSeedChange H fvk.full (encode40 salt))`. -/
theorem fvk_nk_change_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (salt : Digest24) :
    AspisTree16.fvk_nk_change copyB32 copyDigest ops fvk salt =
      .ok (dk (nkSeedChange H fvk.full (encode40 salt))) := by
  simp [AspisTree16.fvk_nk_change, tree16Ops]

/-- Translated `fvk_owner_deposit` equals `ownerDepositNK` within `< 2^20`. -/
theorem fvk_owner_deposit_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (i : U32) :
    AspisTree16.fvk_owner_deposit copyB32 copyDigest ops fvk i =
      .ok (if i.val < 1048576 then some (ownerDepositNK H dk fvk.ak fvk.full i.val) else none) := by
  unfold AspisTree16.fvk_owner_deposit
  rw [fvk_nk_deposit_eq]
  split_ifs with h
  · simp [AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      tree16Ops, ownerDepositNK]
  · simp [AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      AspisTree16.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- Translated `fvk_owner_issue` equals `ownerIssueNK` within `< 2^20`. -/
theorem fvk_owner_issue_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (k : U32) :
    AspisTree16.fvk_owner_issue copyB32 copyDigest ops fvk k =
      .ok (if k.val < 1048576 then some (ownerIssueNK H dk fvk.ak fvk.full k.val) else none) := by
  unfold AspisTree16.fvk_owner_issue
  rw [fvk_nk_issue_eq]
  split_ifs with h
  · simp [AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      tree16Ops, ownerIssueNK]
  · simp [AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      AspisTree16.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- Translated `fvk_owner_change` equals `ownerChangeNK`. -/
theorem fvk_owner_change_eq (fvk : AspisTree16.SplitFvk B32 Digest24) (salt : Digest24) :
    AspisTree16.fvk_owner_change copyB32 copyDigest ops fvk salt =
      .ok (ownerChangeNK H dk fvk.ak fvk.full (encode40 salt)) := by
  unfold AspisTree16.fvk_owner_change
  rw [fvk_nk_change_eq]
  simp only [bind_ok, tree16Ops, ownerChangeNK]

/-- Map a translated `AspisTree16.NoteKeyRef` to `V2Model.NK.KeyTree.RefNK`. -/
def refOfTree16 : AspisTree16.NoteKeyRef → RefNK
  | .Address d => .deposit d.val
  | .Issue k => .issue k.val
  | .Change => .change

/-- **Translated `fvk_resolve` equals `KeyTreeNK.resolveNK`**:
when `deposit_idx` and `issue_idx` record the first matching deposit/issue indices in bounded
owner tables (`wDep ≤ 1048576`, `wIss ≤ 1048576`), `AspisTree16.fvk_resolve` returns the exact
same `(ref, nk)` pair as `V2Model.NK.KeyTree.resolveNK`, and `fvk_detect_nullifier` returns
`some (nullifierNK nk salt)` whenever resolved. -/
theorem fvk_resolve_eq_resolveNK (fvk : AspisTree16.SplitFvk B32 Digest24)
    (owner salt : Digest24) (wDep wIss : ℕ)
    (hwDep : wDep ≤ 1048576) (hwIss : wIss ≤ 1048576)
    (depIdx issIdx : Option U32)
    (hDep : depIdx.map UScalar.val =
      (List.range wDep).find? (fun i => decide (ownerDepositNK H dk fvk.ak fvk.full i = owner)))
    (hIss : issIdx.map UScalar.val =
      (List.range wIss).find? (fun k => decide (ownerIssueNK H dk fvk.ak fvk.full k = owner))) :
    ∃ r, AspisTree16.fvk_resolve copyB32 copyDigest ops fvk owner salt depIdx issIdx = .ok r ∧
      r.map (fun p => (refOfTree16 p.1, p.2)) =
        resolveNK H dk fvk.ak fvk.full wDep wIss ⟨owner, encode40 salt⟩ ∧
      AspisTree16.fvk_detect_nullifier copyB32 copyDigest ops fvk owner salt depIdx issIdx =
        .ok (r.map (fun p => nullifierNK p.2 salt)) := by
  cases depIdx with
  | some d =>
    have hFind : (List.range wDep).find? (fun i => decide (ownerDepositNK H dk fvk.ak fvk.full i = owner)) = some d.val :=
      hDep.symm
    have hdMem : d.val ∈ List.range wDep := List.mem_of_find?_eq_some hFind
    have hdLt : d.val < 1048576 := lt_of_lt_of_le (List.mem_range.mp hdMem) hwDep
    have hres : AspisTree16.fvk_resolve copyB32 copyDigest ops fvk owner salt (some d) issIdx =
        .ok (some (.Address d, dk (nkSeedDeposit H fvk.full d.val))) := by
      unfold AspisTree16.fvk_resolve
      dsimp only
      rw [fvk_nk_deposit_eq]
      simp [hdLt]
    refine ⟨some (.Address d, dk (nkSeedDeposit H fvk.full d.val)), hres, ?_, ?_⟩
    · simp [resolveNK, hFind, refOfTree16]
    · unfold AspisTree16.fvk_detect_nullifier
      rw [hres]
      simp only [bind_ok, AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        tree16Ops, Option.map]
      rfl
  | none =>
    have hFindDep : (List.range wDep).find? (fun i => decide (ownerDepositNK H dk fvk.ak fvk.full i = owner)) = none :=
      hDep.symm
    cases issIdx with
    | some k =>
      have hFind : (List.range wIss).find? (fun j => decide (ownerIssueNK H dk fvk.ak fvk.full j = owner)) = some k.val :=
        hIss.symm
      have hkMem : k.val ∈ List.range wIss := List.mem_of_find?_eq_some hFind
      have hkLt : k.val < 1048576 := lt_of_lt_of_le (List.mem_range.mp hkMem) hwIss
      have hres : AspisTree16.fvk_resolve copyB32 copyDigest ops fvk owner salt none (some k) =
          .ok (some (.Issue k, dk (nkSeedIssue H fvk.full k.val))) := by
        unfold AspisTree16.fvk_resolve
        dsimp only
        rw [fvk_nk_issue_eq]
        simp [hkLt]
      refine ⟨some (.Issue k, dk (nkSeedIssue H fvk.full k.val)), hres, ?_, ?_⟩
      · simp [resolveNK, hFindDep, hFind, refOfTree16]
      · unfold AspisTree16.fvk_detect_nullifier
        rw [hres]
        simp only [bind_ok, AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          tree16Ops, Option.map]
        rfl
    | none =>
      have hFindIss : (List.range wIss).find? (fun j => decide (ownerIssueNK H dk fvk.ak fvk.full j = owner)) = none :=
        hIss.symm
      let nk := dk (nkSeedChange H fvk.full (encode40 salt))
      by_cases hEq : splitOwner fvk.ak nk = owner
      · have hres : AspisTree16.fvk_resolve copyB32 copyDigest ops fvk owner salt none none =
            .ok (some (.Change, nk)) := by
          unfold AspisTree16.fvk_resolve
          dsimp only
          rw [fvk_nk_change_eq]
          simp [tree16Ops, nk, hEq]
        refine ⟨some (.Change, nk), hres, ?_, ?_⟩
        · simp [resolveNK, hFindDep, hFindIss, refOfTree16, nk, hEq]
        · unfold AspisTree16.fvk_detect_nullifier
          rw [hres]
          simp only [bind_ok, AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            tree16Ops, Option.map]
          rfl
      · have hres : AspisTree16.fvk_resolve copyB32 copyDigest ops fvk owner salt none none =
            .ok none := by
          unfold AspisTree16.fvk_resolve
          dsimp only
          rw [fvk_nk_change_eq]
          simp [tree16Ops, nk, hEq]
        refine ⟨none, hres, ?_, ?_⟩
        · simp [resolveNK, hFindDep, hFindIss, nk, hEq]
        · unfold AspisTree16.fvk_detect_nullifier
          rw [hres]
          simp only [bind_ok, AspisTree16.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            AspisTree16.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            Option.map]

/-- Translated `ivk_local_seal_key` matches `ivkLocalSealModel`. -/
theorem ivk_local_seal_key_eq (pool domain xwing : B32) :
    AspisTree16.ivk_local_seal_key copyB32 copyDigest ops pool domain xwing =
      .ok (ivkLocalSealModel H xwing pool domain) := rfl

end Tree16Refinement

/-! ## 2. Translated `AspisV2ClientPin8` Poseidon2 primitives ↔ `V2Model.NK` -/

section ClientPoseidonNK

open AspisV2ClientPin8.aspis_statement.poseidon24
open V2.ClientProof

theorem auth_domain_eq :
    (AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val : V2.Sound.M) = authDomain := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN authDomain
  norm_num

theorem owner_tweak_eq :
    (AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK.val : V2.Sound.M) = ownerTweak := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK ownerTweak
  norm_num

private theorem c8_P_eq :
    AspisV2ClientPin8.aspis_core.field.P = AspisV2Client.aspis_core.field.P := by
  unfold AspisV2ClientPin8.aspis_core.field.P AspisV2Client.aspis_core.field.P; rfl

private theorem c8_M31_ZERO_eq :
    AspisV2ClientPin8.aspis_core.field.M31.ZERO = AspisV2Client.aspis_core.field.M31.ZERO := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.ZERO AspisV2Client.aspis_core.field.M31.ZERO; rfl

private theorem c8_M31_Copy_eq :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreMarkerCopy =
    AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreMarkerCopy
    AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCloneClone
    AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCloneClone.clone
    AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone.clone
  rfl

private theorem c8_M31_PartialEq_eq :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 =
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  rfl

private theorem c8_M31_add_eq :
    AspisV2ClientPin8.aspis_core.field.M31.add = AspisV2Client.aspis_core.field.M31.add := by
  funext a b
  unfold AspisV2ClientPin8.aspis_core.field.M31.add AspisV2Client.aspis_core.field.M31.add
  simp only [c8_P_eq]

private theorem c8_reduce_u64_eq :
    AspisV2ClientPin8.aspis_core.field.reduce_u64 = AspisV2Client.aspis_core.field.reduce_u64 := by
  funext x
  unfold AspisV2ClientPin8.aspis_core.field.reduce_u64 AspisV2Client.aspis_core.field.reduce_u64
  simp only [c8_P_eq]

private theorem c8_M31_reduce_u62_eq :
    AspisV2ClientPin8.aspis_core.field.M31.reduce_u62 =
    AspisV2Client.aspis_core.field.M31.reduce_u62 := by
  funext x
  unfold AspisV2ClientPin8.aspis_core.field.M31.reduce_u62
    AspisV2Client.aspis_core.field.M31.reduce_u62
  simp only [c8_reduce_u64_eq]

private theorem c8_M31_mul_eq :
    AspisV2ClientPin8.aspis_core.field.M31.mul = AspisV2Client.aspis_core.field.M31.mul := by
  funext a b
  unfold AspisV2ClientPin8.aspis_core.field.M31.mul AspisV2Client.aspis_core.field.M31.mul
  simp only [c8_reduce_u64_eq]

private theorem c8_M31_double_eq :
    AspisV2ClientPin8.aspis_core.field.M31.double = AspisV2Client.aspis_core.field.M31.double := by
  funext a
  unfold AspisV2ClientPin8.aspis_core.field.M31.double AspisV2Client.aspis_core.field.M31.double
  simp only [c8_M31_add_eq]

private theorem c8_sbox5_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.sbox5 =
    AspisV2Client.aspis_statement.poseidon24.sbox5 := by
  funext x
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.sbox5
    AspisV2Client.aspis_statement.poseidon24.sbox5
  simp only [c8_M31_mul_eq]

private theorem c8_INTERNAL_SHIFTS_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 =
    AspisV2Client.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
    AspisV2Client.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
  rfl

private theorem c8_EXTERNAL_INITIAL_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 =
    AspisV2Client.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24
    AspisV2Client.aspis_statement.poseidon24.EXTERNAL_INITIAL_24
  rfl

private theorem c8_EXTERNAL_FINAL_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24 =
    AspisV2Client.aspis_statement.poseidon24.EXTERNAL_FINAL_24 := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24
    AspisV2Client.aspis_statement.poseidon24.EXTERNAL_FINAL_24
  rfl

private theorem c8_INTERNAL_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.INTERNAL_24 =
    AspisV2Client.aspis_statement.poseidon24.INTERNAL_24 := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.INTERNAL_24
    AspisV2Client.aspis_statement.poseidon24.INTERNAL_24
  rfl

private theorem c8_POSEIDON24_RATE_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.POSEIDON24_RATE =
    AspisV2Client.aspis_statement.poseidon24.POSEIDON24_RATE := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.POSEIDON24_RATE
    AspisV2Client.aspis_statement.poseidon24.POSEIDON24_RATE
  rfl

private theorem c8_DOMAIN_NULLIFIER_eq :
    AspisV2ClientPin8.aspis_statement.spend.DOMAIN_NULLIFIER =
    AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER := by
  unfold AspisV2ClientPin8.aspis_statement.spend.DOMAIN_NULLIFIER
    AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER
  rfl

private theorem c8_internal_linear_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24 =
    AspisV2Client.aspis_statement.poseidon24.internal_linear_24 := by
  have h0 : AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop0 =
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop0 := by
    funext st sum i
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop0
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop0
      AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop0.body
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop0.body
    rfl
  have h1 : AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop1 =
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop1 := by
    funext sum st i
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop1
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop1
      AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24_loop1.body
      AspisV2Client.aspis_statement.poseidon24.internal_linear_24_loop1.body
    simp only [c8_INTERNAL_SHIFTS_24_eq, c8_M31_reduce_u62_eq]
  funext st
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.internal_linear_24
    AspisV2Client.aspis_statement.poseidon24.internal_linear_24
  simp only [h0, h1, c8_P_eq, c8_M31_reduce_u62_eq]

private theorem c8_internal_round_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.internal_round_24 =
    AspisV2Client.aspis_statement.poseidon24.internal_round_24 := by
  funext st rc
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.internal_round_24
    AspisV2Client.aspis_statement.poseidon24.internal_round_24
  simp only [c8_M31_add_eq, c8_sbox5_eq, c8_internal_linear_24_eq]

private theorem client8_ext_linear_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24 =
    AspisV2Client.aspis_statement.poseidon24.external_linear_24 := by
  have h0 : AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop0 =
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop0 := by
    funext st i
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop0
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop0
      AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop0.body
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop0.body
    simp only [c8_M31_reduce_u62_eq]
  have h1 : AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop1 =
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop1 := by
    funext st col
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop1
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop1
      AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24_loop1.body
      AspisV2Client.aspis_statement.poseidon24.external_linear_24_loop1.body
    simp only [c8_M31_reduce_u62_eq]
  funext st
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.external_linear_24
    AspisV2Client.aspis_statement.poseidon24.external_linear_24
  simp only [h0, h1]

private theorem client8_full_round_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.full_round_24 =
    AspisV2Client.aspis_statement.poseidon24.full_round_24 := by
  have hl : AspisV2ClientPin8.aspis_statement.poseidon24.full_round_24_loop =
      AspisV2Client.aspis_statement.poseidon24.full_round_24_loop := by
    funext rc st i
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.full_round_24_loop
      AspisV2Client.aspis_statement.poseidon24.full_round_24_loop
      AspisV2ClientPin8.aspis_statement.poseidon24.full_round_24_loop.body
      AspisV2Client.aspis_statement.poseidon24.full_round_24_loop.body
    simp only [c8_M31_add_eq, c8_sbox5_eq]
  funext st rc
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.full_round_24
    AspisV2Client.aspis_statement.poseidon24.full_round_24
  simp only [hl, client8_ext_linear_eq]

theorem client8_permute24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.permute24 =
    AspisV2Client.aspis_statement.poseidon24.permute24 := by
  have h0 : AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop0 =
      AspisV2Client.aspis_statement.poseidon24.permute24_loop0 := by
    funext st r
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop0
      AspisV2Client.aspis_statement.poseidon24.permute24_loop0
      AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop0.body
      AspisV2Client.aspis_statement.poseidon24.permute24_loop0.body
    simp only [c8_EXTERNAL_INITIAL_24_eq, client8_full_round_eq]
  have h1 : AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop1 =
      AspisV2Client.aspis_statement.poseidon24.permute24_loop1 := by
    funext st r
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop1
      AspisV2Client.aspis_statement.poseidon24.permute24_loop1
      AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop1.body
      AspisV2Client.aspis_statement.poseidon24.permute24_loop1.body
    simp only [c8_INTERNAL_24_eq, c8_internal_round_24_eq]
  have h2 : AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop2 =
      AspisV2Client.aspis_statement.poseidon24.permute24_loop2 := by
    funext st r
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop2
      AspisV2Client.aspis_statement.poseidon24.permute24_loop2
      AspisV2ClientPin8.aspis_statement.poseidon24.permute24_loop2.body
      AspisV2Client.aspis_statement.poseidon24.permute24_loop2.body
    simp only [c8_EXTERNAL_FINAL_24_eq, client8_full_round_eq]
  funext st
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.permute24
    AspisV2Client.aspis_statement.poseidon24.permute24
  simp only [client8_ext_linear_eq, h0, h1, h2]

private theorem client8_hash_fields_state_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24 =
    AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24 := by
  have h00 : AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0 := by
    funext inp st off e lane
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0
      AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0.body
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0_loop0.body
    simp only [c8_M31_add_eq]
  have h0 : AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0 := by
    funext inp st off
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0
      AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24_loop0.body
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24_loop0.body
    simp only [c8_POSEIDON24_RATE_eq, h00, client8_permute24_eq]
  funext dom inp
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_state_24
    AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24
  simp only [c8_M31_ZERO_eq, c8_POSEIDON24_RATE_eq, client8_permute24_eq, h0]

theorem client8_hash_fields_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_24 =
    AspisV2Client.aspis_statement.poseidon24.hash_fields_24 := by
  funext dom inp
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.hash_fields_24
    AspisV2Client.aspis_statement.poseidon24.hash_fields_24
  simp only [client8_hash_fields_state_24_eq]

theorem client8_derive_nullifier_state_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_state_24 =
    AspisV2Client.aspis_statement.poseidon24.derive_nullifier_state_24 := by
  funext nk salt
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_state_24
    AspisV2Client.aspis_statement.poseidon24.derive_nullifier_state_24
  simp only [c8_M31_ZERO_eq, c8_M31_Copy_eq, c8_DOMAIN_NULLIFIER_eq, client8_hash_fields_state_24_eq]

theorem client8_derive_nullifier_24_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_24 =
    AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24 := by
  funext nk salt
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_24
    AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24
  simp only [client8_derive_nullifier_state_24_eq]

/-- `V2.ClientProof.Perm.digest24OfArray` agrees pointwise with `V2.Funds11.Poseidon24Ref.digest24OfArray`. -/
private theorem perm_digest_eq (d : Array U32 10#usize) :
    V2.ClientProof.Perm.digest24OfArray d = digest24OfArray d := by
  funext k
  rfl

/-- `V2.ClientProof.Perm.state24OfArray` agrees pointwise with `V2.Funds11.Poseidon24Ref.state24OfArray`. -/
private theorem perm_state_eq (s : Array U32 24#usize) :
    V2.ClientProof.Perm.state24OfArray s = state24OfArray s := by
  funext k
  rfl

/-- `V2.ClientProof.Perm.permute24` agrees with `V2.Funds11.Poseidon24Ref.permute24`
via `permute24_pool_spec` determinism (symbolic — zero round unfolding). -/
private theorem perm_permute24_eq (s : V2.Funds11.Poseidon24Ref.State24) :
    V2.ClientProof.Perm.permute24 s = V2.Funds11.Poseidon24Ref.permute24 s := by
  have : NeZero P24 := ⟨by unfold P24; decide⟩
  let arr : Array U32 24#usize := Array.make 24#usize
    (List.ofFn fun i : Fin 24 => U32.ofNatCore (s i).val (by
      have hlt : (s i).val < P24 := (s i).val_lt
      have hP : P24 < 2 ^ UScalarTy.U32.numBits := by unfold P24; decide
      exact lt_trans hlt hP))
    (by simp)
  have hst : state24OfArray arr = s := by
    funext i
    unfold state24OfArray arr
    simp only [Array.make_val, List.getElem_ofFn, UScalar.ofNatCore_val_eq]
    exact ZMod.natCast_zmod_val (s i)
  obtain ⟨y1, hy1, _, ey1⟩ := V2.ClientProof.Perm.permute24_pool_spec arr
  obtain ⟨y2, hy2, _, ey2⟩ := V2.Funds11.Poseidon24Ref.permute24_pool_spec arr
  have hyEq : y1 = y2 := by
    have h := hy1.symm.trans hy2
    rw [Result.ok.injEq] at h
    exact h
  subst hyEq
  have h1 := ey1.symm.trans ((perm_state_eq y1).trans ey2)
  rw [perm_state_eq, hst] at h1
  exact h1

/-- Helper equating `ClientProof.sponge` on a 10-element `Digest24` with `V2.ZK.P15.blockState`. -/
private theorem sponge_len10_eq_blockState (dom : M24) (d : Array U32 10#usize) :
    V2.ClientProof.Perm.digestOfState24 (V2.ClientProof.sponge dom d.val) =
      fun k => V2.ZK.P15.blockState
        (fun i => if i = 14 then dom else if i = 15 then (10 : M24) else 0)
        (fun i => if hi : i < 10 then digest24OfArray d ⟨i, hi⟩ else 0) 11 k.val := by
  funext k
  have hlen : d.val.length = 10 := d.property
  unfold V2.ClientProof.sponge V2.ClientProof.Perm.digestOfState24
  simp only [hlen, show (10 : ℕ) ≤ 14 by decide, ↓reduceIte, show min 14 10 = 10 by decide]
  have hblk := congrFun (blockState_eq_permute24
    (fun i => if i = 14 then dom else if i = 15 then (10 : M24) else 0)
    (fun i => if hi : i < 10 then digest24OfArray d ⟨i, hi⟩ else 0)) ⟨k.val, by omega⟩
  dsimp only at hblk
  rw [perm_permute24_eq, hblk]
  congr 1
  funext i
  unfold V2.ClientProof.absorb V2.ClientProof.initial V2.ClientProof.wordAt digest24OfArray
  by_cases h10 : i.val < 10
  · have h14 : i.val < 14 := by omega
    have hne14 : i.val ≠ 14 := by omega
    have hne15 : i.val ≠ 15 := by omega
    have hget : (d.val[0 + i.val]?.getD 0#u32) = d.val[i.val]'(by omega) := by
      simp [List.getElem?_eq_getElem (by omega : i.val < d.val.length)]
    simp only [h10, h14, hne14, hne15, ↓reduceIte, ↓reduceDIte, hget]
    rfl
  · by_cases h14 : i.val < 14
    · have hne14 : i.val ≠ 14 := by omega
      have hne15 : i.val ≠ 15 := by omega
      have hnone : (d.val[0 + i.val]?.getD 0#u32) = 0#u32 := by
        simp [List.getElem?_eq_none (by omega : d.val.length ≤ i.val)]
      simp only [h10, h14, hne14, hne15, ↓reduceIte, ↓reduceDIte, hnone, add_zero]
      rfl
    · by_cases h15 : i.val = 15
      · simp [h10, h14, h15]
      · by_cases he14 : i.val = 14
        · simp [h10, h14, h15, he14]
        · simp only [h10, h14, h15, he14, ↓reduceIte]
          rfl

/-- **Refinement of `AspisV2ClientPin8.derive_auth_key_24` to `V2Model.NK.authDigest`**. -/
theorem derive_auth_key_24_refines (sk : Array U32 10#usize)
    (hsk : DigestCanonical sk) :
    ∃ ak, AspisV2ClientPin8.aspis_statement.poseidon24.derive_auth_key_24 sk = .ok ak ∧
      DigestCanonical ak ∧
      digest24OfArray ak = authDigest (digest24OfArray sk) := by
  have hclean : V2.ClientProof.Clean sk.val := V2.ClientProof.cleanOfCanonical sk hsk
  have hlen : sk.to_slice.val.length = 10 := by simp [Array.to_slice, sk.property]
  obtain ⟨v, hv, cv, ev⟩ := V2.ClientProof.hashDigest sk.to_slice
    AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    (by unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN P24; decide)
    (by simpa [Array.to_slice] using hclean)
    (by omega) (by omega)
  refine ⟨v, ?_, cv, ?_⟩
  · unfold AspisV2ClientPin8.aspis_statement.poseidon24.derive_auth_key_24
    rw [client8_hash_fields_24_eq]
    simpa [lift] using hv
  · rw [← perm_digest_eq, ev]
    have hsl : sk.to_slice.val = sk.val := by simp [Array.to_slice]
    have hdom : (AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val : M24) = authDomain :=
      auth_domain_eq
    rw [hsl, sponge_len10_eq_blockState, hdom]
    rfl

/-- Helper for `copy_from_slice` on equal-length slices. -/
private theorem copy_from_slice_ok {α : Type} (copyInst : core.marker.Copy α)
    (dst src : Slice α) (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice copyInst dst src = .ok src := by
  unfold core.slice.Slice.copy_from_slice
  simp [hlen]

/-- Helper to unpack a `Result` from an `Aeneas.Std.WP.spec` postcondition. -/
private theorem wp_spec_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  rcases V2.Refine.outcome m with hdiv | ⟨_, hfail⟩ | ⟨x, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at h; exact False.elim h
  · rw [hfail, Aeneas.Std.WP.spec_fail] at h; exact False.elim h
  · rw [hok, Aeneas.Std.WP.spec_ok] at h; exact ⟨x, hok, h⟩

/-- Helper for `Array.index_mut` with `RangeTo` (`..e`). -/
private theorem array_range_to_mut_ok {α : Type} {N : Usize} (a : Array α N)
    (e : Usize) (he : e.val ≤ N.val) :
    ∃ (sub : Slice α) (back : Slice α → Array α N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = .ok (sub, back) ∧
      sub.val.length = e.val ∧
      ∀ sub' : Slice α, sub'.val.length = e.val →
        (back sub').val = sub'.val ++ a.val.drop e.val := by
  have halen : a.val.length = N.val := a.property
  have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := e } a.to_slice (by simp [Array.to_slice, Slice.length, halen, he])
  obtain ⟨⟨s1, bk⟩, h, hs1, hlen1, hbk⟩ := wp_spec_exists hspec
  refine ⟨s1, fun o => a.from_slice (bk o), ?_, ?_, ?_⟩
  · simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, h]
  · simpa [Slice.length] using hlen1
  · intro sub' hsub'
    have hsum : e.val + (N.val - e.val) = N.val := by omega
    simp [Array.from_slice, hbk sub', Array.to_slice, List.setSlice!, hsub',
      Nat.min_eq_left he, hsum]

/-- Helper for `Array.index_mut` with `Range` (`s..e`). -/
private theorem array_range_mut_ok {α : Type} {N : Usize} (a : Array α N)
    (st e : Usize) (hle : st.val ≤ e.val) (he : e.val ≤ N.val) :
    ∃ (sub : Slice α) (back : Slice α → Array α N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := st, «end» := e } = .ok (sub, back) ∧
      sub.val.length = e.val - st.val ∧
      ∀ sub' : Slice α, sub'.val.length = e.val - st.val →
        (back sub').val = a.val.take st.val ++ sub'.val ++ a.val.drop e.val := by
  have halen : a.val.length = N.val := a.property
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := st, «end» := e } a.to_slice
    (by simp [hle]) (by simp [Array.to_slice, Slice.length, halen, he])
  obtain ⟨⟨s1, bk⟩, h, hs1, hlen1, hbk⟩ := wp_spec_exists hspec
  refine ⟨s1, fun o => a.from_slice (bk o), ?_, ?_, ?_⟩
  · simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, h]
  · simpa [Slice.length] using hlen1
  · intro sub' hsub'
    have hmin : min (e.val - st.val) (N.val - st.val) = e.val - st.val := by omega
    have hmin1 : min st.val N.val = st.val := by omega
    have hsum : st.val + (e.val - st.val) = e.val := by omega
    have htot : st.val + ((e.val - st.val) + (N.val - e.val)) = N.val := by omega
    simp [Array.from_slice, hbk sub', Array.to_slice, List.setSlice!, List.append_assoc,
      hsub', hmin, hmin1, hsum, htot]

/-- **Refinement of `AspisV2ClientPin8.split_owner` to `V2Model.NK.splitOwner`**. -/
theorem split_owner_refines (ak nk : Array U32 10#usize)
    (hak : DigestCanonical ak) (hnk : DigestCanonical nk) :
    ∃ o, AspisV2ClientPin8.aspis_statement.poseidon24.split_owner ak nk = .ok o ∧
      DigestCanonical o ∧
      digest24OfArray o = splitOwner (digest24OfArray ak) (digest24OfArray nk) := by
  have hnklen : nk.val.length = 10 := nk.property
  have haklen : ak.val.length = 10 := ak.property
  have hnkS : (Array.to_slice nk).val.length = (10#usize).val := by simp [Array.to_slice, hnklen]
  have hakS : (Array.to_slice ak).val.length = (20#usize).val - (10#usize).val := by
    simp [Array.to_slice, haklen]
  let st0 : Array U32 24#usize := Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO
  obtain ⟨s0, back0, hmut0, hlen0, hback0⟩ := array_range_to_mut_ok st0 10#usize (by decide)
  have hcp0 : core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy
      s0 (Array.to_slice nk) = .ok (Array.to_slice nk) :=
    copy_from_slice_ok _ s0 (Array.to_slice nk) (by rw [hlen0, hnkS])
  let st1 := back0 (Array.to_slice nk)
  have hst1_val : st1.val = nk.val ++ List.replicate 14 AspisV2Client.aspis_core.field.M31.ZERO := by
    have hb := hback0 (Array.to_slice nk) hnkS
    simpa [st1, st0, Array.to_slice, Array.repeat, Array.from_val, List.drop_replicate] using hb
  obtain ⟨s3, back1, hmut1, hlen1, hback1⟩ := array_range_mut_ok st1 10#usize 20#usize (by decide) (by decide)
  have hcp1 : core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy
      s3 (Array.to_slice ak) = .ok (Array.to_slice ak) :=
    copy_from_slice_ok _ s3 (Array.to_slice ak) (by rw [hlen1, hakS])
  let st2 := back1 (Array.to_slice ak)
  have hst2_val : st2.val = nk.val ++ ak.val ++ List.replicate 4 AspisV2Client.aspis_core.field.M31.ZERO := by
    have hb := hback1 (Array.to_slice ak) hakS
    have hb' : st2.val = st1.val.take 10 ++ ak.val ++ st1.val.drop 20 := by
      simpa [st2, Array.to_slice] using hb
    rw [hb', hst1_val]
    have htake : (nk.val ++ List.replicate 14 AspisV2Client.aspis_core.field.M31.ZERO).take 10 = nk.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (nk.val ++ List.replicate 14 AspisV2Client.aspis_core.field.M31.ZERO).drop 20 =
        List.replicate 4 AspisV2Client.aspis_core.field.M31.ZERO := by
      rw [List.drop_append, hnklen, List.drop_of_length_le (by omega), List.nil_append, List.drop_replicate]
    rw [htake, hdrop]
  have hupd : ∃ st3 : Array U32 24#usize,
      Array.update st2 23#usize AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK = .ok st3 ∧
      st3.val = st2.val.set 23 AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK := by
    have hlt : (23#usize).val < st2.val.length := by rw [st2.property]; decide
    simp [Array.update, List.getElem?_eq_getElem hlt, Array.from_val]
  obtain ⟨st3, hst3_run, hst3_val⟩ := hupd
  obtain ⟨st4, hperm, cperm, eperm⟩ := V2.ClientProof.permutation st3
  have hst4_len : st4.val.length = 24 := by simpa using st4.property
  have hidx : ∀ (i : Fin 10) (hU : i.val < 2 ^ UScalarTy.Usize.numBits),
      Array.index_usize st4 (Usize.ofNatCore i.val hU) =
        .ok (st4.val[i.val]'(by omega)) := by
    intro i hU
    have hget : st4.val[(Usize.ofNatCore i.val hU).val]? = some (st4.val[i.val]'(by omega)) := by
      simp [List.getElem?_eq_getElem (by omega : i.val < st4.val.length)]
    exact V2.Funds5P.InitState.array_index_usize_eq _ _ _ hget
  let out : Array U32 10#usize := Array.make 10#usize
    [st4.val[0]'(by omega), st4.val[1]'(by omega), st4.val[2]'(by omega), st4.val[3]'(by omega),
     st4.val[4]'(by omega), st4.val[5]'(by omega), st4.val[6]'(by omega), st4.val[7]'(by omega),
     st4.val[8]'(by omega), st4.val[9]'(by omega)] rfl
  have hst3_math : state24OfArray st3 =
      (fun i : Fin 24 =>
        if hi : i.val < 10 then digest24OfArray nk ⟨i.val, hi⟩
        else if hj : i.val < 20 then digest24OfArray ak ⟨i.val - 10, by omega⟩
        else if i.val = 23 then ownerTweak
        else 0) := by
    funext i
    unfold state24OfArray digest24OfArray
    simp only [hst3_val, hst2_val]
    have hst2_len : (nk.val ++ ak.val ++ List.replicate 4 AspisV2Client.aspis_core.field.M31.ZERO).length = 24 := by
      simp [hnklen, haklen]
    by_cases h23 : i.val = 23
    · have h10 : ¬ i.val < 10 := by omega
      have h20 : ¬ i.val < 20 := by omega
      have hget : ((nk.val ++ ak.val ++ List.replicate 4 AspisV2Client.aspis_core.field.M31.ZERO).set 23
          AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK)[i.val]'(by rw [List.length_set, hst2_len]; exact i.isLt) =
          AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK := by
        simp only [h23, List.getElem_set_self]
      rw [hget]
      simp only [h10, h20, h23, show ¬ (23 < 10) by decide, show ¬ (23 < 20) by decide, ↓reduceDIte, ↓reduceIte]
      exact owner_tweak_eq
    · rw [List.getElem_set_ne (Ne.symm h23)]
      by_cases h10 : i.val < 10
      · have hlt : i.val < nk.val.length := by omega
        simp only [h10, ↓reduceDIte, List.append_assoc, List.getElem_append_left hlt]
      · by_cases h20 : i.val < 20
        · have hge : nk.val.length ≤ i.val := by omega
          have hlt2 : i.val - nk.val.length < ak.val.length := by omega
          simp only [h10, h20, ↓reduceDIte, List.append_assoc, List.getElem_append_right hge,
            List.getElem_append_left hlt2]
          have hidx_eq : i.val - nk.val.length = i.val - 10 := by omega
          simp only [hidx_eq]
        · have hge : (nk.val ++ ak.val).length ≤ i.val := by simp [hnklen, haklen]; omega
          rw [List.getElem_append_right hge, List.getElem_replicate]
          simp [h10, h20, h23, AspisV2Client.aspis_core.field.M31.ZERO]
  refine ⟨out, ?_, ?_, ?_⟩
  · unfold AspisV2ClientPin8.aspis_statement.poseidon24.split_owner
    rw [client8_permute24_eq, c8_M31_ZERO_eq, c8_M31_Copy_eq]
    change (do
      let (s0', back0') ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U32)) st0 { «end» := 10#usize }
      let s1' ← lift (Array.to_slice nk)
      let s2' ← core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s0' s1'
      let state1 := back0' s2'
      let (s3', back1') ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) state1 { start := 10#usize, «end» := 20#usize }
      let s4' ← lift (Array.to_slice ak)
      let s5' ← core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s3' s4'
      let state2 := back1' s5'
      let state3 ← Array.update state2 23#usize AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK
      let state4 ← AspisV2Client.aspis_statement.poseidon24.permute24 state3
      let m ← Array.index_usize state4 0#usize
      let m1 ← Array.index_usize state4 1#usize
      let m2 ← Array.index_usize state4 2#usize
      let m3 ← Array.index_usize state4 3#usize
      let m4 ← Array.index_usize state4 4#usize
      let m5 ← Array.index_usize state4 5#usize
      let m6 ← Array.index_usize state4 6#usize
      let m7 ← Array.index_usize state4 7#usize
      let m8 ← Array.index_usize state4 8#usize
      let m9 ← Array.index_usize state4 9#usize
      ok (Array.make 10#usize [m, m1, m2, m3, m4, m5, m6, m7, m8, m9])) = .ok out
    have hi0 : Array.index_usize st4 0#usize = .ok (st4.val[0]'(by omega)) := hidx ⟨0, by decide⟩ _
    have hi1 : Array.index_usize st4 1#usize = .ok (st4.val[1]'(by omega)) := hidx ⟨1, by decide⟩ _
    have hi2 : Array.index_usize st4 2#usize = .ok (st4.val[2]'(by omega)) := hidx ⟨2, by decide⟩ _
    have hi3 : Array.index_usize st4 3#usize = .ok (st4.val[3]'(by omega)) := hidx ⟨3, by decide⟩ _
    have hi4 : Array.index_usize st4 4#usize = .ok (st4.val[4]'(by omega)) := hidx ⟨4, by decide⟩ _
    have hi5 : Array.index_usize st4 5#usize = .ok (st4.val[5]'(by omega)) := hidx ⟨5, by decide⟩ _
    have hi6 : Array.index_usize st4 6#usize = .ok (st4.val[6]'(by omega)) := hidx ⟨6, by decide⟩ _
    have hi7 : Array.index_usize st4 7#usize = .ok (st4.val[7]'(by omega)) := hidx ⟨7, by decide⟩ _
    have hi8 : Array.index_usize st4 8#usize = .ok (st4.val[8]'(by omega)) := hidx ⟨8, by decide⟩ _
    have hi9 : Array.index_usize st4 9#usize = .ok (st4.val[9]'(by omega)) := hidx ⟨9, by decide⟩ _
    simp [hmut0, lift, hcp0, st1, st2, hmut1, hcp1, hst3_run, hperm,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, out]
  · intro i
    fin_cases i
    all_goals exact cperm ⟨_, by decide⟩
  · funext i
    have hblk := congrFun (blockState_eq_permute24
      (fun j =>
        if hj : j < 10 then digest24OfArray nk ⟨j, hj⟩
        else if hk : j < 20 then digest24OfArray ak ⟨j - 10, by omega⟩
        else if j = 23 then ownerTweak
        else 0)
      (fun _ => 0)) ⟨i.val, by omega⟩
    dsimp only at hblk
    have hzero : (fun j : Fin 24 =>
        if j.val < 14 then
          (if hj : j.val < 10 then digest24OfArray nk ⟨j.val, hj⟩
           else if hk : j.val < 20 then digest24OfArray ak ⟨j.val - 10, by omega⟩
           else if j.val = 23 then ownerTweak else 0) + 0
        else
          (if hj : j.val < 10 then digest24OfArray nk ⟨j.val, hj⟩
           else if hk : j.val < 20 then digest24OfArray ak ⟨j.val - 10, by omega⟩
           else if j.val = 23 then ownerTweak else 0)) =
        state24OfArray st3 := by
      rw [hst3_math]; funext j; split_ifs <;> simp
    have hperm_eq : V2.Funds11.Poseidon24Ref.permute24 (state24OfArray st3) ⟨i.val, by omega⟩ =
        V2.ZK.P15.blockState
          (fun j =>
            if hj : j < 10 then digest24OfArray nk ⟨j, hj⟩
            else if hk : j < 20 then digest24OfArray ak ⟨j - 10, by omega⟩
            else if j = 23 then ownerTweak else 0)
          (fun _ => 0) 11 i.val := by
      rw [← hzero]; exact hblk.symm
    have hout_i : digest24OfArray out i = state24OfArray st4 ⟨i.val, by omega⟩ := by
      fin_cases i <;> rfl
    have heperm_i : state24OfArray st4 ⟨i.val, by omega⟩ =
        V2.Funds11.Poseidon24Ref.permute24 (state24OfArray st3) ⟨i.val, by omega⟩ := by
      rw [← perm_state_eq, eperm, perm_permute24_eq, perm_state_eq]
    rw [hout_i, heperm_i, hperm_eq]
    rfl

/-- Helper: `List.allM` over zipped equal-length lists with a pure equality predicate. -/
private theorem list_allM_zip_eq {α : Type} [DecidableEq α] (p : α → α → Result Bool)
    (hp : ∀ x y, p x y = .ok (decide (x = y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM (fun xy => p xy.1 xy.2) (List.zip l1 l2) = .ok (decide (l1 = l2))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := by simpa using hlen
    simp only [List.zip_cons_cons, List.allM, hp x y, bind_ok]
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, ↓reduceIte, list_allM_zip_eq p hp xs ys htl]
      congr 1; simp
    · simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte]
      have hne : (x :: xs) ≠ (y :: ys) := fun hc => hxy (List.cons.inj hc).1
      rw [decide_eq_false hne]
      simp [pure]

/-- Canonical `Array U32 10#usize` values agree iff their `Digest24` projections agree. -/
private theorem canonical_array_eq_iff (a b : Array U32 10#usize)
    (ha : DigestCanonical a) (hb : DigestCanonical b) :
    a.val = b.val ↔ digest24OfArray a = digest24OfArray b := by
  constructor
  · intro h
    funext k
    unfold digest24OfArray
    simp [h]
  · intro h
    apply List.ext_getElem (by rw [a.property, b.property])
    intro i hi1 hi2
    have hi10 : i < 10 := by rw [a.property] at hi1; exact hi1
    have hfi := congrFun h ⟨i, hi10⟩
    unfold digest24OfArray at hfi
    have ha_i : (a.val[i]'hi1).val < P24 := ha ⟨i, hi10⟩
    have hb_i : (b.val[i]'hi2).val < P24 := hb ⟨i, hi10⟩
    have hval : (a.val[i]'hi1).val = (b.val[i]'hi2).val := by
      have hmod := congrArg ZMod.val hfi
      rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
      dsimp only at hmod
      rw [Nat.mod_eq_of_lt ha_i, Nat.mod_eq_of_lt hb_i] at hmod
      exact hmod
    exact UScalar.eq_of_val_eq hval

/-- **Refinement of `AspisV2ClientPin8.f5w24_prover.client_wallet.owner_matches`**:
on canonical `(sk, nk, owner)`, `owner_matches` returns `.ok true` iff
`splitOwner (authDigest sk) nk = owner`. -/
theorem owner_matches_refines (sk nk owner : Array U32 10#usize)
    (hsk : DigestCanonical sk) (hnk : DigestCanonical nk) (hown : DigestCanonical owner) :
    ∃ b : Bool,
      AspisV2ClientPin8.f5w24_prover.client_wallet.owner_matches sk nk owner = .ok b ∧
      (b = true ↔ splitOwner (authDigest (digest24OfArray sk)) (digest24OfArray nk) =
        digest24OfArray owner) := by
  obtain ⟨ak, hak_run, cak, eak⟩ := derive_auth_key_24_refines sk hsk
  obtain ⟨o, ho_run, co, eo⟩ := split_owner_refines ak nk cak hnk
  have hNe : ∀ x y : U32,
      Bind.bind (AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x y)
        (fun b => ok (!b)) = .ok (decide (x = y)) := by
    intro x y
    simp [core.cmp.PartialEq.ne.default,
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
  have heq : core.array.equality.PartialEqArray.eq
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 o owner =
      .ok (decide (o.val = owner.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    simp only [Array.length, o.property, owner.property, ↓reduceIte]
    exact list_allM_zip_eq
      (fun x y => Bind.bind (AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x y)
        (fun b => ok (!b)))
      hNe o.val owner.val (by rw [o.property, owner.property])
  refine ⟨decide (o.val = owner.val), ?_, ?_⟩
  · unfold AspisV2ClientPin8.f5w24_prover.client_wallet.owner_matches
    rw [c8_M31_PartialEq_eq]
    simp only [hak_run, bind_ok, ho_run, heq]
  · rw [decide_eq_true_eq]
    rw [← eak, ← eo]
    exact canonical_array_eq_iff o owner co hown

/-- **Refinement of `AspisV2ClientPin8.derive_nullifier_24` to `V2Model.NK.nullifierNK`**. -/
theorem derive_nullifier_24_refines (nk salt : Array U32 10#usize)
    (hnk : DigestCanonical nk) (hsalt : DigestCanonical salt) :
    ∃ nfOut,
      AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_24 nk salt = .ok nfOut ∧
      DigestCanonical nfOut ∧
      digest24OfArray nfOut = nullifierNK (digest24OfArray nk) (digest24OfArray salt) := by
  obtain ⟨st, hst, cst, est⟩ := V2.ClientProof.nullifierState nk salt
    (V2.ClientProof.cleanOfCanonical nk hnk) (V2.ClientProof.cleanOfCanonical salt hsalt)
  obtain ⟨out, hout, eout, cout⟩ := V2.ClientProof.firstTen_spec st
  refine ⟨out, ?_, cout cst, ?_⟩
  · rw [client8_derive_nullifier_24_eq]
    unfold AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24
    rw [hst, bind_ok]
    exact hout
  · rw [← perm_digest_eq, eout, est]
    funext k
    unfold nullifierNK V2Model.modelPoseidon24Ops
      V2.ClientProof.nf V2.ClientProof.sponge V2.ClientProof.Perm.digestOfState24
    have hnklen : nk.val.length = 10 := nk.property
    have hsllen : salt.val.length = 10 := salt.property
    have hlen : (nk.val ++ salt.val).length = 20 := by rw [List.length_append, hnklen, hsllen]
    simp only [hlen, show ¬ (20 : ℕ) ≤ 14 by decide, ↓reduceIte]
    have hblk1 := blockState_eq_permute24
      (fun j => if j = 14 then (0x41530002 : M24) else if j = 15 then (20 : M24) else 0)
      (fun j =>
        if hj : j < 10 then digest24OfArray nk ⟨j, hj⟩
        else if hk : j < 14 then digest24OfArray salt ⟨j - 10, by omega⟩
        else 0)
    have hst1 :
        V2.ClientProof.Perm.permute24 (V2.ClientProof.absorb (V2.ClientProof.initial 0x41530002 20)
          (nk.val ++ salt.val) 0 14) =
        fun j : Fin 24 => V2.ZK.P15.blockState
          (fun m => if m = 14 then (0x41530002 : M24) else if m = 15 then (20 : M24) else 0)
          (fun m =>
            if hm : m < 10 then digest24OfArray nk ⟨m, hm⟩
            else if hn : m < 14 then digest24OfArray salt ⟨m - 10, by omega⟩
            else 0) 11 j.val := by
      rw [perm_permute24_eq, hblk1]
      congr 1
      funext j
      unfold V2.ClientProof.absorb V2.ClientProof.initial V2.ClientProof.wordAt digest24OfArray
      by_cases h10 : j.val < 10
      · have h14 : j.val < 14 := by omega
        have hlt : j.val < nk.val.length := by omega
        have hget : ((nk.val ++ salt.val)[0 + j.val]?.getD 0#u32) = nk.val[j.val]'hlt := by
          simp [List.getElem?_eq_getElem (by omega : j.val < (nk.val ++ salt.val).length),
            List.getElem_append_left hlt]
        simp only [h10, h14, show j.val ≠ 14 by omega, show j.val ≠ 15 by omega,
          ↓reduceIte, ↓reduceDIte, hget]
        rfl
      · by_cases h14 : j.val < 14
        · have hge : nk.val.length ≤ j.val := by omega
          have hget : ((nk.val ++ salt.val)[0 + j.val]?.getD 0#u32) =
              salt.val[j.val - 10]'(by omega) := by
            simp [List.getElem?_eq_getElem (by omega : j.val < (nk.val ++ salt.val).length),
              List.getElem_append_right hge, hnklen]
          simp only [h10, h14, show j.val ≠ 14 by omega, show j.val ≠ 15 by omega,
            ↓reduceIte, ↓reduceDIte, hget]
          rfl
        · by_cases he14 : j.val = 14
          · simp [h10, h14, he14]
          · by_cases he15 : j.val = 15
            · simp [h10, h14, he14, he15]
            · simp only [h10, h14, he14, he15, ↓reduceIte]
              rfl
    rw [perm_permute24_eq]
    change V2.Funds11.Poseidon24Ref.permute24
      (V2.ClientProof.absorb
        (V2.ClientProof.Perm.permute24 (V2.ClientProof.absorb (V2.ClientProof.initial 0x41530002 20)
          (nk.val ++ salt.val) 0 14))
        (nk.val ++ salt.val) 14 (20 - 14)) ⟨k.val, by omega⟩ = _
    rw [hst1]
    let mid : V2.ZK.P15.StateM := V2.ZK.P15.blockState
      (fun i => if i = 14 then (0x41530002 : V2.Sound.M) else if i = 15 then (20 : V2.Sound.M) else 0)
      (fun i =>
        if hi : i < 10 then digest24OfArray nk ⟨i, hi⟩
        else if hj : i < 14 then digest24OfArray salt ⟨i - 10, by omega⟩
        else 0) 11
    let mid24 : Fin 24 → M24 := fun j => mid j.val
    have hblk2 := congrFun (blockState_eq_permute24 mid
      (fun i => if hi : i < 6 then digest24OfArray salt ⟨i + 4, by omega⟩ else 0)) ⟨k.val, by omega⟩
    dsimp only at hblk2
    have harg :
        V2.ClientProof.absorb mid24 (nk.val ++ salt.val) 14 (20 - 14) =
        (fun i : Fin 24 =>
          if i.val < 14 then
            mid24 i + (if hi : i.val < 6 then digest24OfArray salt ⟨i.val + 4, by omega⟩ else 0)
          else mid24 i) := by
      funext i
      unfold V2.ClientProof.absorb V2.ClientProof.wordAt digest24OfArray
      by_cases h6 : i.val < 6
      · have h14 : i.val < 14 := by omega
        have hge : nk.val.length ≤ 14 + i.val := by omega
        have hget : ((nk.val ++ salt.val)[14 + i.val]?.getD 0#u32) =
            salt.val[i.val + 4]'(by omega) := by
          have hidx : 14 + i.val - 10 = i.val + 4 := by omega
          simp [List.getElem?_eq_getElem (by omega : 14 + i.val < (nk.val ++ salt.val).length),
            List.getElem_append_right hge, hnklen, hidx]
        simp only [h6, h14, show 20 - 14 = 6 by decide, ↓reduceIte, ↓reduceDIte, hget]
      · by_cases h14 : i.val < 14
        · simp only [h6, h14, show 20 - 14 = 6 by decide, ↓reduceIte, ↓reduceDIte, add_zero]
        · simp only [h6, h14, show 20 - 14 = 6 by decide, ↓reduceIte]
    change V2.Funds11.Poseidon24Ref.permute24
      (V2.ClientProof.absorb mid24 (nk.val ++ salt.val) 14 (20 - 14))
      ⟨k.val, by omega⟩ = _
    rw [harg]
    have hfin : V2.Funds11.Poseidon24Ref.permute24
        (fun i : Fin 24 =>
          if i.val < 14 then
            mid24 i + (if hi : i.val < 6 then digest24OfArray salt ⟨i.val + 4, by omega⟩ else 0)
          else mid24 i) ⟨k.val, by omega⟩ =
        V2.ZK.P15.blockState mid
          (fun i => if hi : i < 6 then digest24OfArray salt ⟨i + 4, by omega⟩ else 0) 11 k.val :=
      hblk2.symm
    rw [hfin]
    unfold V2.Redirect.nf V2.Redirect.initial25 V2.Redirect.first V2.Redirect.second
      V2Model.joinInput
    dsimp only [mid]
    congr 1
    · congr 1
      funext i
      by_cases h10 : i < 10
      · have h14 : i < 14 := by omega
        simp only [h10, h14, ↓reduceDIte, ↓reduceIte]
        rfl
      · by_cases h14 : i < 14
        · simp only [h10, h14, ↓reduceDIte, ↓reduceIte]
          rfl
        · simp only [h10, h14, ↓reduceDIte, ↓reduceIte]
    · funext i
      by_cases h6 : i < 6
      · have h10 : ¬ (14 + i < 10) := by omega
        simp only [h6, h10, ↓reduceDIte, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp; omega
      · simp only [h6, ↓reduceDIte, ↓reduceIte]

end ClientPoseidonNK

/-! ## 3. V2-PIN-8 FVK (`aspisfvk2:`) and IVK (`aspisivk2:`) binary codec (`ver = 3`) -/

section ViewingKeyCodecNK

abbrev RawBytes := List (Fin 256)

def vkVersion : Fin 256 := ⟨3, by decide⟩
def vkKindIvk : Fin 256 := ⟨0, by decide⟩
def vkKindFvk : Fin 256 := ⟨1, by decide⟩

def u16le (n : ℕ) : RawBytes :=
  [⟨n % 256, by omega⟩, ⟨(n / 256) % 256, by omega⟩]

def pullBytes (n : ℕ) (xs : RawBytes) : Option (RawBytes × RawBytes) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

theorem pullBytes_append {x : RawBytes} {n : ℕ} (h : x.length = n) (s : RawBytes) :
    pullBytes n (x ++ s) = some (x, s) := by
  subst n
  simp [pullBytes]

def ValidOwnerTable (canonical : RawBytes → Bool) (xs : List RawBytes) : Prop :=
  xs.length < 65536 ∧ ∀ x ∈ xs, x.length = 40 ∧ canonical x = true

def readOwnerRows (canonical : RawBytes → Bool) : ℕ → RawBytes → Option (List RawBytes × RawBytes)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
    let (a, tail) ← pullBytes 40 xs
    guard (canonical a)
    let (b, rest) ← readOwnerRows canonical n tail
    return (a :: b, rest)

def readOwnerTable (canonical : RawBytes → Bool) : RawBytes → Option (List RawBytes × RawBytes)
  | a :: b :: xs => readOwnerRows canonical (a.val + 256 * b.val) xs
  | _ => none

theorem readOwnerTable_spec {c : RawBytes → Bool} {xs : List RawBytes}
    (valid : ValidOwnerTable c xs) (s : RawBytes) :
    readOwnerTable c (u16le xs.length ++ (xs.flatten ++ s)) = some (xs, s) := by
  have hlen : xs.length % 256 + 256 * (xs.length / 256 % 256) = xs.length := by
    have := valid.1; omega
  simp only [u16le, List.cons_append, List.nil_append, readOwnerTable, hlen]
  clear hlen
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w, ok⟩ := valid.2 x List.mem_cons_self
    have tail : ValidOwnerTable c xs :=
      ⟨Nat.lt_of_succ_lt valid.1, fun y hy => valid.2 y (List.mem_cons_of_mem _ hy)⟩
    simp [guard, readOwnerRows, List.append_assoc, pullBytes_append w, ok, ih tail]

/-- Structured V2-PIN-8 full viewing key (`aspisfvk2:`, version `3`, kind `1`).
Never contains `account`, `prk`, or `sk`. -/
structure FvkPayload where
  pool : RawBytes
  domain : RawBytes
  ak : RawBytes
  full : RawBytes
  deriving DecidableEq

/-- Structured V2-PIN-8 incoming viewing key (`aspisivk2:`, version `3`, kind `0`).
Carries only `(pool, domain, xwingSeed)` and bounded owner tables — never `ak`, `full`,
or `changeAead`. -/
structure IvkPayload where
  pool : RawBytes
  domain : RawBytes
  xwingSeed : RawBytes
  owners : List RawBytes
  issueOwners : List RawBytes
  deriving DecidableEq

inductive DecodedSplitVk
  | full (f : FvkPayload)
  | incoming (i : IvkPayload)
  deriving DecidableEq

def fvkBody (f : FvkPayload) : RawBytes :=
  [vkVersion, vkKindFvk] ++ f.pool ++ f.domain ++ f.ak ++ f.full

def ivkBody (i : IvkPayload) : RawBytes :=
  [vkVersion, vkKindIvk] ++ i.pool ++ i.domain ++ i.xwingSeed ++
    u16le i.owners.length ++ i.owners.flatten ++
    u16le i.issueOwners.length ++ i.issueOwners.flatten

def encodeFvkRaw (check4 : RawBytes → RawBytes) (f : FvkPayload) : RawBytes :=
  fvkBody f ++ check4 (fvkBody f)

def encodeIvkRaw (check4 : RawBytes → RawBytes) (i : IvkPayload) : RawBytes :=
  ivkBody i ++ check4 (ivkBody i)

/-- Exact 142-byte wire length of a V2-PIN-8 FVK (`2 + 32 + 32 + 40 + 32 + 4`). -/
theorem fvk_wire_length (check4 : RawBytes → RawBytes) (h4 : ∀ s, (check4 s).length = 4)
    (f : FvkPayload) (hp : f.pool.length = 32) (hd : f.domain.length = 32)
    (hak : f.ak.length = 40) (hf : f.full.length = 32) :
    (encodeFvkRaw check4 f).length = 142 := by
  simp [encodeFvkRaw, fvkBody, h4, hp, hd, hak, hf]

def parseSplitVkBody (canonical : RawBytes → Bool) (expectFvk : Bool) :
    RawBytes → Option DecodedSplitVk
  | ver :: kind :: rest => do
    guard (ver = vkVersion)
    guard ((kind = vkKindFvk) = expectFvk ∧ (kind = vkKindFvk ∨ kind = vkKindIvk))
    let (pool, r1) ← pullBytes 32 rest
    let (domain, r2) ← pullBytes 32 r1
    if expectFvk then
      let (ak, r3) ← pullBytes 40 r2
      guard (canonical ak)
      let (full, r4) ← pullBytes 32 r3
      guard r4.isEmpty
      return .full ⟨pool, domain, ak, full⟩
    else
      let (xwing, r3) ← pullBytes 32 r2
      let (owners, r4) ← readOwnerTable canonical r3
      let (issueOwners, r5) ← readOwnerTable canonical r4
      guard r5.isEmpty
      return .incoming ⟨pool, domain, xwing, owners, issueOwners⟩
  | _ => none

/-- Exact binary decoder matching `decode_split_vk` in `docs/v2-128/pin24/split_keys_patch.rs`. -/
def decodeSplitVkRaw (check4 : RawBytes → RawBytes) (canonical : RawBytes → Bool)
    (expectFvk : Bool) (raw : RawBytes) : Option DecodedSplitVk := do
  guard (70 ≤ raw.length)
  let (data, cks) ← pullBytes (raw.length - 4) raw
  guard (check4 data = cks)
  parseSplitVkBody canonical expectFvk data

/-- **FVK binary round-trip** (`aspisfvk2:`, version 3, kind 1). -/
theorem fvk_roundtrip (check4 : RawBytes → RawBytes) (h4 : ∀ s, (check4 s).length = 4)
    (canonical : RawBytes → Bool) (f : FvkPayload)
    (hp : f.pool.length = 32) (hd : f.domain.length = 32)
    (hak : f.ak.length = 40) (hakCan : canonical f.ak = true) (hf : f.full.length = 32) :
    decodeSplitVkRaw check4 canonical true (encodeFvkRaw check4 f) = some (.full f) := by
  have hlen : (encodeFvkRaw check4 f).length = 142 := fvk_wire_length check4 h4 f hp hd hak hf
  have hbody : (fvkBody f).length = 138 := by simp [fvkBody, hp, hd, hak, hf]
  have hpullFull : pullBytes 32 f.full = some (f.full, []) := by
    simpa using pullBytes_append hf []
  unfold decodeSplitVkRaw encodeFvkRaw
  rw [show (fvkBody f ++ check4 (fvkBody f)).length = 142 from hlen,
    show 142 - 4 = (fvkBody f).length by omega]
  simp only [show 70 ≤ 142 by decide, guard, pure, Option.pure_def, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, pullBytes_append rfl]
  simp only [fvkBody, parseSplitVkBody, List.cons_append, List.nil_append, List.append_assoc,
    guard, pure, Option.pure_def, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    pullBytes_append hp, pullBytes_append hd, pullBytes_append hak, hakCan, hpullFull]
  rfl

/-- **IVK binary round-trip** (`aspisivk2:`, version 3, kind 0). -/
theorem ivk_roundtrip (check4 : RawBytes → RawBytes) (h4 : ∀ s, (check4 s).length = 4)
    (canonical : RawBytes → Bool) (i : IvkPayload)
    (hp : i.pool.length = 32) (hd : i.domain.length = 32) (hx : i.xwingSeed.length = 32)
    (ho : ValidOwnerTable canonical i.owners) (hi : ValidOwnerTable canonical i.issueOwners) :
    decodeSplitVkRaw check4 canonical false (encodeIvkRaw check4 i) = some (.incoming i) := by
  have hlen : 70 ≤ (ivkBody i ++ check4 (ivkBody i)).length := by
    rw [List.length_append, h4]
    simp only [ivkBody, List.length_append, List.length_cons, List.length_nil, u16le, hp, hd, hx]
    omega
  have hsz : (ivkBody i ++ check4 (ivkBody i)).length - 4 = (ivkBody i).length := by
    rw [List.length_append, h4]; omega
  have hlast := readOwnerTable_spec hi []
  rw [List.append_nil] at hlast
  unfold decodeSplitVkRaw encodeIvkRaw
  rw [hsz]
  simp only [hlen, guard, pure, Option.pure_def, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, pullBytes_append rfl]
  simp only [ivkBody, parseSplitVkBody, List.cons_append, List.nil_append, List.append_assoc,
    vkKindIvk, vkKindFvk, guard, pure, Option.pure_def, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, pullBytes_append hp, pullBytes_append hd,
    pullBytes_append hx, readOwnerTable_spec ho, hlast]
  rfl

/-- Prefix swap rejected: an encoded FVK fails decoding under the IVK prefix (`expectFvk = false`). -/
theorem fvk_rejects_ivk_prefix (check4 : RawBytes → RawBytes) (h4 : ∀ s, (check4 s).length = 4)
    (canonical : RawBytes → Bool) (f : FvkPayload) :
    decodeSplitVkRaw check4 canonical false (encodeFvkRaw check4 f) = none := by
  unfold decodeSplitVkRaw encodeFvkRaw
  by_cases hlen : 70 ≤ (fvkBody f ++ check4 (fvkBody f)).length
  · have hsz : (fvkBody f ++ check4 (fvkBody f)).length - 4 = (fvkBody f).length := by
      rw [List.length_append, h4]; omega
    rw [hsz]
    simp only [hlen, guard, pure, Option.pure_def, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, pullBytes_append rfl]
    simp [fvkBody, parseSplitVkBody, vkKindFvk, vkKindIvk, guard, failure, Option.bind_eq_bind]
  · simp only [hlen, guard, ↓reduceIte]
    rfl

/-- Prefix swap rejected: an encoded IVK fails decoding under the FVK prefix (`expectFvk = true`). -/
theorem ivk_rejects_fvk_prefix (check4 : RawBytes → RawBytes) (h4 : ∀ s, (check4 s).length = 4)
    (canonical : RawBytes → Bool) (i : IvkPayload) :
    decodeSplitVkRaw check4 canonical true (encodeIvkRaw check4 i) = none := by
  unfold decodeSplitVkRaw encodeIvkRaw
  by_cases hlen : 70 ≤ (ivkBody i ++ check4 (ivkBody i)).length
  · have hsz : (ivkBody i ++ check4 (ivkBody i)).length - 4 = (ivkBody i).length := by
      rw [List.length_append, h4]; omega
    rw [hsz]
    simp only [hlen, guard, pure, Option.pure_def, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, pullBytes_append rfl]
    simp [ivkBody, parseSplitVkBody, vkKindFvk, vkKindIvk, guard, failure, Option.bind_eq_bind]
  · simp only [hlen, guard, ↓reduceIte]
    rfl

/-- R13 version-2 (`ver = 2`) viewing keys are rejected cleanly by `decodeSplitVkRaw`. -/
theorem rejects_v2_version (canonical : RawBytes → Bool)
    (expectFvk : Bool) (rest : RawBytes) :
    parseSplitVkBody canonical expectFvk (⟨2, by decide⟩ :: rest) = none := by
  cases rest with
  | nil => rfl
  | cons k tl =>
    simp only [parseSplitVkBody, vkVersion, guard, failure, Option.bind_eq_bind, Option.bind_none]
    have hne : (⟨2, by decide⟩ : Fin 256) ≠ ⟨3, by decide⟩ := by decide
    simp [hne]

/-- Corrupted checksum is rejected cleanly by `decodeSplitVkRaw`. -/
theorem rejects_bad_checksum (check4 : RawBytes → RawBytes)
    (canonical : RawBytes → Bool) (expectFvk : Bool) (data badCks : RawBytes)
    (hbadLen : badCks.length = 4) (hbad : check4 data ≠ badCks) :
    decodeSplitVkRaw check4 canonical expectFvk (data ++ badCks) = none := by
  unfold decodeSplitVkRaw
  by_cases hlen : 70 ≤ (data ++ badCks).length
  · have hsz : (data ++ badCks).length - 4 = data.length := by
      rw [List.length_append, hbadLen]; omega
    rw [hsz]
    simp [hlen, guard, pure, failure, Option.pure_def, Option.bind_eq_bind,
      pullBytes_append rfl, hbad]
  · simp only [hlen, guard, ↓reduceIte]
    rfl

end ViewingKeyCodecNK

#print axioms prk_of_eq
#print axioms auth_secret_eq
#print axioms auth_key_eq
#print axioms full_viewing_key_eq
#print axioms fvk_viewing_keys_eq
#print axioms fvk_nk_deposit_eq
#print axioms fvk_nk_issue_eq
#print axioms fvk_nk_change_eq
#print axioms fvk_owner_deposit_eq
#print axioms fvk_owner_issue_eq
#print axioms fvk_owner_change_eq
#print axioms fvk_resolve_eq_resolveNK
#print axioms ivk_local_seal_key_eq
#print axioms ivkLocalSealSalt_ne_scopeSalt
#print axioms ivkLocalSealSalt_ne_fullChild
#print axioms derive_auth_key_24_refines
#print axioms split_owner_refines
#print axioms owner_matches_refines
#print axioms derive_nullifier_24_refines
#print axioms fvk_wire_length
#print axioms fvk_roundtrip
#print axioms ivk_roundtrip
#print axioms fvk_rejects_ivk_prefix
#print axioms ivk_rejects_fvk_prefix
#print axioms rejects_v2_version
#print axioms rejects_bad_checksum
end V2.NKRefine.KeyTree
