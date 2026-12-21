import model.Bounds

/-!
# Concrete V2 Delivery-Envelope Specification and Metered Oracle Machine

Formalises the exact byte-level note-delivery envelope construction of
`docs/v2-128/wallet/src/envelope_v2.rs` (`encrypt_recipient_note_24`,
`encrypt_change_note_24`, `scan_note_24`, `validate_recipient_envelope_24`,
`validate_change_envelope_24`) together with a concrete, syntactic,
work-metered oracle-machine model (`EnvProg`) whose work meter counts the
adversary's actual local steps, primitive calls (using exact `Work.blocks`
SHA-256 and HMAC-SHA256 compression counts), and online oracle queries.

Because `EnvProg.work` and `EnvProg.onlineQueries` are fixed syntactic
functions over finite programs rather than uninterpreted predicates, no
tautological meter instantiation (`probe_assumptions_tautology_meter`) exists.
-/

noncomputable section
namespace V2Model.Env

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-! ## 1. Finite Byte Vectors and Uniform Distribution -/

abbrev Byte := Fin 256
abbrev Bytes (k : ℕ) := Fin k → Byte

/-- Uniform PMF over any finite nonempty type. -/
def uniformPMF (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ => (Fintype.card α : ENNReal)⁻¹, by
    have hne : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : (∑ _ : α, (Fintype.card α : ENNReal)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hne htop]
    simpa [hsum] using hasSum_fintype (fun _ : α => (Fintype.card α : ENNReal)⁻¹)⟩

theorem uniformPMF_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ENNReal)⁻¹ := rfl

theorem card_bytes (k : ℕ) : Fintype.card (Bytes k) = 256 ^ k := by
  simp [Bytes, Byte]

theorem card_bytes_pow2 (k : ℕ) : Fintype.card (Bytes k) = 2 ^ (8 * k) := by
  rw [card_bytes]
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [h256, ← pow_mul]

def zeroBytes (k : ℕ) : Bytes k := fun _ => 0

def bytesToList {k : ℕ} (x : Bytes k) : List Byte := List.ofFn x

theorem bytesToList_length {k : ℕ} (x : Bytes k) : (bytesToList x).length = k :=
  List.length_ofFn

def asciiBytes (s : String) : List Byte :=
  s.toUTF8.toList.map UInt8.toFin

def concat2 {a b : ℕ} (x : Bytes a) (y : Bytes b) : Bytes (a + b) :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩ else y ⟨i.val - a, by omega⟩

def split2Left {a b : ℕ} (z : Bytes (a + b)) : Bytes a :=
  fun i => z ⟨i.val, by omega⟩

def split2Right {a b : ℕ} (z : Bytes (a + b)) : Bytes b :=
  fun i => z ⟨a + i.val, by omega⟩

theorem split2Left_concat2 {a b : ℕ} (x : Bytes a) (y : Bytes b) :
    split2Left (concat2 x y) = x := by
  funext i
  simp [split2Left, concat2, i.isLt]

theorem split2Right_concat2 {a b : ℕ} (x : Bytes a) (y : Bytes b) :
    split2Right (concat2 x y) = y := by
  funext i
  simp [split2Right, concat2]

def concat3 {a b c : ℕ} (x : Bytes a) (y : Bytes b) (z : Bytes c) : Bytes (a + b + c) :=
  concat2 (concat2 x y) z

def split3A {a b c : ℕ} (w : Bytes (a + b + c)) : Bytes a :=
  split2Left (split2Left w)

def split3B {a b c : ℕ} (w : Bytes (a + b + c)) : Bytes b :=
  split2Right (split2Left w)

def split3C {a b c : ℕ} (w : Bytes (a + b + c)) : Bytes c :=
  split2Right w

theorem split3_concat3 {a b c : ℕ} (x : Bytes a) (y : Bytes b) (z : Bytes c) :
    split3A (concat3 x y z) = x ∧
    split3B (concat3 x y z) = y ∧
    split3C (concat3 x y z) = z := by
  refine ⟨?_, ?_, ?_⟩
  · unfold split3A concat3; rw [split2Left_concat2, split2Left_concat2]
  · unfold split3B concat3; rw [split2Left_concat2, split2Right_concat2]
  · unfold split3C concat3; rw [split2Right_concat2]

/-! ## 2. Exact `wallet/src/envelope_v2.rs` Primitives and Wire Format -/

/-- Exact SHA-256 compression block count (matches `Work.blocks` in `model4/Accounting.lean`). -/
def sha256Blocks (bytes : ℕ) : ℕ := (bytes + 8) / 64 + 1

/-- Exact RFC 8439 Poly1305 16-byte MAC block count (`ceil(aad/16) + ceil(pt/16) + 1`). -/
def poly1305Blocks (aadLen ptLen : ℕ) : ℕ :=
  (aadLen + 15) / 16 + (ptLen + 15) / 16 + 1

/-- Concrete cryptographic primitive suite matching `wallet/src/envelope_v2.rs`
and `crates/aspis-pq-notes/src/xwing.rs`. -/
structure EnvSuite where
  /-- X-Wing deterministic keygen from 32-byte seed (`xwing.rs`). -/
  xwingPk : Bytes 32 → Bytes 1216
  /-- X-Wing encapsulation `(pk, coins) ↦ (ss, ct)` (`envelope_v2.rs:251`). -/
  xwingEncap : Bytes 1216 → Bytes 64 → Bytes 32 × Bytes 1120
  /-- X-Wing decapsulation `(sk, ct) ↦ ss` (`envelope_v2.rs:389`). -/
  xwingDecap : Bytes 32 → Bytes 1120 → Bytes 32
  /-- X-Wing correctness: decapsulating an honest ciphertext recovers `ss`. -/
  xwingCorrect : ∀ sk coins,
    xwingDecap sk (xwingEncap (xwingPk sk) coins).2 = (xwingEncap (xwingPk sk) coins).1
  /-- SHA-256 (`sha2::Sha256`). -/
  sha256 : List Byte → Bytes 32
  /-- `HKDF-SHA256` recipient expansion (`envelope_v2.rs:256-261`):
      `HKDF-Extract(kdf_salt, ss)` then `HKDF-Expand(RECIPIENT_AEAD_INFO, 44)`. -/
  hkdfRec : Bytes 32 → Bytes 32 → Bytes 32 × Bytes 12
  /-- `HKDF-SHA256` change expansion (`envelope_v2.rs:297-306`):
      `HKDF-Extract(kdf_salt, change_key)` then `HKDF-Expand(CHANGE_VIEW_TAG_INFO, 1)`
      and `HKDF-Expand(CHANGE_AEAD_INFO, 44)`. -/
  hkdfChg : Bytes 32 → Bytes 32 → Byte × Bytes 32 × Bytes 12
  /-- `ChaCha20-Poly1305` authenticated encryption (`envelope_v2.rs:206-221`). -/
  aeadSeal : Bytes 32 → Bytes 12 → List Byte → Bytes 96 → Bytes 112
  /-- `ChaCha20-Poly1305` authenticated decryption (`envelope_v2.rs:223-240`). -/
  aeadOpen : Bytes 32 → Bytes 12 → List Byte → Bytes 112 → Option (Bytes 96)
  /-- AEAD correctness: opening a sealed ciphertext recovers the 96-byte plaintext. -/
  aeadCorrect : ∀ key nonce aad pt,
    aeadOpen key nonce aad (aeadSeal key nonce aad pt) = some pt

def recipientKdfSaltDomain : List Byte :=
  asciiBytes "aspis:pq-notes:v2:w24:recipient-kdf-salt"

def changeKdfSaltDomain : List Byte :=
  asciiBytes "aspis:pq-notes:v2:w24:change-kdf-salt"

/-- Fixed 16-byte `ASNE` v2 recipient envelope header (`envelope_v2.rs:263-271`,
NO view tag: bytes `14..16` are zero). -/
def recipientHeader : Bytes 16 :=
  fun i => match i.val with
    | 0 => 0x41 | 1 => 0x53 | 2 => 0x4e | 3 => 0x45 -- "ASNE"
    | 4 => 0x02                                       -- version = 2
    | 5 => 0x01                                       -- kind = recipient
    | 6 => 0x64 | 7 => 0x7a                           -- XWING_HPKE_KEM_ID = 0x647a
    | 8 => 0x00 | 9 => 0x01                           -- HKDF_SHA256_KDF_ID = 0x0001
    | 10 => 0x00 | 11 => 0x03                         -- CHACHA20_POLY1305_AEAD_ID = 0x0003
    | 12 => 0x00 | 13 => 0x70                         -- 112 B AEAD ciphertext+tag
    | _ => 0x00                                       -- reserved zero (no view tag)

/-- 16-byte `ASNE` v2 change/deposit envelope header (`envelope_v2.rs:308-317`,
1-byte `view_tag` at byte 15). -/
def changeHeader (viewTag : Byte) : Bytes 16 :=
  fun i => match i.val with
    | 0 => 0x41 | 1 => 0x53 | 2 => 0x4e | 3 => 0x45 -- "ASNE"
    | 4 => 0x02                                       -- version = 2
    | 5 => 0x02                                       -- kind = change
    | 6 => 0x00 | 7 => 0x00                           -- SYMMETRIC_KEM_ID_NONE
    | 8 => 0x00 | 9 => 0x01                           -- HKDF_SHA256_KDF_ID
    | 10 => 0x00 | 11 => 0x03                         -- CHACHA20_POLY1305_AEAD_ID
    | 12 => 0x00 | 13 => 0x70                         -- 112 B AEAD ciphertext+tag
    | 14 => 0x00
    | _ => viewTag

/-- `recipient_kdf_salt` (`envelope_v2.rs:184-193`): `40 + 152 + 1120 = 1,312` B. -/
def recipientKdfSalt (S : EnvSuite) (ctx : Bytes 152) (ct : Bytes 1120) : Bytes 32 :=
  S.sha256 (recipientKdfSaltDomain ++ bytesToList ctx ++ bytesToList ct)

/-- `change_kdf_salt` (`envelope_v2.rs:195-204`): `37 + 152 + 24 = 213` B. -/
def changeKdfSalt (S : EnvSuite) (ctx : Bytes 152) (salt24 : Bytes 24) : Bytes 32 :=
  S.sha256 (changeKdfSaltDomain ++ bytesToList ctx ++ bytesToList salt24)

/-- Recipient AEAD AAD (`envelope_v2.rs:273`): `16 + 1120 + 152 = 1,288` B. -/
def recipientAad (ctx : Bytes 152) (ct : Bytes 1120) : List Byte :=
  bytesToList recipientHeader ++ bytesToList ct ++ bytesToList ctx

/-- Change AEAD AAD (`envelope_v2.rs:319`): `16 + 24 + 152 = 192` B. -/
def changeAad (viewTag : Byte) (salt24 : Bytes 24) (ctx : Bytes 152) : List Byte :=
  bytesToList (changeHeader viewTag) ++ bytesToList salt24 ++ bytesToList ctx

theorem envelope_aad_lengths_and_blocks (ctx : Bytes 152) (ct : Bytes 1120)
    (vt : Byte) (s24 : Bytes 24) :
    (recipientAad ctx ct).length = 1288 ∧
    poly1305Blocks 1288 96 = 88 ∧
    (changeAad vt s24 ctx).length = 192 ∧
    poly1305Blocks 192 96 = 19 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · simp [recipientAad, bytesToList_length]
  · simp [changeAad, bytesToList_length]

/-- Pack `1,248`-byte recipient envelope (`envelope_v2.rs:277-281`). -/
def packRecipientEnv (ct : Bytes 1120) (aeadCt : Bytes 112) : Bytes 1248 :=
  concat3 (a := 16) (b := 1120) (c := 112) recipientHeader ct aeadCt

/-- Validate and unpack a `1,248`-byte recipient envelope (`envelope_v2.rs:330-346`). -/
def unpackRecipientEnv (env : Bytes 1248) : Option (Bytes 1120 × Bytes 112) :=
  let hdr := split3A (a := 16) (b := 1120) (c := 112) env
  if hdr = recipientHeader then
    some (split3B (a := 16) (b := 1120) (c := 112) env,
          split3C (a := 16) (b := 1120) (c := 112) env)
  else none

theorem unpack_pack_recipient (ct : Bytes 1120) (aeadCt : Bytes 112) :
    unpackRecipientEnv (packRecipientEnv ct aeadCt) = some (ct, aeadCt) := by
  unfold unpackRecipientEnv packRecipientEnv
  obtain ⟨hA, hB, hC⟩ := split3_concat3 (a := 16) (b := 1120) (c := 112) recipientHeader ct aeadCt
  simp [hA, hB, hC]

/-- Pack `152`-byte change/deposit envelope (`envelope_v2.rs:323-327`). -/
def packChangeEnv (viewTag : Byte) (salt24 : Bytes 24) (aeadCt : Bytes 112) : Bytes 152 :=
  concat3 (a := 16) (b := 24) (c := 112) (changeHeader viewTag) salt24 aeadCt

/-- Validate and unpack a `152`-byte change/deposit envelope (`envelope_v2.rs:348-364`). -/
def unpackChangeEnv (env : Bytes 152) : Option (Byte × Bytes 24 × Bytes 112) :=
  let hdr := split3A (a := 16) (b := 24) (c := 112) env
  let vt := hdr ⟨15, by decide⟩
  if hdr = changeHeader vt then
    some (vt, split3B (a := 16) (b := 24) (c := 112) env,
              split3C (a := 16) (b := 24) (c := 112) env)
  else none

theorem unpack_pack_change (vt : Byte) (s24 : Bytes 24) (aeadCt : Bytes 112) :
    unpackChangeEnv (packChangeEnv vt s24 aeadCt) = some (vt, s24, aeadCt) := by
  unfold unpackChangeEnv packChangeEnv
  obtain ⟨hA, hB, hC⟩ := split3_concat3 (a := 16) (b := 24) (c := 112) (changeHeader vt) s24 aeadCt
  have hvt : changeHeader vt 15 = vt := rfl
  simp [hA, hB, hC, hvt]

/-- Exact `encrypt_recipient_note_24` (`wallet/src/envelope_v2.rs:243-282`). -/
def encryptRecipientNote24 (S : EnvSuite) (pt : Bytes 96) (ctx : Bytes 152)
    (pk : Bytes 1216) (coins : Bytes 64) : Bytes 1248 :=
  let (ss, ct) := S.xwingEncap pk coins
  let salt := recipientKdfSalt S ctx ct
  let (key, nonce) := S.hkdfRec salt ss
  let aeadCt := S.aeadSeal key nonce (recipientAad ctx ct) pt
  packRecipientEnv ct aeadCt

/-- Exact `encrypt_change_note_24` (`wallet/src/envelope_v2.rs:285-328`). -/
def encryptChangeNote24 (S : EnvSuite) (pt : Bytes 96) (ctx : Bytes 152)
    (ck : Bytes 32) (salt24 : Bytes 24) : Bytes 152 :=
  let salt := changeKdfSalt S ctx salt24
  let (vt, key, nonce) := S.hkdfChg salt ck
  let aeadCt := S.aeadSeal key nonce (changeAad vt salt24 ctx) pt
  packChangeEnv vt salt24 aeadCt

/-- Exact recipient branch of `scan_note_24` (`wallet/src/envelope_v2.rs:380-409`). -/
def scanRecipientNote24 (S : EnvSuite) (sk : Bytes 32) (ctx : Bytes 152)
    (env : Bytes 1248) : Option (Bytes 96) :=
  match unpackRecipientEnv env with
  | none => none
  | some (ct, aeadCt) =>
    let ss := S.xwingDecap sk ct
    let salt := recipientKdfSalt S ctx ct
    let (key, nonce) := S.hkdfRec salt ss
    S.aeadOpen key nonce (recipientAad ctx ct) aeadCt

/-- Exact change branch of `scan_note_24` (`wallet/src/envelope_v2.rs:411-444`). -/
def scanChangeNote24 (S : EnvSuite) (ck : Bytes 32) (ctx : Bytes 152)
    (env : Bytes 152) : Option (Bytes 96) :=
  match unpackChangeEnv env with
  | none => none
  | some (vt, salt24, aeadCt) =>
    let salt := changeKdfSalt S ctx salt24
    let (expVt, key, nonce) := S.hkdfChg salt ck
    if expVt = vt then
      S.aeadOpen key nonce (changeAad vt salt24 ctx) aeadCt
    else none

theorem scan_encrypt_recipient_roundtrip (S : EnvSuite) (sk : Bytes 32)
    (pt : Bytes 96) (ctx : Bytes 152) (coins : Bytes 64) :
    scanRecipientNote24 S sk ctx (encryptRecipientNote24 S pt ctx (S.xwingPk sk) coins) =
      some pt := by
  unfold scanRecipientNote24 encryptRecipientNote24
  simp only [unpack_pack_recipient, S.xwingCorrect, S.aeadCorrect]

theorem scan_encrypt_change_roundtrip (S : EnvSuite) (ck : Bytes 32)
    (pt : Bytes 96) (ctx : Bytes 152) (salt24 : Bytes 24) :
    scanChangeNote24 S ck ctx (encryptChangeNote24 S pt ctx ck salt24) = some pt := by
  unfold scanChangeNote24 encryptChangeNote24
  simp only [unpack_pack_change, ↓reduceIte, S.aeadCorrect]

/-! ## 3. Concrete Syntactic Oracle Machine (`EnvProg`) and Fixed Work Meter -/

/-- Typed register store holding intermediate byte arrays and Boolean flags. -/
structure EnvStore where
  bytes : ℕ → Byte
  b12   : ℕ → Bytes 12
  b24   : ℕ → Bytes 24
  b32   : ℕ → Bytes 32
  b64   : ℕ → Bytes 64
  b96   : ℕ → Bytes 96
  b112  : ℕ → Bytes 112
  b152  : ℕ → Bytes 152
  b1120 : ℕ → Bytes 1120
  b1216 : ℕ → Bytes 1216
  b1248 : ℕ → Bytes 1248
  flag  : ℕ → Bool

def EnvStore.empty : EnvStore where
  bytes _ := 0
  b12 _ := zeroBytes 12
  b24 _ := zeroBytes 24
  b32 _ := zeroBytes 32
  b64 _ := zeroBytes 64
  b96 _ := zeroBytes 96
  b112 _ := zeroBytes 112
  b152 _ := zeroBytes 152
  b1120 _ := zeroBytes 1120
  b1216 _ := zeroBytes 1216
  b1248 _ := zeroBytes 1248
  flag _ := false

def updateAt {α : Type} (f : ℕ → α) (i : ℕ) (v : α) : ℕ → α :=
  fun j => if j = i then v else f j

theorem updateAt_self {α : Type} (f : ℕ → α) (i : ℕ) (v : α) :
    updateAt f i v i = v := by simp [updateAt]

theorem updateAt_ne {α : Type} (f : ℕ → α) {i j : ℕ} (h : j ≠ i) (v : α) :
    updateAt f i v j = f j := by simp [updateAt, h]

/-- Primitive operations evaluated via `suite : EnvSuite`, each charged its
exact offline primitive cost (including exact SHA-256 and HMAC-SHA256 block counts). -/
inductive PrimOp where
  | xwingPk (sk pk : ℕ)
  | xwingEncap (pk coins ss ct : ℕ)
  | xwingDecap (sk ct ss : ℕ)
  | recKdfSalt (ctx ct salt : ℕ)
  | chgKdfSalt (ctx s24 salt : ℕ)
  | hkdfRec (salt ss key nonce : ℕ)
  | hkdfChg (salt ck vtag key nonce : ℕ)
  | sealRec (key nonce ctx ct pt out : ℕ)
  | sealChg (key nonce vtag s24 ctx pt out : ℕ)
  | openRec (key nonce ctx ct aead ok pt : ℕ)
  | openChg (key nonce vtag s24 ctx aead ok pt : ℕ)
  | packRec (ct aead env : ℕ)
  | packChg (vtag s24 aead env : ℕ)
  | unpackRec (env ok ct aead : ℕ)
  | unpackChg (env ok vtag s24 aead : ℕ)

/-- Exact offline work charge for each primitive call:
* `recKdfSalt`: `sha256Blocks 1312 = 21` SHA-256 blocks
* `chgKdfSalt`: `sha256Blocks 213 = 4` SHA-256 blocks
* `hkdfRec`: `13` HMAC-SHA256 compression blocks (Extract `4` + `T(1)` `4` + `T(2)` `5`)
* `hkdfChg`: `17` HMAC-SHA256 compression blocks (Extract `4` + `view_tag` `4` + `T(1)` `4` + `T(2)` `5`)
* X-Wing, ChaCha20-Poly1305, and pack/unpack calls: `1` unit each. -/
def primCost : PrimOp → ℕ
  | .recKdfSalt _ _ _ => sha256Blocks 1312
  | .chgKdfSalt _ _ _ => sha256Blocks 213
  | .hkdfRec _ _ _ _ => 13
  | .hkdfChg _ _ _ _ _ => 17
  | _ => 1

def evalPrim (S : EnvSuite) (st : EnvStore) : PrimOp → EnvStore
  | .xwingPk sk pk =>
      { st with b1216 := updateAt st.b1216 pk (S.xwingPk (st.b32 sk)) }
  | .xwingEncap pk coins ss ct =>
      let res := S.xwingEncap (st.b1216 pk) (st.b64 coins)
      { st with b32 := updateAt st.b32 ss res.1, b1120 := updateAt st.b1120 ct res.2 }
  | .xwingDecap sk ct ss =>
      { st with b32 := updateAt st.b32 ss (S.xwingDecap (st.b32 sk) (st.b1120 ct)) }
  | .recKdfSalt ctx ct salt =>
      { st with b32 := updateAt st.b32 salt (recipientKdfSalt S (st.b152 ctx) (st.b1120 ct)) }
  | .chgKdfSalt ctx s24 salt =>
      { st with b32 := updateAt st.b32 salt (changeKdfSalt S (st.b152 ctx) (st.b24 s24)) }
  | .hkdfRec salt ss key nonce =>
      let res := S.hkdfRec (st.b32 salt) (st.b32 ss)
      { st with b32 := updateAt st.b32 key res.1, b12 := updateAt st.b12 nonce res.2 }
  | .hkdfChg salt ck vtag key nonce =>
      let res := S.hkdfChg (st.b32 salt) (st.b32 ck)
      { st with
        bytes := updateAt st.bytes vtag res.1
        b32 := updateAt st.b32 key res.2.1
        b12 := updateAt st.b12 nonce res.2.2 }
  | .sealRec key nonce ctx ct pt out =>
      let ctOut := S.aeadSeal (st.b32 key) (st.b12 nonce)
        (recipientAad (st.b152 ctx) (st.b1120 ct)) (st.b96 pt)
      { st with b112 := updateAt st.b112 out ctOut }
  | .sealChg key nonce vtag s24 ctx pt out =>
      let ctOut := S.aeadSeal (st.b32 key) (st.b12 nonce)
        (changeAad (st.bytes vtag) (st.b24 s24) (st.b152 ctx)) (st.b96 pt)
      { st with b112 := updateAt st.b112 out ctOut }
  | .openRec key nonce ctx ct aead ok pt =>
      match S.aeadOpen (st.b32 key) (st.b12 nonce)
              (recipientAad (st.b152 ctx) (st.b1120 ct)) (st.b112 aead) with
      | some p => { st with flag := updateAt st.flag ok true, b96 := updateAt st.b96 pt p }
      | none => { st with flag := updateAt st.flag ok false }
  | .openChg key nonce vtag s24 ctx aead ok pt =>
      match S.aeadOpen (st.b32 key) (st.b12 nonce)
              (changeAad (st.bytes vtag) (st.b24 s24) (st.b152 ctx)) (st.b112 aead) with
      | some p => { st with flag := updateAt st.flag ok true, b96 := updateAt st.b96 pt p }
      | none => { st with flag := updateAt st.flag ok false }
  | .packRec ct aead env =>
      { st with b1248 := updateAt st.b1248 env (packRecipientEnv (st.b1120 ct) (st.b112 aead)) }
  | .packChg vtag s24 aead env =>
      { st with b152 := updateAt st.b152 env (packChangeEnv (st.bytes vtag) (st.b24 s24) (st.b112 aead)) }
  | .unpackRec env ok ct aead =>
      match unpackRecipientEnv (st.b1248 env) with
      | some (c, a) =>
        { st with
          flag := updateAt st.flag ok true
          b1120 := updateAt st.b1120 ct c
          b112 := updateAt st.b112 aead a }
      | none => { st with flag := updateAt st.flag ok false }
  | .unpackChg env ok vtag s24 aead =>
      match unpackChangeEnv (st.b152 env) with
      | some (v, s, a) =>
        { st with
          flag := updateAt st.flag ok true
          bytes := updateAt st.bytes vtag v
          b24 := updateAt st.b24 s24 s
          b112 := updateAt st.b112 aead a }
      | none => { st with flag := updateAt st.flag ok false }

def PrimOp.mapReg (f : ℕ → ℕ) : PrimOp → PrimOp
  | .xwingPk a b => .xwingPk (f a) (f b)
  | .xwingEncap a b c d => .xwingEncap (f a) (f b) (f c) (f d)
  | .xwingDecap a b c => .xwingDecap (f a) (f b) (f c)
  | .recKdfSalt a b c => .recKdfSalt (f a) (f b) (f c)
  | .chgKdfSalt a b c => .chgKdfSalt (f a) (f b) (f c)
  | .hkdfRec a b c d => .hkdfRec (f a) (f b) (f c) (f d)
  | .hkdfChg a b c d e => .hkdfChg (f a) (f b) (f c) (f d) (f e)
  | .sealRec a b c d e g => .sealRec (f a) (f b) (f c) (f d) (f e) (f g)
  | .sealChg a b c d e g h => .sealChg (f a) (f b) (f c) (f d) (f e) (f g) (f h)
  | .openRec a b c d e g h => .openRec (f a) (f b) (f c) (f d) (f e) (f g) (f h)
  | .openChg a b c d e g h i => .openChg (f a) (f b) (f c) (f d) (f e) (f g) (f h) (f i)
  | .packRec a b c => .packRec (f a) (f b) (f c)
  | .packChg a b c d => .packChg (f a) (f b) (f c) (f d)
  | .unpackRec a b c d => .unpackRec (f a) (f b) (f c) (f d)
  | .unpackChg a b c d e => .unpackChg (f a) (f b) (f c) (f d) (f e)

theorem primCost_mapReg (f : ℕ → ℕ) (op : PrimOp) : primCost (op.mapReg f) = primCost op := by
  cases op <;> rfl

/-- Pure local byte/register operations with ZERO access to `EnvSuite`. -/
inductive LocalOp where
  | setFlag (dst : ℕ) (b : Bool)
  | setByte (dst : ℕ) (x : Byte)
  | setB12 (dst : ℕ) (x : Bytes 12)
  | setB24 (dst : ℕ) (x : Bytes 24)
  | setB32 (dst : ℕ) (x : Bytes 32)
  | setB96 (dst : ℕ) (x : Bytes 96)
  | setB112 (dst : ℕ) (x : Bytes 112)
  | setB152 (dst : ℕ) (x : Bytes 152)
  | setB1120 (dst : ℕ) (x : Bytes 1120)
  | copyByte (src dst : ℕ)
  | copyB12 (src dst : ℕ)
  | copyB24 (src dst : ℕ)
  | copyB32 (src dst : ℕ)
  | copyB112 (src dst : ℕ)
  | copyB152 (src dst : ℕ)
  | copyB1120 (src dst : ℕ)
  | copyB1248 (src dst : ℕ)
  | copyFlag (src dst : ℕ)
  | byteOp (fn : Byte → Byte → Byte) (a b dst : ℕ)
  | boolOp (fn : Bool → Bool → Bool) (a b dst : ℕ)
  | eqByte (a b dst : ℕ)
  | eqB12 (a b dst : ℕ)
  | eqB24 (a b dst : ℕ)
  | eqB32 (a b dst : ℕ)
  | eqB112 (a b dst : ℕ)
  | eqB152 (a b dst : ℕ)
  | eqB1120 (a b dst : ℕ)
  | eqB1248 (a b dst : ℕ)
  | readB32 (src : ℕ) (i : Fin 32) (dst : ℕ)
  | readB112 (src : ℕ) (i : Fin 112) (dst : ℕ)
  | readB152 (src : ℕ) (i : Fin 152) (dst : ℕ)
  | readB1120 (src : ℕ) (i : Fin 1120) (dst : ℕ)
  | readB1216 (src : ℕ) (i : Fin 1216) (dst : ℕ)
  | readB1248 (src : ℕ) (i : Fin 1248) (dst : ℕ)

def evalLocal (st : EnvStore) : LocalOp → EnvStore
  | .setFlag d v => { st with flag := updateAt st.flag d v }
  | .setByte d v => { st with bytes := updateAt st.bytes d v }
  | .setB12 d v => { st with b12 := updateAt st.b12 d v }
  | .setB24 d v => { st with b24 := updateAt st.b24 d v }
  | .setB32 d v => { st with b32 := updateAt st.b32 d v }
  | .setB96 d v => { st with b96 := updateAt st.b96 d v }
  | .setB112 d v => { st with b112 := updateAt st.b112 d v }
  | .setB152 d v => { st with b152 := updateAt st.b152 d v }
  | .setB1120 d v => { st with b1120 := updateAt st.b1120 d v }
  | .copyByte s d => { st with bytes := updateAt st.bytes d (st.bytes s) }
  | .copyB12 s d => { st with b12 := updateAt st.b12 d (st.b12 s) }
  | .copyB24 s d => { st with b24 := updateAt st.b24 d (st.b24 s) }
  | .copyB32 s d => { st with b32 := updateAt st.b32 d (st.b32 s) }
  | .copyB112 s d => { st with b112 := updateAt st.b112 d (st.b112 s) }
  | .copyB152 s d => { st with b152 := updateAt st.b152 d (st.b152 s) }
  | .copyB1120 s d => { st with b1120 := updateAt st.b1120 d (st.b1120 s) }
  | .copyB1248 s d => { st with b1248 := updateAt st.b1248 d (st.b1248 s) }
  | .copyFlag s d => { st with flag := updateAt st.flag d (st.flag s) }
  | .byteOp fn a b d => { st with bytes := updateAt st.bytes d (fn (st.bytes a) (st.bytes b)) }
  | .boolOp fn a b d => { st with flag := updateAt st.flag d (fn (st.flag a) (st.flag b)) }
  | .eqByte a b d => { st with flag := updateAt st.flag d (decide (st.bytes a = st.bytes b)) }
  | .eqB12 a b d => { st with flag := updateAt st.flag d (decide (st.b12 a = st.b12 b)) }
  | .eqB24 a b d => { st with flag := updateAt st.flag d (decide (st.b24 a = st.b24 b)) }
  | .eqB32 a b d => { st with flag := updateAt st.flag d (decide (st.b32 a = st.b32 b)) }
  | .eqB112 a b d => { st with flag := updateAt st.flag d (decide (st.b112 a = st.b112 b)) }
  | .eqB152 a b d => { st with flag := updateAt st.flag d (decide (st.b152 a = st.b152 b)) }
  | .eqB1120 a b d => { st with flag := updateAt st.flag d (decide (st.b1120 a = st.b1120 b)) }
  | .eqB1248 a b d => { st with flag := updateAt st.flag d (decide (st.b1248 a = st.b1248 b)) }
  | .readB32 s i d => { st with bytes := updateAt st.bytes d (st.b32 s i) }
  | .readB112 s i d => { st with bytes := updateAt st.bytes d (st.b112 s i) }
  | .readB152 s i d => { st with bytes := updateAt st.bytes d (st.b152 s i) }
  | .readB1120 s i d => { st with bytes := updateAt st.bytes d (st.b1120 s i) }
  | .readB1216 s i d => { st with bytes := updateAt st.bytes d (st.b1216 s i) }
  | .readB1248 s i d => { st with bytes := updateAt st.bytes d (st.b1248 s i) }

def LocalOp.mapReg (f : ℕ → ℕ) : LocalOp → LocalOp
  | .setFlag d v => .setFlag (f d) v
  | .setByte d v => .setByte (f d) v
  | .setB12 d v => .setB12 (f d) v
  | .setB24 d v => .setB24 (f d) v
  | .setB32 d v => .setB32 (f d) v
  | .setB96 d v => .setB96 (f d) v
  | .setB112 d v => .setB112 (f d) v
  | .setB152 d v => .setB152 (f d) v
  | .setB1120 d v => .setB1120 (f d) v
  | .copyByte s d => .copyByte (f s) (f d)
  | .copyB12 s d => .copyB12 (f s) (f d)
  | .copyB24 s d => .copyB24 (f s) (f d)
  | .copyB32 s d => .copyB32 (f s) (f d)
  | .copyB112 s d => .copyB112 (f s) (f d)
  | .copyB152 s d => .copyB152 (f s) (f d)
  | .copyB1120 s d => .copyB1120 (f s) (f d)
  | .copyB1248 s d => .copyB1248 (f s) (f d)
  | .copyFlag s d => .copyFlag (f s) (f d)
  | .byteOp fn a b d => .byteOp fn (f a) (f b) (f d)
  | .boolOp fn a b d => .boolOp fn (f a) (f b) (f d)
  | .eqByte a b d => .eqByte (f a) (f b) (f d)
  | .eqB12 a b d => .eqB12 (f a) (f b) (f d)
  | .eqB24 a b d => .eqB24 (f a) (f b) (f d)
  | .eqB32 a b d => .eqB32 (f a) (f b) (f d)
  | .eqB112 a b d => .eqB112 (f a) (f b) (f d)
  | .eqB152 a b d => .eqB152 (f a) (f b) (f d)
  | .eqB1120 a b d => .eqB1120 (f a) (f b) (f d)
  | .eqB1248 a b d => .eqB1248 (f a) (f b) (f d)
  | .readB32 s i d => .readB32 (f s) i (f d)
  | .readB112 s i d => .readB112 (f s) i (f d)
  | .readB152 s i d => .readB152 (f s) i (f d)
  | .readB1120 s i d => .readB1120 (f s) i (f d)
  | .readB1216 s i d => .readB1216 (f s) i (f d)
  | .readB1248 s i d => .readB1248 (f s) i (f d)

/-- Fresh uniform randomness draws. -/
inductive RandOp where
  | randByte (dst : ℕ)
  | randB12 (dst : ℕ)
  | randB24 (dst : ℕ)
  | randB32 (dst : ℕ)
  | randB64 (dst : ℕ)
  | randB112 (dst : ℕ)

def evalRand (st : EnvStore) : RandOp → PMF EnvStore
  | .randByte d => (uniformPMF Byte).map fun v => { st with bytes := updateAt st.bytes d v }
  | .randB12 d => (uniformPMF (Bytes 12)).map fun v => { st with b12 := updateAt st.b12 d v }
  | .randB24 d => (uniformPMF (Bytes 24)).map fun v => { st with b24 := updateAt st.b24 d v }
  | .randB32 d => (uniformPMF (Bytes 32)).map fun v => { st with b32 := updateAt st.b32 d v }
  | .randB64 d => (uniformPMF (Bytes 64)).map fun v => { st with b64 := updateAt st.b64 d v }
  | .randB112 d => (uniformPMF (Bytes 112)).map fun v => { st with b112 := updateAt st.b112 d v }

def RandOp.mapReg (f : ℕ → ℕ) : RandOp → RandOp
  | .randByte d => .randByte (f d)
  | .randB12 d => .randB12 (f d)
  | .randB24 d => .randB24 (f d)
  | .randB32 d => .randB32 (f d)
  | .randB64 d => .randB64 (f d)
  | .randB112 d => .randB112 (f d)

/-- Concrete finite syntactic oracle-machine program parameterised by the game's
online oracle command type `OnCmd`. -/
inductive EnvProg (OnCmd : Type) where
  | retConst (b : Bool)
  | retFlag (idx : ℕ)
  | localOp (op : LocalOp) (next : EnvProg OnCmd)
  | randOp (op : RandOp) (next : EnvProg OnCmd)
  | primOp (op : PrimOp) (next : EnvProg OnCmd)
  | branch (flagIdx : ℕ) (tBranch fBranch : EnvProg OnCmd)
  | online (cmd : OnCmd) (next : EnvProg OnCmd)

/-- Concrete syntactic offline work meter (worst-case local steps + exact
primitive costs along any execution path). -/
def EnvProg.work {OnCmd : Type} : EnvProg OnCmd → ℕ
  | .retConst _ => 0
  | .retFlag _ => 1
  | .localOp _ next => 1 + next.work
  | .randOp _ next => 1 + next.work
  | .primOp op next => primCost op + next.work
  | .branch _ t f => 1 + max t.work f.work
  | .online _ next => 1 + next.work

/-- Concrete syntactic online oracle query meter (`q_D`). -/
def EnvProg.onlineQueries {OnCmd : Type} : EnvProg OnCmd → ℕ
  | .retConst _ => 0
  | .retFlag _ => 0
  | .localOp _ next => next.onlineQueries
  | .randOp _ next => next.onlineQueries
  | .primOp _ next => next.onlineQueries
  | .branch _ t f => max t.onlineQueries f.onlineQueries
  | .online _ next => 1 + next.onlineQueries

/-- Concrete semantics of an `EnvProg` against primitive suite `S`, online
oracle interpreter `onEval`, and initial register store `st`. -/
def EnvProg.eval {OnCmd : Type} (S : EnvSuite) (onEval : OnCmd → EnvStore → EnvStore) :
    EnvProg OnCmd → EnvStore → PMF Bool
  | .retConst b, _ => PMF.pure b
  | .retFlag idx, st => PMF.pure (st.flag idx)
  | .localOp op next, st => next.eval S onEval (evalLocal st op)
  | .randOp op next, st => (evalRand st op).bind (next.eval S onEval)
  | .primOp op next, st => next.eval S onEval (evalPrim S st op)
  | .branch idx t f, st => if st.flag idx then t.eval S onEval st else f.eval S onEval st
  | .online cmd next, st => next.eval S onEval (onEval cmd st)

/-- Every `0`-work program is a constant bit `retConst b` and has advantage `0`
on any pair of distributions. -/
theorem eval_zero_work {OnCmd : Type} (S : EnvSuite) (onEval : OnCmd → EnvStore → EnvStore)
    (p : EnvProg OnCmd) (hw : p.work = 0) :
    ∃ b, ∀ st, p.eval S onEval st = PMF.pure b := by
  cases p with
  | retConst b => exact ⟨b, fun _ => rfl⟩
  | retFlag _ => simp [EnvProg.work] at hw
  | localOp _ _ => simp [EnvProg.work] at hw
  | randOp _ _ => simp [EnvProg.work] at hw
  | primOp op _ =>
    cases op <;> simp [EnvProg.work, primCost, sha256Blocks] at hw
  | branch _ _ _ => simp [EnvProg.work] at hw
  | online _ _ => simp [EnvProg.work] at hw

/-! ## 4. Register-Lifting and Compositional Online-Oracle Compilation -/

/-- Agreement of two stores on the image of a register map `f : ℕ → ℕ`
(specifically `f r = 2 * r` so adversary registers occupy even indices and
reduction scratch/key registers occupy odd indices). -/
def StoreAgreesOn (f : ℕ → ℕ) (st₁ st₂ : EnvStore) : Prop :=
  (∀ r, st₂.bytes (f r) = st₁.bytes r) ∧
  (∀ r, st₂.b12 (f r) = st₁.b12 r) ∧
  (∀ r, st₂.b24 (f r) = st₁.b24 r) ∧
  (∀ r, st₂.b32 (f r) = st₁.b32 r) ∧
  (∀ r, st₂.b64 (f r) = st₁.b64 r) ∧
  (∀ r, st₂.b96 (f r) = st₁.b96 r) ∧
  (∀ r, st₂.b112 (f r) = st₁.b112 r) ∧
  (∀ r, st₂.b152 (f r) = st₁.b152 r) ∧
  (∀ r, st₂.b1120 (f r) = st₁.b1120 r) ∧
  (∀ r, st₂.b1216 (f r) = st₁.b1216 r) ∧
  (∀ r, st₂.b1248 (f r) = st₁.b1248 r) ∧
  (∀ r, st₂.flag (f r) = st₁.flag r)

/-- Predicate stating that two stores agree on every register outside the image
of `f` (e.g., all odd registers when `f r = 2 * r`). -/
def StorePreservesOff (f : ℕ → ℕ) (st₁ st₂ : EnvStore) : Prop :=
  (∀ r, (∀ k, r ≠ f k) → st₂.bytes r = st₁.bytes r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b12 r = st₁.b12 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b24 r = st₁.b24 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b32 r = st₁.b32 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b64 r = st₁.b64 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b96 r = st₁.b96 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b112 r = st₁.b112 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b152 r = st₁.b152 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b1120 r = st₁.b1120 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b1216 r = st₁.b1216 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.b1248 r = st₁.b1248 r) ∧
  (∀ r, (∀ k, r ≠ f k) → st₂.flag r = st₁.flag r)

private theorem updateAt_agrees {α : Type} {f : ℕ → ℕ} (hinj : Function.Injective f)
    {g₁ g₂ : ℕ → α} (hg : ∀ r, g₂ (f r) = g₁ r) (d : ℕ) (v : α) :
    ∀ r, updateAt g₂ (f d) v (f r) = updateAt g₁ d v r := by
  intro r
  unfold updateAt
  by_cases h : r = d
  · subst h; simp
  · have hne : f r ≠ f d := fun eq => h (hinj eq)
    simp [h, hne, hg r]

private theorem updateAt_preservesOff {α : Type} {f : ℕ → ℕ}
    (g : ℕ → α) (d : ℕ) (v : α) :
    (∀ r, (∀ k, r ≠ f k) → updateAt g (f d) v r = g r) = True :=
  propext ⟨fun _ => trivial, fun _ _ hr => updateAt_ne g (hr d) v⟩

theorem evalLocal_mapReg {f : ℕ → ℕ} (hinj : Function.Injective f)
    {st₁ st₂ : EnvStore} (hag : StoreAgreesOn f st₁ st₂) (op : LocalOp) :
    StoreAgreesOn f (evalLocal st₁ op) (evalLocal st₂ (op.mapReg f)) ∧
    StorePreservesOff f st₂ (evalLocal st₂ (op.mapReg f)) := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  cases op <;>
    simp only [LocalOp.mapReg, evalLocal, StoreAgreesOn, StorePreservesOff,
      updateAt_agrees hinj, updateAt_preservesOff,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, implies_true, and_self]

theorem evalPrim_mapReg (S : EnvSuite) {f : ℕ → ℕ} (hinj : Function.Injective f)
    {st₁ st₂ : EnvStore} (hag : StoreAgreesOn f st₁ st₂) (op : PrimOp) :
    StoreAgreesOn f (evalPrim S st₁ op) (evalPrim S st₂ (op.mapReg f)) ∧
    StorePreservesOff f st₂ (evalPrim S st₂ (op.mapReg f)) := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  cases op <;>
    simp only [PrimOp.mapReg, evalPrim, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  all_goals
    try (split)
    all_goals
      simp only [StoreAgreesOn, StorePreservesOff,
        updateAt_agrees hinj, updateAt_preservesOff,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, implies_true, and_self]

/-- Compile an `EnvProg OnCmd₁` into an `EnvProg OnCmd₂` by lifting all
adversary registers through `f` (e.g. `r ↦ 2 * r`) and replacing every online
command `cmd` with a concrete translator `tr cmd`. -/
def compileProg {OnCmd₁ OnCmd₂ : Type} (f : ℕ → ℕ)
    (tr : OnCmd₁ → EnvProg OnCmd₂ → EnvProg OnCmd₂) :
    EnvProg OnCmd₁ → EnvProg OnCmd₂
  | .retConst b => .retConst b
  | .retFlag i => .retFlag (f i)
  | .localOp op next => .localOp (op.mapReg f) (compileProg f tr next)
  | .randOp op next => .randOp (op.mapReg f) (compileProg f tr next)
  | .primOp op next => .primOp (op.mapReg f) (compileProg f tr next)
  | .branch i t e => .branch (f i) (compileProg f tr t) (compileProg f tr e)
  | .online cmd next => tr cmd (compileProg f tr next)

/-- Exact work bound for `compileProg`: if translating each online command adds
at most `C_work` offline steps and at most `C_on` online queries, then the
compiled reduction pays at most `p.work + C_work * p.onlineQueries` offline
work and at most `C_on * p.onlineQueries` online queries. -/
theorem compileProg_cost {OnCmd₁ OnCmd₂ : Type} (f : ℕ → ℕ)
    (tr : OnCmd₁ → EnvProg OnCmd₂ → EnvProg OnCmd₂) (C_work C_on : ℕ)
    (hw : ∀ cmd next, (tr cmd next).work ≤ C_work + next.work)
    (hq : ∀ cmd next, (tr cmd next).onlineQueries ≤ C_on + next.onlineQueries)
    (p : EnvProg OnCmd₁) :
    (compileProg f tr p).work ≤ p.work + C_work * p.onlineQueries ∧
    (compileProg f tr p).onlineQueries ≤ C_on * p.onlineQueries := by
  induction p with
  | retConst b => simp [compileProg, EnvProg.work, EnvProg.onlineQueries]
  | retFlag i => simp [compileProg, EnvProg.work, EnvProg.onlineQueries]
  | localOp op next ih =>
    simp only [compileProg, EnvProg.work, EnvProg.onlineQueries]
    omega
  | randOp op next ih =>
    simp only [compileProg, EnvProg.work, EnvProg.onlineQueries]
    omega
  | primOp op next ih =>
    simp only [compileProg, EnvProg.work, EnvProg.onlineQueries, primCost_mapReg]
    omega
  | branch i t e iht ihe =>
    simp only [compileProg, EnvProg.work, EnvProg.onlineQueries]
    constructor
    · have h1 : (compileProg f tr t).work ≤ max t.work e.work + C_work * max t.onlineQueries e.onlineQueries := by
        have hm := Nat.mul_le_mul_left C_work (le_max_left t.onlineQueries e.onlineQueries)
        omega
      have h2 : (compileProg f tr e).work ≤ max t.work e.work + C_work * max t.onlineQueries e.onlineQueries := by
        have hm := Nat.mul_le_mul_left C_work (le_max_right t.onlineQueries e.onlineQueries)
        omega
      omega
    · have h1 : (compileProg f tr t).onlineQueries ≤ C_on * max t.onlineQueries e.onlineQueries :=
        ihe.2 |> fun _ => iht.2.trans (Nat.mul_le_mul_left C_on (le_max_left _ _))
      have h2 : (compileProg f tr e).onlineQueries ≤ C_on * max t.onlineQueries e.onlineQueries :=
        ihe.2.trans (Nat.mul_le_mul_left C_on (le_max_right _ _))
      exact max_le h1 h2
  | online cmd next ih =>
    simp only [compileProg, EnvProg.work, EnvProg.onlineQueries]
    have htw := hw cmd (compileProg f tr next)
    have htq := hq cmd (compileProg f tr next)
    constructor
    · calc (tr cmd (compileProg f tr next)).work
          ≤ C_work + (compileProg f tr next).work := htw
        _ ≤ C_work + (next.work + C_work * next.onlineQueries) := by omega
        _ ≤ 1 + next.work + C_work * (1 + next.onlineQueries) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
    · calc (tr cmd (compileProg f tr next)).onlineQueries
          ≤ C_on + (compileProg f tr next).onlineQueries := htq
        _ ≤ C_on + C_on * next.onlineQueries := by omega
        _ = C_on * (1 + next.onlineQueries) := by rw [Nat.mul_add, Nat.mul_one]

/-- Compositional simulation theorem for `compileProg`: if `Inv` is an
invariant on the reduction's off-image registers preserved by every off-image-
preserving update, and `tr cmd next` simulates `onEval₁ cmd` while preserving
`Inv`, then `compileProg f tr p` produces the EXACT same output PMF as `p`. -/
theorem eval_compileProg {OnCmd₁ OnCmd₂ : Type} (S : EnvSuite)
    (f : ℕ → ℕ) (hinj : Function.Injective f)
    (onEval₁ : OnCmd₁ → EnvStore → EnvStore)
    (onEval₂ : OnCmd₂ → EnvStore → EnvStore)
    (tr : OnCmd₁ → EnvProg OnCmd₂ → EnvProg OnCmd₂)
    (Inv : EnvStore → Prop)
    (hInv_pres : ∀ st st', Inv st → StorePreservesOff f st st' → Inv st')
    (htr : ∀ cmd next st₁ st₂ (next_res : PMF Bool), StoreAgreesOn f st₁ st₂ → Inv st₂ →
      (∀ st₂', StoreAgreesOn f (onEval₁ cmd st₁) st₂' → Inv st₂' →
        next.eval S onEval₂ st₂' = next_res) →
      (tr cmd next).eval S onEval₂ st₂ = next_res)
    (p : EnvProg OnCmd₁) :
    ∀ st₁ st₂, StoreAgreesOn f st₁ st₂ → Inv st₂ →
      (compileProg f tr p).eval S onEval₂ st₂ = p.eval S onEval₁ st₁ := by
  induction p with
  | retConst b =>
    intro _ _ _ _; rfl
  | retFlag i =>
    intro st₁ st₂ hag _
    simp [compileProg, EnvProg.eval, hag.2.2.2.2.2.2.2.2.2.2.2 i]
  | localOp op next ih =>
    intro st₁ st₂ hag hinv
    obtain ⟨hag', hpres⟩ := evalLocal_mapReg hinj hag op
    exact ih _ _ hag' (hInv_pres _ _ hinv hpres)
  | randOp op next ih =>
    intro st₁ st₂ hag hinv
    rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    cases op <;>
      simp only [compileProg, RandOp.mapReg, EnvProg.eval, evalRand, PMF.bind_map, Function.comp_def]
    all_goals
      congr 1; funext v
      refine ih _ _ ?_ (hInv_pres _ _ hinv ?_)
      · simp only [StoreAgreesOn, updateAt_agrees hinj,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, implies_true, and_self]
      · simp only [StorePreservesOff, updateAt_preservesOff, implies_true, and_self]
  | primOp op next ih =>
    intro st₁ st₂ hag hinv
    obtain ⟨hag', hpres⟩ := evalPrim_mapReg S hinj hag op
    exact ih _ _ hag' (hInv_pres _ _ hinv hpres)
  | branch i t e iht ihe =>
    intro st₁ st₂ hag hinv
    simp only [compileProg, EnvProg.eval, hag.2.2.2.2.2.2.2.2.2.2.2 i]
    split_ifs
    · exact iht st₁ st₂ hag hinv
    · exact ihe st₁ st₂ hag hinv
  | online cmd next ih =>
    intro st₁ st₂ hag hinv
    exact htr cmd (compileProg f tr next) st₁ st₂ (next.eval S onEval₁ (onEval₁ cmd st₁)) hag hinv
      (fun st₂' hag' hinv' => ih (onEval₁ cmd st₁) st₂' hag' hinv')

/-! ## 5. Concrete Finite Membership-Test Programs (for Pigeonhole Refutations) -/

/-- Build a finite `EnvProg` that tests whether `(st.b32 reg1, st.b32 reg2)`
belongs to a finite list of candidate pairs `xs : List (Bytes 32 × Bytes 32)`. -/
def progMemPairB32 {OnCmd : Type} (reg1 reg2 tmp1 tmp2 f1 f2 : ℕ) :
    List (Bytes 32 × Bytes 32) → EnvProg OnCmd
  | [] => .retConst false
  | (a, b) :: rest =>
      .localOp (.setB32 tmp1 a) <|
      .localOp (.setB32 tmp2 b) <|
      .localOp (.eqB32 reg1 tmp1 f1) <|
      .branch f1
        (.localOp (.eqB32 reg2 tmp2 f2) <|
         .branch f2 (.retConst true) (progMemPairB32 reg1 reg2 tmp1 tmp2 f1 f2 rest))
        (progMemPairB32 reg1 reg2 tmp1 tmp2 f1 f2 rest)

theorem eval_progMemPairB32 {OnCmd : Type} (S : EnvSuite)
    (onEval : OnCmd → EnvStore → EnvStore)
    (reg1 reg2 tmp1 tmp2 f1 f2 : ℕ)
    (h1 : tmp1 ≠ reg1) (h2 : tmp1 ≠ reg2) (h3 : tmp2 ≠ reg1) (h4 : tmp2 ≠ reg2)
    (h5 : tmp1 ≠ tmp2)
    (xs : List (Bytes 32 × Bytes 32)) (st : EnvStore) :
    (progMemPairB32 reg1 reg2 tmp1 tmp2 f1 f2 xs).eval S onEval st =
      PMF.pure (decide ((st.b32 reg1, st.b32 reg2) ∈ xs)) := by
  induction xs generalizing st with
  | nil => simp [progMemPairB32, EnvProg.eval]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [progMemPairB32, EnvProg.eval, evalLocal, updateAt_self,
      updateAt_ne _ h1.symm, updateAt_ne _ h2.symm, updateAt_ne _ h3.symm,
      updateAt_ne _ h4.symm, updateAt_ne _ h5, List.mem_cons, Prod.mk.injEq]
    by_cases ha : st.b32 reg1 = a
    · simp only [ha, decide_true, ↓reduceIte, true_and]
      by_cases hb : st.b32 reg2 = b
      · simp [hb]
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
        have hih := ih { st with
          b32 := updateAt (updateAt st.b32 tmp1 a) tmp2 b
          flag := updateAt (updateAt st.flag f1 true) f2 false }
        simpa [updateAt_ne _ h1.symm, updateAt_ne _ h2.symm,
          updateAt_ne _ h3.symm, updateAt_ne _ h4.symm, ha] using hih
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      have hih := ih { st with
        b32 := updateAt (updateAt st.b32 tmp1 a) tmp2 b
        flag := updateAt st.flag f1 false }
      simpa [updateAt_ne _ h1.symm, updateAt_ne _ h2.symm,
        updateAt_ne _ h3.symm, updateAt_ne _ h4.symm] using hih

/-- Build a finite `EnvProg` that tests whether `(st.bytes rV, st.b32 rK, st.b12 rN)`
belongs to a finite list of HKDF change outputs. -/
def progMemChgOut {OnCmd : Type} (rV rK rN tV tK tN f1 f2 f3 : ℕ) :
    List (Byte × Bytes 32 × Bytes 12) → EnvProg OnCmd
  | [] => .retConst false
  | (v, k, n) :: rest =>
      .localOp (.setByte tV v) <|
      .localOp (.setB32 tK k) <|
      .localOp (.setB12 tN n) <|
      .localOp (.eqByte rV tV f1) <|
      .branch f1
        (.localOp (.eqB32 rK tK f2) <|
         .branch f2
           (.localOp (.eqB12 rN tN f3) <|
            .branch f3 (.retConst true) (progMemChgOut rV rK rN tV tK tN f1 f2 f3 rest))
           (progMemChgOut rV rK rN tV tK tN f1 f2 f3 rest))
        (progMemChgOut rV rK rN tV tK tN f1 f2 f3 rest)

theorem eval_progMemChgOut {OnCmd : Type} (S : EnvSuite)
    (onEval : OnCmd → EnvStore → EnvStore)
    (rV rK rN tV tK tN f1 f2 f3 : ℕ)
    (hV : tV ≠ rV) (hK : tK ≠ rK) (hN : tN ≠ rN)
    (xs : List (Byte × Bytes 32 × Bytes 12)) (st : EnvStore) :
    (progMemChgOut rV rK rN tV tK tN f1 f2 f3 xs).eval S onEval st =
      PMF.pure (decide ((st.bytes rV, st.b32 rK, st.b12 rN) ∈ xs)) := by
  induction xs generalizing st with
  | nil => simp [progMemChgOut, EnvProg.eval]
  | cons p rest ih =>
    rcases p with ⟨v, k, n⟩
    simp only [progMemChgOut, EnvProg.eval, evalLocal, updateAt_self,
      updateAt_ne _ hV.symm, updateAt_ne _ hK.symm, updateAt_ne _ hN.symm,
      List.mem_cons, Prod.mk.injEq]
    by_cases hv : st.bytes rV = v
    · simp only [hv, decide_true, ↓reduceIte, true_and]
      by_cases hk : st.b32 rK = k
      · simp only [hk, decide_true, ↓reduceIte, true_and]
        by_cases hn : st.b12 rN = n
        · simp [hn]
        · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
          have hih := ih { st with
            bytes := updateAt st.bytes tV v
            b32 := updateAt st.b32 tK k
            b12 := updateAt st.b12 tN n
            flag := updateAt (updateAt (updateAt st.flag f1 true) f2 true) f3 false }
          simpa [updateAt_ne _ hV.symm, updateAt_ne _ hK.symm, updateAt_ne _ hN.symm, hv, hk] using hih
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
        have hih := ih { st with
          bytes := updateAt st.bytes tV v
          b32 := updateAt st.b32 tK k
          b12 := updateAt st.b12 tN n
          flag := updateAt (updateAt st.flag f1 true) f2 false }
        simpa [updateAt_ne _ hV.symm, updateAt_ne _ hK.symm, updateAt_ne _ hN.symm, hv] using hih
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      have hih := ih { st with
        bytes := updateAt st.bytes tV v
        b32 := updateAt st.b32 tK k
        b12 := updateAt st.b12 tN n
        flag := updateAt st.flag f1 false }
      simpa [updateAt_ne _ hV.symm, updateAt_ne _ hK.symm, updateAt_ne _ hN.symm] using hih

/-- Build a finite `EnvProg` that tests whether `st.b112 reg` belongs to a finite
list of `Bytes 112` values (used for AEAD pigeonhole refutation). -/
def progMemB112 {OnCmd : Type} (reg tmp f : ℕ) : List (Bytes 112) → EnvProg OnCmd
  | [] => .retConst false
  | a :: rest =>
      .localOp (.setB112 tmp a) <|
      .localOp (.eqB112 reg tmp f) <|
      .branch f (.retConst true) (progMemB112 reg tmp f rest)

theorem eval_progMemB112 {OnCmd : Type} (S : EnvSuite)
    (onEval : OnCmd → EnvStore → EnvStore)
    (reg tmp f : ℕ) (hne : tmp ≠ reg) (xs : List (Bytes 112)) (st : EnvStore) :
    (progMemB112 reg tmp f xs).eval S onEval st =
      PMF.pure (decide (st.b112 reg ∈ xs)) := by
  induction xs generalizing st with
  | nil => simp [progMemB112, EnvProg.eval]
  | cons a rest ih =>
    simp only [progMemB112, EnvProg.eval, evalLocal, updateAt_self,
      updateAt_ne _ hne.symm, List.mem_cons]
    by_cases ha : st.b112 reg = a
    · simp [ha]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
      have hih := ih { st with b112 := updateAt st.b112 tmp a, flag := updateAt st.flag f false }
      simpa [updateAt_ne _ hne.symm] using hih

/-- Build a finite `EnvProg` that tests whether `st.b1120 reg` belongs to a finite
list of `Bytes 1120` ciphertexts (used for X-Wing IK-CCA refutation). -/
def progMemB1120 {OnCmd : Type} (reg tmp f : ℕ) : List (Bytes 1120) → EnvProg OnCmd
  | [] => .retConst false
  | a :: rest =>
      .localOp (.setB1120 tmp a) <|
      .localOp (.eqB1120 reg tmp f) <|
      .branch f (.retConst true) (progMemB1120 reg tmp f rest)

theorem eval_progMemB1120 {OnCmd : Type} (S : EnvSuite)
    (onEval : OnCmd → EnvStore → EnvStore)
    (reg tmp f : ℕ) (hne : tmp ≠ reg) (xs : List (Bytes 1120)) (st : EnvStore) :
    (progMemB1120 reg tmp f xs).eval S onEval st =
      PMF.pure (decide (st.b1120 reg ∈ xs)) := by
  induction xs generalizing st with
  | nil => simp [progMemB1120, EnvProg.eval]
  | cons a rest ih =>
    simp only [progMemB1120, EnvProg.eval, evalLocal, updateAt_self,
      updateAt_ne _ hne.symm, List.mem_cons]
    by_cases ha : st.b1120 reg = a
    · simp [ha]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
      have hih := ih { st with b1120 := updateAt st.b1120 tmp a, flag := updateAt st.flag f false }
      simpa [updateAt_ne _ hne.symm] using hih

#print axioms card_bytes_pow2
#print axioms envelope_aad_lengths_and_blocks
#print axioms unpack_pack_recipient
#print axioms unpack_pack_change
#print axioms scan_encrypt_recipient_roundtrip
#print axioms scan_encrypt_change_roundtrip
#print axioms eval_zero_work
#print axioms compileProg_cost
#print axioms eval_compileProg
end V2Model.Env
