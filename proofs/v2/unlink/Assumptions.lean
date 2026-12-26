import model.Bounds
import unlink.Envelope

/-!
# Concrete Multi-User Games and Named Standard Assumptions for V2 Envelopes

Replaces the abstract uninterpreted-meter schemas of `UNLINK2` (which held
tautologically under `probe_assumptions_tautology_meter`) with four concrete
real/ideal cryptographic games bound directly to `EnvSuite` and the exact
`wallet/src/envelope_v2.rs` wire formats, metered by the fixed syntactic
oracle-machine cost `(EnvProg.work, EnvProg.onlineQueries)`:

1. `XWingMultiINDCCA S` — multi-user IND-CCA of X-Wing (`X25519` + `ML-KEM-768`,
   `draft-connolly-cfrg-xwing-kem-11`, `crates/aspis-pq-notes/src/xwing.rs`).
   Barbosa et al. (IACR CiC 2024, ePrint 2024/039, Theorems 1–2) reduce X-Wing
   IND-CCA to component KEM IND-CCA in the `SHA3-256` ROM; the linearised
   `n_e * (t + q_D) / 2^180` term is a NIST Category 3 concrete-hardness
   estimate on `ML-KEM-768`.
2. `XWingMultiIKCCA S` — multi-user key-privacy / anonymity (IK-CCA / ANO-CCA)
   of X-Wing, required when `hideRecipients = true`. Grubbs, Maram, and
   Paterson (EUROCRYPT 2022, ePrint 2021/708) and Xagawa (ASIACRYPT 2022,
   ePrint 2021/1323) analyse pre-FIPS 203 Kyber anonymity (carried over to
   FIPS 203 `ML-KEM-768` under Module-LWE, with `X25519` `ct_X` unconditionally
   recipient-independent).
3. `HkdfSha256MultiPRF S` — multi-user PRF / dual-PRF security of `HKDF-SHA256`
   as used in `wallet/src/envelope_v2.rs:256-261, 297-306`. Because
   `encrypt_change_note_24` computes `HKDF-Extract(salt = kdf_salt, ikm =
   change_key)` with a public, varying `kdf_salt` and a fixed secret
   `change_key`, security relies on dual-PRF security of `HMAC-SHA256`
   (Bellare, CRYPTO 2006; Bellare and Lysyanskaya, CRYPTO 2015) alongside
   Krawczyk (CRYPTO 2010, RFC 5869).
4. `ChaCha20Poly1305MultiAEAD S` — multi-user IND$-CPA + INT-CTXT of single-use
   `ChaCha20-Poly1305` over `96`-byte `ASPN` plaintexts and at most `L_blocks =
   88` Poly1305 16-byte blocks (`1,288` B recipient AAD; `192` B change AAD;
   RFC 8439; Procter, ePrint 2014/613; Degabriele et al., CRYPTO 2021,
   ePrint 2021/1007).

Also proves:
* `pigeonhole_image_distinguisher` and genuine unbounded-work refutations of
  all four assumptions using concrete finite `EnvProg` brute-force programs;
* `nonDegenerateSuite` witnessing `XWingKeyDependent`;
* `envelopeBounds_96` certifying exact enclosures at `n = d = u = n_rec = q_D
  = 2^20`, `n_e = 2^21`, `u_hkdf = 2^21`, `Q = 2^96`, for any `t ≤ 2^96 + 2^44`.
-/

noncomputable section
namespace V2Model

open V2.ZK V2.Campaign V2.Redirect2 V2.Cost2.Security V2Model.Env
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Explicit Concrete Security Bounds -/

/-- Explicit classical bound for `XWingMultiINDCCA`:
`n_e * (t + q_D) / 2^180 + (t + n_e + q_D) / 2^256`. -/
def xwingIndCcaBound (_u n_e t q_D : ℕ) : ℝ :=
  ((n_e : ℝ) * ((t + q_D : ℕ) : ℝ)) / (2 : ℝ) ^ 180 +
  (((t + n_e + q_D : ℕ) : ℝ)) / (2 : ℝ) ^ 256

/-- Explicit classical bound for `XWingMultiIKCCA`:
`n_e * (t + q_D) / 2^180 + (t + n_e + q_D) / 2^256`. -/
def xwingIkCcaBound (_u n_e t q_D : ℕ) : ℝ :=
  ((n_e : ℝ) * ((t + q_D : ℕ) : ℝ)) / (2 : ℝ) ^ 180 +
  (((t + n_e + q_D : ℕ) : ℝ)) / (2 : ℝ) ^ 256

/-- Explicit classical bound for `HkdfSha256MultiPRF`:
`u * t / 2^256 + C(n_e, 2) / 2^192 + C(t + n_e, 2) / 2^256`,
where `u` is the total number of independent 256-bit HKDF keys (change keys
plus uniform recipient shared secrets). -/
def hkdfMultiPrfBound (u n_e t : ℕ) : ℝ :=
  ((u : ℝ) * (t : ℝ)) / (2 : ℝ) ^ 256 +
  ((n_e.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 192 +
  (((t + n_e).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 256

/-- Explicit classical bound for `ChaCha20Poly1305MultiAEAD`:
`n_e * t / 2^256 + 8 * 88 * q_D / 2^106`,
with `L_blocks = 88` (`81` AAD + `6` plaintext + `1` length blocks for a
`1,248`-byte recipient envelope; `19` blocks for a `152`-byte change envelope). -/
def chachaPolyMultiAeadBound (n_e t q_D : ℕ) : ℝ :=
  ((n_e : ℝ) * (t : ℝ)) / (2 : ℝ) ^ 256 +
  (8 * 88 * (q_D : ℝ)) / (2 : ℝ) ^ 106

theorem xwingIndCcaBound_nonneg (u n_e t q_D : ℕ) : 0 ≤ xwingIndCcaBound u n_e t q_D := by
  unfold xwingIndCcaBound; positivity

theorem xwingIkCcaBound_nonneg (u n_e t q_D : ℕ) : 0 ≤ xwingIkCcaBound u n_e t q_D := by
  unfold xwingIkCcaBound; positivity

theorem hkdfMultiPrfBound_nonneg (u n_e t : ℕ) : 0 ≤ hkdfMultiPrfBound u n_e t := by
  unfold hkdfMultiPrfBound; positivity

theorem chachaPolyMultiAeadBound_nonneg (n_e t q_D : ℕ) : 0 ≤ chachaPolyMultiAeadBound n_e t q_D := by
  unfold chachaPolyMultiAeadBound; positivity

/-! ## 2. Concrete Real/Ideal Games Bound to `EnvSuite` and `envelope_v2.rs` -/

/-! ### 2.1 Multi-User X-Wing IND-CCA and IK-CCA Games -/

/-- Online decapsulation command for multi-user X-Wing CCA games: queries user
`user`'s decapsulation oracle on `st.b1120 ctReg`, writing success into
`st.flag okReg` and shared secret into `st.b32 ssReg`. -/
inductive DecapCmd (u : ℕ) where
  | decap (user : Fin u) (ctReg okReg ssReg : ℕ)

/-- Concrete multi-user CCA decapsulation oracle: rejects any challenge pair
`(who j, ct j)` with `ok = false` and decapsulates all other ciphertexts via
`S.xwingDecap (sk user)`. -/
def decapOracle (S : EnvSuite) {u n_rec : ℕ} (who : Fin n_rec → Fin u)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) :
    DecapCmd u → EnvStore → EnvStore
  | .decap user ctReg okReg ssReg, st =>
      let qCt := st.b1120 ctReg
      if ∃ j : Fin n_rec, who j = user ∧ ct j = qCt then
        { st with flag := updateAt st.flag okReg false }
      else
        { st with
          flag := updateAt st.flag okReg true
          b32 := updateAt st.b32 ssReg (S.xwingDecap (sk user) qCt) }

/-- Initial store for `XWingIndCcaGame`: places `pk i` in even slot `b1216 (2*i)`,
`ct j` in odd slot `b1120 (2*j + 1)`, and `ss j` in odd slot `b32 (2*j + 1)`. -/
def indCcaInitStore {u n_rec : ℕ} (pk : Fin u → Bytes 1216)
    (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32) : EnvStore :=
  { EnvStore.empty with
    b1216 := fun r => if h : r % 2 = 0 ∧ r / 2 < u then pk ⟨r / 2, h.2⟩ else zeroBytes 1216
    b1120 := fun r => if h : r % 2 = 1 ∧ r / 2 < n_rec then ct ⟨r / 2, h.2⟩ else zeroBytes 1120
    b32 := fun r => if h : r % 2 = 1 ∧ r / 2 < n_rec then ss ⟨r / 2, h.2⟩ else zeroBytes 32 }

/-- Concrete real multi-user X-Wing IND-CCA experiment. -/
def xwingIndCcaReal (S : EnvSuite) (u n_rec : ℕ) (who : Fin n_rec → Fin u)
    (prog : EnvProg (DecapCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
    let pk := fun i => S.xwingPk (sk i)
    let res := fun j => S.xwingEncap (pk (who j)) (coins j)
    let ss := fun j => (res j).1
    let ct := fun j => (res j).2
    prog.eval S (decapOracle S who sk ct) (indCcaInitStore pk ct ss)

/-- Concrete ideal multi-user X-Wing IND-CCA experiment (shared secrets replaced
by independent uniform 32-byte keys). -/
def xwingIndCcaIdeal (S : EnvSuite) (u n_rec : ℕ) (who : Fin n_rec → Fin u)
    (prog : EnvProg (DecapCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ssRand =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := fun j => (S.xwingEncap (pk (who j)) (coins j)).2
    prog.eval S (decapOracle S who sk ct) (indCcaInitStore pk ct ssRand)

/-- Initial store for `XWingIkCcaGame`: places `pk i` in `b1216 (2*i)` and
`ct j` in `b1120 (2*j + 1)`. -/
def ikCcaInitStore {u n_rec : ℕ} (pk : Fin u → Bytes 1216)
    (ct : Fin n_rec → Bytes 1120) : EnvStore :=
  { EnvStore.empty with
    b1216 := fun r => if h : r % 2 = 0 ∧ r / 2 < u then pk ⟨r / 2, h.2⟩ else zeroBytes 1216
    b1120 := fun r => if h : r % 2 = 1 ∧ r / 2 < n_rec then ct ⟨r / 2, h.2⟩ else zeroBytes 1120 }

/-- Concrete real multi-user X-Wing IK-CCA experiment (`ct j` encapsulated to
recipient `pk (who j)`). -/
def xwingIkCcaReal (S : EnvSuite) (u n_rec : ℕ) (who : Fin n_rec → Fin u)
    (prog : EnvProg (DecapCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := fun j => (S.xwingEncap (pk (who j)) (coins j)).2
    prog.eval S (decapOracle S who sk ct) (ikCcaInitStore pk ct)

/-- Concrete ideal multi-user X-Wing IK-CCA experiment (`ct j` encapsulated to
one fresh recipient-independent key `pkAnon = S.xwingPk skAnon`). -/
def xwingIkCcaIdeal (S : EnvSuite) (u n_rec : ℕ) (who : Fin n_rec → Fin u)
    (prog : EnvProg (DecapCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Bytes 32)).bind fun skAnon =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := fun j => (S.xwingEncap (S.xwingPk skAnon) (coins j)).2
    prog.eval S (decapOracle S who sk ct) (ikCcaInitStore pk ct)

/-! ### 2.2 Multi-User `HKDF-SHA256` PRF / Dual-PRF Game -/

/-- Online PRF oracle commands for non-challenge recipient/change KDF lookups
during `scan_note_24`. -/
inductive HkdfCmd (u n_rec : ℕ) where
  | recKdf (slot : Fin n_rec) (saltReg keyReg nonceReg : ℕ)
  | chgKdf (user : Fin u) (saltReg vtagReg keyReg nonceReg : ℕ)

/-- Real `HKDF-SHA256` oracle (`S.hkdfRec` and `S.hkdfChg`). -/
def hkdfRealOracle (S : EnvSuite) {u n_rec : ℕ}
    (ss : Fin n_rec → Bytes 32) (ck : Fin u → Bytes 32) :
    HkdfCmd u n_rec → EnvStore → EnvStore
  | .recKdf j sR kR nR, st =>
      let res := S.hkdfRec (st.b32 sR) (ss j)
      { st with b32 := updateAt st.b32 kR res.1, b12 := updateAt st.b12 nR res.2 }
  | .chgKdf i sR vR kR nR, st =>
      let res := S.hkdfChg (st.b32 sR) (ck i)
      { st with
        bytes := updateAt st.bytes vR res.1
        b32 := updateAt st.b32 kR res.2.1
        b12 := updateAt st.b12 nR res.2.2 }

/-- Ideal multi-user RoR-PRF oracle: returns the independent uniform challenge
outputs on challenge salts and answers non-challenge salts using `S.hkdfRec`
and `S.hkdfChg` on `(ss, ck)` (standard multi-challenge RoR-PRF with
non-challenge PRF oracle). -/
def hkdfIdealOracle (S : EnvSuite) {u n_rec n_chg : ℕ}
    (ss : Fin n_rec → Bytes 32) (ck : Fin u → Bytes 32)
    (recSalt : Fin n_rec → Bytes 32)
    (recKm : Fin n_rec → Bytes 32 × Bytes 12)
    (chgOwner : Fin n_chg → Fin u)
    (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) :
    HkdfCmd u n_rec → EnvStore → EnvStore
  | .recKdf j sR kR nR, st =>
      let q := st.b32 sR
      let res := if q = recSalt j then recKm j else S.hkdfRec q (ss j)
      { st with b32 := updateAt st.b32 kR res.1, b12 := updateAt st.b12 nR res.2 }
  | .chgKdf i sR vR kR nR, st =>
      let q := st.b32 sR
      let res := match (List.finRange n_chg).find? (fun j => decide (chgOwner j = i ∧ chgSalt j = q)) with
        | some j => chgOut j
        | none => S.hkdfChg q (ck i)
      { st with
        bytes := updateAt st.bytes vR res.1
        b32 := updateAt st.b32 kR res.2.1
        b12 := updateAt st.b12 nR res.2.2 }

/-- Initial store for `HkdfPrfGame` (all challenge material in odd slots):
* Recipient `j : Fin n_rec`: key in `b32 (2*j + 1)`, nonce in `b12 (2*j + 1)`.
* Change `j : Fin n_chg`: `salt24` in `b24 (2*j + 1)`, `view_tag` in
  `bytes (2*j + 1)`, key in `b32 (2*(n_rec + j) + 1)`, nonce in
  `b12 (2*(n_rec + j) + 1)`. -/
def hkdfInitStore {n_rec n_chg : ℕ}
    (recKm : Fin n_rec → Bytes 32 × Bytes 12)
    (salt24 : Fin n_chg → Bytes 24)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) : EnvStore :=
  { EnvStore.empty with
    bytes := fun r => if h : r % 2 = 1 ∧ r / 2 < n_chg then (chgOut ⟨r / 2, h.2⟩).1 else 0
    b24 := fun r => if h : r % 2 = 1 ∧ r / 2 < n_chg then salt24 ⟨r / 2, h.2⟩ else zeroBytes 24
    b32 := fun r =>
      if h1 : r % 2 = 1 ∧ r / 2 < n_rec then (recKm ⟨r / 2, h1.2⟩).1
      else if h2 : r % 2 = 1 ∧ r / 2 - n_rec < n_chg then (chgOut ⟨r / 2 - n_rec, h2.2⟩).2.1
      else zeroBytes 32
    b12 := fun r =>
      if h1 : r % 2 = 1 ∧ r / 2 < n_rec then (recKm ⟨r / 2, h1.2⟩).2
      else if h2 : r % 2 = 1 ∧ r / 2 - n_rec < n_chg then (chgOut ⟨r / 2 - n_rec, h2.2⟩).2.2
      else zeroBytes 12 }

/-- Concrete real multi-user `HKDF-SHA256` PRF experiment. -/
def hkdfPrfReal (S : EnvSuite) (u n_rec n_chg : ℕ)
    (recSalt : Fin n_rec → Bytes 32)
    (chgOwner : Fin n_chg → Fin u) (chgCtx : Fin n_chg → Bytes 152)
    (prog : EnvProg (HkdfCmd u n_rec)) : PMF Bool :=
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
    let recKm := fun j => S.hkdfRec (recSalt j) (ss j)
    let chgOut := fun j => S.hkdfChg (changeKdfSalt S (chgCtx j) (salt24 j)) (ck (chgOwner j))
    prog.eval S (hkdfRealOracle S ss ck) (hkdfInitStore recKm salt24 chgOut)

/-- Concrete ideal multi-user `HKDF-SHA256` RoR-PRF experiment (all challenge
`(key, nonce)` and `(view_tag, key, nonce)` outputs replaced by independent
uniform bytes, with non-challenge queries answered by the underlying PRF). -/
def hkdfPrfIdeal (S : EnvSuite) (u n_rec n_chg : ℕ)
    (recSalt : Fin n_rec → Bytes 32)
    (chgOwner : Fin n_chg → Fin u) (chgCtx : Fin n_chg → Bytes 152)
    (prog : EnvProg (HkdfCmd u n_rec)) : PMF Bool :=
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
  (uniformPMF (Fin n_rec → Bytes 32 × Bytes 12)).bind fun recKm =>
  (uniformPMF (Fin n_chg → Env.Byte × Bytes 32 × Bytes 12)).bind fun chgOut =>
    let chgSalt := fun j => changeKdfSalt S (chgCtx j) (salt24 j)
    prog.eval S (hkdfIdealOracle S ss ck recSalt recKm chgOwner chgSalt chgOut)
      (hkdfInitStore recKm salt24 chgOut)

/-! ### 2.3 Multi-User Single-Use `ChaCha20-Poly1305` IND$-CPA + INT-CTXT Game -/

/-- Online AEAD decryption/forgery verification command for single-use
recipient and change envelope keys (`L_blocks <= 88`). -/
inductive AeadOpenCmd (n_rec n_chg : ℕ) where
  | openRec (slot : Fin n_rec) (ctxReg aeadReg okReg ptReg : ℕ)
  | openChg (slot : Fin n_chg) (vtReg s24Reg ctxReg aeadReg okReg ptReg : ℕ)

/-- Real multi-user single-use AEAD decryption oracle (rejects the exact
challenge `(ctx, ciphertext)` with `ok = false` and calls `S.aeadOpen` on any
tampered ciphertext or context; AAD length is always `1,288` B for recipient
and `192` B for change, so `L_blocks ≤ 88` holds identically). -/
def aeadRealOracle (S : EnvSuite) {n_rec n_chg : ℕ}
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (recKey : Fin n_rec → Bytes 32) (recNonce : Fin n_rec → Bytes 12)
    (recChal : Fin n_rec → Bytes 112)
    (chgVt : Fin n_chg → Env.Byte) (chgS24 : Fin n_chg → Bytes 24)
    (chgCtx : Fin n_chg → Bytes 152)
    (chgKey : Fin n_chg → Bytes 32) (chgNonce : Fin n_chg → Bytes 12)
    (chgChal : Fin n_chg → Bytes 112) :
    AeadOpenCmd n_rec n_chg → EnvStore → EnvStore
  | .openRec j ctxReg aeadReg okReg ptReg, st =>
      let qCtx := st.b152 ctxReg
      let q := st.b112 aeadReg
      if qCtx = recCtx j ∧ q = recChal j then
        { st with flag := updateAt st.flag okReg false }
      else
        match S.aeadOpen (recKey j) (recNonce j) (recipientAad qCtx (recCt j)) q with
        | some pt => { st with flag := updateAt st.flag okReg true, b96 := updateAt st.b96 ptReg pt }
        | none => { st with flag := updateAt st.flag okReg false }
  | .openChg j vtReg s24Reg ctxReg aeadReg okReg ptReg, st =>
      let qVt := st.bytes vtReg
      let qS24 := st.b24 s24Reg
      let qCtx := st.b152 ctxReg
      let q := st.b112 aeadReg
      if qVt = chgVt j ∧ qS24 = chgS24 j ∧ qCtx = chgCtx j ∧ q = chgChal j then
        { st with flag := updateAt st.flag okReg false }
      else
        match S.aeadOpen (chgKey j) (chgNonce j) (changeAad qVt qS24 qCtx) q with
        | some pt => { st with flag := updateAt st.flag okReg true, b96 := updateAt st.b96 ptReg pt }
        | none => { st with flag := updateAt st.flag okReg false }

/-- Ideal INT-CTXT decryption oracle: rejects every tampered ciphertext. -/
def aeadIdealOracle {n_rec n_chg : ℕ} :
    AeadOpenCmd n_rec n_chg → EnvStore → EnvStore
  | .openRec _ _ _ okReg _, st => { st with flag := updateAt st.flag okReg false }
  | .openChg _ _ _ _ _ okReg _, st => { st with flag := updateAt st.flag okReg false }

/-- Initial store for `ChaChaPolyAeadGame` (all challenge 112-byte ciphertexts
in odd `b112` slots: `2*j + 1` for recipient, `2*(n_rec + j) + 1` for change). -/
def aeadInitStore {n_rec n_chg : ℕ}
    (recAead : Fin n_rec → Bytes 112) (chgAead : Fin n_chg → Bytes 112) : EnvStore :=
  { EnvStore.empty with
    b112 := fun r =>
      if h1 : r % 2 = 1 ∧ r / 2 < n_rec then recAead ⟨r / 2, h1.2⟩
      else if h2 : r % 2 = 1 ∧ r / 2 - n_rec < n_chg then chgAead ⟨r / 2 - n_rec, h2.2⟩
      else zeroBytes 112 }

/-- Concrete real multi-user `ChaCha20-Poly1305` IND$-CPA + INT-CTXT game. -/
def aeadGameReal (S : EnvSuite) (n_rec n_chg : ℕ)
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (recPt : Fin n_rec → Bytes 96)
    (chgVt : Fin n_chg → Env.Byte) (chgS24 : Fin n_chg → Bytes 24)
    (chgCtx : Fin n_chg → Bytes 152) (chgPt : Fin n_chg → Bytes 96)
    (prog : EnvProg (AeadOpenCmd n_rec n_chg)) : PMF Bool :=
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun recKey =>
  (uniformPMF (Fin n_rec → Bytes 12)).bind fun recNonce =>
  (uniformPMF (Fin n_chg → Bytes 32)).bind fun chgKey =>
  (uniformPMF (Fin n_chg → Bytes 12)).bind fun chgNonce =>
    let recAead := fun j =>
      S.aeadSeal (recKey j) (recNonce j) (recipientAad (recCtx j) (recCt j)) (recPt j)
    let chgAead := fun j =>
      S.aeadSeal (chgKey j) (chgNonce j) (changeAad (chgVt j) (chgS24 j) (chgCtx j)) (chgPt j)
    prog.eval S
      (aeadRealOracle S recCtx recCt recKey recNonce recAead
        chgVt chgS24 chgCtx chgKey chgNonce chgAead)
      (aeadInitStore recAead chgAead)

/-- Concrete ideal multi-user `ChaCha20-Poly1305` game (uniform 112-byte
ciphertexts+tags and always-rejecting forgery oracle). -/
def aeadGameIdeal (S : EnvSuite) (n_rec n_chg : ℕ)
    (prog : EnvProg (AeadOpenCmd n_rec n_chg)) : PMF Bool :=
  (uniformPMF (Fin n_rec → Bytes 112)).bind fun recAead =>
  (uniformPMF (Fin n_chg → Bytes 112)).bind fun chgAead =>
    prog.eval S aeadIdealOracle (aeadInitStore recAead chgAead)

/-! ## 3. Four Named Standard Cryptographic Assumptions (Fixed Syntactic Meter) -/

/-- Named standard assumption: multi-user IND-CCA security of X-Wing
(`draft-connolly-cfrg-xwing-kem-11`) against concrete metered `EnvProg`
adversaries. No uninterpreted meter parameter exists. -/
def XWingMultiINDCCA (S : EnvSuite) : Prop :=
  ∀ (u n_rec : ℕ) (who : Fin n_rec → Fin u) (prog : EnvProg (DecapCmd u)) (t q_D : ℕ),
    prog.work ≤ t → prog.onlineQueries ≤ q_D →
    |yes (xwingIndCcaReal S u n_rec who prog) -
     yes (xwingIndCcaIdeal S u n_rec who prog)| ≤
      xwingIndCcaBound u n_rec t q_D

/-- Named standard assumption: multi-user key-privacy / anonymity (IK-CCA) of
X-Wing against concrete metered `EnvProg` adversaries. -/
def XWingMultiIKCCA (S : EnvSuite) : Prop :=
  ∀ (u n_rec : ℕ) (who : Fin n_rec → Fin u) (prog : EnvProg (DecapCmd u)) (t q_D : ℕ),
    prog.work ≤ t → prog.onlineQueries ≤ q_D →
    |yes (xwingIkCcaReal S u n_rec who prog) -
     yes (xwingIkCcaIdeal S u n_rec who prog)| ≤
      xwingIkCcaBound u n_rec t q_D

/-- Named standard assumption: multi-user PRF / dual-PRF security of
`HKDF-SHA256` (including `HMAC-SHA256` dual-PRF for `change_key` under public
varying `kdf_salt`) against concrete metered `EnvProg` adversaries. -/
def HkdfSha256MultiPRF (S : EnvSuite) : Prop :=
  ∀ (u n_rec n_chg : ℕ) (recSalt : Fin n_rec → Bytes 32)
    (chgOwner : Fin n_chg → Fin u) (chgCtx : Fin n_chg → Bytes 152)
    (prog : EnvProg (HkdfCmd u n_rec)) (t : ℕ),
    prog.work ≤ t →
    |yes (hkdfPrfReal S u n_rec n_chg recSalt chgOwner chgCtx prog) -
     yes (hkdfPrfIdeal S u n_rec n_chg recSalt chgOwner chgCtx prog)| ≤
      hkdfMultiPrfBound (u + n_rec) (n_rec + n_chg) t

/-- Named standard assumption: multi-user single-use IND$-CPA + INT-CTXT
security of `ChaCha20-Poly1305` (`L_blocks ≤ 88`) against concrete metered
`EnvProg` adversaries. -/
def ChaCha20Poly1305MultiAEAD (S : EnvSuite) : Prop :=
  ∀ (n_rec n_chg : ℕ)
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (recPt : Fin n_rec → Bytes 96)
    (chgVt : Fin n_chg → Env.Byte) (chgS24 : Fin n_chg → Bytes 24)
    (chgCtx : Fin n_chg → Bytes 152) (chgPt : Fin n_chg → Bytes 96)
    (prog : EnvProg (AeadOpenCmd n_rec n_chg)) (t q_D : ℕ),
    prog.work ≤ t → prog.onlineQueries ≤ q_D →
    |yes (aeadGameReal S n_rec n_chg recCtx recCt recPt chgVt chgS24 chgCtx chgPt prog) -
     yes (aeadGameIdeal S n_rec n_chg prog)| ≤
      chachaPolyMultiAeadBound (n_rec + n_chg) t q_D

/-- Bundle of all four concrete, metered envelope cryptographic assumptions for
primitive suite `S : EnvSuite`. -/
structure EnvelopeCryptoAssumptions (S : EnvSuite) : Prop where
  xwingIndCca : XWingMultiINDCCA S
  xwingIkCca : XWingMultiIKCCA S
  hkdfPrf : HkdfSha256MultiPRF S
  chachaPolyAead : ChaCha20Poly1305MultiAEAD S

/-- Extended `CryptoAssumptions` combining `model/Hypotheses.lean` Poseidon2-24
assumptions with the concrete metered envelope assumptions for `S : EnvSuite`. -/
structure UnlinkCryptoAssumptions {h m k n Q : ℕ}
    (spec : FaerieSaltSpec) (S : EnvSuite)
    (ownerMeter : Meter h m k (Tape n Q))
    (nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair) : Prop
    extends CryptoAssumptions spec ownerMeter nfMeter saltMeter,
            EnvelopeCryptoAssumptions S

/-! ## 4. Genuine Pigeonhole Refutations Against Unbounded `EnvProg` -/

/-- Generic image-membership distinguisher for any map `f : K → Y` with
`Fintype.card K < Fintype.card Y`: an unbounded distinguisher separates the
pushforward of uniform `K` from uniform `Y` by at least `1 - |K| / |Y|`. -/
theorem pigeonhole_image_distinguisher {K Y : Type} [Fintype K] [Fintype Y]
    [Nonempty K] [Nonempty Y] (f : K → Y) :
    let real : PMF Y := (uniformPMF K).map f
    let ideal : PMF Y := uniformPMF Y
    let A : Y → PMF Bool := fun y => PMF.pure (@decide (∃ x : K, f x = y) (Classical.propDecidable _))
    1 - (Fintype.card K : ℝ) / (Fintype.card Y : ℝ) ≤
      |yes (real.bind A) - yes (ideal.bind A)| := by
  intro real ideal A
  have hreal : yes (real.bind A) = 1 := by
    have hbind : real.bind A = PMF.pure true := by
      dsimp only [real]
      rw [PMF.bind_map]
      ext b
      rw [PMF.bind_apply, PMF.pure_apply]
      simp only [uniformPMF_apply, Function.comp_def, A, PMF.pure_apply]
      trans (∑' _ : K, (Fintype.card K : ENNReal)⁻¹ * if b = true then 1 else 0)
      · congr 1; funext x
        have hex : ∃ x' : K, f x' = f x := ⟨x, rfl⟩
        rw [@decide_eq_true _ (Classical.propDecidable _) hex]
        split_ifs <;> rfl
      · rw [ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_ne : (Fintype.card K : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _), one_mul]
        split_ifs <;> rfl
    simp [hbind, yes]
  have hideal : yes (ideal.bind A) ≤ (Fintype.card K : ℝ) / (Fintype.card Y : ℝ) := by
    let S : Finset Y := Finset.univ.image f
    have hcardS : S.card ≤ Fintype.card K :=
      (Finset.card_image_le).trans_eq Finset.card_univ
    have hval : yes (ideal.bind A) = (S.card : ℝ) / (Fintype.card Y : ℝ) := by
      unfold yes
      have hsum : (ideal.bind A) true = (S.card : ENNReal) * (Fintype.card Y : ENNReal)⁻¹ := by
        rw [PMF.bind_apply, tsum_fintype]
        simp only [ideal, uniformPMF_apply, A, PMF.pure_apply]
        trans (∑ y ∈ (Finset.univ : Finset Y), if y ∈ S then (Fintype.card Y : ENNReal)⁻¹ else 0)
        · refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ S
          · have hex : ∃ x : K, f x = y := by simpa [S] using hy
            simp [hy, hex]
          · have hnex : ¬ ∃ x : K, f x = y := by simpa [S] using hy
            simp [hy, hnex]
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
            add_zero, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hval]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcardS) (Nat.cast_nonneg _)
  rw [hreal]
  have hdiff : 1 - (Fintype.card K : ℝ) / (Fintype.card Y : ℝ) ≤ 1 - yes (ideal.bind A) := by
    linarith
  exact hdiff.trans (le_abs_self _)

private theorem uniform_image_yes_le {K Y : Type} [Fintype K] [Fintype Y]
    [Nonempty K] [Nonempty Y] (f : K → Y) :
    yes ((uniformPMF Y).bind fun y => PMF.pure (@decide (∃ x : K, f x = y) (Classical.propDecidable _))) ≤
      (Fintype.card K : ℝ) / (Fintype.card Y : ℝ) := by
  have hp := pigeonhole_image_distinguisher f
  dsimp only at hp
  have hreal : yes (((uniformPMF K).map f).bind fun y =>
      PMF.pure (@decide (∃ x : K, f x = y) (Classical.propDecidable _))) = 1 := by
    have hbind : ((uniformPMF K).map f).bind
        (fun y => PMF.pure (@decide (∃ x : K, f x = y) (Classical.propDecidable _))) =
        PMF.pure true := by
      rw [PMF.bind_map]
      ext b
      rw [PMF.bind_apply, PMF.pure_apply]
      simp only [uniformPMF_apply, Function.comp_def, PMF.pure_apply]
      trans (∑' _ : K, (Fintype.card K : ENNReal)⁻¹ * if b = true then 1 else 0)
      · congr 1; funext x
        have hex : ∃ x' : K, f x' = f x := ⟨x, rfl⟩
        rw [@decide_eq_true _ (Classical.propDecidable _) hex]
        split_ifs <;> rfl
      · rw [ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_ne : (Fintype.card K : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _), one_mul]
        split_ifs <;> rfl
    simp [hbind, yes]
  have hle1 : yes ((uniformPMF Y).bind fun y =>
      PMF.pure (@decide (∃ x : K, f x = y) (Classical.propDecidable _))) ≤ 1 := by
    unfold yes
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  rw [hreal, abs_of_nonneg (by linarith)] at hp
  linarith

private theorem yes_bind_pure_true {α : Type} (μ : PMF α) :
    yes (μ.bind fun _ => PMF.pure true) = 1 := by
  simp [PMF.bind_const, yes]

private theorem yes_bind_le_of_pointwise {α : Type} [Fintype α]
    (μ : PMF α) (f : α → PMF Bool) (c : ℝ) (h : ∀ a, yes (f a) ≤ c) :
    yes (μ.bind f) ≤ c := by
  unfold yes at h ⊢
  have h1 : (μ.bind f) true = ∑ a : α, μ a * f a true := by
    rw [PMF.bind_apply, tsum_fintype]
  rw [h1, ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (f a) true))]
  calc ∑ a : α, (μ a * f a true).toReal
      = ∑ a : α, (μ a).toReal * (f a true).toReal := by
        refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    _ ≤ ∑ a : α, (μ a).toReal * c := by
        refine Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (μ a).toReal) * c := by rw [Finset.sum_mul]
    _ = 1 * c := by
        congr 1
        rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
        have hsum : ∑ a : α, μ a = 1 := by simpa [tsum_fintype] using μ.tsum_coe
        rw [hsum, ENNReal.toReal_one]
    _ = c := one_mul c

/-- Concrete finite `EnvProg` brute-forcing X-Wing IND-CCA (`u = 1, n_rec = 2`)
by iterating `S.xwingDecap sk'` over all `sk' : Bytes 32` and testing both
challenge shared secrets `(st.b32 1, st.b32 3)`. -/
def progXWingIndCcaAttack : List (Bytes 32) → EnvProg (DecapCmd 1)
  | [] => .retConst false
  | sk' :: rest =>
      .localOp (.setB32 10 sk') <|
      .primOp (.xwingDecap 10 1 12) <|
      .localOp (.eqB32 1 12 0) <|
      .branch 0
        (.primOp (.xwingDecap 10 3 14) <|
         .localOp (.eqB32 3 14 1) <|
         .branch 1 (.retConst true) (progXWingIndCcaAttack rest))
        (progXWingIndCcaAttack rest)

private theorem eval_progXWingIndCcaAttack (S : EnvSuite)
    (onEval : DecapCmd 1 → EnvStore → EnvStore)
    (xs : List (Bytes 32)) (st : EnvStore) :
    (progXWingIndCcaAttack xs).eval S onEval st =
      PMF.pure (decide (∃ sk' ∈ xs,
        st.b32 1 = S.xwingDecap sk' (st.b1120 1) ∧
        st.b32 3 = S.xwingDecap sk' (st.b1120 3))) := by
  induction xs generalizing st with
  | nil => simp [progXWingIndCcaAttack, EnvProg.eval]
  | cons sk' rest ih =>
    simp only [progXWingIndCcaAttack, EnvProg.eval, evalLocal, evalPrim,
      updateAt_self, updateAt_ne _ (by decide : (1 : ℕ) ≠ 10),
      updateAt_ne _ (by decide : (3 : ℕ) ≠ 10),
      updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
      updateAt_ne _ (by decide : (3 : ℕ) ≠ 12),
      updateAt_ne _ (by decide : (3 : ℕ) ≠ 14),
      updateAt_ne _ (by decide : (10 : ℕ) ≠ 12),
      List.mem_cons, exists_eq_or_imp]
    by_cases h1 : st.b32 1 = S.xwingDecap sk' (st.b1120 1)
    · simp only [h1, decide_true, ↓reduceIte, true_and]
      by_cases h2 : st.b32 3 = S.xwingDecap sk' (st.b1120 3)
      · simp [h2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
        have hih := ih { st with
          b32 := updateAt (updateAt (updateAt st.b32 10 sk') 12 (S.xwingDecap sk' (st.b1120 1)))
            14 (S.xwingDecap sk' (st.b1120 3))
          flag := updateAt (updateAt st.flag 0 true) 1 false }
        simpa [updateAt_ne _ (by decide : (1 : ℕ) ≠ 10),
          updateAt_ne _ (by decide : (3 : ℕ) ≠ 10),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
          updateAt_ne _ (by decide : (3 : ℕ) ≠ 12),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 14),
          updateAt_ne _ (by decide : (3 : ℕ) ≠ 14), h1] using hih
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      have hih := ih { st with
        b32 := updateAt (updateAt st.b32 10 sk') 12 (S.xwingDecap sk' (st.b1120 1))
        flag := updateAt st.flag 0 false }
      simpa [updateAt_ne _ (by decide : (1 : ℕ) ≠ 10),
        updateAt_ne _ (by decide : (3 : ℕ) ≠ 10),
        updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
        updateAt_ne _ (by decide : (3 : ℕ) ≠ 12)] using hih

/-- Genuine non-circularity of `XWingMultiINDCCA S`: for EVERY `S : EnvSuite`,
dropping the work bound (`t = 0, q_D = 0`) is refuted by the concrete finite
brute-force program `progXWingIndCcaAttack` via `pigeonhole_image_distinguisher`
(`1 - 2^256 / 2^512 > 2 / 2^256`). -/
theorem xwingMultiINDCCA_refuted_unbounded (S : EnvSuite) :
    ¬ (∀ (u n_rec : ℕ) (who : Fin n_rec → Fin u) (prog : EnvProg (DecapCmd u)),
      |yes (xwingIndCcaReal S u n_rec who prog) -
       yes (xwingIndCcaIdeal S u n_rec who prog)| ≤ xwingIndCcaBound u n_rec 0 0) := by
  intro h
  let allSk : List (Bytes 32) := (Finset.univ : Finset (Bytes 32)).toList
  let prog := progXWingIndCcaAttack allSk
  have hle := h 1 2 (fun _ => 0) prog
  have hreal : yes (xwingIndCcaReal S 1 2 (fun _ => 0) prog) = 1 := by
    unfold xwingIndCcaReal
    have hstep : ∀ (sk : Fin 1 → Bytes 32) (coins : Fin 2 → Bytes 64),
        prog.eval S (decapOracle S (fun _ => 0) sk (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2))
          (indCcaInitStore (fun i => S.xwingPk (sk i))
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2)
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).1)) = PMF.pure true := by
      intro sk coins
      rw [eval_progXWingIndCcaAttack]
      have hex : ∃ sk' ∈ allSk,
          (indCcaInitStore (fun i => S.xwingPk (sk i))
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2)
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).1)).b32 1 =
            S.xwingDecap sk' ((indCcaInitStore (fun i => S.xwingPk (sk i))
              (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2)
              (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).1)).b1120 1) ∧
          (indCcaInitStore (fun i => S.xwingPk (sk i))
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2)
            (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).1)).b32 3 =
            S.xwingDecap sk' ((indCcaInitStore (fun i => S.xwingPk (sk i))
              (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2)
              (fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).1)).b1120 3) := by
        refine ⟨sk 0, Finset.mem_toList.mpr (Finset.mem_univ _), ?_, ?_⟩ <;>
          simp [indCcaInitStore, S.xwingCorrect]
      simp [hex]
    simp only [hstep, PMF.bind_const, yes, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  have hideal : yes (xwingIndCcaIdeal S 1 2 (fun _ => 0) prog) ≤
      (Fintype.card (Bytes 32) : ℝ) / (Fintype.card (Fin 2 → Bytes 32) : ℝ) := by
    unfold xwingIndCcaIdeal
    refine yes_bind_le_of_pointwise _ _ _ fun sk => ?_
    refine yes_bind_le_of_pointwise _ _ _ fun coins => ?_
    let ct : Fin 2 → Bytes 1120 := fun j => (S.xwingEncap (S.xwingPk (sk 0)) (coins j)).2
    let f : Bytes 32 → (Fin 2 → Bytes 32) := fun sk' j => S.xwingDecap sk' (ct j)
    have hEq : (fun ssRand : Fin 2 → Bytes 32 =>
        prog.eval S (decapOracle S (fun _ => 0) sk ct)
          (indCcaInitStore (fun i => S.xwingPk (sk i)) ct ssRand)) =
        (fun ssRand => PMF.pure (@decide (∃ sk' : Bytes 32, f sk' = ssRand) (Classical.propDecidable _))) := by
      funext ssRand
      rw [eval_progXWingIndCcaAttack]
      congr 1; exact decide_eq_decide.mpr ⟨by
        rintro ⟨sk', _, h0, h1⟩
        refine ⟨sk', ?_⟩
        funext j; fin_cases j
        · simpa [f, indCcaInitStore] using h0.symm
        · simpa [f, indCcaInitStore] using h1.symm, by
        rintro ⟨sk', hf⟩
        refine ⟨sk', Finset.mem_toList.mpr (Finset.mem_univ _), ?_, ?_⟩
        · simpa [f, indCcaInitStore] using (congrFun hf 0).symm
        · simpa [f, indCcaInitStore] using (congrFun hf 1).symm⟩
    rw [hEq]
    exact uniform_image_yes_le f
  have hratio : (Fintype.card (Bytes 32) : ℝ) / (Fintype.card (Fin 2 → Bytes 32) : ℝ) =
      1 / (2 : ℝ) ^ 256 := by
    have h1 : Fintype.card (Bytes 32) = 2 ^ 256 := card_bytes_pow2 32
    have h2 : Fintype.card (Fin 2 → Bytes 32) = (2 ^ 256) ^ 2 := by
      rw [Fintype.card_fun, Fintype.card_fin, h1]
    rw [h1, h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hratio] at hideal
  rw [hreal] at hle
  have hge : 1 - 1 / (2 : ℝ) ^ 256 ≤ |1 - yes (xwingIndCcaIdeal S 1 2 (fun _ => 0) prog)| :=
    (by linarith : 1 - 1 / (2 : ℝ) ^ 256 ≤ 1 - yes (xwingIndCcaIdeal S 1 2 (fun _ => 0) prog)).trans
      (le_abs_self _)
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ 256 :=
    le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hsmall : (3 : ℝ) / (2 : ℝ) ^ 256 < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hbound : xwingIndCcaBound 1 2 0 0 = 2 / (2 : ℝ) ^ 256 := by
    unfold xwingIndCcaBound; norm_num
  rw [hbound] at hle
  linarith

/-- Concrete finite `EnvProg` brute-forcing `HkdfSha256MultiPRF` (`u = 1, n_rec = 0, n_chg = 1`)
by iterating `S.hkdfChg` over all `ck' : Bytes 32` for the fixed `chgCtx = 0` and
drawn `salt24 = st.b24 1`. -/
def progHkdfAttack : List (Bytes 32) → EnvProg (HkdfCmd 1 0)
  | [] => .retConst false
  | ck' :: rest =>
      .localOp (.setB152 10 (zeroBytes 152)) <|
      .primOp (.chgKdfSalt 10 1 12) <|
      .localOp (.setB32 14 ck') <|
      .primOp (.hkdfChg 12 14 16 18 20) <|
      .localOp (.eqByte 1 16 0) <|
      .branch 0
        (.localOp (.eqB32 1 18 1) <|
         .branch 1
           (.localOp (.eqB12 1 20 2) <|
            .branch 2 (.retConst true) (progHkdfAttack rest))
           (progHkdfAttack rest))
        (progHkdfAttack rest)

private theorem eval_progHkdfAttack (S : EnvSuite)
    (onEval : HkdfCmd 1 0 → EnvStore → EnvStore)
    (xs : List (Bytes 32)) (st : EnvStore) :
    (progHkdfAttack xs).eval S onEval st =
      PMF.pure (decide (∃ ck' ∈ xs,
        st.bytes 1 = (S.hkdfChg (changeKdfSalt S (zeroBytes 152) (st.b24 1)) ck').1 ∧
        st.b32 1 = (S.hkdfChg (changeKdfSalt S (zeroBytes 152) (st.b24 1)) ck').2.1 ∧
        st.b12 1 = (S.hkdfChg (changeKdfSalt S (zeroBytes 152) (st.b24 1)) ck').2.2)) := by
  induction xs generalizing st with
  | nil => simp [progHkdfAttack, EnvProg.eval]
  | cons ck' rest ih =>
    simp only [progHkdfAttack, EnvProg.eval, evalLocal, evalPrim,
      updateAt_self, updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
      updateAt_ne _ (by decide : (1 : ℕ) ≠ 14),
      updateAt_ne _ (by decide : (1 : ℕ) ≠ 16),
      updateAt_ne _ (by decide : (1 : ℕ) ≠ 18),
      updateAt_ne _ (by decide : (1 : ℕ) ≠ 20),
      updateAt_ne _ (by decide : (12 : ℕ) ≠ 14),
      List.mem_cons, exists_eq_or_imp]
    set res := S.hkdfChg (changeKdfSalt S (zeroBytes 152) (st.b24 1)) ck'
    by_cases h1 : st.bytes 1 = res.1
    · simp only [h1, decide_true, ↓reduceIte, true_and]
      by_cases h2 : st.b32 1 = res.2.1
      · simp only [h2, decide_true, ↓reduceIte, true_and]
        by_cases h3 : st.b12 1 = res.2.2
        · simp [h3]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
          have hih := ih { st with
            b152 := updateAt st.b152 10 (zeroBytes 152)
            bytes := updateAt st.bytes 16 res.1
            b32 := updateAt (updateAt (updateAt st.b32 12 (changeKdfSalt S (zeroBytes 152) (st.b24 1))) 14 ck') 18 res.2.1
            b12 := updateAt st.b12 20 res.2.2
            flag := updateAt (updateAt (updateAt st.flag 0 true) 1 true) 2 false }
          simpa [updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
            updateAt_ne _ (by decide : (1 : ℕ) ≠ 14),
            updateAt_ne _ (by decide : (1 : ℕ) ≠ 16),
            updateAt_ne _ (by decide : (1 : ℕ) ≠ 18),
            updateAt_ne _ (by decide : (1 : ℕ) ≠ 20), res, h1, h2] using hih
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
        have hih := ih { st with
          b152 := updateAt st.b152 10 (zeroBytes 152)
          bytes := updateAt st.bytes 16 res.1
          b32 := updateAt (updateAt (updateAt st.b32 12 (changeKdfSalt S (zeroBytes 152) (st.b24 1))) 14 ck') 18 res.2.1
          b12 := updateAt st.b12 20 res.2.2
          flag := updateAt (updateAt st.flag 0 true) 1 false }
        simpa [updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 14),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 16),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 18),
          updateAt_ne _ (by decide : (1 : ℕ) ≠ 20), res, h1] using hih
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      have hih := ih { st with
        b152 := updateAt st.b152 10 (zeroBytes 152)
        bytes := updateAt st.bytes 16 res.1
        b32 := updateAt (updateAt (updateAt st.b32 12 (changeKdfSalt S (zeroBytes 152) (st.b24 1))) 14 ck') 18 res.2.1
        b12 := updateAt st.b12 20 res.2.2
        flag := updateAt st.flag 0 false }
      simpa [updateAt_ne _ (by decide : (1 : ℕ) ≠ 12),
        updateAt_ne _ (by decide : (1 : ℕ) ≠ 14),
        updateAt_ne _ (by decide : (1 : ℕ) ≠ 16),
        updateAt_ne _ (by decide : (1 : ℕ) ≠ 18),
        updateAt_ne _ (by decide : (1 : ℕ) ≠ 20), res] using hih

/-- Genuine non-circularity of `HkdfSha256MultiPRF S`: for EVERY `S : EnvSuite`,
dropping the work bound (`t = 0`) is refuted by `progHkdfAttack` via
`pigeonhole_image_distinguisher` (`1 - 2^256 / 2^360 > 0`). -/
theorem hkdfSha256MultiPRF_refuted_unbounded (S : EnvSuite) :
    ¬ (∀ (u n_rec n_chg : ℕ) (recSalt : Fin n_rec → Bytes 32)
      (chgOwner : Fin n_chg → Fin u) (chgCtx : Fin n_chg → Bytes 152)
      (prog : EnvProg (HkdfCmd u n_rec)),
      |yes (hkdfPrfReal S u n_rec n_chg recSalt chgOwner chgCtx prog) -
       yes (hkdfPrfIdeal S u n_rec n_chg recSalt chgOwner chgCtx prog)| ≤
        hkdfMultiPrfBound (u + n_rec) (n_rec + n_chg) 0) := by
  intro h
  let allCk : List (Bytes 32) := (Finset.univ : Finset (Bytes 32)).toList
  let prog := progHkdfAttack allCk
  have hle := h 1 0 1 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 152) prog
  have hreal : yes (hkdfPrfReal S 1 0 1 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 152) prog) = 1 := by
    unfold hkdfPrfReal
    have hstep : ∀ (ss : Fin 0 → Bytes 32) (ck : Fin 1 → Bytes 32) (s24 : Fin 1 → Bytes 24),
        prog.eval S (hkdfRealOracle S ss ck)
          (hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
            (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))) =
          PMF.pure true := by
      intro ss ck s24
      rw [eval_progHkdfAttack]
      have hex : ∃ ck' ∈ allCk,
          (hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
            (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).bytes 1 =
            (S.hkdfChg (changeKdfSalt S (zeroBytes 152)
              ((hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
                (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).b24 1)) ck').1 ∧
          (hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
            (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).b32 1 =
            (S.hkdfChg (changeKdfSalt S (zeroBytes 152)
              ((hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
                (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).b24 1)) ck').2.1 ∧
          (hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
            (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).b12 1 =
            (S.hkdfChg (changeKdfSalt S (zeroBytes 152)
              ((hkdfInitStore (fun j => S.hkdfRec (Fin.elim0 j) (ss j)) s24
                (fun j => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 j)) (ck 0))).b24 1)) ck').2.2 := by
        refine ⟨ck 0, Finset.mem_toList.mpr (Finset.mem_univ _), ?_, ?_, ?_⟩ <;> simp [hkdfInitStore]
      simp [hex]
    simp only [hstep, PMF.bind_const, yes, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  have hideal : yes (hkdfPrfIdeal S 1 0 1 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 152) prog) ≤
      (Fintype.card (Bytes 32) : ℝ) / (Fintype.card (Fin 1 → Env.Byte × Bytes 32 × Bytes 12) : ℝ) := by
    unfold hkdfPrfIdeal
    refine yes_bind_le_of_pointwise _ _ _ fun ss => ?_
    refine yes_bind_le_of_pointwise _ _ _ fun ck => ?_
    refine yes_bind_le_of_pointwise _ _ _ fun s24 => ?_
    refine yes_bind_le_of_pointwise _ _ _ fun recKm => ?_
    let f : Bytes 32 → (Fin 1 → Env.Byte × Bytes 32 × Bytes 12) :=
      fun ck' _ => S.hkdfChg (changeKdfSalt S (zeroBytes 152) (s24 0)) ck'
    have hEq : (fun chgOut : Fin 1 → Env.Byte × Bytes 32 × Bytes 12 =>
        prog.eval S
          (hkdfIdealOracle S ss ck Fin.elim0 recKm (fun _ => 0)
            (fun j => changeKdfSalt S (zeroBytes 152) (s24 j)) chgOut)
          (hkdfInitStore recKm s24 chgOut)) =
        (fun chgOut => PMF.pure (@decide (∃ ck' : Bytes 32, f ck' = chgOut) (Classical.propDecidable _))) := by
      funext chgOut
      rw [eval_progHkdfAttack]
      congr 1; exact decide_eq_decide.mpr ⟨by
        rintro ⟨ck', _, h1, h2, h3⟩
        refine ⟨ck', ?_⟩
        funext j; fin_cases j
        exact Prod.ext (by simpa [f, hkdfInitStore] using h1.symm)
          (Prod.ext (by simpa [f, hkdfInitStore] using h2.symm)
            (by simpa [f, hkdfInitStore] using h3.symm)), by
        rintro ⟨ck', hf⟩
        refine ⟨ck', Finset.mem_toList.mpr (Finset.mem_univ _), ?_, ?_, ?_⟩
        · have h0 := congrFun hf 0; simpa [f, hkdfInitStore] using (congrArg Prod.fst h0).symm
        · have h0 := congrFun hf 0; simpa [f, hkdfInitStore] using (congrArg (fun p => p.2.1) h0).symm
        · have h0 := congrFun hf 0; simpa [f, hkdfInitStore] using (congrArg (fun p => p.2.2) h0).symm⟩
    rw [hEq]
    exact uniform_image_yes_le f
  have hratio : (Fintype.card (Bytes 32) : ℝ) /
      (Fintype.card (Fin 1 → Env.Byte × Bytes 32 × Bytes 12) : ℝ) = 1 / (2 : ℝ) ^ 104 := by
    have h1 : Fintype.card (Bytes 32) = 2 ^ 256 := card_bytes_pow2 32
    have h2 : Fintype.card (Bytes 12) = 2 ^ 96 := card_bytes_pow2 12
    have hb : Fintype.card Env.Byte = 2 ^ 8 := by decide
    have h3 : Fintype.card (Fin 1 → Env.Byte × Bytes 32 × Bytes 12) = 2 ^ 8 * (2 ^ 256 * 2 ^ 96) := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_prod, Fintype.card_prod, hb, h1, h2]
    rw [h1, h3, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hratio] at hideal
  rw [hreal] at hle
  have hge : 1 - 1 / (2 : ℝ) ^ 104 ≤
      |1 - yes (hkdfPrfIdeal S 1 0 1 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 152) prog)| :=
    (by linarith : 1 - 1 / (2 : ℝ) ^ 104 ≤
      1 - yes (hkdfPrfIdeal S 1 0 1 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 152) prog)).trans
      (le_abs_self _)
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ 104 :=
    le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hsmall : (1 : ℝ) / (2 : ℝ) ^ 104 < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hbound : hkdfMultiPrfBound (1 + 0) (0 + 1) 0 = 0 := by
    unfold hkdfMultiPrfBound; norm_num
  rw [hbound] at hle
  exact not_le_of_gt (sub_pos.mpr hsmall) (hge.trans hle)

/-- Genuine non-circularity of `ChaCha20Poly1305MultiAEAD S`: for EVERY
`S : EnvSuite`, dropping the work bound (`t = 0, q_D = 0`) is refuted by
`progMemB112` over the image of `aeadSeal` via `pigeonhole_image_distinguisher`
(`1 - 2^352 / 2^896 > 0`). -/
theorem chachaPoly1305MultiAEAD_refuted_unbounded (S : EnvSuite) :
    ¬ (∀ (n_rec n_chg : ℕ)
      (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
      (recPt : Fin n_rec → Bytes 96)
      (chgVt : Fin n_chg → Env.Byte) (chgS24 : Fin n_chg → Bytes 24)
      (chgCtx : Fin n_chg → Bytes 152) (chgPt : Fin n_chg → Bytes 96)
      (prog : EnvProg (AeadOpenCmd n_rec n_chg)),
      |yes (aeadGameReal S n_rec n_chg recCtx recCt recPt chgVt chgS24 chgCtx chgPt prog) -
       yes (aeadGameIdeal S n_rec n_chg prog)| ≤
        chachaPolyMultiAeadBound (n_rec + n_chg) 0 0) := by
  intro h
  let aad0 := changeAad 0 (zeroBytes 24) (zeroBytes 152)
  let f : Bytes 32 × Bytes 12 → Bytes 112 := fun kn => S.aeadSeal kn.1 kn.2 aad0 (zeroBytes 96)
  let imgList : List (Bytes 112) := (Finset.univ.image f).toList
  let prog : EnvProg (AeadOpenCmd 0 1) := progMemB112 1 10 0 imgList
  have hle := h 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => 0) (fun _ => zeroBytes 24)
    (fun _ => zeroBytes 152) (fun _ => zeroBytes 96) prog
  have hreal : yes (aeadGameReal S 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => 0) (fun _ => zeroBytes 24) (fun _ => zeroBytes 152) (fun _ => zeroBytes 96) prog) = 1 := by
    unfold aeadGameReal
    have hstep : ∀ (rk : Fin 0 → Bytes 32) (rn : Fin 0 → Bytes 12)
        (ck : Fin 1 → Bytes 32) (cn : Fin 1 → Bytes 12),
        prog.eval S
          (aeadRealOracle S Fin.elim0 Fin.elim0 rk rn
            (fun j => S.aeadSeal (rk j) (rn j) (recipientAad (Fin.elim0 j) (Fin.elim0 j)) (Fin.elim0 j))
            (fun _ => 0) (fun _ => zeroBytes 24) (fun _ => zeroBytes 152) ck cn
            (fun j => S.aeadSeal (ck j) (cn j) aad0 (zeroBytes 96)))
          (aeadInitStore
            (fun j => S.aeadSeal (rk j) (rn j) (recipientAad (Fin.elim0 j) (Fin.elim0 j)) (Fin.elim0 j))
            (fun j => S.aeadSeal (ck j) (cn j) aad0 (zeroBytes 96))) = PMF.pure true := by
      intro rk rn ck cn
      rw [eval_progMemB112 S _ 1 10 0 (by decide)]
      have hmem : S.aeadSeal (ck 0) (cn 0) aad0 (zeroBytes 96) ∈ imgList := by
        simp only [imgList, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨(ck 0, cn 0), rfl⟩
      have hst : (aeadInitStore
          (fun j => S.aeadSeal (rk j) (rn j) (recipientAad (Fin.elim0 j) (Fin.elim0 j)) (Fin.elim0 j))
          (fun j => S.aeadSeal (ck j) (cn j) aad0 (zeroBytes 96))).b112 1 =
          S.aeadSeal (ck 0) (cn 0) aad0 (zeroBytes 96) := by
        simp [aeadInitStore]
      rw [hst, decide_eq_true hmem]
    dsimp only [aad0] at hstep
    simp only [hstep, PMF.bind_const, yes, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  have hideal : yes (aeadGameIdeal S 0 1 prog) ≤
      (Fintype.card (Bytes 32 × Bytes 12) : ℝ) / (Fintype.card (Fin 1 → Bytes 112) : ℝ) := by
    unfold aeadGameIdeal
    refine yes_bind_le_of_pointwise _ _ _ fun recAead => ?_
    let f1 : Bytes 32 × Bytes 12 → (Fin 1 → Bytes 112) := fun kn _ => f kn
    have hEq : (fun chgAead : Fin 1 → Bytes 112 =>
        prog.eval S aeadIdealOracle (aeadInitStore recAead chgAead)) =
        (fun chgAead => PMF.pure (@decide (∃ kn : Bytes 32 × Bytes 12, f1 kn = chgAead)
          (Classical.propDecidable _))) := by
      funext chgAead
      rw [eval_progMemB112 S _ 1 10 0 (by decide)]
      congr 1; exact decide_eq_decide.mpr (by
        have hst : (aeadInitStore recAead chgAead).b112 1 = chgAead 0 := by simp [aeadInitStore]
        rw [hst]
        simp only [imgList, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and, f1]
        constructor
        · rintro ⟨kn, hkn⟩
          refine ⟨kn, ?_⟩
          funext j; fin_cases j; exact hkn
        · rintro ⟨kn, hkn⟩
          exact ⟨kn, congrFun hkn 0⟩)
    rw [hEq]
    exact uniform_image_yes_le f1
  have hratio : (Fintype.card (Bytes 32 × Bytes 12) : ℝ) /
      (Fintype.card (Fin 1 → Bytes 112) : ℝ) = 1 / (2 : ℝ) ^ 544 := by
    have h1 : Fintype.card (Bytes 32) = 2 ^ (8 * 32) := card_bytes_pow2 32
    have h2 : Fintype.card (Bytes 12) = 2 ^ (8 * 12) := card_bytes_pow2 12
    have h3 : Fintype.card (Bytes 112) = 2 ^ (8 * 112) := card_bytes_pow2 112
    have h4 : Fintype.card (Bytes 32 × Bytes 12) = 2 ^ (8 * 32) * 2 ^ (8 * 12) := by
      rw [Fintype.card_prod, h1, h2]
    have h5 : Fintype.card (Fin 1 → Bytes 112) = 2 ^ (8 * 112) := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_one, h3]
    have hexp : 8 * 32 + 8 * 12 + 544 = 8 * 112 := by decide
    rw [h4, h5, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add, hexp]
  rw [hratio] at hideal
  rw [hreal] at hle
  have hge : 1 - 1 / (2 : ℝ) ^ 544 ≤ |1 - yes (aeadGameIdeal S 0 1 prog)| :=
    (sub_le_sub_left hideal 1).trans (le_abs_self _)
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ 544 :=
    le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hsmall : (1 : ℝ) / (2 : ℝ) ^ 544 < 1 :=
    (div_lt_one (lt_of_lt_of_le (by norm_num) hpow)).mpr (lt_of_lt_of_le (by norm_num) hpow)
  have hbound : chachaPolyMultiAeadBound (0 + 1) 0 0 = 0 := by
    unfold chachaPolyMultiAeadBound; norm_num
  rw [hbound] at hle
  exact not_le_of_gt (sub_pos.mpr hsmall) (hge.trans hle)

/-- Non-degeneracy criterion for `XWingMultiIKCCA`: there exists a key-dependent
ciphertext coordinate separating `xwingIkCcaReal` from `xwingIkCcaIdeal` by
more than `1 / 2^256`. Constant-ciphertext KEMs are unconditionally anonymous,
so a non-degeneracy hypothesis is mathematically necessary to refute IK-CCA. -/
def XWingKeyDependent (S : EnvSuite) : Prop :=
  ∃ (iPk : Fin 1216) (iCt : Fin 1120),
    yes ((uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (S.xwingPk sk iPk = (S.xwingEncap (S.xwingPk sk) coins).2 iCt))) -
    yes ((uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 32)).bind fun skAnon =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (S.xwingPk sk iPk = (S.xwingEncap (S.xwingPk skAnon) coins).2 iCt))) >
      1 / (2 : ℝ) ^ 256

/-- Concrete non-degenerate `EnvSuite` witness satisfying `xwingCorrect`,
`aeadCorrect`, and `XWingKeyDependent`: encapsulates `(ss = coins[0..32] ⊕ pk[0..32],
ct[0] = pk[0], ct[1..33] = coins[0..32])`, confirming that `XWingMultiIKCCA` is
not trivially vacuous and is genuinely refuted on key-dependent KEMs when the
work meter is removed (while constant-ciphertext KEMs are unconditionally
anonymous, explaining why non-degeneracy is mathematically necessary). -/
def nonDegenerateSuite : EnvSuite where
  xwingPk sk := fun i => if h : i.val < 32 then sk ⟨i.val, h⟩ else 0
  xwingEncap pk coins :=
    (fun i => coins ⟨i.val, by omega⟩,
     fun i => if h : i.val < 32 then pk ⟨i.val, by omega⟩
              else if h2 : i.val < 64 then coins ⟨i.val - 32, by omega⟩ else 0)
  xwingDecap _ ct := fun i => ct ⟨i.val + 32, by omega⟩
  xwingCorrect sk coins := by
    funext i
    have h1 : ¬ (i.val + 32 < 32) := by omega
    have h2 : i.val + 32 < 64 := by omega
    simp [h1, h2]
  sha256 _ := zeroBytes 32
  hkdfRec _ _ := (zeroBytes 32, zeroBytes 12)
  hkdfChg _ _ := (0, zeroBytes 32, zeroBytes 12)
  aeadSeal _ _ _ pt := fun i => if h : i.val < 96 then pt ⟨i.val, h⟩ else 0
  aeadOpen _ _ _ ct := some (fun i => ct ⟨i.val, by omega⟩)
  aeadCorrect _ _ _ pt := by
    congr 1; funext i; simp [i.isLt]

theorem nonDegenerateSuite_keyDependent : XWingKeyDependent nonDegenerateSuite := by
  refine ⟨0, 0, ?_⟩
  have h1 : yes ((uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (nonDegenerateSuite.xwingPk sk 0 =
          (nonDegenerateSuite.xwingEncap (nonDegenerateSuite.xwingPk sk) coins).2 0))) = 1 := by
    simp [nonDegenerateSuite, PMF.bind_const, yes]
  have h2 : yes ((uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 32)).bind fun skAnon =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (nonDegenerateSuite.xwingPk sk 0 =
          (nonDegenerateSuite.xwingEncap (nonDegenerateSuite.xwingPk skAnon) coins).2 0))) ≤
      (1 : ℝ) / 256 := by
    refine yes_bind_le_of_pointwise _ _ _ fun sk => ?_
    have hinner : ∀ skAnon : Bytes 32,
        ((uniformPMF (Bytes 64)).bind fun coins =>
          PMF.pure (decide (nonDegenerateSuite.xwingPk sk 0 =
            (nonDegenerateSuite.xwingEncap (nonDegenerateSuite.xwingPk skAnon) coins).2 0))) =
        PMF.pure (decide (sk 0 = skAnon 0)) := by
      intro skAnon
      simp [nonDegenerateSuite, PMF.bind_const]
    simp only [hinner]
    let S0 : Finset (Bytes 32) := Finset.univ.filter fun skAnon : Bytes 32 => sk 0 = skAnon 0
    have hcardS0 : S0.card = 256 ^ 31 := by
      have hbij : S0.card = Fintype.card (Fin 31 → Env.Byte) := by
        apply Finset.card_bij (fun f _ (i : Fin 31) => f ⟨i.val + 1, by omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb heq
          funext i
          by_cases hi : i.val = 0
          · have h0 : i = 0 := Fin.ext hi
            subst h0
            exact ((Finset.mem_filter.mp ha).2.symm).trans (Finset.mem_filter.mp hb).2
          · have h1 := congrFun heq ⟨i.val - 1, by omega⟩
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using h1
        · intro g _
          refine ⟨fun i => if h : i.val = 0 then sk 0 else g ⟨i.val - 1, by omega⟩, ?_, ?_⟩
          · simp [S0]
          · funext i; simp
      rw [hbij]
      exact card_bytes 31
    unfold yes
    have hsum : ((uniformPMF (Bytes 32)).bind fun skAnon => PMF.pure (decide (sk 0 = skAnon 0))) true =
        (S0.card : ENNReal) * (Fintype.card (Bytes 32) : ENNReal)⁻¹ := by
      rw [PMF.bind_apply, tsum_fintype]
      trans (∑ x : Bytes 32, if x ∈ S0 then (Fintype.card (Bytes 32) : ENNReal)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [uniformPMF_apply, PMF.pure_apply]
        by_cases hx : sk 0 = x 0
        · simp [S0, hx]
        · simp [S0, hx]
      · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcardS0, card_bytes, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_mul_inv]
    have hpow : (256 : ℝ) ^ 32 = (256 : ℝ) ^ 31 * 256 := by ring
    rw [hpow]
    have hpos : (0 : ℝ) < (256 : ℝ) ^ 31 := by positivity
    field_simp [hpos.ne']
    norm_num
  rw [h1]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ 256 :=
    le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hlt : (1 : ℝ) / (2 : ℝ) ^ 256 ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
  linarith

private theorem uniformPMF_fin1_map {α : Type} [Fintype α] [Nonempty α] :
    (uniformPMF (Fin 1 → α)).map (fun f => f 0) = uniformPMF α := by
  ext x
  rw [PMF.map_apply, tsum_fintype, uniformPMF_apply]
  have hfilt : (Finset.univ.filter fun a : Fin 1 → α => x = a 0) = {fun _ => x} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => funext fun j => by fin_cases j; exact hx.symm, fun ha => by rw [ha]⟩
  trans (∑ a : Fin 1 → α, if x = a 0 then (Fintype.card (Fin 1 → α) : ENNReal)⁻¹ else 0)
  · refine Finset.sum_congr rfl fun a _ => by simp [uniformPMF_apply]
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      hfilt, Finset.card_singleton, Nat.cast_one, one_mul,
      Fintype.card_fun (α := Fin 1) (β := α), Fintype.card_fin, pow_one]

/-- Genuine non-circularity of `XWingMultiIKCCA`: refuted for any key-dependent
`S` (witnessed concretely by `nonDegenerateSuite`) by a concrete `EnvProg`
comparing `pk[iPk]` and `ct[iCt]` without any work cap. -/
theorem xwingMultiIKCCA_refuted_unbounded (S : EnvSuite) (hdep : XWingKeyDependent S) :
    ¬ (∀ (u n_rec : ℕ) (who : Fin n_rec → Fin u) (prog : EnvProg (DecapCmd u)),
      |yes (xwingIkCcaReal S u n_rec who prog) -
       yes (xwingIkCcaIdeal S u n_rec who prog)| ≤ xwingIkCcaBound u n_rec 0 0) := by
  intro h
  rcases hdep with ⟨iPk, iCt, hgap⟩
  let prog : EnvProg (DecapCmd 1) :=
    .localOp (.readB1216 0 iPk 0) <|
    .localOp (.readB1120 1 iCt 1) <|
    .localOp (.eqByte 0 1 0) <|
    .retFlag 0
  have hle := h 1 1 (fun _ => 0) prog
  have heval : ∀ (pk : Fin 1 → Bytes 1216) (ct : Fin 1 → Bytes 1120)
      (onEval : DecapCmd 1 → EnvStore → EnvStore),
      prog.eval S onEval (ikCcaInitStore pk ct) = PMF.pure (decide (pk 0 iPk = ct 0 iCt)) := by
    intro pk ct onEval
    simp [prog, EnvProg.eval, evalLocal, ikCcaInitStore, updateAt_self,
      updateAt_ne _ (by decide : (0 : ℕ) ≠ 1)]
  have hreal : xwingIkCcaReal S 1 1 (fun _ => 0) prog =
      (uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (S.xwingPk sk iPk = (S.xwingEncap (S.xwingPk sk) coins).2 iCt)) := by
    unfold xwingIkCcaReal
    simp only [heval]
    rw [← uniformPMF_fin1_map (α := Bytes 32), PMF.bind_map]
    congr 1; funext sk
    simp only [Function.comp_def]
    rw [← uniformPMF_fin1_map (α := Bytes 64), PMF.bind_map]
    rfl
  have hideal : xwingIkCcaIdeal S 1 1 (fun _ => 0) prog =
      (uniformPMF (Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 32)).bind fun skAnon =>
      (uniformPMF (Bytes 64)).bind fun coins =>
        PMF.pure (decide (S.xwingPk sk iPk = (S.xwingEncap (S.xwingPk skAnon) coins).2 iCt)) := by
    unfold xwingIkCcaIdeal
    simp only [heval]
    rw [← uniformPMF_fin1_map (α := Bytes 32), PMF.bind_map]
    congr 1; funext sk
    simp only [Function.comp_def]
    congr 1; funext skAnon
    rw [← uniformPMF_fin1_map (α := Bytes 64), PMF.bind_map]
    rfl
  rw [hreal, hideal] at hle
  have hgt := lt_of_lt_of_le hgap (le_abs_self _)
  have hbound : xwingIkCcaBound 1 1 0 0 = 1 / (2 : ℝ) ^ 256 := by
    unfold xwingIkCcaBound; norm_num
  rw [hbound] at hle
  linarith

/-! ## 5. Concrete Enclosures at the `n = 2^20, Q = 2^96` Operating Point -/

section
set_option exponentiation.threshold 512

/-- Exact kernel-checked enclosures for all four envelope bounds at the V2
operating point (`u = n_rec = q_D = 2^20`, `n_e = 2^21`, `u_hkdf = u + n_rec
= 2^21`, and any total offline work `t ≤ 2^96 + 2^48`, accommodating both
`simOverhead ≈ 2^31.62` and the concrete `EnvProg` reduction overhead). -/
theorem envelopeBounds_96 {t : ℕ} (ht : t ≤ 2 ^ 96 + 2 ^ 48) :
    xwingIndCcaBound (2 ^ 20) (2 ^ 20) t (2 ^ 20) < 1000001 / (1000000 * (2 : ℝ) ^ 64) ∧
    xwingIkCcaBound (2 ^ 20) (2 ^ 20) t (2 ^ 20) < 1000001 / (1000000 * (2 : ℝ) ^ 64) ∧
    hkdfMultiPrfBound (2 ^ 21) (2 ^ 21) t < 1000001 / (1000000 * (2 : ℝ) ^ 65) ∧
    chachaPolyMultiAeadBound (2 ^ 21) t (2 ^ 20) < 1 / (2 : ℝ) ^ 76 := by
  have htR : (t : ℝ) ≤ (2 : ℝ) ^ 96 + (2 : ℝ) ^ 48 := by exact_mod_cast ht
  have hch : (((t + 2 ^ 21).choose 2 : ℕ) : ℝ) ≤
      (((2 ^ 96 + 2 ^ 48 + 2 ^ 21).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (by omega)
  have hxwing :
      ((2 ^ 20 : ℝ) * ((t : ℝ) + (2 ^ 20 : ℝ))) / (2 : ℝ) ^ 180 +
      ((t : ℝ) + (2 ^ 20 : ℝ) + (2 ^ 20 : ℝ)) / (2 : ℝ) ^ 256 <
      1000001 / (1000000 * (2 : ℝ) ^ 64) := by
    have h1 : ((2 ^ 20 : ℝ) * ((t : ℝ) + (2 ^ 20 : ℝ))) / (2 : ℝ) ^ 180 ≤
        ((2 ^ 20 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48 + (2 ^ 20 : ℝ))) / (2 : ℝ) ^ 180 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    have h2 : ((t : ℝ) + (2 ^ 20 : ℝ) + (2 ^ 20 : ℝ)) / (2 : ℝ) ^ 256 ≤
        ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48 + (2 ^ 20 : ℝ) + (2 ^ 20 : ℝ)) / (2 : ℝ) ^ 256 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hnum : ((2 ^ 20 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48 + (2 ^ 20 : ℝ))) / (2 : ℝ) ^ 180 +
        ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48 + (2 ^ 20 : ℝ) + (2 ^ 20 : ℝ)) / (2 : ℝ) ^ 256 <
        1000001 / (1000000 * (2 : ℝ) ^ 64) := by norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold xwingIndCcaBound; push_cast; linarith
  · unfold xwingIkCcaBound; push_cast; linarith
  · unfold hkdfMultiPrfBound
    have hnum : ((2 ^ 21 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48)) / (2 : ℝ) ^ 256 +
        (((2 ^ 21 : ℕ).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 192 +
        (((2 ^ 96 + 2 ^ 48 + 2 ^ 21).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 256 <
        1000001 / (1000000 * (2 : ℝ) ^ 65) := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      norm_num
    have h1 : ((2 ^ 21 : ℝ) * (t : ℝ)) / (2 : ℝ) ^ 256 ≤
        ((2 ^ 21 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48)) / (2 : ℝ) ^ 256 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htR (by positivity)) (by positivity)
    have h3 : (((t + 2 ^ 21).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 256 ≤
        (((2 ^ 96 + 2 ^ 48 + 2 ^ 21).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 256 :=
      div_le_div_of_nonneg_right hch (by positivity)
    linarith
  · unfold chachaPolyMultiAeadBound
    have h1 : ((2 ^ 21 : ℝ) * (t : ℝ)) / (2 : ℝ) ^ 256 ≤
        ((2 ^ 21 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48)) / (2 : ℝ) ^ 256 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htR (by positivity)) (by positivity)
    have hnum : ((2 ^ 21 : ℝ) * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 48)) / (2 : ℝ) ^ 256 +
        (8 * 88 * (2 ^ 20 : ℝ)) / (2 : ℝ) ^ 106 < 1 / (2 : ℝ) ^ 76 := by
      norm_num
    linarith

end

#print axioms pigeonhole_image_distinguisher
#print axioms xwingMultiINDCCA_refuted_unbounded
#print axioms hkdfSha256MultiPRF_refuted_unbounded
#print axioms chachaPoly1305MultiAEAD_refuted_unbounded
#print axioms nonDegenerateSuite_keyDependent
#print axioms xwingMultiIKCCA_refuted_unbounded
#print axioms envelopeBounds_96
end V2Model
