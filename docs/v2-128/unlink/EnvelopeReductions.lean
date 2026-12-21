import unlink.Assumptions

/-!
# Concrete Five-Hybrid Envelope Reductions Against `wallet/src/envelope_v2.rs`

Proves all four envelope hybrid transitions (`simulated → randKem → anonKem →
randKdf → opaqueView`) as explicit, concrete `EnvProg` reductions to the four
metered cryptographic games in `unlink/Assumptions.lean`:

1. `xwing_indcca_reduction`: compiles any bounded campaign `EnvProg (ScanCmd u)`
   into a concrete `EnvProg (DecapCmd u)` against `XWingMultiINDCCA S`, proving
   exact distribution equality (`simEnv` = real, `randKemEnv` = ideal) and
   explicit work/query bounds.
2. `xwing_ikcca_reduction`: compiles any bounded `EnvProg (ScanCmd u)` into a
   concrete `EnvProg (DecapCmd u)` against `XWingMultiIKCCA S` when
   `hideRecipients = true` (and proves `anonKemEnv = randKemEnv` identically
   when `hideRecipients = false`).
3. `hkdf_prf_reduction`: compiles any bounded `EnvProg (ScanCmd u)` into a
   concrete `EnvProg (HkdfCmd u n_rec)` against `HkdfSha256MultiPRF S`, proving
   exact distribution equality (`anonKemEnv` = real, `randKdfEnv` = ideal) and
   explicit work bounds.
4. `aead_reduction`: compiles any bounded `EnvProg (ScanCmd u)` into a concrete
   `EnvProg (AeadOpenCmd n_rec n_chg)` against `ChaCha20Poly1305MultiAEAD S`,
   proving exact distribution equality (`randKdfEnv` = real, `opaqueEnv` =
   ideal) and explicit work/query bounds.
5. `opaqueEnv_indep_plaintexts`: proves that `opaqueEnv` is completely
   independent of all private note plaintexts `(recPt, chgPt)` (and independent
   of `recUser` for envelopes when `hideRecipients = true`).
-/

noncomputable section
namespace V2Model.Env

open V2.ZK V2Model
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. `Fin`-Indexed Uniform Sampling and `EnvProg` Combinators -/

theorem uniformPMF_fin0 {α : Type} [Fintype α] [Nonempty α]
    (F : (Fin 0 → α) → PMF Bool) :
    (uniformPMF (Fin 0 → α)).bind F = F Fin.elim0 := by
  have h1 : uniformPMF (Fin 0 → α) = PMF.pure Fin.elim0 := by
    ext f
    rw [uniformPMF_apply, PMF.pure_apply]
    have hcard : Fintype.card (Fin 0 → α) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_zero]
    have heq : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [heq]
  rw [h1, PMF.pure_bind]

theorem uniformPMF_fin_succ {m : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (F : (Fin (m + 1) → α) → PMF Bool) :
    (uniformPMF (Fin (m + 1) → α)).bind F =
    (uniformPMF α).bind fun a0 =>
    (uniformPMF (Fin m → α)).bind fun rest =>
      F (Fin.cons a0 rest) := by
  have hmap : ((uniformPMF α).bind fun a0 =>
      (uniformPMF (Fin m → α)).map fun rest => Fin.cons a0 rest) =
      uniformPMF (Fin (m + 1) → α) := by
    ext f
    rw [PMF.bind_apply, tsum_fintype, uniformPMF_apply]
    have hcard : (Fintype.card (Fin (m + 1) → α) : ENNReal) =
        (Fintype.card α : ENNReal) * (Fintype.card (Fin m → α) : ENNReal) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ',
        Nat.cast_mul]
    have hterm : ∀ a0 : α,
        ((uniformPMF (Fin m → α)).map fun rest => Fin.cons a0 rest) f =
        if a0 = f 0 then (Fintype.card (Fin m → α) : ENNReal)⁻¹ else 0 := by
      intro a0
      rw [PMF.map_apply, tsum_fintype]
      by_cases h0 : a0 = f 0
      · subst h0
        have huniq : ∀ rest : Fin m → α, f = Fin.cons (f 0) rest ↔ rest = Fin.tail f := by
          intro rest
          constructor
          · intro hf; funext i; simpa [Fin.tail] using (congrFun hf i.succ).symm
          · intro hr; subst hr; exact (Fin.cons_self_tail f).symm
        simp only [↓reduceIte]
        trans (∑ rest : Fin m → α, if rest = Fin.tail f then (Fintype.card (Fin m → α) : ENNReal)⁻¹ else 0)
        · refine Finset.sum_congr rfl fun rest _ => by simp [uniformPMF_apply, huniq]
        · simp
      · simp only [h0, ↓reduceIte]
        refine Finset.sum_eq_zero fun rest _ => ?_
        have hne : f ≠ Fin.cons a0 rest := fun heq => h0 (by simpa using (congrFun heq 0).symm)
        simp [hne]
    trans (∑ a0 : α, if a0 = f 0 then (Fintype.card α : ENNReal)⁻¹ * (Fintype.card (Fin m → α) : ENNReal)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [uniformPMF_apply, hterm a0]
      split_ifs <;> simp
    · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hcard,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
  rw [← hmap, PMF.bind_bind]
  congr 1; funext a0
  rw [PMF.bind_map]
  rfl

/-- Deterministic `Fin m` instruction loop. -/
def forFin {OnCmd : Type} : (m : ℕ) → (Fin m → EnvProg OnCmd → EnvProg OnCmd) →
    EnvProg OnCmd → EnvProg OnCmd
  | 0, _, next => next
  | m + 1, step, next => step 0 (forFin m (fun i => step i.succ) next)

theorem forFin_cost {OnCmd : Type} (m : ℕ)
    (step : Fin m → EnvProg OnCmd → EnvProg OnCmd) (cw cq : ℕ)
    (hw : ∀ i p, (step i p).work ≤ cw + p.work)
    (hq : ∀ i p, (step i p).onlineQueries ≤ cq + p.onlineQueries)
    (next : EnvProg OnCmd) :
    (forFin m step next).work ≤ cw * m + next.work ∧
    (forFin m step next).onlineQueries ≤ cq * m + next.onlineQueries := by
  induction m with
  | zero => simp [forFin]
  | succ m ih =>
    have hih := ih (fun i => step i.succ) (fun i p => hw i.succ p) (fun i p => hq i.succ p)
    have h0w := hw 0 (forFin m (fun i => step i.succ) next)
    have h0q := hq 0 (forFin m (fun i => step i.succ) next)
    simp only [forFin]
    constructor
    · calc (step 0 (forFin m (fun i => step i.succ) next)).work
          ≤ cw + (forFin m (fun i => step i.succ) next).work := h0w
        _ ≤ cw + (cw * m + next.work) := by omega
        _ = cw * (m + 1) + next.work := by ring
    · calc (step 0 (forFin m (fun i => step i.succ) next)).onlineQueries
          ≤ cq + (forFin m (fun i => step i.succ) next).onlineQueries := h0q
        _ ≤ cq + (cq * m + next.onlineQueries) := by omega
        _ = cq * (m + 1) + next.onlineQueries := by ring

/-- Uniform `Fin m` sampling loops into concrete odd registers. -/
def sampleFin {OnCmd : Type} : (m : ℕ) → (Fin m → RandOp) → EnvProg OnCmd → EnvProg OnCmd
  | 0, _, next => next
  | m + 1, op, next => .randOp (op 0) (sampleFin m (fun i => op i.succ) next)

theorem sampleFin_cost {OnCmd : Type} (m : ℕ) (op : Fin m → RandOp) (next : EnvProg OnCmd) :
    (sampleFin m op next).work = m + next.work ∧
    (sampleFin m op next).onlineQueries = next.onlineQueries := by
  induction m with
  | zero => simp [sampleFin]
  | succ m ih =>
    have h := ih (fun i => op i.succ)
    simp only [sampleFin, EnvProg.work, EnvProg.onlineQueries, h.1, h.2]
    exact ⟨by omega, trivial⟩

/-! ## 2. Concrete Envelope Campaign Matching `wallet/src/envelope_v2.rs` -/

/-- Fixed per-slice envelope payload: `n_rec` recipient notes and `n_chg`
change / self-deposit notes across `u` honest users. -/
structure EnvPayload (u n_rec n_chg : ℕ) where
  recUser : Fin n_rec → Fin u
  recCtx  : Fin n_rec → Bytes 152
  recPt   : Fin n_rec → Bytes 96
  chgUser : Fin n_chg → Fin u
  chgCtx  : Fin n_chg → Bytes 152
  chgPt   : Fin n_chg → Bytes 96

/-- Online `scan_note_24` query commands issued by the campaign distinguisher
(`wallet/src/envelope_v2.rs:371-447`). -/
inductive ScanCmd (u : ℕ) where
  | scanRec (user : Fin u) (ctxReg envReg okReg ptReg : ℕ)
  | scanChg (user : Fin u) (ctxReg envReg okReg ptReg : ℕ)

/-- Initial adversary store loading `pk`, `recEnv`, and `chgEnv` at indices
`0..u-1`, `0..n_rec-1`, and `0..n_chg-1`. -/
def envInitStore {u n_rec n_chg : ℕ}
    (pk : Fin u → Bytes 1216) (recEnv : Fin n_rec → Bytes 1248)
    (chgEnv : Fin n_chg → Bytes 152) : EnvStore :=
  { EnvStore.empty with
    b1216 := fun r => if h : r < u then pk ⟨r, h⟩ else zeroBytes 1216
    b1248 := fun r => if h : r < n_rec then recEnv ⟨r, h⟩ else zeroBytes 1248
    b152 := fun r => if h : r < n_chg then chgEnv ⟨r, h⟩ else zeroBytes 152 }

/-- Unified `scan_note_24` oracle interpreter parameterized by the hybrid's
challenge-slot decryption handlers (`recHandler`, `chgHandler`). -/
def evalScanCore (S : EnvSuite) {u n_rec n_chg : ℕ}
    (sk : Fin u → Bytes 32) (ck : Fin u → Bytes 32)
    (recUser : Fin n_rec → Fin u) (recCt : Fin n_rec → Bytes 1120)
    (recHandler : Fin n_rec → Bytes 152 → Bytes 112 → Option (Bytes 96))
    (chgUser : Fin n_chg → Fin u) (chgSalt : Fin n_chg → Bytes 32)
    (chgHandler : Fin n_chg → Env.Byte → Bytes 24 → Bytes 152 → Bytes 112 → Option (Bytes 96)) :
    ScanCmd u → EnvStore → EnvStore
  | .scanRec user ctxReg envReg okReg ptReg, st =>
      let qCtx := st.b152 ctxReg
      match unpackRecipientEnv (st.b1248 envReg) with
      | none => { st with flag := updateAt st.flag okReg false }
      | some (qCt, qAead) =>
          let res : Option (Bytes 96) :=
            match (List.finRange n_rec).find? (fun j => decide (recUser j = user ∧ recCt j = qCt)) with
            | some j => recHandler j qCtx qAead
            | none =>
                let ss := S.xwingDecap (sk user) qCt
                let salt := recipientKdfSalt S qCtx qCt
                let km := S.hkdfRec salt ss
                S.aeadOpen km.1 km.2 (recipientAad qCtx qCt) qAead
          match res with
          | some pt => { st with flag := updateAt st.flag okReg true, b96 := updateAt st.b96 ptReg pt }
          | none => { st with flag := updateAt st.flag okReg false }
  | .scanChg user ctxReg envReg okReg ptReg, st =>
      let qCtx := st.b152 ctxReg
      match unpackChangeEnv (st.b152 envReg) with
      | none => { st with flag := updateAt st.flag okReg false }
      | some (qVt, qS24, qAead) =>
          let qSalt := changeKdfSalt S qCtx qS24
          let res : Option (Bytes 96) :=
            match (List.finRange n_chg).find? (fun j => decide (chgUser j = user ∧ chgSalt j = qSalt)) with
            | some j => chgHandler j qVt qS24 qCtx qAead
            | none =>
                let out := S.hkdfChg qSalt (ck user)
                if out.1 = qVt then
                  S.aeadOpen out.2.1 out.2.2 (changeAad qVt qS24 qCtx) qAead
                else none
          match res with
          | some pt => { st with flag := updateAt st.flag okReg true, b96 := updateAt st.b96 ptReg pt }
          | none => { st with flag := updateAt st.flag okReg false }

/-- Standard CCA recipient handler for Hybrids 1–3 (holds `ss j`, rejects exact
challenge `(recCtx j, recAead j)`, opens all other contexts/ciphertexts with
`S.hkdfRec` + `S.aeadOpen`). -/
def recHandlerKem (S : EnvSuite) {n_rec : ℕ}
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (recAead : Fin n_rec → Bytes 112)
    (j : Fin n_rec) (qCtx : Bytes 152) (qAead : Bytes 112) : Option (Bytes 96) :=
  if qCtx = recCtx j ∧ qAead = recAead j then none
  else
    let salt := recipientKdfSalt S qCtx (recCt j)
    let km := S.hkdfRec salt (ss j)
    S.aeadOpen km.1 km.2 (recipientAad qCtx (recCt j)) qAead

/-- Standard CCA recipient handler for Hybrid 4 (`randKdf`): uses uniform
`(recKey j, recNonce j)` whenever `recipientKdfSalt S qCtx (recCt j) = recSalt j`,
else `S.hkdfRec` on `ss j`. -/
def recHandlerKdf (S : EnvSuite) {n_rec : ℕ}
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32)
    (recKm : Fin n_rec → Bytes 32 × Bytes 12) (recAead : Fin n_rec → Bytes 112)
    (j : Fin n_rec) (qCtx : Bytes 152) (qAead : Bytes 112) : Option (Bytes 96) :=
  if qCtx = recCtx j ∧ qAead = recAead j then none
  else
    let qSalt := recipientKdfSalt S qCtx (recCt j)
    let km := if qSalt = recipientKdfSalt S (recCtx j) (recCt j) then recKm j
              else S.hkdfRec qSalt (ss j)
    S.aeadOpen km.1 km.2 (recipientAad qCtx (recCt j)) qAead

/-- Ideal INT-CTXT recipient handler for Hybrid 5 (`opaqueView`): rejects any
query matching challenge `kdf_salt` (including all tampered ciphertexts on
`recCtx j`), while opening re-salted contexts via `ss j`. -/
def recHandlerOpaque (S : EnvSuite) {n_rec : ℕ}
    (recCtx : Fin n_rec → Bytes 152) (recCt : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32)
    (j : Fin n_rec) (qCtx : Bytes 152) (qAead : Bytes 112) : Option (Bytes 96) :=
  let qSalt := recipientKdfSalt S qCtx (recCt j)
  if qSalt = recipientKdfSalt S (recCtx j) (recCt j) then none
  else
    let km := S.hkdfRec qSalt (ss j)
    S.aeadOpen km.1 km.2 (recipientAad qCtx (recCt j)) qAead

/-- Standard CCA change handler for Hybrids 1–4 (holds `(chgVt j, chgKey j,
chgNonce j)`, rejects exact challenge replay, checks `view_tag`, and opens). -/
def chgHandlerReal (S : EnvSuite) {n_chg : ℕ}
    (chgCtx : Fin n_chg → Bytes 152) (salt24 : Fin n_chg → Bytes 24)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (j : Fin n_chg) (qVt : Env.Byte) (qS24 : Bytes 24) (qCtx : Bytes 152) (qAead : Bytes 112) :
    Option (Bytes 96) :=
  if qVt = (chgOut j).1 ∧ qS24 = salt24 j ∧ qCtx = chgCtx j ∧ qAead = chgAead j then none
  else if (chgOut j).1 = qVt then
    S.aeadOpen (chgOut j).2.1 (chgOut j).2.2 (changeAad qVt qS24 qCtx) qAead
  else none

/-- Ideal INT-CTXT change handler for Hybrid 5 (`opaqueView`): always rejects
forgeries on challenge `kdf_salt`s. -/
def chgHandlerOpaque {n_chg : ℕ} :
    Fin n_chg → Env.Byte → Bytes 24 → Bytes 152 → Bytes 112 → Option (Bytes 96) :=
  fun _ _ _ _ _ => none

/-! ### Exact Five Concrete Envelope Hybrids -/

/-- Hybrid 1 (`simEnv`): exact `wallet/src/envelope_v2.rs` encryption
(`encryptRecipientNote24`, `encryptChangeNote24`) and `scan_note_24` oracle. -/
def simEnv (S : EnvSuite) {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
    let pk := fun i => S.xwingPk (sk i)
    let res := fun j => S.xwingEncap (pk (P.recUser j)) (coins j)
    let ss := fun j => (res j).1
    let ct := fun j => (res j).2
    let recAead := fun j =>
      let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
      S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgOut := fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
    let chgAead := fun j =>
      S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
        (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    D.eval S
      (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
        P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
      (envInitStore pk recEnv chgEnv)

/-- Confirm `simEnv` uses the exact `encryptRecipientNote24` and
`encryptChangeNote24` functions of `wallet/src/envelope_v2.rs`. -/
theorem simEnv_matches_wallet_encryption (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (sk : Fin u → Bytes 32) (coins : Fin n_rec → Bytes 64)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24) :
    (∀ j, packRecipientEnv (S.xwingEncap (S.xwingPk (sk (P.recUser j))) (coins j)).2
      (let res := S.xwingEncap (S.xwingPk (sk (P.recUser j))) (coins j)
       let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) res.2) res.1
       S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) res.2) (P.recPt j)) =
      encryptRecipientNote24 S (P.recPt j) (P.recCtx j) (S.xwingPk (sk (P.recUser j))) (coins j)) ∧
    (∀ j,
      let chgOut := S.hkdfChg (changeKdfSalt S (P.chgCtx j) (salt24 j)) (ck (P.chgUser j))
      packChangeEnv chgOut.1 (salt24 j)
        (S.aeadSeal chgOut.2.1 chgOut.2.2 (changeAad chgOut.1 (salt24 j) (P.chgCtx j)) (P.chgPt j)) =
      encryptChangeNote24 S (P.chgPt j) (P.chgCtx j) (ck (P.chgUser j)) (salt24 j)) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Hybrid 2 (`randKemEnv`): replaces every recipient X-Wing shared secret
`ss j` with a fresh independent uniform 32-byte key. -/
def randKemEnv (S : EnvSuite) {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := fun j => (S.xwingEncap (pk (P.recUser j)) (coins j)).2
    let recAead := fun j =>
      let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
      S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgOut := fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
    let chgAead := fun j =>
      S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
        (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    D.eval S
      (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
        P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
      (envInitStore pk recEnv chgEnv)

/-- Helper computing recipient X-Wing ciphertexts under `hideRecipients`. -/
def hybridCt (S : EnvSuite) (hideRecipients : Bool) {u n_rec : ℕ}
    (pk : Fin u → Bytes 1216) (skAnon : Bytes 32) (recUser : Fin n_rec → Fin u)
    (coins : Fin n_rec → Bytes 64) : Fin n_rec → Bytes 1120 :=
  if hideRecipients then fun j => (S.xwingEncap (S.xwingPk skAnon) (coins j)).2
  else fun j => (S.xwingEncap (pk (recUser j)) (coins j)).2

/-- Hybrid 3 (`anonKemEnv`): when `hideRecipients = true`, replaces every
recipient X-Wing ciphertext by one encapsulated to a fresh anonymous key
`skAnon`; when `hideRecipients = false`, equals `randKemEnv` identically. -/
def anonKemEnv (S : EnvSuite) (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Bytes 32)).bind fun skAnon =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := hybridCt S hideRecipients pk skAnon P.recUser coins
    let recAead := fun j =>
      let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
      S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgOut := fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
    let chgAead := fun j =>
      S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
        (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    D.eval S
      (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
        P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
      (envInitStore pk recEnv chgEnv)

theorem anonKemEnv_false_eq (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u)) :
    anonKemEnv S false P D = randKemEnv S P D := by
  unfold anonKemEnv randKemEnv hybridCt
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- Hybrid 4 (`randKdfEnv`): replaces every challenge recipient `(key, nonce)`
and every challenge change `(view_tag, key, nonce)` with fresh independent
uniform bytes. -/
def randKdfEnv (S : EnvSuite) (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Bytes 32)).bind fun skAnon =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
  (uniformPMF (Fin n_rec → Bytes 32 × Bytes 12)).bind fun recKm =>
  (uniformPMF (Fin n_chg → Env.Byte × Bytes 32 × Bytes 12)).bind fun chgOut =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := hybridCt S hideRecipients pk skAnon P.recUser coins
    let recAead := fun j =>
      S.aeadSeal (recKm j).1 (recKm j).2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgAead := fun j =>
      S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
        (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    D.eval S
      (evalScanCore S sk ck P.recUser ct (recHandlerKdf S P.recCtx ct ss recKm recAead)
        P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
      (envInitStore pk recEnv chgEnv)

/-- Hybrid 5 (`opaqueEnv`): replaces every 112-byte AEAD ciphertext+tag with
fresh independent uniform `Bytes 112` and rejects all tampered challenge
envelopes. Completely independent of all private note plaintexts `(recPt, chgPt)`. -/
def opaqueEnv (S : EnvSuite) (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u)) : PMF Bool :=
  (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
  (uniformPMF (Bytes 32)).bind fun skAnon =>
  (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
  (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
  (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
  (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
  (uniformPMF (Fin n_chg → Env.Byte)).bind fun chgVt =>
  (uniformPMF (Fin n_rec → Bytes 112)).bind fun recAead =>
  (uniformPMF (Fin n_chg → Bytes 112)).bind fun chgAead =>
    let pk := fun i => S.xwingPk (sk i)
    let ct := hybridCt S hideRecipients pk skAnon P.recUser coins
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgEnv := fun j => packChangeEnv (chgVt j) (salt24 j) (chgAead j)
    D.eval S
      (evalScanCore S sk ck P.recUser ct (recHandlerOpaque S P.recCtx ct ss)
        P.chgUser chgSalt chgHandlerOpaque)
      (envInitStore pk recEnv chgEnv)

/-- **PROVED PLAINTEXT INDEPENDENCE**: `opaqueEnv` is identically equal for any
two payloads that agree on public envelope metadata (`recUser`, `recCtx`,
`chgUser`, `chgCtx`), regardless of all private note plaintexts `(recPt, chgPt)`. -/
theorem opaqueEnv_indep_plaintexts (S : EnvSuite) (hideRecipients : Bool)
    {u n_rec n_chg : ℕ} (P₁ P₂ : EnvPayload u n_rec n_chg)
    (hru : P₁.recUser = P₂.recUser) (hrc : P₁.recCtx = P₂.recCtx)
    (hcu : P₁.chgUser = P₂.chgUser) (hcc : P₁.chgCtx = P₂.chgCtx)
    (D : EnvProg (ScanCmd u)) :
    opaqueEnv S hideRecipients P₁ D = opaqueEnv S hideRecipients P₂ D := by
  unfold opaqueEnv
  simp only [hru, hrc, hcu, hcc]

/-- **PROVED RECIPIENT-IDENTITY INDEPENDENCE** (for passive / non-scan observers
with `D.onlineQueries = 0` when `hideRecipients = true`): `opaqueEnv` is
completely independent of `recUser`, `recCtx`, `recPt`, `chgUser`, `chgCtx`,
and `chgPt`. -/
theorem opaqueEnv_indep_all_passive (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P₁ P₂ : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (hpassive : D.onlineQueries = 0) :
    opaqueEnv S true P₁ D = opaqueEnv S true P₂ D := by
  have heval_indep : ∀ (p : EnvProg (ScanCmd u)) (hp : p.onlineQueries = 0)
      (on₁ on₂ : ScanCmd u → EnvStore → EnvStore) (st : EnvStore),
      p.eval S on₁ st = p.eval S on₂ st := by
    intro p
    induction p with
    | retConst _ => intros; rfl
    | retFlag _ => intros; rfl
    | localOp _ next ih => intro hp on₁ on₂ st; exact ih hp on₁ on₂ _
    | randOp _ next ih =>
      intro hp on₁ on₂ st
      simp only [EnvProg.eval]; congr 1; funext st'; exact ih hp on₁ on₂ st'
    | primOp _ next ih => intro hp on₁ on₂ st; exact ih hp on₁ on₂ _
    | branch i t e iht ihe =>
      intro hp on₁ on₂ st
      simp only [EnvProg.onlineQueries] at hp
      have ht0 : t.onlineQueries = 0 := by omega
      have he0 : e.onlineQueries = 0 := by omega
      simp only [EnvProg.eval]
      split_ifs
      · exact iht ht0 on₁ on₂ st
      · exact ihe he0 on₁ on₂ st
    | online _ _ => intro hp; simp [EnvProg.onlineQueries] at hp
  unfold opaqueEnv hybridCt
  simp only [↓reduceIte]
  congr 1; funext sk
  congr 1; funext skAnon
  congr 1; funext coins
  congr 1; funext ss
  congr 1; funext ck
  congr 1; funext salt24
  congr 1; funext chgVt
  congr 1; funext recAead
  congr 1; funext chgAead
  exact heval_indep D hpassive _ _ _

/-! ## 3. Shared Register Layout and `evenReg` Helpers -/

def evenReg (r : ℕ) : ℕ := 2 * r
def oddReg (k : ℕ) : ℕ := 2 * k + 1

theorem evenReg_inj : Function.Injective evenReg := by
  intro a b h; unfold evenReg at h; omega

theorem oddReg_ne_evenReg (k r : ℕ) : oddReg k ≠ evenReg r := by
  unfold oddReg evenReg; omega

theorem oddReg_inj {a b : ℕ} (h : oddReg a = oddReg b) : a = b := by
  unfold oddReg at h; omega

theorem oddReg_ne {a b : ℕ} (h : a ≠ b) : oddReg a ≠ oddReg b :=
  fun eq => h (oddReg_inj eq)

theorem updateAt_odd_even {α : Type} (f : ℕ → α) (k : ℕ) (v : α) (r : ℕ) :
    updateAt f (oddReg k) v (evenReg r) = f (evenReg r) :=
  updateAt_ne f (oddReg_ne_evenReg k r).symm v

theorem evenReg_eq_oddReg_iff (r k : ℕ) : (evenReg r = oddReg k) ↔ False :=
  iff_false_intro (oddReg_ne_evenReg k r).symm

theorem evenReg_eq_evenReg_iff (r d : ℕ) : (evenReg r = evenReg d) ↔ r = d :=
  ⟨fun h => evenReg_inj h, congrArg evenReg⟩

private theorem storeAgrees_updateOdd_bytes {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Env.Byte) :
    StoreAgreesOn evenReg st₁ { st₂ with bytes := updateAt st₂.bytes (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨fun r => ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h1 r

private theorem storeAgrees_updateOdd_b12 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 12) :
    StoreAgreesOn evenReg st₁ { st₂ with b12 := updateAt st₂.b12 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, fun r => ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h2 r

private theorem storeAgrees_updateOdd_b24 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 24) :
    StoreAgreesOn evenReg st₁ { st₂ with b24 := updateAt st₂.b24 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, fun r => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h3 r

private theorem storeAgrees_updateOdd_b32 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 32) :
    StoreAgreesOn evenReg st₁ { st₂ with b32 := updateAt st₂.b32 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, fun r => ?_, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h4 r

private theorem storeAgrees_updateOdd_b64 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 64) :
    StoreAgreesOn evenReg st₁ { st₂ with b64 := updateAt st₂.b64 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, fun r => ?_, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h5 r

private theorem storeAgrees_updateOdd_b96 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 96) :
    StoreAgreesOn evenReg st₁ { st₂ with b96 := updateAt st₂.b96 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, fun r => ?_, h7, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h6 r

private theorem storeAgrees_updateOdd_b112 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 112) :
    StoreAgreesOn evenReg st₁ { st₂ with b112 := updateAt st₂.b112 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, fun r => ?_, h8, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h7 r

private theorem storeAgrees_updateOdd_b152 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 152) :
    StoreAgreesOn evenReg st₁ { st₂ with b152 := updateAt st₂.b152 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun r => ?_, h9, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h8 r

private theorem storeAgrees_updateOdd_b1120 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bytes 1120) :
    StoreAgreesOn evenReg st₁ { st₂ with b1120 := updateAt st₂.b1120 (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r => ?_, h10, h11, h12⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h9 r

private theorem storeAgrees_updateOdd_flag {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (k : ℕ) (v : Bool) :
    StoreAgreesOn evenReg st₁ { st₂ with flag := updateAt st₂.flag (oddReg k) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun r => ?_⟩
  dsimp only; rw [updateAt_ne _ (oddReg_ne_evenReg k r).symm]; exact h12 r

private theorem storeAgrees_updateEven_flag {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (d : ℕ) (v : Bool) :
    StoreAgreesOn evenReg { st₁ with flag := updateAt st₁.flag d v }
      { st₂ with flag := updateAt st₂.flag (evenReg d) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun r => ?_⟩
  unfold updateAt
  by_cases hr : r = d
  · subst hr; simp
  · have hne : evenReg r ≠ evenReg d := fun eq => hr (evenReg_inj eq)
    simp [hr, hne, h12 r]

private theorem storeAgrees_updateEven_b96 {st₁ st₂ : EnvStore}
    (hag : StoreAgreesOn evenReg st₁ st₂) (d : ℕ) (v : Bytes 96) :
    StoreAgreesOn evenReg { st₁ with b96 := updateAt st₁.b96 d v }
      { st₂ with b96 := updateAt st₂.b96 (evenReg d) v } := by
  rcases hag with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, fun r => ?_, h7, h8, h9, h10, h11, h12⟩
  unfold updateAt
  by_cases hr : r = d
  · subst hr; simp
  · have hne : evenReg r ≠ evenReg d := fun eq => hr (evenReg_inj eq)
    simp [hr, hne, h6 r]

/-! ## 4. Concrete Reductions 1 & 2 (`XWingMultiINDCCA` and `XWingMultiIKCCA`) -/

/-- Disjoint odd-register slot allocation for Reductions 1 & 2:
* `b1120 (oddReg j)` (`j < n_rec`): challenge X-Wing ciphertext `ct j`
* `b32   (oddReg j)` (`j < n_rec`): challenge shared secret `ss j`
* `b112  (oddReg j)` (`j < n_rec`): built recipient AEAD ciphertext `recAead j`
* `bytes (oddReg j)` (`j < n_chg`): built change `view_tag j`
* `b24   (oddReg j)` (`j < n_chg`): sampled change `salt24 j`
* `b112  (oddReg (n_rec + j))` (`j < n_chg`): built change `chgAead j`
* `b32   (oddReg (n_rec + j))` (`j < n_chg`): derived change AEAD key `chgKey j`
* `b12   (oddReg (n_rec + j))` (`j < n_chg`): derived change AEAD nonce `chgNonce j`
* `b32   (oddReg (n_rec + n_chg + i))` (`i < u`): sampled `change_key i`
* `b32   (oddReg (n_rec + n_chg + u + j))` (`j < n_chg`): precomputed `chgSalt j`
* Scratch registers at `oddReg (r1Base + 0..7)`, strictly above all key/challenge slots. -/
def r1ChgKeySlot (n_rec j : ℕ) : ℕ := n_rec + j
def r1CkSlot (n_rec n_chg i : ℕ) : ℕ := n_rec + n_chg + i
def r1ChgSaltSlot (u n_rec n_chg j : ℕ) : ℕ := n_rec + n_chg + u + j
def r1Base (u n_rec n_chg : ℕ) : ℕ := n_rec + 2 * n_chg + u + 4

/-- Exact offline work overhead of Reduction 1 (`XWingMultiINDCCA`). -/
def indCcaOverhead (u n_rec n_chg q_D : ℕ) : ℕ :=
  u + 42 * n_rec + 32 * n_chg + (15 * n_rec + 20 * n_chg + 70) * q_D

/-- Exact offline work overhead of Reduction 2 (`XWingMultiIKCCA`). -/
def ikCcaOverhead (u n_rec n_chg q_D : ℕ) : ℕ :=
  n_rec + indCcaOverhead u n_rec n_chg q_D

/-- Reduction 1 (`R₁`) search helper for `scanRec`: checks challenge slots in
`js : List (Fin n_rec)` for `(recUser j = user ∧ ct j = qCt)` using odd scratch
registers above `base`. -/
def r1ScanRecLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (DecapCmd u)) : List (Fin n_rec) → EnvProg (DecapCmd u)
  | [] =>
      .online (.decap user (oddReg (base + 1)) (oddReg (base + 5)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 5))
        (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
         .primOp (.hkdfRec (oddReg (base + 3)) (oddReg (base + 2)) (oddReg (base + 4)) (oddReg (base + 4))) <|
         .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
           (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
        (.localOp (.setFlag (evenReg okReg) false) next)
  | j :: rest =>
      if P.recUser j = user then
        .localOp (.eqB1120 (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.localOp (.setB152 (oddReg (base + 6)) (P.recCtx j)) <|
           .localOp (.eqB152 (evenReg ctxReg) (oddReg (base + 6)) (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.localOp (.eqB112 (oddReg (base + 2)) (oddReg j.val) (oddReg (base + 5))) <|
              .branch (oddReg (base + 5))
                (.localOp (.setFlag (evenReg okReg) false) next)
                (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
                 .primOp (.hkdfRec (oddReg (base + 3)) (oddReg j.val) (oddReg (base + 4)) (oddReg (base + 4))) <|
                 .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
                   (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next))
             (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
              .primOp (.hkdfRec (oddReg (base + 3)) (oddReg j.val) (oddReg (base + 4)) (oddReg (base + 4))) <|
              .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
                (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next))
          (r1ScanRecLoop P user ctxReg okReg ptReg base next rest)
      else
        r1ScanRecLoop P user ctxReg okReg ptReg base next rest

/-- Reduction 1 (`R₁`) search helper for `scanChg`. -/
def r1ScanChgLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (DecapCmd u)) : List (Fin n_chg) → EnvProg (DecapCmd u)
  | [] =>
      let ckSlot := oddReg (r1CkSlot n_rec n_chg user.val)
      .primOp (.hkdfChg (oddReg (base + 3)) ckSlot (oddReg (base + 6)) (oddReg (base + 4)) (oddReg (base + 4))) <|
      .localOp (.eqByte (oddReg (base + 6)) (oddReg (base + 1)) (oddReg (base + 5))) <|
      .branch (oddReg (base + 5))
        (.primOp (.openChg (oddReg (base + 4)) (oddReg (base + 4)) (oddReg (base + 1))
          (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
        (.localOp (.setFlag (evenReg okReg) false) next)
  | j :: rest =>
      if P.chgUser j = user then
        let saltSlot := oddReg (r1ChgSaltSlot u n_rec n_chg j.val)
        let kSlot := oddReg (r1ChgKeySlot n_rec j.val)
        .localOp (.eqB32 (oddReg (base + 3)) saltSlot (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.localOp (.eqByte (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.localOp (.eqB24 (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
              .branch (oddReg (base + 5))
                (.localOp (.setB152 (oddReg (base + 6)) (P.chgCtx j)) <|
                 .localOp (.eqB152 (evenReg ctxReg) (oddReg (base + 6)) (oddReg (base + 5))) <|
                 .branch (oddReg (base + 5))
                   (.localOp (.eqB112 (oddReg (base + 2)) kSlot (oddReg (base + 5))) <|
                    .branch (oddReg (base + 5))
                      (.localOp (.setFlag (evenReg okReg) false) next)
                      (.primOp (.openChg kSlot kSlot
                        (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                        (evenReg okReg) (evenReg ptReg)) next))
                   (.primOp (.openChg kSlot kSlot
                     (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                     (evenReg okReg) (evenReg ptReg)) next))
                (.primOp (.openChg kSlot kSlot
                  (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                  (evenReg okReg) (evenReg ptReg)) next))
             (.localOp (.setFlag (evenReg okReg) false) next))
          (r1ScanChgLoop P user ctxReg okReg ptReg base next rest)
      else
        r1ScanChgLoop P user ctxReg okReg ptReg base next rest

/-- Translate one `ScanCmd u` into `DecapCmd u` for Reductions 1 & 2. -/
def r1TranslateScan {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg) (base : ℕ) :
    ScanCmd u → EnvProg (DecapCmd u) → EnvProg (DecapCmd u)
  | .scanRec user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackRec (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (r1ScanRecLoop P user ctxReg okReg ptReg base next (List.finRange n_rec))
        (.localOp (.setFlag (evenReg okReg) false) next)
  | .scanChg user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackChg (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1))
        (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (.primOp (.chgKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
         r1ScanChgLoop P user ctxReg okReg ptReg base next (List.finRange n_chg))
        (.localOp (.setFlag (evenReg okReg) false) next)

/-- Reduction 1 (`R₁`) concrete `EnvProg (DecapCmd u)`:
1. Builds `n_rec` recipient envelopes in even `b1248 (evenReg j)` from odd `ct, ss`.
2. Samples `u` change keys `ck i` in odd `b32 (oddReg (r1CkSlot n_rec n_chg i))`.
3. Samples `n_chg` salts `salt24 j` in odd `b24 (oddReg j)` and builds `n_chg`
   change envelopes in even `b152 (evenReg j)`.
4. Executes `compileProg evenReg (r1TranslateScan P base) D`. -/
def r1Prog {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) : EnvProg (DecapCmd u) :=
  let base := r1Base u n_rec n_chg
  let buildRec : Fin n_rec → EnvProg (DecapCmd u) → EnvProg (DecapCmd u) := fun j next =>
    .localOp (.setB152 (oddReg (base + 0)) (P.recCtx j)) <|
    .localOp (.setB96 (oddReg (base + 0)) (P.recPt j)) <|
    .primOp (.recKdfSalt (oddReg (base + 0)) (oddReg j.val) (oddReg (base + 1))) <|
    .primOp (.hkdfRec (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 2)) (oddReg (base + 2))) <|
    .primOp (.sealRec (oddReg (base + 2)) (oddReg (base + 2)) (oddReg (base + 0))
      (oddReg j.val) (oddReg (base + 0)) (oddReg j.val)) <|
    .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next
  let buildChg : Fin n_chg → EnvProg (DecapCmd u) → EnvProg (DecapCmd u) := fun j next =>
    let kSlot := oddReg (r1ChgKeySlot n_rec j.val)
    let ckSlot := oddReg (r1CkSlot n_rec n_chg (P.chgUser j).val)
    let saltSlot := oddReg (r1ChgSaltSlot u n_rec n_chg j.val)
    .localOp (.setB152 (oddReg (base + 0)) (P.chgCtx j)) <|
    .localOp (.setB96 (oddReg (base + 0)) (P.chgPt j)) <|
    .primOp (.chgKdfSalt (oddReg (base + 0)) (oddReg j.val) saltSlot) <|
    .primOp (.hkdfChg saltSlot ckSlot (oddReg j.val) kSlot kSlot) <|
    .primOp (.sealChg kSlot kSlot (oddReg j.val) (oddReg j.val) (oddReg (base + 0))
      (oddReg (base + 0)) kSlot) <|
    .primOp (.packChg (oddReg j.val) (oddReg j.val) kSlot (evenReg j.val)) next
  forFin n_rec buildRec <|
  sampleFin u (fun i => .randB32 (oddReg (r1CkSlot n_rec n_chg i.val))) <|
  sampleFin n_chg (fun j => .randB24 (oddReg j.val)) <|
  forFin n_chg buildChg <|
  compileProg evenReg (r1TranslateScan P base) D

/-- Reduction 2 (`R₂`) concrete `EnvProg (DecapCmd u)` for `XWingMultiIKCCA`:
samples fresh uniform `ss j` into `oddReg j` and runs `r1Prog P D`. -/
def r2Prog {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) : EnvProg (DecapCmd u) :=
  sampleFin n_rec (fun j => .randB32 (oddReg j.val)) (r1Prog P D)

/-! ### Cost Bounds for Reductions 1 & 2 -/

private theorem r1ScanRecLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (DecapCmd u))
    (js : List (Fin n_rec)) :
    (r1ScanRecLoop P user ctxReg okReg ptReg base next js).work ≤
      15 * js.length + 50 + next.work ∧
    (r1ScanRecLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      1 + next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r1ScanRecLoop, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks, List.length_nil]
    omega
  | cons j rest ih =>
    simp only [r1ScanRecLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]
      omega
    · omega

private theorem r1ScanChgLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (DecapCmd u))
    (js : List (Fin n_chg)) :
    (r1ScanChgLoop P user ctxReg okReg ptReg base next js).work ≤
      20 * js.length + 40 + next.work ∧
    (r1ScanChgLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r1ScanChgLoop, EnvProg.work, EnvProg.onlineQueries, primCost, List.length_nil]
    omega
  | cons j rest ih =>
    simp only [r1ScanChgLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries, primCost]
      omega
    · omega

theorem r1Prog_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) :
    (r1Prog P D).work ≤ D.work + indCcaOverhead u n_rec n_chg D.onlineQueries ∧
    (r1Prog P D).onlineQueries ≤ D.onlineQueries := by
  unfold r1Prog indCcaOverhead
  have htr : ∀ cmd next,
      (r1TranslateScan P (r1Base u n_rec n_chg) cmd next).work ≤
        (15 * n_rec + 20 * n_chg + 70) + next.work ∧
      (r1TranslateScan P (r1Base u n_rec n_chg) cmd next).onlineQueries ≤
        1 + next.onlineQueries := by
    intro cmd next
    cases cmd with
    | scanRec user ctxReg envReg okReg ptReg =>
      have hl := r1ScanRecLoop_cost P user ctxReg okReg ptReg (r1Base u n_rec n_chg) next (List.finRange n_rec)
      rw [List.length_finRange] at hl
      simp only [r1TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost]
      omega
    | scanChg user ctxReg envReg okReg ptReg =>
      have hl := r1ScanChgLoop_cost P user ctxReg okReg ptReg (r1Base u n_rec n_chg) next (List.finRange n_chg)
      rw [List.length_finRange] at hl
      simp only [r1TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]
      omega
  let pComp := compileProg evenReg (r1TranslateScan P (r1Base u n_rec n_chg)) D
  let pChg := forFin n_chg
    (fun j next =>
      .localOp (.setB152 (oddReg (r1Base u n_rec n_chg + 0)) (P.chgCtx j)) <|
      .localOp (.setB96 (oddReg (r1Base u n_rec n_chg + 0)) (P.chgPt j)) <|
      .primOp (.chgKdfSalt (oddReg (r1Base u n_rec n_chg + 0)) (oddReg j.val)
        (oddReg (r1ChgSaltSlot u n_rec n_chg j.val))) <|
      .primOp (.hkdfChg (oddReg (r1ChgSaltSlot u n_rec n_chg j.val))
        (oddReg (r1CkSlot n_rec n_chg (P.chgUser j).val)) (oddReg j.val)
        (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (r1ChgKeySlot n_rec j.val))) <|
      .primOp (.sealChg (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (r1ChgKeySlot n_rec j.val))
        (oddReg j.val) (oddReg j.val) (oddReg (r1Base u n_rec n_chg + 0))
        (oddReg (r1Base u n_rec n_chg + 0)) (oddReg (r1ChgKeySlot n_rec j.val))) <|
      .primOp (.packChg (oddReg j.val) (oddReg j.val) (oddReg (r1ChgKeySlot n_rec j.val)) (evenReg j.val)) next)
    pComp
  let pS24 := sampleFin n_chg (fun j => .randB24 (oddReg j.val)) pChg
  let pCk := sampleFin u (fun i => .randB32 (oddReg (r1CkSlot n_rec n_chg i.val))) pS24
  have hc := compileProg_cost evenReg (r1TranslateScan P (r1Base u n_rec n_chg))
    (15 * n_rec + 20 * n_chg + 70) 1 (fun c n => (htr c n).1) (fun c n => (htr c n).2) D
  have hchg := forFin_cost n_chg
    (fun j next =>
      .localOp (.setB152 (oddReg (r1Base u n_rec n_chg + 0)) (P.chgCtx j)) <|
      .localOp (.setB96 (oddReg (r1Base u n_rec n_chg + 0)) (P.chgPt j)) <|
      .primOp (.chgKdfSalt (oddReg (r1Base u n_rec n_chg + 0)) (oddReg j.val)
        (oddReg (r1ChgSaltSlot u n_rec n_chg j.val))) <|
      .primOp (.hkdfChg (oddReg (r1ChgSaltSlot u n_rec n_chg j.val))
        (oddReg (r1CkSlot n_rec n_chg (P.chgUser j).val)) (oddReg j.val)
        (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (r1ChgKeySlot n_rec j.val))) <|
      .primOp (.sealChg (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (r1ChgKeySlot n_rec j.val))
        (oddReg j.val) (oddReg j.val) (oddReg (r1Base u n_rec n_chg + 0))
        (oddReg (r1Base u n_rec n_chg + 0)) (oddReg (r1ChgKeySlot n_rec j.val))) <|
      .primOp (.packChg (oddReg j.val) (oddReg j.val) (oddReg (r1ChgKeySlot n_rec j.val)) (evenReg j.val)) next)
    31 0 (by intro j p; simp [EnvProg.work, primCost, sha256Blocks]; omega)
    (by intro j p; simp [EnvProg.onlineQueries])
    pComp
  have hs24 := sampleFin_cost n_chg (fun j => .randB24 (oddReg j.val)) pChg
  have hsck := sampleFin_cost u (fun i => .randB32 (oddReg (r1CkSlot n_rec n_chg i.val))) pS24
  have hrec := forFin_cost n_rec
    (fun j next =>
      .localOp (.setB152 (oddReg (r1Base u n_rec n_chg + 0)) (P.recCtx j)) <|
      .localOp (.setB96 (oddReg (r1Base u n_rec n_chg + 0)) (P.recPt j)) <|
      .primOp (.recKdfSalt (oddReg (r1Base u n_rec n_chg + 0)) (oddReg j.val) (oddReg (r1Base u n_rec n_chg + 1))) <|
      .primOp (.hkdfRec (oddReg (r1Base u n_rec n_chg + 1)) (oddReg j.val)
        (oddReg (r1Base u n_rec n_chg + 2)) (oddReg (r1Base u n_rec n_chg + 2))) <|
      .primOp (.sealRec (oddReg (r1Base u n_rec n_chg + 2)) (oddReg (r1Base u n_rec n_chg + 2))
        (oddReg (r1Base u n_rec n_chg + 0)) (oddReg j.val) (oddReg (r1Base u n_rec n_chg + 0)) (oddReg j.val)) <|
      .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next)
    42 0 (by intro j p; simp [EnvProg.work, primCost, sha256Blocks]; omega)
    (by intro j p; simp [EnvProg.onlineQueries])
    pCk
  dsimp only [pCk, pS24, pChg, pComp] at hrec hsck hs24 hchg hc ⊢
  exact ⟨by omega, by omega⟩

theorem r2Prog_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (D : EnvProg (ScanCmd u)) :
    (r2Prog P D).work ≤ D.work + ikCcaOverhead u n_rec n_chg D.onlineQueries ∧
    (r2Prog P D).onlineQueries ≤ D.onlineQueries := by
  unfold r2Prog ikCcaOverhead
  have h1 := r1Prog_cost P D
  have hs := sampleFin_cost n_rec (fun j => .randB32 (oddReg j.val)) (r1Prog P D)
  omega

/-! ### Exact Semantics Proofs for Reductions 1 & 2 -/

/-- Invariant on the odd reduction registers during `compileProg evenReg (r1TranslateScan ...) D`. -/
def R1Inv (_S : EnvSuite) {u n_rec n_chg : ℕ} (_P : EnvPayload u n_rec n_chg)
    (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32) (recAead : Fin n_rec → Bytes 112)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24)
    (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (st : EnvStore) : Prop :=
  (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
  (∀ j : Fin n_rec, st.b32 (oddReg j.val) = ss j) ∧
  (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
  (∀ i : Fin u, st.b32 (oddReg (r1CkSlot n_rec n_chg i.val)) = ck i) ∧
  (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
  (∀ j : Fin n_chg, st.bytes (oddReg j.val) = (chgOut j).1) ∧
  (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
  (∀ j : Fin n_chg, st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
  (∀ j : Fin n_chg, st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
  (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgSaltSlot u n_rec n_chg j.val)) = chgSalt j)

private theorem r1Inv_preservesOff (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st st' : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (hpres : StorePreservesOff evenReg st st') :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st' := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases hpres with ⟨p1, p2, p3, p4, _, _, p7, _, p9, _, _, _⟩
  refine ⟨fun j => by rw [p9 _ (oddReg_ne_evenReg _)]; exact a1 j,
          fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a2 j,
          fun j => by rw [p7 _ (oddReg_ne_evenReg _)]; exact a3 j,
          fun i => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a4 i,
          fun j => by rw [p3 _ (oddReg_ne_evenReg _)]; exact a5 j,
          fun j => by rw [p1 _ (oddReg_ne_evenReg _)]; exact a6 j,
          fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a7 j,
          fun j => by rw [p2 _ (oddReg_ne_evenReg _)]; exact a8 j,
          fun j => by rw [p7 _ (oddReg_ne_evenReg _)]; exact a9 j,
          fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a10 j⟩

private theorem r1Inv_scratch_bytes (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Env.Byte) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with bytes := updateAt st.bytes (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨a1, a2, a3, a4, a5, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a6 j, a7, a8, a9, a10⟩

private theorem r1Inv_scratch_b12 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Bytes 12) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b12 := updateAt st.b12 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨a1, a2, a3, a4, a5, a6, a7, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a8 j, a9, a10⟩

private theorem r1Inv_scratch_b24 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Bytes 24) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b24 := updateAt st.b24 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨a1, a2, a3, a4, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a5 j, a6, a7, a8, a9, a10⟩

private theorem r1Inv_scratch_b32 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Bytes 32) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b32 := updateAt st.b32 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨a1, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a2 j,
    a3, fun i => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1CkSlot; omega))]; exact a4 i,
    a5, a6, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a7 j,
    a8, a9, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgSaltSlot; omega))]; exact a10 j⟩

private theorem r1Inv_scratch_b112 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Bytes 112) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b112 := updateAt st.b112 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨a1, a2, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a3 j,
    a4, a5, a6, a7, a8, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a9 j, a10⟩

private theorem r1Inv_scratch_b152 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (v : Bytes 152) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b152 := updateAt st.b152 (oddReg k) v } := hinv

private theorem r1Inv_scratch_b1120 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r1Base u n_rec n_chg ≤ k) (v : Bytes 1120) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b1120 := updateAt st.b1120 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  unfold r1Base at hk
  exact ⟨fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a1 j, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

private theorem r1Inv_scratch_flag (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (v : Bool) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with flag := updateAt st.flag (oddReg k) v } := hinv

private theorem r1Inv_even_flag (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (d : ℕ) (v : Bool) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with flag := updateAt st.flag (evenReg d) v } := hinv

private theorem r1Inv_even_b96 (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    {ct ss recAead ck salt24 chgSalt chgOut chgAead} {st : EnvStore}
    (hinv : R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st)
    (d : ℕ) (v : Bytes 96) :
    R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead
      { st with b96 := updateAt st.b96 (evenReg d) v } := hinv

private theorem eval_r1ScanRecLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (recAead : Fin n_rec → Bytes 112)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24)
    (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qCt : Bytes 1120) (qAead : Bytes 112)
    (next : EnvProg (DecapCmd u)) (next_res : PMF Bool)
    (st₁ : EnvStore)
    (js : List (Fin n_rec))
    (hPrior : ∀ j : Fin n_rec, j ∉ js → ¬ (P.recUser j = user ∧ ct j = qCt)) :
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st₂ →
      st₂.b1120 (oddReg (r1Base u n_rec n_chg + 1)) = qCt →
      st₂.b112 (oddReg (r1Base u n_rec n_chg + 2)) = qAead →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.recUser j = user ∧ ct j = qCt)) with
          | some j => recHandlerKem S P.recCtx ct ss recAead j (st₁.b152 ctxReg) qAead
          | none =>
              let s := S.xwingDecap (sk user) qCt
              let km := S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) s
              S.aeadOpen km.1 km.2 (recipientAad (st₁.b152 ctxReg) qCt) qAead
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st₂' →
        next.eval S (decapOracle S P.recUser sk ct) st₂' = next_res) →
      (r1ScanRecLoop P user ctxReg okReg ptReg (r1Base u n_rec n_chg) next js).eval S
        (decapOracle S P.recUser sk ct) st₂ = next_res := by
  set B := r1Base u n_rec n_chg
  induction js with
  | nil =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hnone : ¬ ∃ j : Fin n_rec, P.recUser j = user ∧ ct j = qCt := by
      rintro ⟨j, hj⟩; exact hPrior j (by simp) hj
    simp only [r1ScanRecLoop, EnvProg.eval, decapOracle, hqCt, hnone, ↓reduceIte,
      updateAt_self, evalPrim]
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    have hne1 : oddReg (B + 2) ≠ oddReg (B + 3) := oddReg_ne (by omega)
    simp only [hctx, hqAead, updateAt_self, updateAt_ne _ hne1]
    cases hopen : S.aeadOpen
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).1
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).2
        (recipientAad (st₁.b152 ctxReg) qCt) qAead with
    | none =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P
          (r1Inv_scratch_b32 S P hinv (B + 2) (by omega) _) (B + 3) (by omega) _)
          (B + 4) (by omega) _) (B + 4) (by omega) _
    | some pt =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P
          (r1Inv_scratch_b32 S P hinv (B + 2) (by omega) _) (B + 3) (by omega) _)
          (B + 4) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    by_cases hu : P.recUser j = user
    · simp only [r1ScanRecLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqCt, hinv.1 j, updateAt_self]
      by_cases hct : ct j = qCt
      · have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) = some j := by
          simp [hu, hct]
        simp only [hct, decide_true, ↓reduceIte,
          updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqAead, hinv.2.2.1 j]
        by_cases hc : st₁.b152 ctxReg = P.recCtx j
        · simp only [hc, decide_true, ↓reduceIte]
          by_cases ha : qAead = recAead j
          · simp only [ha, decide_true, ↓reduceIte]
            refine hnext _ ?_ hinv
            simp only [hfind, recHandlerKem, hc, ha, and_self, ↓reduceIte, StoreAgreesOn, updateAt,
              evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
              hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
          · have hnot : ¬ (st₁.b152 ctxReg = P.recCtx j ∧ qAead = recAead j) := fun h => ha h.2
            simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, evalPrim,
              updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqCt, hqAead,
              updateAt_self, updateAt_ne _ (oddReg_ne (show j.val ≠ B + 3 by unfold B r1Base; omega)),
              hinv.2.1 j]
            cases hopen : S.aeadOpen
                (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).1
                (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).2
                (recipientAad (st₁.b152 ctxReg) qCt) qAead with
            | none =>
              refine hnext _ ?_ ?_
              · simp only [hfind, recHandlerKem, hnot, ↓reduceIte, hct, hopen,
                  StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P hinv
                  (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
            | some pt =>
              refine hnext _ ?_ ?_
              · simp only [hfind, recHandlerKem, hnot, ↓reduceIte, hct, hopen,
                  StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P hinv
                  (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, evalPrim,
            updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqCt, hqAead,
            updateAt_self, updateAt_ne _ (oddReg_ne (show j.val ≠ B + 3 by unfold B r1Base; omega)),
            hinv.2.1 j]
          cases hopen : S.aeadOpen
              (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).1
              (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).2
              (recipientAad (st₁.b152 ctxReg) qCt) qAead with
          | none =>
            refine hnext _ ?_ ?_
            · simp only [hfind, recHandlerKem, hc, false_and, ↓reduceIte, hct, hopen,
                StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P hinv
                (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
          | some pt =>
            refine hnext _ ?_ ?_
            · simp only [hfind, recHandlerKem, hc, false_and, ↓reduceIte, hct, hopen,
                StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_b32 S P hinv
                (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
      · have hne : qCt ≠ ct j := fun eq => hct eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih (fun j' hj' => ?_) _ (storeAgrees_updateOdd_flag hag _ _) hinv hqCt hqAead ?_
        · by_cases heq : j' = j
          · subst heq; exact fun hc => hct hc.2
          · exact hPrior j' (by simp [heq, hj'])
        · intro st₂'
          have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
              rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by
            simp [hct]
          simpa only [hfind] using hnext st₂'
    · simp only [r1ScanRecLoop, hu, ↓reduceIte]
      refine ih (fun j' hj' => ?_) st₂ hag hinv hqCt hqAead ?_
      · by_cases heq : j' = j
        · subst heq; exact fun hc => hu hc.1
        · exact hPrior j' (by simp [heq, hj'])
      · intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
            rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by
          simp [hu]
        simpa only [hfind] using hnext st₂'

private theorem eval_r1ScanChgLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (recAead : Fin n_rec → Bytes 112)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24)
    (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qVt : Env.Byte) (qS24 : Bytes 24) (qAead : Bytes 112) (qSalt : Bytes 32)
    (next : EnvProg (DecapCmd u)) (next_res : PMF Bool)
    (st₁ : EnvStore)
    (js : List (Fin n_chg)) :
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st₂ →
      st₂.bytes (oddReg (r1Base u n_rec n_chg + 1)) = qVt →
      st₂.b24 (oddReg (r1Base u n_rec n_chg + 1)) = qS24 →
      st₂.b112 (oddReg (r1Base u n_rec n_chg + 2)) = qAead →
      st₂.b32 (oddReg (r1Base u n_rec n_chg + 3)) = qSalt →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.chgUser j = user ∧ chgSalt j = qSalt)) with
          | some j => chgHandlerReal S P.chgCtx salt24 chgOut chgAead j qVt qS24 (st₁.b152 ctxReg) qAead
          | none =>
              let out := S.hkdfChg qSalt (ck user)
              if out.1 = qVt then
                S.aeadOpen out.2.1 out.2.2 (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead
              else none
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st₂' →
        next.eval S (decapOracle S P.recUser sk ct) st₂' = next_res) →
      (r1ScanChgLoop P user ctxReg okReg ptReg (r1Base u n_rec n_chg) next js).eval S
        (decapOracle S P.recUser sk ct) st₂ = next_res := by
  set B := r1Base u n_rec n_chg
  have hctx_eq : ∀ st₂, StoreAgreesOn evenReg st₁ st₂ → st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg :=
    fun _ hag => hag.2.2.2.2.2.2.2.1 ctxReg
  induction js with
  | nil =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    have hck : st₂.b32 (oddReg (r1CkSlot n_rec n_chg user.val)) = ck user := hinv.2.2.2.1 user
    have hne_vt : oddReg (B + 1) ≠ oddReg (B + 6) := oddReg_ne (by omega)
    simp only [r1ScanChgLoop, EnvProg.eval, evalPrim, evalLocal, hqSalt, hck, updateAt_self,
      updateAt_ne _ hne_vt, hqVt]
    by_cases hvt : (S.hkdfChg qSalt (ck user)).1 = qVt
    · simp only [hvt, decide_true, ↓reduceIte, hqS24, hctx_eq st₂ hag, hqAead]
      cases hopen : S.aeadOpen (S.hkdfChg qSalt (ck user)).2.1 (S.hkdfChg qSalt (ck user)).2.2
          (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead with
      | none =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_bytes S P hinv
            (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
      | some pt =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_bytes S P hinv
            (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
    · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hvt, ↓reduceIte, StoreAgreesOn, updateAt,
          evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r1Inv_scratch_b12 S P (r1Inv_scratch_b32 S P (r1Inv_scratch_bytes S P hinv
          (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    by_cases hu : P.chgUser j = user
    · simp only [r1ScanChgLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqSalt,
        hinv.2.2.2.2.2.2.2.2.2 j, updateAt_self]
      by_cases hs : chgSalt j = qSalt
      · have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) = some j := by
          simp [hu, hs]
        simp only [hs, decide_true, ↓reduceIte, hqVt, hinv.2.2.2.2.2.1 j]
        by_cases hvt : qVt = (chgOut j).1
        · simp only [hvt, decide_true, ↓reduceIte, hqS24, hinv.2.2.2.2.1 j]
          have hopen_branch : ∀ (st_mid : EnvStore),
              StoreAgreesOn evenReg st₁ st_mid →
              R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead st_mid →
              st_mid.bytes (oddReg (B + 1)) = qVt →
              st_mid.b24 (oddReg (B + 1)) = qS24 →
              st_mid.b112 (oddReg (B + 2)) = qAead →
              ¬ (qVt = (chgOut j).1 ∧ qS24 = salt24 j ∧ st₁.b152 ctxReg = P.chgCtx j ∧ qAead = chgAead j) →
              (EnvProg.primOp (.openChg (oddReg (r1ChgKeySlot n_rec j.val))
                (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (B + 1)) (oddReg (B + 1))
                (evenReg ctxReg) (oddReg (B + 2)) (evenReg okReg) (evenReg ptReg)) next).eval S
                (decapOracle S P.recUser sk ct) st_mid = next_res := by
            intro st_mid hag_m hinv_m hmVt hmS24 hmAead hnotreplay
            simp only [EnvProg.eval, evalPrim, hinv_m.2.2.2.2.2.2.1 j, hinv_m.2.2.2.2.2.2.2.1 j,
              hmVt, hmS24, hctx_eq st_mid hag_m, hmAead]
            cases hopen : S.aeadOpen (chgOut j).2.1 (chgOut j).2.2
                (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead with
            | none =>
              refine hnext _ ?_ hinv_m
              simp only [hfind, chgHandlerReal, hnotreplay, ↓reduceIte]
              simp only [hvt.symm, ↓reduceIte, hopen]
              exact storeAgrees_updateEven_flag hag_m _ _
            | some pt =>
              refine hnext _ ?_ hinv_m
              simp only [hfind, chgHandlerReal, hnotreplay, ↓reduceIte]
              simp only [hvt.symm, ↓reduceIte, hopen]
              exact storeAgrees_updateEven_b96 (storeAgrees_updateEven_flag hag_m _ _) _ _
          by_cases hs24 : qS24 = salt24 j
          · simp only [hs24, decide_true, ↓reduceIte,
              updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx_eq st₂ hag]
            by_cases hctx : st₁.b152 ctxReg = P.chgCtx j
            · simp only [hctx, decide_true, ↓reduceIte, hqAead, hinv.2.2.2.2.2.2.2.2.1 j]
              by_cases ha : qAead = chgAead j
              · simp only [ha, decide_true, ↓reduceIte]
                refine hnext _ ?_ hinv
                simp only [hfind, chgHandlerReal, hvt, hs24, hctx, ha, and_self, ↓reduceIte,
                  StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => ha hc.2.2.2)
                simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · simp only [hctx, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => hctx hc.2.2.1)
              simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
          · simp only [hs24, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => hs24 hc.2.1)
            simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
              hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hvt' : (chgOut j).1 ≠ qVt := fun eq => hvt eq.symm
          refine hnext _ ?_ hinv
          simp only [hfind, chgHandlerReal, hvt, hvt', false_and, ↓reduceIte,
            StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · have hne : qSalt ≠ chgSalt j := fun eq => hs eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih _ (storeAgrees_updateOdd_flag hag _ _) hinv hqVt hqS24 hqAead hqSalt ?_
        intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
            rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by
          simp [hs]
        simpa only [hfind] using hnext st₂'
    · simp only [r1ScanChgLoop, hu, ↓reduceIte]
      refine ih st₂ hag hinv hqVt hqS24 hqAead hqSalt ?_
      intro st₂'
      have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
          rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by
        simp [hu]
      simpa only [hfind] using hnext st₂'

/-! ### Generic PMF and Loop Semantics Lemmas -/

theorem yes_uniform_bind {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    yes ((uniformPMF α).bind f) = (∑ x : α, yes (f x)) / (Fintype.card α : ℝ) := by
  unfold yes
  rw [PMF.bind_apply, tsum_fintype]
  have hne : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (∑ x : α, (uniformPMF α) x * (f x) true) =
      (Fintype.card α : ENNReal)⁻¹ * ∑ x : α, (f x) true := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [uniformPMF_apply]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), inv_mul_eq_div]

theorem abs_yes_uniform_bind_le {α : Type} [Fintype α] [Nonempty α]
    (f g : α → PMF Bool) (B : ℝ) (h : ∀ x, |yes (f x) - yes (g x)| ≤ B) :
    |yes ((uniformPMF α).bind f) - yes ((uniformPMF α).bind g)| ≤ B := by
  rw [yes_uniform_bind, yes_uniform_bind, ← sub_div, ← Finset.sum_sub_distrib]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ x : α, (yes (f x) - yes (g x))|
      ≤ ∑ x : α, |yes (f x) - yes (g x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : α, B := Finset.sum_le_sum (fun x _ => h x)
    _ = B * (Fintype.card α : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem uniformPMF_fin_prod {n : ℕ} {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : (Fin n → α × β) → PMF Bool) :
    (uniformPMF (Fin n → α × β)).bind f =
    (uniformPMF (Fin n → α)).bind fun a =>
    (uniformPMF (Fin n → β)).bind fun b =>
      f (fun i => (a i, b i)) := by
  let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
    { toFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun g => by funext i; exact Prod.eta (g i)
      right_inv := fun p => by cases p; rfl }
  have hcard : (Fintype.card (Fin n → α × β) : ENNReal) =
      (Fintype.card (Fin n → α) : ENNReal) * (Fintype.card (Fin n → β) : ENNReal) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  ext b
  simp only [PMF.bind_apply, tsum_fintype, uniformPMF_apply]
  have hsum : (∑ x : Fin n → α × β,
      (Fintype.card (Fin n → α × β) : ENNReal)⁻¹ * f x b) =
      ∑ p : (Fin n → α) × (Fin n → β),
        (Fintype.card (Fin n → α × β) : ENNReal)⁻¹ * f (e.symm p) b := by
    refine Fintype.sum_equiv e _ _ (fun x => by simp [e])
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hcard, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  rfl

theorem eval_forFin_inv {OnCmd : Type} (S : EnvSuite) (on : OnCmd → EnvStore → EnvStore)
    (m : ℕ) (step : Fin m → EnvProg OnCmd → EnvProg OnCmd)
    (Inv : ℕ → EnvStore → Prop)
    (hstep : ∀ (i : Fin m) (p : EnvProg OnCmd) (st : EnvStore),
      Inv i.val st → ∃ st', (step i p).eval S on st = p.eval S on st' ∧ Inv (i.val + 1) st')
    (next : EnvProg OnCmd) (res : PMF Bool) (st : EnvStore)
    (h0 : Inv 0 st)
    (hnext : ∀ st', Inv m st' → next.eval S on st' = res) :
    (forFin m step next).eval S on st = res := by
  induction m generalizing Inv st with
  | zero => exact hnext st h0
  | succ m ih =>
    rcases hstep 0 (forFin m (fun i => step i.succ) next) st h0 with ⟨st₁, heq, h1⟩
    simp only [forFin, heq]
    exact ih (fun i => step i.succ) (fun k s => Inv (k + 1) s)
      (fun i p s hs => hstep i.succ p s hs) st₁ h1 (fun s hs => hnext s hs)

theorem eval_sampleFin_b32 {OnCmd : Type} (S : EnvSuite) (on : OnCmd → EnvStore → EnvStore)
    (m : ℕ) (slot : Fin m → ℕ) (hinj : Function.Injective slot)
    (next : EnvProg OnCmd) (res : (Fin m → Bytes 32) → PMF Bool) (st : EnvStore)
    (hnext : ∀ (xs : Fin m → Bytes 32) (st' : EnvStore),
      (∀ i : Fin m, st'.b32 (slot i) = xs i) →
      (∀ r, (∀ i : Fin m, r ≠ slot i) → st'.b32 r = st.b32 r) →
      { st' with b32 := st.b32 } = st →
      next.eval S on st' = res xs) :
    (sampleFin m (fun i => .randB32 (slot i)) next).eval S on st =
    (uniformPMF (Fin m → Bytes 32)).bind res := by
  induction m generalizing st with
  | zero =>
    rw [uniformPMF_fin0]
    simp only [sampleFin]
    exact hnext Fin.elim0 st (fun i => Fin.elim0 i) (fun _ _ => rfl) rfl
  | succ m ih =>
    rw [uniformPMF_fin_succ]
    simp only [sampleFin, EnvProg.eval, evalRand, PMF.bind_map]
    congr 1; funext v0
    refine ih (fun i => slot i.succ) (fun a b h => Fin.succ_injective _ (hinj h))
      (fun rest => res (Fin.cons v0 rest))
      { st with b32 := updateAt st.b32 (slot 0) v0 } ?_
    intro rest st' hslot hoff hrest
    refine hnext (Fin.cons v0 rest) st' ?_ ?_ ?_
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [hoff (slot 0) (fun j heq => Fin.succ_ne_zero j (hinj heq.symm))]
        dsimp only; rw [updateAt_self]; rfl
      · intro j; exact hslot j
    · intro r hr
      rw [hoff r (fun j => hr j.succ)]
      dsimp only; rw [updateAt_ne _ (hr 0)]
    · cases st; cases st'; simp only [EnvStore.mk.injEq] at hrest ⊢
      exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, trivial, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
             hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
             hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2⟩

theorem eval_sampleFin_b24 {OnCmd : Type} (S : EnvSuite) (on : OnCmd → EnvStore → EnvStore)
    (m : ℕ) (slot : Fin m → ℕ) (hinj : Function.Injective slot)
    (next : EnvProg OnCmd) (res : (Fin m → Bytes 24) → PMF Bool) (st : EnvStore)
    (hnext : ∀ (xs : Fin m → Bytes 24) (st' : EnvStore),
      (∀ i : Fin m, st'.b24 (slot i) = xs i) →
      (∀ r, (∀ i : Fin m, r ≠ slot i) → st'.b24 r = st.b24 r) →
      { st' with b24 := st.b24 } = st →
      next.eval S on st' = res xs) :
    (sampleFin m (fun i => .randB24 (slot i)) next).eval S on st =
    (uniformPMF (Fin m → Bytes 24)).bind res := by
  induction m generalizing st with
  | zero =>
    rw [uniformPMF_fin0]
    simp only [sampleFin]
    exact hnext Fin.elim0 st (fun i => Fin.elim0 i) (fun _ _ => rfl) rfl
  | succ m ih =>
    rw [uniformPMF_fin_succ]
    simp only [sampleFin, EnvProg.eval, evalRand, PMF.bind_map]
    congr 1; funext v0
    refine ih (fun i => slot i.succ) (fun a b h => Fin.succ_injective _ (hinj h))
      (fun rest => res (Fin.cons v0 rest))
      { st with b24 := updateAt st.b24 (slot 0) v0 } ?_
    intro rest st' hslot hoff hrest
    refine hnext (Fin.cons v0 rest) st' ?_ ?_ ?_
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [hoff (slot 0) (fun j heq => Fin.succ_ne_zero j (hinj heq.symm))]
        dsimp only; rw [updateAt_self]; rfl
      · intro j; exact hslot j
    · intro r hr
      rw [hoff r (fun j => hr j.succ)]
      dsimp only; rw [updateAt_ne _ (hr 0)]
    · cases st; cases st'; simp only [EnvStore.mk.injEq] at hrest ⊢
      exact ⟨hrest.1, hrest.2.1, trivial, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
             hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
             hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Full Semantics & Reduction Theorems for `R₁` (`XWingMultiINDCCA`) and `R₂` (`XWingMultiIKCCA`) -/

private theorem eval_r1Prog (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32) :
    let pk := fun i => S.xwingPk (sk i)
    (r1Prog P D).eval S (decapOracle S P.recUser sk ct) (indCcaInitStore pk ct ss) =
    (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
    (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
      let recAead := fun j =>
        let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
        S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
      let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
      let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
      let chgOut := fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
      let chgAead := fun j =>
        S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
          (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
      let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
      D.eval S
        (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
          P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
        (envInitStore pk recEnv chgEnv) := by
  intro pk
  let B := r1Base u n_rec n_chg
  let recAead : Fin n_rec → Bytes 112 := fun j =>
    let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
    S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
  let recEnv : Fin n_rec → Bytes 1248 := fun j => packRecipientEnv (ct j) (recAead j)
  unfold r1Prog; dsimp only
  -- Step 1: `forFin n_rec buildRec`
  let RecInv : ℕ → EnvStore → Prop := fun k st =>
    (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
    (∀ r, (∀ i : Fin u, evenReg r ≠ evenReg i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
    (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
    (∀ j : Fin n_rec, st.b32 (oddReg j.val) = ss j) ∧
    (∀ j : Fin n_rec, j.val < k → st.b112 (oddReg j.val) = recAead j) ∧
    (∀ j : Fin n_rec, j.val < k → st.b1248 (evenReg j.val) = recEnv j) ∧
    (∀ r, (∀ j : Fin n_rec, j.val < k → r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
    (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
      st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
      st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
      st.b112 (evenReg r) = zeroBytes 112 ∧ st.b152 (evenReg r) = zeroBytes 152 ∧
      st.b1120 (evenReg r) = zeroBytes 1120 ∧ st.flag (evenReg r) = false)
  refine eval_forFin_inv S (decapOracle S P.recUser sk ct) n_rec _ RecInv ?_ _ _ _ ?_ ?_
  · intro j p st h
    rcases h with ⟨hpk, hpk0, hct, hss, hra, hre, hre0, hev⟩
    refine ⟨_, rfl, ?_⟩
    have hne_s1 : oddReg j.val ≠ oddReg (r1Base u n_rec n_chg + 1) := oddReg_ne (by unfold r1Base; omega)
    simp only [evalLocal, evalPrim, updateAt_self, updateAt_ne _ hne_s1, hct j, hss j]
    refine ⟨hpk, hpk0, hct, fun j' => ?_, fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_, fun r => ?_⟩
    · dsimp only
      rw [updateAt_ne _ (oddReg_ne (by unfold r1Base; omega)),
          updateAt_ne _ (oddReg_ne (by unfold r1Base; omega))]; exact hss j'
    · dsimp only
      by_cases heq : j' = j
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
        exact hra j' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      by_cases heq : j' = j
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
        exact hre j' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq))]
      exact hre0 r (fun j' hj' => hr j' (by omega))
    · have h0 := hev r
      dsimp only
      refine ⟨h0.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.1,
        h0.2.2.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm, updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
        h0.2.2.2.2.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.2.1,
        h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨?_, ?_, ?_, ?_, fun j hj => by omega, fun j hj => by omega, ?_, ?_⟩
    · intro i; simp [indCcaInitStore, evenReg, i.isLt]
    · intro r hr
      simp only [indCcaInitStore, evenReg]
      split_ifs with h
      · exact False.elim (hr ⟨r, by omega⟩ rfl)
      · rfl
    · intro j
      have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_rec := by unfold oddReg; omega
      simp only [indCcaInitStore, dite_eq_left h]
      exact congrArg ct (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j
      have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_rec := by unfold oddReg; omega
      simp only [indCcaInitStore, dite_eq_left h]
      exact congrArg ss (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro r _; rfl
    · intro r
      refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;>
        simp [indCcaInitStore, evenReg]
  · intro st_rec hrec
    rcases hrec with ⟨hpk, hpk0, hct, hss, hra, hre, hre0, hev⟩
    -- Step 2: `sampleFin u ck`
    refine eval_sampleFin_b32 S (decapOracle S P.recUser sk ct) u
      (fun i => oddReg (r1CkSlot n_rec n_chg i.val))
      (fun a b h => Fin.ext (by have := oddReg_inj h; unfold r1CkSlot at this; omega)) _ _ st_rec ?_
    intro ck st_ck hck hck_off hck_rest
    have hct_ck : ∀ j : Fin n_rec, st_ck.b1120 (oddReg j.val) = ct j := by
      intro j; have := congrArg EnvStore.b1120 hck_rest; simpa using this.symm ▸ hct j
    have hss_ck : ∀ j : Fin n_rec, st_ck.b32 (oddReg j.val) = ss j := by
      intro j; rw [hck_off _ (fun i => oddReg_ne (by unfold r1CkSlot; omega))]; exact hss j
    have hpk_ck : ∀ i : Fin u, st_ck.b1216 (evenReg i.val) = pk i := by
      intro i; have := congrArg EnvStore.b1216 hck_rest; simpa using this.symm ▸ hpk i
    have hpk0_ck : ∀ r, (∀ i : Fin u, evenReg r ≠ evenReg i.val) → st_ck.b1216 (evenReg r) = zeroBytes 1216 := by
      intro r hr; have := congrArg EnvStore.b1216 hck_rest; simpa using this.symm ▸ hpk0 r hr
    have hra_ck : ∀ j : Fin n_rec, st_ck.b112 (oddReg j.val) = recAead j := by
      intro j; have := congrArg EnvStore.b112 hck_rest; simpa using this.symm ▸ hra j j.isLt
    have hre_ck : ∀ j : Fin n_rec, st_ck.b1248 (evenReg j.val) = recEnv j := by
      intro j; have := congrArg EnvStore.b1248 hck_rest; simpa using this.symm ▸ hre j j.isLt
    have hre0_ck : ∀ r, (∀ j : Fin n_rec, r ≠ j.val) → st_ck.b1248 (evenReg r) = zeroBytes 1248 := by
      intro r hr; have := congrArg EnvStore.b1248 hck_rest
      simpa using this.symm ▸ hre0 r (fun j _ => hr j)
    have hev_ck : ∀ r, st_ck.bytes (evenReg r) = 0 ∧ st_ck.b12 (evenReg r) = zeroBytes 12 ∧
        st_ck.b24 (evenReg r) = zeroBytes 24 ∧ st_ck.b32 (evenReg r) = zeroBytes 32 ∧
        st_ck.b64 (evenReg r) = zeroBytes 64 ∧ st_ck.b96 (evenReg r) = zeroBytes 96 ∧
        st_ck.b112 (evenReg r) = zeroBytes 112 ∧ st_ck.b152 (evenReg r) = zeroBytes 152 ∧
        st_ck.b1120 (evenReg r) = zeroBytes 1120 ∧ st_ck.flag (evenReg r) = false := by
      intro r
      have h0 := hev r
      refine ⟨by have := congrArg EnvStore.bytes hck_rest; simpa using this.symm ▸ h0.1,
        by have := congrArg EnvStore.b12 hck_rest; simpa using this.symm ▸ h0.2.1,
        by have := congrArg EnvStore.b24 hck_rest; simpa using this.symm ▸ h0.2.2.1,
        by rw [hck_off _ (fun i => (oddReg_ne_evenReg _ _).symm)]; exact h0.2.2.2.1,
        by have := congrArg EnvStore.b64 hck_rest; simpa using this.symm ▸ h0.2.2.2.2.1,
        by have := congrArg EnvStore.b96 hck_rest; simpa using this.symm ▸ h0.2.2.2.2.2.1,
        by have := congrArg EnvStore.b112 hck_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.1,
        by have := congrArg EnvStore.b152 hck_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.2.1,
        by have := congrArg EnvStore.b1120 hck_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.2.2.1,
        by have := congrArg EnvStore.flag hck_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.2.2.2⟩
    -- Step 3: `sampleFin n_chg salt24`
    refine eval_sampleFin_b24 S (decapOracle S P.recUser sk ct) n_chg
      (fun j => oddReg j.val)
      (fun a b h => Fin.ext (oddReg_inj h)) _ _ st_ck ?_
    intro salt24 st_s24 hs24 hs24_off hs24_rest
    let chgSalt : Fin n_chg → Bytes 32 := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12 :=
      fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
    let chgAead : Fin n_chg → Bytes 112 := fun j =>
      S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
        (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv : Fin n_chg → Bytes 152 := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    -- Step 4: `forFin n_chg buildChg`
    let ChgInv : ℕ → EnvStore → Prop := fun k st =>
      (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
      (∀ r, (∀ i : Fin u, evenReg r ≠ evenReg i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
      (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
      (∀ j : Fin n_rec, st.b32 (oddReg j.val) = ss j) ∧
      (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
      (∀ j : Fin n_rec, st.b1248 (evenReg j.val) = recEnv j) ∧
      (∀ r, (∀ j : Fin n_rec, r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
      (∀ i : Fin u, st.b32 (oddReg (r1CkSlot n_rec n_chg i.val)) = ck i) ∧
      (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
      (∀ j : Fin n_chg, j.val < k → st.bytes (oddReg j.val) = (chgOut j).1) ∧
      (∀ j : Fin n_chg, j.val < k → st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
      (∀ j : Fin n_chg, j.val < k → st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
      (∀ j : Fin n_chg, j.val < k → st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
      (∀ j : Fin n_chg, j.val < k → st.b32 (oddReg (r1ChgSaltSlot u n_rec n_chg j.val)) = chgSalt j) ∧
      (∀ j : Fin n_chg, j.val < k → st.b152 (evenReg j.val) = chgEnv j) ∧
      (∀ r, (∀ j : Fin n_chg, j.val < k → r ≠ j.val) → st.b152 (evenReg r) = zeroBytes 152) ∧
      (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
        st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
        st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
        st.b112 (evenReg r) = zeroBytes 112 ∧ st.b1120 (evenReg r) = zeroBytes 1120 ∧
        st.flag (evenReg r) = false)
    refine eval_forFin_inv S (decapOracle S P.recUser sk ct) n_chg _ ChgInv ?_ _ _ _ ?_ ?_
    · intro j p st h
      rcases h with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17⟩
      refine ⟨_, rfl, ?_⟩
      have hne_ck_salt : oddReg (r1CkSlot n_rec n_chg (P.chgUser j).val) ≠
          oddReg (r1ChgSaltSlot u n_rec n_chg j.val) :=
        oddReg_ne (by unfold r1CkSlot r1ChgSaltSlot; omega)
      have hne_k_salt : oddReg (r1ChgKeySlot n_rec j.val) ≠
          oddReg (r1ChgSaltSlot u n_rec n_chg j.val) :=
        oddReg_ne (by unfold r1ChgKeySlot r1ChgSaltSlot; omega)
      simp only [evalLocal, evalPrim, updateAt_self, updateAt_ne _ hne_ck_salt,
        i8 (P.chgUser j), i9 j]
      refine ⟨i1, i2, i3, fun j' => ?_, fun j' => ?_, i6, i7, fun i => ?_, i9,
        fun j' hj' => ?_, fun j' hj' => ?_, fun j' hj' => ?_, fun j' hj' => ?_,
        fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_, fun r => ?_⟩
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega)),
            updateAt_ne _ (oddReg_ne (by unfold r1ChgSaltSlot; omega))]; exact i4 j'
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact i5 j'
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r1CkSlot r1ChgKeySlot; omega)),
            updateAt_ne _ (oddReg_ne (by unfold r1CkSlot r1ChgSaltSlot; omega))]; exact i8 i
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
          exact i10 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; have := Fin.val_ne_of_ne heq; omega)),
              updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot r1ChgSaltSlot; omega))]
          exact i11 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; have := Fin.val_ne_of_ne heq; omega))]
          exact i12 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; have := Fin.val_ne_of_ne heq; omega))]
          exact i13 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_ne _ hne_k_salt.symm, updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgSaltSlot r1ChgKeySlot; omega)),
              updateAt_ne _ (oddReg_ne (by unfold r1ChgSaltSlot; have := Fin.val_ne_of_ne heq; omega))]
          exact i14 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq))),
              updateAt_ne _ (oddReg_ne_evenReg _ _).symm]
          exact i15 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq)),
            updateAt_ne _ (oddReg_ne_evenReg _ _).symm]
        exact i16 r (fun j' hj' => hr j' (by omega))
      · have h0 := i17 r
        dsimp only
        refine ⟨by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.1,
          h0.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm, updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
          h0.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.1,
          h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2⟩
    · refine ⟨by intro i; have := congrArg EnvStore.b1216 hs24_rest; simpa using this.symm ▸ hpk_ck i,
        by intro r hr; have := congrArg EnvStore.b1216 hs24_rest; simpa using this.symm ▸ hpk0_ck r hr,
        by intro j; have := congrArg EnvStore.b1120 hs24_rest; simpa using this.symm ▸ hct_ck j,
        by intro j; have := congrArg EnvStore.b32 hs24_rest; simpa using this.symm ▸ hss_ck j,
        by intro j; have := congrArg EnvStore.b112 hs24_rest; simpa using this.symm ▸ hra_ck j,
        by intro j; have := congrArg EnvStore.b1248 hs24_rest; simpa using this.symm ▸ hre_ck j,
        by intro r hr; have := congrArg EnvStore.b1248 hs24_rest; simpa using this.symm ▸ hre0_ck r hr,
        by intro i; have := congrArg EnvStore.b32 hs24_rest; simpa using this.symm ▸ hck i,
        hs24,
        fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
        fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
        by intro r _; have := congrArg EnvStore.b152 hs24_rest; simpa using this.symm ▸ (hev_ck r).2.2.2.2.2.2.2.1,
        by
          intro r; have h0 := hev_ck r
          refine ⟨by have := congrArg EnvStore.bytes hs24_rest; simpa using this.symm ▸ h0.1,
            by have := congrArg EnvStore.b12 hs24_rest; simpa using this.symm ▸ h0.2.1,
            by rw [hs24_off _ (fun j => (oddReg_ne_evenReg _ _).symm)]; exact h0.2.2.1,
            by have := congrArg EnvStore.b32 hs24_rest; simpa using this.symm ▸ h0.2.2.2.1,
            by have := congrArg EnvStore.b64 hs24_rest; simpa using this.symm ▸ h0.2.2.2.2.1,
            by have := congrArg EnvStore.b96 hs24_rest; simpa using this.symm ▸ h0.2.2.2.2.2.1,
            by have := congrArg EnvStore.b112 hs24_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.1,
            by have := congrArg EnvStore.b1120 hs24_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.2.2.1,
            by have := congrArg EnvStore.flag hs24_rest; simpa using this.symm ▸ h0.2.2.2.2.2.2.2.2.2⟩⟩
    · intro st_fin hfin
      rcases hfin with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17⟩
      -- Step 5: `eval_compileProg`!
      refine eval_compileProg S evenReg evenReg_inj
        (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
          P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
        (decapOracle S P.recUser sk ct)
        (r1TranslateScan P B)
        (R1Inv S P ct ss recAead ck salt24 chgSalt chgOut chgAead)
        (fun _ _ hinv hpres => r1Inv_preservesOff S P hinv hpres)
        ?_ D (envInitStore pk recEnv chgEnv) st_fin ?_ ?_
      · intro cmd next st₁ st₂ next_res hag hinv hnext
        cases cmd with
        | scanRec user ctxReg envReg okReg ptReg =>
          have henv : st₂.b1248 (evenReg envReg) = st₁.b1248 envReg := hag.2.2.2.2.2.2.2.2.2.2.1 envReg
          simp only [r1TranslateScan, EnvProg.eval, evalPrim, henv]
          cases hunp : unpackRecipientEnv (st₁.b1248 envReg) with
          | none =>
            simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
            refine hnext _ ?_ ?_
            · simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            · exact r1Inv_even_flag S P (r1Inv_scratch_flag S P hinv _ _) _ _
          | some p =>
            rcases p with ⟨qCt, qAead⟩
            simp only [updateAt_self, ↓reduceIte]
            refine eval_r1ScanRecLoop S P sk ct ss recAead ck salt24 chgSalt chgOut chgAead
              user ctxReg okReg ptReg qCt qAead next next_res st₁ (List.finRange n_rec)
              (fun j hj => False.elim (hj (List.mem_finRange j))) _
              (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b1120 (storeAgrees_updateOdd_flag hag _ _) _ _) _ _)
              (r1Inv_scratch_b112 S P (r1Inv_scratch_b1120 S P (r1Inv_scratch_flag S P hinv _ _)
                (B + 1) (by omega) _) (B + 2) (by omega) _)
              (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
            dsimp only; intro st₂' hag' hinv'
            refine hnext st₂' ?_ hinv'
            simpa only [evalScanCore, hunp] using hag'
        | scanChg user ctxReg envReg okReg ptReg =>
          have henv : st₂.b152 (evenReg envReg) = st₁.b152 envReg := hag.2.2.2.2.2.2.2.1 envReg
          have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
          simp only [r1TranslateScan, EnvProg.eval, evalPrim, henv]
          cases hunp : unpackChangeEnv (st₁.b152 envReg) with
          | none =>
            simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
            refine hnext _ ?_ ?_
            · simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            · exact r1Inv_even_flag S P (r1Inv_scratch_flag S P hinv _ _) _ _
          | some p =>
            rcases p with ⟨qVt, qS24, qAead⟩
            simp only [updateAt_self, ↓reduceIte, hctx]
            refine eval_r1ScanChgLoop S P sk ct ss recAead ck salt24 chgSalt chgOut chgAead
              user ctxReg okReg ptReg qVt qS24 qAead (changeKdfSalt S (st₁.b152 ctxReg) qS24)
              next next_res st₁ (List.finRange n_chg) _
              (storeAgrees_updateOdd_b32 (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b24
                (storeAgrees_updateOdd_bytes (storeAgrees_updateOdd_flag hag _ _) _ _) _ _) _ _) _ _)
              (r1Inv_scratch_b32 S P (r1Inv_scratch_b112 S P (r1Inv_scratch_b24 S P
                (r1Inv_scratch_bytes S P (r1Inv_scratch_flag S P hinv _ _) (B + 1) (by omega) _)
                  (B + 1) (by omega) _) (B + 2) (by omega) _) (B + 3) (by omega) _)
              (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
            dsimp only; intro st₂' hag' hinv'
            refine hnext st₂' ?_ hinv'
            simpa only [evalScanCore, hunp] using hag'
      · refine ⟨fun r => (i17 r).1, fun r => (i17 r).2.1, fun r => (i17 r).2.2.1,
          fun r => (i17 r).2.2.2.1, fun r => (i17 r).2.2.2.2.1, fun r => (i17 r).2.2.2.2.2.1,
          fun r => (i17 r).2.2.2.2.2.2.1, fun r => ?_, fun r => (i17 r).2.2.2.2.2.2.2.1,
          fun r => ?_, fun r => ?_, fun r => (i17 r).2.2.2.2.2.2.2.2⟩
        · simp only [envInitStore]
          split_ifs with h
          · exact i15 ⟨r, h⟩ h
          · exact i16 r (fun j _ heq => h (heq ▸ j.isLt))
        · simp only [envInitStore]
          split_ifs with h
          · exact i1 ⟨r, h⟩
          · exact i2 r (fun i heq => h ((evenReg_inj heq) ▸ i.isLt))
        · simp only [envInitStore]
          split_ifs with h
          · exact i6 ⟨r, h⟩
          · exact i7 r (fun j heq => h (heq ▸ j.isLt))
      · exact ⟨i3, i4, i5, i8, i9, fun j => i10 j j.isLt, fun j => i11 j j.isLt,
               fun j => i12 j j.isLt, fun j => i13 j j.isLt, fun j => i14 j j.isLt⟩

/-- **PROVED REDUCTION 1 (`simEnv` ↔ `randKemEnv`)**: exact reduction to the
concrete multi-user X-Wing IND-CCA game `XWingMultiINDCCA S`. -/
theorem xwing_indcca_reduction (S : EnvSuite) (hInd : XWingMultiINDCCA S)
    {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (t q_D : ℕ)
    (ht : D.work + indCcaOverhead u n_rec n_chg q_D ≤ t)
    (hq : D.onlineQueries ≤ q_D) :
    |yes (simEnv S P D) - yes (randKemEnv S P D)| ≤
      xwingIndCcaBound u n_rec t q_D := by
  have hreal : xwingIndCcaReal S u n_rec P.recUser (r1Prog P D) = simEnv S P D := by
    unfold xwingIndCcaReal simEnv
    congr 1; funext sk; congr 1; funext coins
    exact eval_r1Prog S P D sk _ _
  have hideal : xwingIndCcaIdeal S u n_rec P.recUser (r1Prog P D) = randKemEnv S P D := by
    unfold xwingIndCcaIdeal randKemEnv
    congr 1; funext sk; congr 1; funext coins; congr 1; funext ss
    exact eval_r1Prog S P D sk _ ss
  rw [← hreal, ← hideal]
  have hc := r1Prog_cost P D
  have hmon : indCcaOverhead u n_rec n_chg D.onlineQueries ≤ indCcaOverhead u n_rec n_chg q_D := by
    unfold indCcaOverhead
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
  exact hInd u n_rec P.recUser (r1Prog P D) t q_D (by omega) (by omega)

/-- **PROVED REDUCTION 2 (`randKemEnv` ↔ `anonKemEnv`)**: exact reduction to the
concrete multi-user X-Wing IK-CCA game `XWingMultiIKCCA S` (zero when
`hideRecipients = false`). -/
theorem xwing_ikcca_reduction (S : EnvSuite) (hIk : XWingMultiIKCCA S)
    (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (t q_D : ℕ)
    (ht : D.work + ikCcaOverhead u n_rec n_chg q_D ≤ t)
    (hq : D.onlineQueries ≤ q_D) :
    |yes (randKemEnv S P D) - yes (anonKemEnv S hideRecipients P D)| ≤
      if hideRecipients then xwingIkCcaBound u n_rec t q_D else 0 := by
  cases hideRecipients with
  | false =>
    rw [anonKemEnv_false_eq, sub_self, abs_zero]
    simp
  | true =>
    simp only [↓reduceIte]
    have hstep : ∀ (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120),
        (r2Prog P D).eval S (decapOracle S P.recUser sk ct)
          (ikCcaInitStore (fun i => S.xwingPk (sk i)) ct) =
        (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
          (r1Prog P D).eval S (decapOracle S P.recUser sk ct)
            (indCcaInitStore (fun i => S.xwingPk (sk i)) ct ss) := by
      intro sk ct
      unfold r2Prog
      refine eval_sampleFin_b32 S (decapOracle S P.recUser sk ct) n_rec
        (fun j => oddReg j.val) (fun a b h => Fin.ext (oddReg_inj h)) _ _ _ ?_
      intro ss st' hslot hoff hrest
      have hst : st' = indCcaInitStore (fun i => S.xwingPk (sk i)) ct ss := by
        cases st'
        simp only [ikCcaInitStore, EnvStore.empty, EnvStore.mk.injEq] at hrest
        simp only [indCcaInitStore, EnvStore.empty, EnvStore.mk.injEq]
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
          hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
          hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2⟩
        funext r
        by_cases h : r % 2 = 1 ∧ r / 2 < n_rec
        · have hr : oddReg (r / 2) = r := by unfold oddReg; omega
          rw [dite_eq_left h]
          have hs := hslot ⟨r / 2, h.2⟩
          dsimp only at hs
          rw [hr] at hs
          exact hs
        · rw [dite_eq_right h]
          exact hoff r (fun j heq => h ⟨by unfold oddReg at heq; omega, by unfold oddReg at heq; omega⟩)
      rw [hst]
    have hreal : xwingIkCcaReal S u n_rec P.recUser (r2Prog P D) = randKemEnv S P D := by
      unfold xwingIkCcaReal randKemEnv
      congr 1; funext sk; congr 1; funext coins
      rw [hstep sk _]
      congr 1; funext ss
      exact eval_r1Prog S P D sk _ ss
    have hideal : xwingIkCcaIdeal S u n_rec P.recUser (r2Prog P D) = anonKemEnv S true P D := by
      unfold xwingIkCcaIdeal anonKemEnv hybridCt
      simp only [↓reduceIte]
      congr 1; funext sk; congr 1; funext skAnon; congr 1; funext coins
      rw [hstep sk _]
      congr 1; funext ss
      exact eval_r1Prog S P D sk _ ss
    rw [← hreal, ← hideal]
    have hc := r2Prog_cost P D
    have hmon : ikCcaOverhead u n_rec n_chg D.onlineQueries ≤ ikCcaOverhead u n_rec n_chg q_D := by
      unfold ikCcaOverhead indCcaOverhead
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _) _
    exact hIk u n_rec P.recUser (r2Prog P D) t q_D (by omega) (by omega)

/-! ## 5. Concrete Reduction 3 (`HkdfSha256MultiPRF`: `anonKemEnv` ↔ `randKdfEnv`) -/

def r3SkSlot (n_rec n_chg i : ℕ) : ℕ := n_rec + n_chg + i
def r3ChgSaltSlot (u n_rec n_chg j : ℕ) : ℕ := n_rec + n_chg + u + j
def r3Base (u n_rec n_chg : ℕ) : ℕ := n_rec + 2 * n_chg + u + 4

/-- Exact offline work overhead of Reduction 3 (`HkdfSha256MultiPRF`). -/
def hkdfPrfOverhead (u n_rec n_chg q_D : ℕ) : ℕ :=
  2 * u + 5 * n_rec + 8 * n_chg + (15 * n_rec + 20 * n_chg + 70) * q_D

def r3ScanRecLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (HkdfCmd u n_rec)) : List (Fin n_rec) → EnvProg (HkdfCmd u n_rec)
  | [] =>
      let skSlot := oddReg (r3SkSlot n_rec n_chg user.val)
      .primOp (.xwingDecap skSlot (oddReg (base + 1)) (oddReg (base + 2))) <|
      .primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
      .primOp (.hkdfRec (oddReg (base + 3)) (oddReg (base + 2)) (oddReg (base + 4)) (oddReg (base + 4))) <|
      .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
        (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next
  | j :: rest =>
      if P.recUser j = user then
        .localOp (.eqB1120 (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.localOp (.setB152 (oddReg (base + 6)) (P.recCtx j)) <|
           .localOp (.eqB152 (evenReg ctxReg) (oddReg (base + 6)) (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.localOp (.eqB112 (oddReg (base + 2)) (oddReg j.val) (oddReg (base + 5))) <|
              .branch (oddReg (base + 5))
                (.localOp (.setFlag (evenReg okReg) false) next)
                (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
                 .online (.recKdf j (oddReg (base + 3)) (oddReg (base + 4)) (oddReg (base + 4))) <|
                 .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
                   (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next))
             (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
              .online (.recKdf j (oddReg (base + 3)) (oddReg (base + 4)) (oddReg (base + 4))) <|
              .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
                (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next))
          (r3ScanRecLoop P user ctxReg okReg ptReg base next rest)
      else
        r3ScanRecLoop P user ctxReg okReg ptReg base next rest

def r3ScanChgLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (HkdfCmd u n_rec)) : List (Fin n_chg) → EnvProg (HkdfCmd u n_rec)
  | [] =>
      .online (.chgKdf user (oddReg (base + 3)) (oddReg (base + 6)) (oddReg (base + 4)) (oddReg (base + 4))) <|
      .localOp (.eqByte (oddReg (base + 6)) (oddReg (base + 1)) (oddReg (base + 5))) <|
      .branch (oddReg (base + 5))
        (.primOp (.openChg (oddReg (base + 4)) (oddReg (base + 4)) (oddReg (base + 1))
          (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
        (.localOp (.setFlag (evenReg okReg) false) next)
  | j :: rest =>
      if P.chgUser j = user then
        let saltSlot := oddReg (r3ChgSaltSlot u n_rec n_chg j.val)
        let kSlot := oddReg (r1ChgKeySlot n_rec j.val)
        .localOp (.eqB32 (oddReg (base + 3)) saltSlot (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.localOp (.eqByte (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.localOp (.eqB24 (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
              .branch (oddReg (base + 5))
                (.localOp (.setB152 (oddReg (base + 6)) (P.chgCtx j)) <|
                 .localOp (.eqB152 (evenReg ctxReg) (oddReg (base + 6)) (oddReg (base + 5))) <|
                 .branch (oddReg (base + 5))
                   (.localOp (.eqB112 (oddReg (base + 2)) kSlot (oddReg (base + 5))) <|
                    .branch (oddReg (base + 5))
                      (.localOp (.setFlag (evenReg okReg) false) next)
                      (.primOp (.openChg kSlot kSlot
                        (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                        (evenReg okReg) (evenReg ptReg)) next))
                   (.primOp (.openChg kSlot kSlot
                     (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                     (evenReg okReg) (evenReg ptReg)) next))
                (.primOp (.openChg kSlot kSlot
                  (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2))
                  (evenReg okReg) (evenReg ptReg)) next))
             (.localOp (.setFlag (evenReg okReg) false) next))
          (r3ScanChgLoop P user ctxReg okReg ptReg base next rest)
      else
        r3ScanChgLoop P user ctxReg okReg ptReg base next rest

def r3TranslateScan {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg) (base : ℕ) :
    ScanCmd u → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec)
  | .scanRec user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackRec (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (r3ScanRecLoop P user ctxReg okReg ptReg base next (List.finRange n_rec))
        (.localOp (.setFlag (evenReg okReg) false) next)
  | .scanChg user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackChg (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1))
        (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (.primOp (.chgKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
         r3ScanChgLoop P user ctxReg okReg ptReg base next (List.finRange n_chg))
        (.localOp (.setFlag (evenReg okReg) false) next)

def r3Prog {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (D : EnvProg (ScanCmd u)) : EnvProg (HkdfCmd u n_rec) :=
  let base := r3Base u n_rec n_chg
  let buildUser : Fin u → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec) := fun i next =>
    let skSlot := oddReg (r3SkSlot n_rec n_chg i.val)
    .localOp (.setB32 skSlot (sk i)) <|
    .primOp (.xwingPk skSlot (evenReg i.val)) next
  let buildRec : Fin n_rec → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec) := fun j next =>
    .localOp (.setB1120 (oddReg j.val) (ct j)) <|
    .localOp (.setB152 (oddReg (base + 0)) (P.recCtx j)) <|
    .localOp (.setB96 (oddReg (base + 0)) (P.recPt j)) <|
    .primOp (.sealRec (oddReg j.val) (oddReg j.val) (oddReg (base + 0))
      (oddReg j.val) (oddReg (base + 0)) (oddReg j.val)) <|
    .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next
  let buildChg : Fin n_chg → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec) := fun j next =>
    let kSlot := oddReg (r1ChgKeySlot n_rec j.val)
    let saltSlot := oddReg (r3ChgSaltSlot u n_rec n_chg j.val)
    .localOp (.setB152 (oddReg (base + 0)) (P.chgCtx j)) <|
    .localOp (.setB96 (oddReg (base + 0)) (P.chgPt j)) <|
    .primOp (.chgKdfSalt (oddReg (base + 0)) (oddReg j.val) saltSlot) <|
    .primOp (.sealChg kSlot kSlot (oddReg j.val) (oddReg j.val) (oddReg (base + 0))
      (oddReg (base + 0)) kSlot) <|
    .primOp (.packChg (oddReg j.val) (oddReg j.val) kSlot (evenReg j.val)) next
  forFin u buildUser <|
  forFin n_rec buildRec <|
  forFin n_chg buildChg <|
  compileProg evenReg (r3TranslateScan P base) D

private theorem r3ScanRecLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (HkdfCmd u n_rec))
    (js : List (Fin n_rec)) :
    (r3ScanRecLoop P user ctxReg okReg ptReg base next js).work ≤
      15 * js.length + 50 + next.work ∧
    (r3ScanRecLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      1 + next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r3ScanRecLoop, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks, List.length_nil]
    omega
  | cons j rest ih =>
    simp only [r3ScanRecLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]; omega
    · omega

private theorem r3ScanChgLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (HkdfCmd u n_rec))
    (js : List (Fin n_chg)) :
    (r3ScanChgLoop P user ctxReg okReg ptReg base next js).work ≤
      20 * js.length + 40 + next.work ∧
    (r3ScanChgLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      1 + next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r3ScanChgLoop, EnvProg.work, EnvProg.onlineQueries, primCost, List.length_nil]; omega
  | cons j rest ih =>
    simp only [r3ScanChgLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries, primCost]; omega
    · omega

theorem r3Prog_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (D : EnvProg (ScanCmd u)) :
    (r3Prog P sk ct D).work ≤ D.work + hkdfPrfOverhead u n_rec n_chg D.onlineQueries := by
  unfold r3Prog hkdfPrfOverhead
  have htr : ∀ cmd next,
      (r3TranslateScan P (r3Base u n_rec n_chg) cmd next).work ≤
        (15 * n_rec + 20 * n_chg + 70) + next.work ∧
      (r3TranslateScan P (r3Base u n_rec n_chg) cmd next).onlineQueries ≤
        1 + next.onlineQueries := by
    intro cmd next
    cases cmd with
    | scanRec user ctxReg envReg okReg ptReg =>
      have hl := r3ScanRecLoop_cost P user ctxReg okReg ptReg (r3Base u n_rec n_chg) next (List.finRange n_rec)
      rw [List.length_finRange] at hl
      simp only [r3TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost]; omega
    | scanChg user ctxReg envReg okReg ptReg =>
      have hl := r3ScanChgLoop_cost P user ctxReg okReg ptReg (r3Base u n_rec n_chg) next (List.finRange n_chg)
      rw [List.length_finRange] at hl
      simp only [r3TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]; omega
  let pComp := compileProg evenReg (r3TranslateScan P (r3Base u n_rec n_chg)) D
  let stepChg : Fin n_chg → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec) := fun j next =>
    .localOp (.setB152 (oddReg (r3Base u n_rec n_chg + 0)) (P.chgCtx j)) <|
    .localOp (.setB96 (oddReg (r3Base u n_rec n_chg + 0)) (P.chgPt j)) <|
    .primOp (.chgKdfSalt (oddReg (r3Base u n_rec n_chg + 0)) (oddReg j.val)
      (oddReg (r3ChgSaltSlot u n_rec n_chg j.val))) <|
    .primOp (.sealChg (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (r1ChgKeySlot n_rec j.val))
      (oddReg j.val) (oddReg j.val) (oddReg (r3Base u n_rec n_chg + 0))
      (oddReg (r3Base u n_rec n_chg + 0)) (oddReg (r1ChgKeySlot n_rec j.val))) <|
    .primOp (.packChg (oddReg j.val) (oddReg j.val) (oddReg (r1ChgKeySlot n_rec j.val)) (evenReg j.val)) next
  let pChg := forFin n_chg stepChg pComp
  let stepRec : Fin n_rec → EnvProg (HkdfCmd u n_rec) → EnvProg (HkdfCmd u n_rec) := fun j next =>
    .localOp (.setB1120 (oddReg j.val) (ct j)) <|
    .localOp (.setB152 (oddReg (r3Base u n_rec n_chg + 0)) (P.recCtx j)) <|
    .localOp (.setB96 (oddReg (r3Base u n_rec n_chg + 0)) (P.recPt j)) <|
    .primOp (.sealRec (oddReg j.val) (oddReg j.val) (oddReg (r3Base u n_rec n_chg + 0))
      (oddReg j.val) (oddReg (r3Base u n_rec n_chg + 0)) (oddReg j.val)) <|
    .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next
  let pRec := forFin n_rec stepRec pChg
  have hc := compileProg_cost evenReg (r3TranslateScan P (r3Base u n_rec n_chg))
    (15 * n_rec + 20 * n_chg + 70) 1 (fun c n => (htr c n).1) (fun c n => (htr c n).2) D
  have hchg := forFin_cost n_chg stepChg 8 0
    (by intro j p; simp [stepChg, EnvProg.work, primCost, sha256Blocks]; omega)
    (by intro j p; simp [stepChg, EnvProg.onlineQueries]) pComp
  have hrec := forFin_cost n_rec stepRec 5 0
    (by intro j p; simp [stepRec, EnvProg.work, primCost]; omega)
    (by intro j p; simp [stepRec, EnvProg.onlineQueries]) pChg
  have husr := forFin_cost u
    (fun i next =>
      .localOp (.setB32 (oddReg (r3SkSlot n_rec n_chg i.val)) (sk i)) <|
      .primOp (.xwingPk (oddReg (r3SkSlot n_rec n_chg i.val)) (evenReg i.val)) next)
    2 0 (by intro i p; simp [EnvProg.work, primCost]; omega)
    (by intro i p; simp [EnvProg.onlineQueries]) pRec
  dsimp only [pRec, pChg, stepRec, stepChg, pComp] at husr hrec hchg hc ⊢
  omega

/-- Odd-register invariant for Reduction 3 (`HkdfSha256MultiPRF`). -/
def R3Inv {u n_rec n_chg : ℕ}
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (recAead : Fin n_rec → Bytes 112)
    (salt24 : Fin n_chg → Bytes 24) (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (st : EnvStore) : Prop :=
  (∀ i : Fin u, st.b32 (oddReg (r3SkSlot n_rec n_chg i.val)) = sk i) ∧
  (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
  (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
  (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
  (∀ j : Fin n_chg, st.bytes (oddReg j.val) = (chgOut j).1) ∧
  (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
  (∀ j : Fin n_chg, st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
  (∀ j : Fin n_chg, st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
  (∀ j : Fin n_chg, st.b32 (oddReg (r3ChgSaltSlot u n_rec n_chg j.val)) = chgSalt j)

private theorem r3Inv_preservesOff {u n_rec n_chg : ℕ}
    {sk : Fin u → Bytes 32} {ct : Fin n_rec → Bytes 1120} {recAead : Fin n_rec → Bytes 112}
    {salt24 : Fin n_chg → Bytes 24} {chgSalt : Fin n_chg → Bytes 32}
    {chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12} {chgAead : Fin n_chg → Bytes 112}
    {st st' : EnvStore}
    (hinv : R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st)
    (hpres : StorePreservesOff evenReg st st') :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st' := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases hpres with ⟨p1, p2, p3, p4, _, _, p7, _, p9, _, _, _⟩
  exact ⟨fun i => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a1 i,
         fun j => by rw [p9 _ (oddReg_ne_evenReg _)]; exact a2 j,
         fun j => by rw [p7 _ (oddReg_ne_evenReg _)]; exact a3 j,
         fun j => by rw [p3 _ (oddReg_ne_evenReg _)]; exact a4 j,
         fun j => by rw [p1 _ (oddReg_ne_evenReg _)]; exact a5 j,
         fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a6 j,
         fun j => by rw [p2 _ (oddReg_ne_evenReg _)]; exact a7 j,
         fun j => by rw [p7 _ (oddReg_ne_evenReg _)]; exact a8 j,
         fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a9 j⟩

private theorem r3Inv_scratch_bytes {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Env.Byte) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with bytes := updateAt st.bytes (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨a1, a2, a3, a4, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a5 j, a6, a7, a8, a9⟩

private theorem r3Inv_scratch_b12 {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Bytes 12) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with b12 := updateAt st.b12 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨a1, a2, a3, a4, a5, a6, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a7 j, a8, a9⟩

private theorem r3Inv_scratch_b24 {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Bytes 24) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with b24 := updateAt st.b24 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨a1, a2, a3, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a4 j, a5, a6, a7, a8, a9⟩

private theorem r3Inv_scratch_b32 {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Bytes 32) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with b32 := updateAt st.b32 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨fun i => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r3SkSlot; omega))]; exact a1 i,
    a2, a3, a4, a5,
    fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a6 j,
    a7, a8,
    fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r3ChgSaltSlot; omega))]; exact a9 j⟩

private theorem r3Inv_scratch_b112 {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Bytes 112) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with b112 := updateAt st.b112 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨a1, a2, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a3 j,
    a4, a5, a6, a7, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact a8 j, a9⟩

private theorem r3Inv_scratch_b1120 {u n_rec n_chg : ℕ} {sk ct recAead salt24 chgSalt chgOut chgAead}
    {st : EnvStore} (hinv : R3Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct recAead salt24 chgSalt chgOut chgAead st)
    (k : ℕ) (hk : r3Base u n_rec n_chg ≤ k) (v : Bytes 1120) :
    R3Inv sk ct recAead salt24 chgSalt chgOut chgAead { st with b1120 := updateAt st.b1120 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩; unfold r3Base at hk
  exact ⟨a1, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a2 j, a3, a4, a5, a6, a7, a8, a9⟩

private theorem eval_r3ScanRecLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (recAead : Fin n_rec → Bytes 112)
    (salt24 : Fin n_chg → Bytes 24) (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (on : HkdfCmd u n_rec → EnvStore → EnvStore)
    (recKdfFn : Fin n_rec → Bytes 32 → Bytes 32 × Bytes 12)
    (hOnRec : ∀ j sR kR nR st,
      on (.recKdf j sR kR nR) st =
      let res := recKdfFn j (st.b32 sR)
      { st with b32 := updateAt st.b32 kR res.1, b12 := updateAt st.b12 nR res.2 })
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qCt : Bytes 1120) (qAead : Bytes 112)
    (next : EnvProg (HkdfCmd u n_rec)) (next_res : PMF Bool)
    (st₁ : EnvStore) (js : List (Fin n_rec)) :
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st₂ →
      st₂.b1120 (oddReg (r3Base u n_rec n_chg + 1)) = qCt →
      st₂.b112 (oddReg (r3Base u n_rec n_chg + 2)) = qAead →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.recUser j = user ∧ ct j = qCt)) with
          | some j =>
              if st₁.b152 ctxReg = P.recCtx j ∧ qAead = recAead j then none
              else
                let km := recKdfFn j (recipientKdfSalt S (st₁.b152 ctxReg) (ct j))
                S.aeadOpen km.1 km.2 (recipientAad (st₁.b152 ctxReg) (ct j)) qAead
          | none =>
              let s := S.xwingDecap (sk user) qCt
              let km := S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) s
              S.aeadOpen km.1 km.2 (recipientAad (st₁.b152 ctxReg) qCt) qAead
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st₂' →
        next.eval S on st₂' = next_res) →
      (r3ScanRecLoop P user ctxReg okReg ptReg (r3Base u n_rec n_chg) next js).eval S on st₂ = next_res := by
  set B := r3Base u n_rec n_chg
  induction js with
  | nil =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    have hne1 : oddReg (B + 2) ≠ oddReg (B + 3) := oddReg_ne (by omega)
    simp only [r3ScanRecLoop, EnvProg.eval, evalPrim, hinv.1 user, hqCt, hctx, hqAead,
      updateAt_self, updateAt_ne _ hne1]
    cases hopen : S.aeadOpen
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).1
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).2
        (recipientAad (st₁.b152 ctxReg) qCt) qAead with
    | none =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32
          (r3Inv_scratch_b32 hinv (B + 2) (by omega) _) (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
    | some pt =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32
          (r3Inv_scratch_b32 hinv (B + 2) (by omega) _) (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    by_cases hu : P.recUser j = user
    · simp only [r3ScanRecLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqCt, hinv.2.1 j, updateAt_self]
      by_cases hct : ct j = qCt
      · have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) = some j := by
          simp [hu, hct]
        simp only [hct, decide_true, ↓reduceIte,
          updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqAead, hinv.2.2.1 j]
        by_cases hc : st₁.b152 ctxReg = P.recCtx j
        · simp only [hc, decide_true, ↓reduceIte]
          by_cases ha : qAead = recAead j
          · simp only [ha, decide_true, ↓reduceIte]
            refine hnext _ ?_ ?_
            · simp only [hfind, hc, ha, and_self, ↓reduceIte, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact hinv
          · have hnot : ¬ (st₁.b152 ctxReg = P.recCtx j ∧ qAead = recAead j) := fun h => ha h.2
            simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, evalPrim, hOnRec,
              updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqCt, hqAead, updateAt_self]
            cases hopen : S.aeadOpen (recKdfFn j (recipientKdfSalt S (st₁.b152 ctxReg) qCt)).1
                (recKdfFn j (recipientKdfSalt S (st₁.b152 ctxReg) qCt)).2
                (recipientAad (st₁.b152 ctxReg) qCt) qAead with
            | none =>
              refine hnext _ ?_ ?_
              · simp only [hfind, hnot, ↓reduceIte, hct, hopen, StoreAgreesOn, updateAt,
                  evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32 hinv
                  (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
            | some pt =>
              refine hnext _ ?_ ?_
              · simp only [hfind, hnot, ↓reduceIte, hct, hopen, StoreAgreesOn, updateAt,
                  evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32 hinv
                  (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, evalPrim, hOnRec,
            updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx, hqCt, hqAead, updateAt_self]
          cases hopen : S.aeadOpen (recKdfFn j (recipientKdfSalt S (st₁.b152 ctxReg) qCt)).1
              (recKdfFn j (recipientKdfSalt S (st₁.b152 ctxReg) qCt)).2
              (recipientAad (st₁.b152 ctxReg) qCt) qAead with
          | none =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hc, false_and, ↓reduceIte, hct, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32 hinv
                (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
          | some pt =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hc, false_and, ↓reduceIte, hct, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_b32 hinv
                (B + 3) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
      · have hne : qCt ≠ ct j := fun eq => hct eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih _ (storeAgrees_updateOdd_flag hag _ _) hinv hqCt hqAead ?_
        intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
            rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by simp [hct]
        simpa only [hfind] using hnext st₂'
    · simp only [r3ScanRecLoop, hu, ↓reduceIte]
      refine ih st₂ hag hinv hqCt hqAead ?_
      intro st₂'
      have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
          rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by simp [hu]
      simpa only [hfind] using hnext st₂'

private theorem eval_r3ScanChgLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (recAead : Fin n_rec → Bytes 112)
    (ck : Fin u → Bytes 32)
    (salt24 : Fin n_chg → Bytes 24) (chgSalt : Fin n_chg → Bytes 32)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12) (chgAead : Fin n_chg → Bytes 112)
    (on : HkdfCmd u n_rec → EnvStore → EnvStore)
    (hOnChg : ∀ (i : Fin u) sR vR kR nR st,
      (¬ ∃ j : Fin n_chg, P.chgUser j = i ∧ chgSalt j = st.b32 sR) →
      on (.chgKdf i sR vR kR nR) st =
      let res := S.hkdfChg (st.b32 sR) (ck i)
      { st with bytes := updateAt st.bytes vR res.1,
                b32 := updateAt st.b32 kR res.2.1,
                b12 := updateAt st.b12 nR res.2.2 })
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qVt : Env.Byte) (qS24 : Bytes 24) (qAead : Bytes 112) (qSalt : Bytes 32)
    (next : EnvProg (HkdfCmd u n_rec)) (next_res : PMF Bool)
    (st₁ : EnvStore) (js : List (Fin n_chg))
    (hPrior : ∀ j : Fin n_chg, j ∉ js → ¬ (P.chgUser j = user ∧ chgSalt j = qSalt)) :
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st₂ →
      st₂.bytes (oddReg (r3Base u n_rec n_chg + 1)) = qVt →
      st₂.b24 (oddReg (r3Base u n_rec n_chg + 1)) = qS24 →
      st₂.b112 (oddReg (r3Base u n_rec n_chg + 2)) = qAead →
      st₂.b32 (oddReg (r3Base u n_rec n_chg + 3)) = qSalt →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.chgUser j = user ∧ chgSalt j = qSalt)) with
          | some j => chgHandlerReal S P.chgCtx salt24 chgOut chgAead j qVt qS24 (st₁.b152 ctxReg) qAead
          | none =>
              let out := S.hkdfChg qSalt (ck user)
              if out.1 = qVt then
                S.aeadOpen out.2.1 out.2.2 (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead
              else none
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st₂' →
        next.eval S on st₂' = next_res) →
      (r3ScanChgLoop P user ctxReg okReg ptReg (r3Base u n_rec n_chg) next js).eval S on st₂ = next_res := by
  set B := r3Base u n_rec n_chg
  have hctx_eq : ∀ st₂, StoreAgreesOn evenReg st₁ st₂ → st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg :=
    fun _ hag => hag.2.2.2.2.2.2.2.1 ctxReg
  induction js with
  | nil =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    have hnone : ¬ ∃ j : Fin n_chg, P.chgUser j = user ∧ chgSalt j = st₂.b32 (oddReg (B + 3)) := by
      rw [hqSalt]; rintro ⟨j, hj⟩; exact hPrior j (by simp) hj
    have hne_vt : oddReg (B + 1) ≠ oddReg (B + 6) := oddReg_ne (by omega)
    simp only [r3ScanChgLoop, EnvProg.eval, hOnChg _ _ _ _ _ _ hnone, evalLocal, evalPrim,
      hqSalt, updateAt_self, updateAt_ne _ hne_vt, hqVt]
    by_cases hvt : (S.hkdfChg qSalt (ck user)).1 = qVt
    · simp only [hvt, decide_true, ↓reduceIte, hqS24, hctx_eq st₂ hag, hqAead]
      cases hopen : S.aeadOpen (S.hkdfChg qSalt (ck user)).2.1 (S.hkdfChg qSalt (ck user)).2.2
          (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead with
      | none =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_bytes hinv
            (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
      | some pt =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_bytes hinv
            (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
    · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hvt, ↓reduceIte, StoreAgreesOn, updateAt,
          evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r3Inv_scratch_b12 (r3Inv_scratch_b32 (r3Inv_scratch_bytes hinv
          (B + 6) (by omega) _) (B + 4) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    by_cases hu : P.chgUser j = user
    · simp only [r3ScanChgLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqSalt,
        hinv.2.2.2.2.2.2.2.2 j, updateAt_self]
      by_cases hs : chgSalt j = qSalt
      · have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) = some j := by
          simp [hu, hs]
        simp only [hs, decide_true, ↓reduceIte, hqVt, hinv.2.2.2.2.1 j]
        by_cases hvt : qVt = (chgOut j).1
        · simp only [hvt, decide_true, ↓reduceIte, hqS24, hinv.2.2.2.1 j]
          have hopen_branch : ∀ (st_mid : EnvStore),
              StoreAgreesOn evenReg st₁ st_mid →
              R3Inv sk ct recAead salt24 chgSalt chgOut chgAead st_mid →
              st_mid.bytes (oddReg (B + 1)) = qVt →
              st_mid.b24 (oddReg (B + 1)) = qS24 →
              st_mid.b112 (oddReg (B + 2)) = qAead →
              ¬ (qVt = (chgOut j).1 ∧ qS24 = salt24 j ∧ st₁.b152 ctxReg = P.chgCtx j ∧ qAead = chgAead j) →
              (EnvProg.primOp (.openChg (oddReg (r1ChgKeySlot n_rec j.val))
                (oddReg (r1ChgKeySlot n_rec j.val)) (oddReg (B + 1)) (oddReg (B + 1))
                (evenReg ctxReg) (oddReg (B + 2)) (evenReg okReg) (evenReg ptReg)) next).eval S on st_mid = next_res := by
            intro st_mid hag_m hinv_m hmVt hmS24 hmAead hnotreplay
            simp only [EnvProg.eval, evalPrim, hinv_m.2.2.2.2.2.1 j, hinv_m.2.2.2.2.2.2.1 j,
              hmVt, hmS24, hctx_eq st_mid hag_m, hmAead]
            cases hopen : S.aeadOpen (chgOut j).2.1 (chgOut j).2.2
                (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead with
            | none =>
              refine hnext _ ?_ hinv_m
              simp only [hfind, chgHandlerReal, hnotreplay, ↓reduceIte]
              simp only [hvt.symm, ↓reduceIte, hopen]
              exact storeAgrees_updateEven_flag hag_m _ _
            | some pt =>
              refine hnext _ ?_ hinv_m
              simp only [hfind, chgHandlerReal, hnotreplay, ↓reduceIte]
              simp only [hvt.symm, ↓reduceIte, hopen]
              exact storeAgrees_updateEven_b96 (storeAgrees_updateEven_flag hag_m _ _) _ _
          by_cases hs24 : qS24 = salt24 j
          · simp only [hs24, decide_true, ↓reduceIte,
              updateAt_ne _ (oddReg_ne_evenReg (B + 6) ctxReg).symm, hctx_eq st₂ hag]
            by_cases hctx : st₁.b152 ctxReg = P.chgCtx j
            · simp only [hctx, decide_true, ↓reduceIte, hqAead, hinv.2.2.2.2.2.2.2.1 j]
              by_cases ha : qAead = chgAead j
              · simp only [ha, decide_true, ↓reduceIte]
                refine hnext _ ?_ hinv
                simp only [hfind, chgHandlerReal, hvt, hs24, hctx, ha, and_self, ↓reduceIte,
                  StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
              · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => ha hc.2.2.2)
                simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
                  hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                  hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · simp only [hctx, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => hctx hc.2.2.1)
              simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
          · simp only [hs24, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine hopen_branch _ ?_ hinv hqVt hqS24 hqAead (fun hc => hs24 hc.2.1)
            simp only [StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, ↓reduceIte,
              hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hvt' : (chgOut j).1 ≠ qVt := fun eq => hvt eq.symm
          refine hnext _ ?_ hinv
          simp only [hfind, chgHandlerReal, hvt, hvt', false_and, ↓reduceIte,
            StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · have hne : qSalt ≠ chgSalt j := fun eq => hs eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih (fun j' hj' => ?_) _ (storeAgrees_updateOdd_flag hag _ _) hinv
          hqVt hqS24 hqAead hqSalt ?_
        · by_cases heq : j' = j
          · subst heq; exact fun hc => hs hc.2
          · exact hPrior j' (by simp [heq, hj'])
        · intro st₂'
          have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
              rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by simp [hs]
          simpa only [hfind] using hnext st₂'
    · simp only [r3ScanChgLoop, hu, ↓reduceIte]
      refine ih (fun j' hj' => ?_) st₂ hag hinv hqVt hqS24 hqAead hqSalt ?_
      · by_cases heq : j' = j
        · subst heq; exact fun hc => hu hc.1
        · exact hPrior j' (by simp [heq, hj'])
      · intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
            rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by simp [hu]
        simpa only [hfind] using hnext st₂'

private theorem eval_r3Prog (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) (ck : Fin u → Bytes 32)
    (recKm : Fin n_rec → Bytes 32 × Bytes 12) (salt24 : Fin n_chg → Bytes 24)
    (chgOut : Fin n_chg → Env.Byte × Bytes 32 × Bytes 12)
    (on : HkdfCmd u n_rec → EnvStore → EnvStore)
    (recKdfFn : Fin n_rec → Bytes 32 → Bytes 32 × Bytes 12)
    (hOnRec : ∀ j sR kR nR st,
      on (.recKdf j sR kR nR) st =
      let res := recKdfFn j (st.b32 sR)
      { st with b32 := updateAt st.b32 kR res.1, b12 := updateAt st.b12 nR res.2 })
    (hOnChg : ∀ (i : Fin u) sR vR kR nR st,
      (¬ ∃ j : Fin n_chg, P.chgUser j = i ∧ changeKdfSalt S (P.chgCtx j) (salt24 j) = st.b32 sR) →
      on (.chgKdf i sR vR kR nR) st =
      let res := S.hkdfChg (st.b32 sR) (ck i)
      { st with bytes := updateAt st.bytes vR res.1,
                b32 := updateAt st.b32 kR res.2.1,
                b12 := updateAt st.b12 nR res.2.2 }) :
    let pk := fun i => S.xwingPk (sk i)
    let recAead := fun j => S.aeadSeal (recKm j).1 (recKm j).2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgAead := fun j => S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
      (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
    let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
    (r3Prog P sk ct D).eval S on (hkdfInitStore recKm salt24 chgOut) =
    D.eval S
      (evalScanCore S sk ck P.recUser ct
        (fun j qCtx qAead =>
          if qCtx = P.recCtx j ∧ qAead = recAead j then none
          else
            let km := recKdfFn j (recipientKdfSalt S qCtx (ct j))
            S.aeadOpen km.1 km.2 (recipientAad qCtx (ct j)) qAead)
        P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
      (envInitStore pk recEnv chgEnv) := by
  intro pk recAead recEnv chgSalt chgAead chgEnv
  let B := r3Base u n_rec n_chg
  unfold r3Prog; dsimp only
  -- Step 1: `forFin u buildUser`
  let UsrInv : ℕ → EnvStore → Prop := fun k st =>
    (∀ i : Fin u, i.val < k → st.b32 (oddReg (r3SkSlot n_rec n_chg i.val)) = sk i) ∧
    (∀ i : Fin u, i.val < k → st.b1216 (evenReg i.val) = pk i) ∧
    (∀ r, (∀ i : Fin u, i.val < k → r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
    (∀ j : Fin n_rec, st.b32 (oddReg j.val) = (recKm j).1) ∧
    (∀ j : Fin n_rec, st.b12 (oddReg j.val) = (recKm j).2) ∧
    (∀ j : Fin n_chg, st.bytes (oddReg j.val) = (chgOut j).1) ∧
    (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
    (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
    (∀ j : Fin n_chg, st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
    (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
      st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
      st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
      st.b112 (evenReg r) = zeroBytes 112 ∧ st.b152 (evenReg r) = zeroBytes 152 ∧
      st.b1120 (evenReg r) = zeroBytes 1120 ∧ st.b1248 (evenReg r) = zeroBytes 1248 ∧
      st.flag (evenReg r) = false)
  refine eval_forFin_inv S on u _ UsrInv ?_ _ _ _ ?_ ?_
  · intro i p st h
    rcases h with ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩
    refine ⟨_, rfl, ?_⟩
    simp only [evalLocal, evalPrim, updateAt_self]
    refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, fun r hr => ?_, fun j => ?_, u5, u6, u7, fun j => ?_, u9, fun r => ?_⟩
    · dsimp only
      by_cases heq : i' = i
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (oddReg_ne (by unfold r3SkSlot; have := Fin.val_ne_of_ne heq; omega))]
        exact u1 i' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      by_cases heq : i' = i
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
        exact u2 i' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      rw [updateAt_ne _ (fun eq => hr i (by omega) (evenReg_inj eq))]
      exact u3 r (fun i' hi' => hr i' (by omega))
    · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r3SkSlot; omega))]; exact u4 j
    · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r3SkSlot r1ChgKeySlot; omega))]; exact u8 j
    · have h0 := u10 r; dsimp only
      exact ⟨h0.1, h0.2.1, h0.2.2.1, by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
        h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1,
        h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_rec := by unfold oddReg; omega
      simp only [hkdfInitStore, dite_eq_left h]; exact congrArg (fun x => (recKm x).1) (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j; have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_rec := by unfold oddReg; omega
      simp only [hkdfInitStore, dite_eq_left h]; exact congrArg (fun x => (recKm x).2) (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j; have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_chg := by unfold oddReg; omega
      simp only [hkdfInitStore, dite_eq_left h]; exact congrArg (fun x => (chgOut x).1) (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j; have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_chg := by unfold oddReg; omega
      simp only [hkdfInitStore, dite_eq_left h]; exact congrArg salt24 (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j
      have h1 : ¬ (oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 < n_rec) := by
        unfold oddReg r1ChgKeySlot; omega
      have h2 : oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 - n_rec < n_chg := by
        unfold oddReg r1ChgKeySlot; omega
      simp only [hkdfInitStore, dite_eq_right h1, dite_eq_left h2]
      exact congrArg (fun x => (chgOut x).2.1) (Fin.ext (by dsimp only; unfold oddReg r1ChgKeySlot; omega))
    · intro j
      have h1 : ¬ (oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 < n_rec) := by
        unfold oddReg r1ChgKeySlot; omega
      have h2 : oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 - n_rec < n_chg := by
        unfold oddReg r1ChgKeySlot; omega
      simp only [hkdfInitStore, dite_eq_right h1, dite_eq_left h2]
      exact congrArg (fun x => (chgOut x).2.2) (Fin.ext (by dsimp only; unfold oddReg r1ChgKeySlot; omega))
    · intro r
      refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp [hkdfInitStore, evenReg]
  · intro st_u hu
    rcases hu with ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩
    -- Step 2: `forFin n_rec buildRec`
    let RecInv : ℕ → EnvStore → Prop := fun k st =>
      (∀ i : Fin u, st.b32 (oddReg (r3SkSlot n_rec n_chg i.val)) = sk i) ∧
      (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
      (∀ r, (∀ i : Fin u, r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
      (∀ j : Fin n_rec, st.b32 (oddReg j.val) = (recKm j).1) ∧
      (∀ j : Fin n_rec, st.b12 (oddReg j.val) = (recKm j).2) ∧
      (∀ j : Fin n_rec, j.val < k → st.b1120 (oddReg j.val) = ct j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b112 (oddReg j.val) = recAead j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b1248 (evenReg j.val) = recEnv j) ∧
      (∀ r, (∀ j : Fin n_rec, j.val < k → r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
      (∀ j : Fin n_chg, st.bytes (oddReg j.val) = (chgOut j).1) ∧
      (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
      (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
      (∀ j : Fin n_chg, st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
      (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
        st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
        st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
        st.b112 (evenReg r) = zeroBytes 112 ∧ st.b152 (evenReg r) = zeroBytes 152 ∧
        st.b1120 (evenReg r) = zeroBytes 1120 ∧ st.flag (evenReg r) = false)
    refine eval_forFin_inv S on n_rec _ RecInv ?_ _ _ _ ?_ ?_
    · intro j p st h
      rcases h with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
      refine ⟨_, rfl, ?_⟩
      simp only [evalLocal, evalPrim, updateAt_self, r4 j, r5 j]
      refine ⟨r1, r2, r3, r4, r5, fun j' hj' => ?_, fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_,
        r10, r11, r12, r13, fun r => ?_⟩
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
          exact r6 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
          exact r7 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
          exact r8 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq))]
        exact r9 r (fun j' hj' => hr j' (by omega))
      · have h0 := r14 r; dsimp only
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.2.2.1,
          h0.2.2.2.2.2.2.2.2.2⟩
    · exact ⟨fun i => u1 i i.isLt, fun i => u2 i i.isLt, fun r hr => u3 r (fun i _ => hr i),
        u4, u5, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
        fun r _ => (u10 r).2.2.2.2.2.2.2.2.2.1, u6, u7, u8, u9,
        fun r => ⟨(u10 r).1, (u10 r).2.1, (u10 r).2.2.1, (u10 r).2.2.2.1, (u10 r).2.2.2.2.1,
          (u10 r).2.2.2.2.2.1, (u10 r).2.2.2.2.2.2.1, (u10 r).2.2.2.2.2.2.2.1,
          (u10 r).2.2.2.2.2.2.2.2.1, (u10 r).2.2.2.2.2.2.2.2.2.2⟩⟩
    · intro st_r hr
      rcases hr with ⟨r1, r2, r3, _, _, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
      -- Step 3: `forFin n_chg buildChg`
      let ChgInv : ℕ → EnvStore → Prop := fun k st =>
        (∀ i : Fin u, st.b32 (oddReg (r3SkSlot n_rec n_chg i.val)) = sk i) ∧
        (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
        (∀ r, (∀ i : Fin u, r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
        (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
        (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
        (∀ j : Fin n_rec, st.b1248 (evenReg j.val) = recEnv j) ∧
        (∀ r, (∀ j : Fin n_rec, r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
        (∀ j : Fin n_chg, st.bytes (oddReg j.val) = (chgOut j).1) ∧
        (∀ j : Fin n_chg, st.b24 (oddReg j.val) = salt24 j) ∧
        (∀ j : Fin n_chg, st.b32 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.1) ∧
        (∀ j : Fin n_chg, st.b12 (oddReg (r1ChgKeySlot n_rec j.val)) = (chgOut j).2.2) ∧
        (∀ j : Fin n_chg, j.val < k → st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
        (∀ j : Fin n_chg, j.val < k → st.b32 (oddReg (r3ChgSaltSlot u n_rec n_chg j.val)) = chgSalt j) ∧
        (∀ j : Fin n_chg, j.val < k → st.b152 (evenReg j.val) = chgEnv j) ∧
        (∀ r, (∀ j : Fin n_chg, j.val < k → r ≠ j.val) → st.b152 (evenReg r) = zeroBytes 152) ∧
        (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
          st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
          st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
          st.b112 (evenReg r) = zeroBytes 112 ∧ st.b1120 (evenReg r) = zeroBytes 1120 ∧
          st.flag (evenReg r) = false)
      refine eval_forFin_inv S on n_chg _ ChgInv ?_ _ _ _ ?_ ?_
      · intro j p st h
        rcases h with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
        refine ⟨_, rfl, ?_⟩
        have hne_k_salt : oddReg (r1ChgKeySlot n_rec j.val) ≠ oddReg (r3ChgSaltSlot u n_rec n_chg j.val) :=
          oddReg_ne (by unfold r1ChgKeySlot r3ChgSaltSlot; omega)
        simp only [evalLocal, evalPrim, updateAt_self, updateAt_ne _ hne_k_salt, c8 j, c9 j, c10 j, c11 j]
        refine ⟨fun i => ?_, c2, c3, c4, fun j' => ?_, c6, c7, c8, c9, fun j' => ?_, c11,
          fun j' hj' => ?_, fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_, fun r => ?_⟩
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r3SkSlot r3ChgSaltSlot; omega))]; exact c1 i
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; omega))]; exact c5 j'
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot r3ChgSaltSlot; omega))]; exact c10 j'
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (oddReg_ne (by unfold r1ChgKeySlot; have := Fin.val_ne_of_ne heq; omega))]
            exact c12 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (oddReg_ne (by unfold r3ChgSaltSlot; have := Fin.val_ne_of_ne heq; omega))]
            exact c13 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq))),
                updateAt_ne _ (oddReg_ne_evenReg _ _).symm]
            exact c14 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq)),
              updateAt_ne _ (oddReg_ne_evenReg _ _).symm]
          exact c15 r (fun j' hj' => hr j' (by omega))
        · have h0 := c16 r; dsimp only
          exact ⟨h0.1, h0.2.1, h0.2.2.1,
            by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
            h0.2.2.2.2.1,
            by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.1,
            by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.1,
            h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2⟩
      · exact ⟨r1, r2, r3, fun j => r6 j j.isLt, fun j => r7 j j.isLt, fun j => r8 j j.isLt,
          fun r hr => r9 r (fun j _ => hr j), r10, r11, r12, r13,
          fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
          fun r _ => (r14 r).2.2.2.2.2.2.2.1,
          fun r => ⟨(r14 r).1, (r14 r).2.1, (r14 r).2.2.1, (r14 r).2.2.2.1, (r14 r).2.2.2.2.1,
            (r14 r).2.2.2.2.2.1, (r14 r).2.2.2.2.2.2.1, (r14 r).2.2.2.2.2.2.2.2.1,
            (r14 r).2.2.2.2.2.2.2.2.2⟩⟩
      · intro st_fin hfin
        rcases hfin with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
        refine eval_compileProg S evenReg evenReg_inj
          (evalScanCore S sk ck P.recUser ct
            (fun j qCtx qAead =>
              if qCtx = P.recCtx j ∧ qAead = recAead j then none
              else
                let km := recKdfFn j (recipientKdfSalt S qCtx (ct j))
                S.aeadOpen km.1 km.2 (recipientAad qCtx (ct j)) qAead)
            P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
          on (r3TranslateScan P B)
          (R3Inv sk ct recAead salt24 chgSalt chgOut chgAead)
          (fun _ _ hinv hpres => r3Inv_preservesOff hinv hpres)
          ?_ D (envInitStore pk recEnv chgEnv) st_fin ?_ ?_
        · intro cmd next st₁ st₂ next_res hag hinv hnext
          cases cmd with
          | scanRec user ctxReg envReg okReg ptReg =>
            have henv : st₂.b1248 (evenReg envReg) = st₁.b1248 envReg := hag.2.2.2.2.2.2.2.2.2.2.1 envReg
            simp only [r3TranslateScan, EnvProg.eval, evalPrim, henv]
            cases hunp : unpackRecipientEnv (st₁.b1248 envReg) with
            | none =>
              simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
              refine hnext _ ?_ hinv
              simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            | some p =>
              rcases p with ⟨qCt, qAead⟩
              simp only [updateAt_self, ↓reduceIte]
              refine eval_r3ScanRecLoop S P sk ct recAead salt24 chgSalt chgOut chgAead on recKdfFn hOnRec
                user ctxReg okReg ptReg qCt qAead next next_res st₁ (List.finRange n_rec) _
                (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b1120 (storeAgrees_updateOdd_flag hag _ _) _ _) _ _)
                (r3Inv_scratch_b112 (r3Inv_scratch_b1120 hinv (B + 1) (by omega) _) (B + 2) (by omega) _)
                (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
              dsimp only; intro st₂' hag' hinv'
              refine hnext st₂' ?_ hinv'
              simpa only [evalScanCore, hunp] using hag'
          | scanChg user ctxReg envReg okReg ptReg =>
            have henv : st₂.b152 (evenReg envReg) = st₁.b152 envReg := hag.2.2.2.2.2.2.2.1 envReg
            have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
            simp only [r3TranslateScan, EnvProg.eval, evalPrim, henv]
            cases hunp : unpackChangeEnv (st₁.b152 envReg) with
            | none =>
              simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
              refine hnext _ ?_ hinv
              simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            | some p =>
              rcases p with ⟨qVt, qS24, qAead⟩
              simp only [updateAt_self, ↓reduceIte, hctx]
              refine eval_r3ScanChgLoop S P sk ct recAead ck salt24 chgSalt chgOut chgAead on hOnChg
                user ctxReg okReg ptReg qVt qS24 qAead (changeKdfSalt S (st₁.b152 ctxReg) qS24)
                next next_res st₁ (List.finRange n_chg)
                (fun j hj => False.elim (hj (List.mem_finRange j))) _
                (storeAgrees_updateOdd_b32 (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b24
                  (storeAgrees_updateOdd_bytes (storeAgrees_updateOdd_flag hag _ _) _ _) _ _) _ _) _ _)
                (r3Inv_scratch_b32 (r3Inv_scratch_b112 (r3Inv_scratch_b24
                  (r3Inv_scratch_bytes hinv (B + 1) (by omega) _) (B + 1) (by omega) _)
                  (B + 2) (by omega) _) (B + 3) (by omega) _)
                (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
              dsimp only; intro st₂' hag' hinv'
              refine hnext st₂' ?_ hinv'
              simpa only [evalScanCore, hunp] using hag'
        · refine ⟨fun r => (c16 r).1, fun r => (c16 r).2.1, fun r => (c16 r).2.2.1,
            fun r => (c16 r).2.2.2.1, fun r => (c16 r).2.2.2.2.1, fun r => (c16 r).2.2.2.2.2.1,
            fun r => (c16 r).2.2.2.2.2.2.1, fun r => ?_, fun r => (c16 r).2.2.2.2.2.2.2.1,
            fun r => ?_, fun r => ?_, fun r => (c16 r).2.2.2.2.2.2.2.2⟩
          · simp only [envInitStore]; split_ifs with h
            · exact c14 ⟨r, h⟩ h
            · exact c15 r (fun j _ heq => h (heq ▸ j.isLt))
          · simp only [envInitStore]; split_ifs with h
            · exact c2 ⟨r, h⟩
            · exact c3 r (fun i heq => h (heq ▸ i.isLt))
          · simp only [envInitStore]; split_ifs with h
            · exact c6 ⟨r, h⟩
            · exact c7 r (fun j heq => h (heq ▸ j.isLt))
        · exact ⟨c1, c4, c5, c9, c8, c10, c11, fun j => c12 j j.isLt, fun j => c13 j j.isLt⟩

/-- **PROVED REDUCTION 3 (`anonKemEnv` ↔ `randKdfEnv`)**: exact reduction to the
concrete multi-user `HKDF-SHA256` PRF game `HkdfSha256MultiPRF S`. -/
theorem hkdf_prf_reduction (S : EnvSuite) (hPrf : HkdfSha256MultiPRF S)
    (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u)) (t : ℕ)
    (ht : D.work + hkdfPrfOverhead u n_rec n_chg D.onlineQueries ≤ t) :
    |yes (anonKemEnv S hideRecipients P D) - yes (randKdfEnv S hideRecipients P D)| ≤
      hkdfMultiPrfBound (u + n_rec) (n_rec + n_chg) t := by
  unfold anonKemEnv randKdfEnv
  refine abs_yes_uniform_bind_le _ _ _ fun sk => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun skAnon => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun coins => ?_
  let pk : Fin u → Bytes 1216 := fun i => S.xwingPk (sk i)
  let ct : Fin n_rec → Bytes 1120 := hybridCt S hideRecipients pk skAnon P.recUser coins
  let recSalt : Fin n_rec → Bytes 32 := fun j => recipientKdfSalt S (P.recCtx j) (ct j)
  have hreal : hkdfPrfReal S u n_rec n_chg recSalt P.chgUser P.chgCtx (r3Prog P sk ct D) =
      (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
      (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
      (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
        let recAead := fun j =>
          let km := S.hkdfRec (recipientKdfSalt S (P.recCtx j) (ct j)) (ss j)
          S.aeadSeal km.1 km.2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
        let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
        let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
        let chgOut := fun j => S.hkdfChg (chgSalt j) (ck (P.chgUser j))
        let chgAead := fun j =>
          S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
            (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
        let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
        D.eval S
          (evalScanCore S sk ck P.recUser ct (recHandlerKem S P.recCtx ct ss recAead)
            P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
          (envInitStore pk recEnv chgEnv) := by
    unfold hkdfPrfReal
    congr 1; funext ss; congr 1; funext ck; congr 1; funext salt24
    exact eval_r3Prog S P D sk ct ck
      (fun j => S.hkdfRec (recSalt j) (ss j)) salt24
      (fun j => S.hkdfChg (changeKdfSalt S (P.chgCtx j) (salt24 j)) (ck (P.chgUser j)))
      (hkdfRealOracle S ss ck) (fun j s => S.hkdfRec s (ss j))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
  have hideal : hkdfPrfIdeal S u n_rec n_chg recSalt P.chgUser P.chgCtx (r3Prog P sk ct D) =
      (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
      (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
      (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
      (uniformPMF (Fin n_rec → Bytes 32 × Bytes 12)).bind fun recKm =>
      (uniformPMF (Fin n_chg → Env.Byte × Bytes 32 × Bytes 12)).bind fun chgOut =>
        let recAead := fun j =>
          S.aeadSeal (recKm j).1 (recKm j).2 (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
        let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
        let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
        let chgAead := fun j =>
          S.aeadSeal (chgOut j).2.1 (chgOut j).2.2
            (changeAad (chgOut j).1 (salt24 j) (P.chgCtx j)) (P.chgPt j)
        let chgEnv := fun j => packChangeEnv (chgOut j).1 (salt24 j) (chgAead j)
        D.eval S
          (evalScanCore S sk ck P.recUser ct (recHandlerKdf S P.recCtx ct ss recKm recAead)
            P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
          (envInitStore pk recEnv chgEnv) := by
    unfold hkdfPrfIdeal
    congr 1; funext ss; congr 1; funext ck; congr 1; funext salt24
    congr 1; funext recKm; congr 1; funext chgOut
    refine eval_r3Prog S P D sk ct ck recKm salt24 chgOut
      (hkdfIdealOracle S ss ck recSalt recKm P.chgUser (fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)) chgOut)
      (fun j s => if s = recSalt j then recKm j else S.hkdfRec s (ss j))
      (fun _ _ _ _ _ => rfl) ?_
    intro i sR vR kR nR st hnone
    have hfind : (List.finRange n_chg).find?
        (fun j => decide (P.chgUser j = i ∧ changeKdfSalt S (P.chgCtx j) (salt24 j) = st.b32 sR)) = none := by
      rw [List.find?_eq_none]
      intro j _
      simp only [decide_eq_true_eq]
      exact fun hc => hnone ⟨j, hc⟩
    simp only [hkdfIdealOracle, hfind]
  rw [← hreal, ← hideal]
  have hc := r3Prog_cost P sk ct D
  exact hPrf u n_rec n_chg recSalt P.chgUser P.chgCtx (r3Prog P sk ct D) t (by omega)

/-! ## 6. Concrete Reduction 4 (`ChaCha20Poly1305MultiAEAD`: `randKdfEnv` ↔ `opaqueEnv`) -/

def r4SkSlot (n_rec i : ℕ) : ℕ := n_rec + i
def r4CkSlot (u n_rec i : ℕ) : ℕ := n_rec + u + i
def r4RecSaltSlot (u n_rec j : ℕ) : ℕ := n_rec + 2 * u + j
def r4ChgSaltSlot (u n_rec j : ℕ) : ℕ := 2 * n_rec + 2 * u + j
def r4Base (u n_rec n_chg : ℕ) : ℕ := 2 * n_rec + n_chg + 2 * u + 4

/-- Exact offline work overhead of Reduction 4 (`ChaCha20Poly1305MultiAEAD`). -/
def aeadOverhead (u n_rec n_chg q_D : ℕ) : ℕ :=
  3 * u + 4 * n_rec + 4 * n_chg + (15 * n_rec + 20 * n_chg + 70) * q_D

def r4ScanRecLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (AeadOpenCmd n_rec n_chg)) : List (Fin n_rec) → EnvProg (AeadOpenCmd n_rec n_chg)
  | [] =>
      let skSlot := oddReg (r4SkSlot n_rec user.val)
      .primOp (.xwingDecap skSlot (oddReg (base + 1)) (oddReg (base + 2))) <|
      .primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
      .primOp (.hkdfRec (oddReg (base + 3)) (oddReg (base + 2)) (oddReg (base + 4)) (oddReg (base + 4))) <|
      .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
        (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next
  | j :: rest =>
      if P.recUser j = user then
        let saltSlot := oddReg (r4RecSaltSlot u n_rec j.val)
        .localOp (.eqB1120 (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.primOp (.recKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
           .localOp (.eqB32 (oddReg (base + 3)) saltSlot (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.online (.openRec j (evenReg ctxReg) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
             (.primOp (.hkdfRec (oddReg (base + 3)) (oddReg j.val) (oddReg (base + 4)) (oddReg (base + 4))) <|
              .primOp (.openRec (oddReg (base + 4)) (oddReg (base + 4)) (evenReg ctxReg)
                (oddReg (base + 1)) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next))
          (r4ScanRecLoop P user ctxReg okReg ptReg base next rest)
      else
        r4ScanRecLoop P user ctxReg okReg ptReg base next rest

def r4ScanChgLoop {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ)
    (next : EnvProg (AeadOpenCmd n_rec n_chg)) : List (Fin n_chg) → EnvProg (AeadOpenCmd n_rec n_chg)
  | [] =>
      let ckSlot := oddReg (r4CkSlot u n_rec user.val)
      .primOp (.hkdfChg (oddReg (base + 3)) ckSlot (oddReg (base + 6)) (oddReg (base + 4)) (oddReg (base + 4))) <|
      .localOp (.eqByte (oddReg (base + 6)) (oddReg (base + 1)) (oddReg (base + 5))) <|
      .branch (oddReg (base + 5))
        (.primOp (.openChg (oddReg (base + 4)) (oddReg (base + 4)) (oddReg (base + 1))
          (oddReg (base + 1)) (evenReg ctxReg) (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
        (.localOp (.setFlag (evenReg okReg) false) next)
  | j :: rest =>
      if P.chgUser j = user then
        let saltSlot := oddReg (r4ChgSaltSlot u n_rec j.val)
        .localOp (.eqB32 (oddReg (base + 3)) saltSlot (oddReg (base + 5))) <|
        .branch (oddReg (base + 5))
          (.localOp (.eqByte (oddReg (base + 1)) (oddReg j.val) (oddReg (base + 5))) <|
           .branch (oddReg (base + 5))
             (.online (.openChg j (oddReg (base + 1)) (oddReg (base + 1)) (evenReg ctxReg)
               (oddReg (base + 2)) (evenReg okReg) (evenReg ptReg)) next)
             (.localOp (.setFlag (evenReg okReg) false) next))
          (r4ScanChgLoop P user ctxReg okReg ptReg base next rest)
      else
        r4ScanChgLoop P user ctxReg okReg ptReg base next rest

def r4TranslateScan {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg) (base : ℕ) :
    ScanCmd u → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg)
  | .scanRec user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackRec (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (r4ScanRecLoop P user ctxReg okReg ptReg base next (List.finRange n_rec))
        (.localOp (.setFlag (evenReg okReg) false) next)
  | .scanChg user ctxReg envReg okReg ptReg, next =>
      .primOp (.unpackChg (evenReg envReg) (oddReg (base + 0)) (oddReg (base + 1))
        (oddReg (base + 1)) (oddReg (base + 2))) <|
      .branch (oddReg (base + 0))
        (.primOp (.chgKdfSalt (evenReg ctxReg) (oddReg (base + 1)) (oddReg (base + 3))) <|
         r4ScanChgLoop P user ctxReg okReg ptReg base next (List.finRange n_chg))
        (.localOp (.setFlag (evenReg okReg) false) next)

def r4Prog {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (recSalt : Fin n_rec → Bytes 32)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24)
    (chgVt : Fin n_chg → Env.Byte) (chgSalt : Fin n_chg → Bytes 32)
    (D : EnvProg (ScanCmd u)) : EnvProg (AeadOpenCmd n_rec n_chg) :=
  let base := r4Base u n_rec n_chg
  let buildUser : Fin u → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg) := fun i next =>
    let skSlot := oddReg (r4SkSlot n_rec i.val)
    let ckSlot := oddReg (r4CkSlot u n_rec i.val)
    .localOp (.setB32 skSlot (sk i)) <|
    .primOp (.xwingPk skSlot (evenReg i.val)) <|
    .localOp (.setB32 ckSlot (ck i)) next
  let buildRec : Fin n_rec → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg) := fun j next =>
    let sSlot := oddReg (r4RecSaltSlot u n_rec j.val)
    .localOp (.setB1120 (oddReg j.val) (ct j)) <|
    .localOp (.setB32 (oddReg j.val) (ss j)) <|
    .localOp (.setB32 sSlot (recSalt j)) <|
    .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next
  let buildChg : Fin n_chg → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg) := fun j next =>
    let kSlot := oddReg (r1ChgKeySlot n_rec j.val)
    let sSlot := oddReg (r4ChgSaltSlot u n_rec j.val)
    .localOp (.setByte (oddReg j.val) (chgVt j)) <|
    .localOp (.setB24 (oddReg j.val) (salt24 j)) <|
    .localOp (.setB32 sSlot (chgSalt j)) <|
    .primOp (.packChg (oddReg j.val) (oddReg j.val) kSlot (evenReg j.val)) next
  forFin u buildUser <|
  forFin n_rec buildRec <|
  forFin n_chg buildChg <|
  compileProg evenReg (r4TranslateScan P base) D

private theorem r4ScanRecLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (AeadOpenCmd n_rec n_chg))
    (js : List (Fin n_rec)) :
    (r4ScanRecLoop P user ctxReg okReg ptReg base next js).work ≤
      15 * js.length + 50 + next.work ∧
    (r4ScanRecLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      1 + next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r4ScanRecLoop, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks, List.length_nil]; omega
  | cons j rest ih =>
    simp only [r4ScanRecLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]; omega
    · omega

private theorem r4ScanChgLoop_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (user : Fin u) (ctxReg okReg ptReg base : ℕ) (next : EnvProg (AeadOpenCmd n_rec n_chg))
    (js : List (Fin n_chg)) :
    (r4ScanChgLoop P user ctxReg okReg ptReg base next js).work ≤
      20 * js.length + 40 + next.work ∧
    (r4ScanChgLoop P user ctxReg okReg ptReg base next js).onlineQueries ≤
      1 + next.onlineQueries := by
  induction js with
  | nil =>
    simp only [r4ScanChgLoop, EnvProg.work, EnvProg.onlineQueries, primCost, List.length_nil]; omega
  | cons j rest ih =>
    simp only [r4ScanChgLoop, List.length_cons]
    split_ifs
    · simp only [EnvProg.work, EnvProg.onlineQueries]; omega
    · omega

theorem r4Prog_cost {u n_rec n_chg : ℕ} (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (recSalt : Fin n_rec → Bytes 32)
    (ck : Fin u → Bytes 32) (salt24 : Fin n_chg → Bytes 24)
    (chgVt : Fin n_chg → Env.Byte) (chgSalt : Fin n_chg → Bytes 32)
    (D : EnvProg (ScanCmd u)) :
    (r4Prog P sk ct ss recSalt ck salt24 chgVt chgSalt D).work ≤
      D.work + aeadOverhead u n_rec n_chg D.onlineQueries ∧
    (r4Prog P sk ct ss recSalt ck salt24 chgVt chgSalt D).onlineQueries ≤ D.onlineQueries := by
  unfold r4Prog aeadOverhead
  have htr : ∀ cmd next,
      (r4TranslateScan P (r4Base u n_rec n_chg) cmd next).work ≤
        (15 * n_rec + 20 * n_chg + 70) + next.work ∧
      (r4TranslateScan P (r4Base u n_rec n_chg) cmd next).onlineQueries ≤
        1 + next.onlineQueries := by
    intro cmd next
    cases cmd with
    | scanRec user ctxReg envReg okReg ptReg =>
      have hl := r4ScanRecLoop_cost P user ctxReg okReg ptReg (r4Base u n_rec n_chg) next (List.finRange n_rec)
      rw [List.length_finRange] at hl
      simp only [r4TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost]; omega
    | scanChg user ctxReg envReg okReg ptReg =>
      have hl := r4ScanChgLoop_cost P user ctxReg okReg ptReg (r4Base u n_rec n_chg) next (List.finRange n_chg)
      rw [List.length_finRange] at hl
      simp only [r4TranslateScan, EnvProg.work, EnvProg.onlineQueries, primCost, sha256Blocks]; omega
  let pComp := compileProg evenReg (r4TranslateScan P (r4Base u n_rec n_chg)) D
  let stepChg : Fin n_chg → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg) := fun j next =>
    .localOp (.setByte (oddReg j.val) (chgVt j)) <|
    .localOp (.setB24 (oddReg j.val) (salt24 j)) <|
    .localOp (.setB32 (oddReg (r4ChgSaltSlot u n_rec j.val)) (chgSalt j)) <|
    .primOp (.packChg (oddReg j.val) (oddReg j.val) (oddReg (r1ChgKeySlot n_rec j.val)) (evenReg j.val)) next
  let pChg := forFin n_chg stepChg pComp
  let stepRec : Fin n_rec → EnvProg (AeadOpenCmd n_rec n_chg) → EnvProg (AeadOpenCmd n_rec n_chg) := fun j next =>
    .localOp (.setB1120 (oddReg j.val) (ct j)) <|
    .localOp (.setB32 (oddReg j.val) (ss j)) <|
    .localOp (.setB32 (oddReg (r4RecSaltSlot u n_rec j.val)) (recSalt j)) <|
    .primOp (.packRec (oddReg j.val) (oddReg j.val) (evenReg j.val)) next
  let pRec := forFin n_rec stepRec pChg
  have hc := compileProg_cost evenReg (r4TranslateScan P (r4Base u n_rec n_chg))
    (15 * n_rec + 20 * n_chg + 70) 1 (fun c n => (htr c n).1) (fun c n => (htr c n).2) D
  have hchg := forFin_cost n_chg stepChg 4 0
    (by intro j p; simp [stepChg, EnvProg.work, primCost]; omega)
    (by intro j p; simp [stepChg, EnvProg.onlineQueries]) pComp
  have hrec := forFin_cost n_rec stepRec 4 0
    (by intro j p; simp [stepRec, EnvProg.work, primCost]; omega)
    (by intro j p; simp [stepRec, EnvProg.onlineQueries]) pChg
  have husr := forFin_cost u
    (fun i next =>
      .localOp (.setB32 (oddReg (r4SkSlot n_rec i.val)) (sk i)) <|
      .primOp (.xwingPk (oddReg (r4SkSlot n_rec i.val)) (evenReg i.val)) <|
      .localOp (.setB32 (oddReg (r4CkSlot u n_rec i.val)) (ck i)) next)
    3 0 (by intro i p; simp [EnvProg.work, primCost]; omega)
    (by intro i p; simp [EnvProg.onlineQueries]) pRec
  dsimp only [pRec, pChg, stepRec, stepChg, pComp] at husr hrec hchg hc ⊢
  exact ⟨by omega, by omega⟩

/-- Odd-register invariant for Reduction 4 (`ChaCha20Poly1305MultiAEAD`). -/
def R4Inv {u n_rec n_chg : ℕ}
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32)
    (recSalt : Fin n_rec → Bytes 32) (ck : Fin u → Bytes 32)
    (chgVt : Fin n_chg → Env.Byte) (chgSalt : Fin n_chg → Bytes 32)
    (st : EnvStore) : Prop :=
  (∀ i : Fin u, st.b32 (oddReg (r4SkSlot n_rec i.val)) = sk i) ∧
  (∀ i : Fin u, st.b32 (oddReg (r4CkSlot u n_rec i.val)) = ck i) ∧
  (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
  (∀ j : Fin n_rec, st.b32 (oddReg j.val) = ss j) ∧
  (∀ j : Fin n_rec, st.b32 (oddReg (r4RecSaltSlot u n_rec j.val)) = recSalt j) ∧
  (∀ j : Fin n_chg, st.bytes (oddReg j.val) = chgVt j) ∧
  (∀ j : Fin n_chg, st.b32 (oddReg (r4ChgSaltSlot u n_rec j.val)) = chgSalt j)

private theorem r4Inv_preservesOff {u n_rec n_chg : ℕ}
    {sk : Fin u → Bytes 32} {ct : Fin n_rec → Bytes 1120} {ss : Fin n_rec → Bytes 32}
    {recSalt : Fin n_rec → Bytes 32} {ck : Fin u → Bytes 32}
    {chgVt : Fin n_chg → Env.Byte} {chgSalt : Fin n_chg → Bytes 32}
    {st st' : EnvStore}
    (hinv : R4Inv sk ct ss recSalt ck chgVt chgSalt st)
    (hpres : StorePreservesOff evenReg st st') :
    R4Inv sk ct ss recSalt ck chgVt chgSalt st' := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7⟩
  rcases hpres with ⟨p1, _, _, p4, _, _, _, _, p9, _, _, _⟩
  exact ⟨fun i => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a1 i,
         fun i => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a2 i,
         fun j => by rw [p9 _ (oddReg_ne_evenReg _)]; exact a3 j,
         fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a4 j,
         fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a5 j,
         fun j => by rw [p1 _ (oddReg_ne_evenReg _)]; exact a6 j,
         fun j => by rw [p4 _ (oddReg_ne_evenReg _)]; exact a7 j⟩

private theorem r4Inv_scratch_bytes {u n_rec n_chg : ℕ} {sk ct ss recSalt ck chgVt chgSalt}
    {st : EnvStore} (hinv : R4Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct ss recSalt ck chgVt chgSalt st)
    (k : ℕ) (hk : r4Base u n_rec n_chg ≤ k) (v : Env.Byte) :
    R4Inv sk ct ss recSalt ck chgVt chgSalt { st with bytes := updateAt st.bytes (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7⟩; unfold r4Base at hk
  exact ⟨a1, a2, a3, a4, a5, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a6 j, a7⟩

private theorem r4Inv_scratch_b32 {u n_rec n_chg : ℕ} {sk ct ss recSalt ck chgVt chgSalt}
    {st : EnvStore} (hinv : R4Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct ss recSalt ck chgVt chgSalt st)
    (k : ℕ) (hk : r4Base u n_rec n_chg ≤ k) (v : Bytes 32) :
    R4Inv sk ct ss recSalt ck chgVt chgSalt { st with b32 := updateAt st.b32 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7⟩; unfold r4Base at hk
  exact ⟨fun i => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4SkSlot; omega))]; exact a1 i,
    fun i => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4CkSlot; omega))]; exact a2 i,
    a3, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a4 j,
    fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4RecSaltSlot; omega))]; exact a5 j,
    a6, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4ChgSaltSlot; omega))]; exact a7 j⟩

private theorem r4Inv_scratch_b1120 {u n_rec n_chg : ℕ} {sk ct ss recSalt ck chgVt chgSalt}
    {st : EnvStore} (hinv : R4Inv (u := u) (n_rec := n_rec) (n_chg := n_chg) sk ct ss recSalt ck chgVt chgSalt st)
    (k : ℕ) (hk : r4Base u n_rec n_chg ≤ k) (v : Bytes 1120) :
    R4Inv sk ct ss recSalt ck chgVt chgSalt { st with b1120 := updateAt st.b1120 (oddReg k) v } := by
  rcases hinv with ⟨a1, a2, a3, a4, a5, a6, a7⟩; unfold r4Base at hk
  exact ⟨a1, a2, fun j => by dsimp only; rw [updateAt_ne _ (oddReg_ne (by omega))]; exact a3 j, a4, a5, a6, a7⟩

private theorem eval_r4ScanRecLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32)
    (ck : Fin u → Bytes 32) (chgVt : Fin n_chg → Env.Byte) (chgSalt : Fin n_chg → Bytes 32)
    (on : AeadOpenCmd n_rec n_chg → EnvStore → EnvStore)
    (openRecFn : Fin n_rec → Bytes 152 → Bytes 112 → Option (Bytes 96))
    (hOnRec : ∀ j ctxR aeadR okR ptR st,
      on (.openRec j ctxR aeadR okR ptR) st =
      match openRecFn j (st.b152 ctxR) (st.b112 aeadR) with
      | some pt => { st with flag := updateAt st.flag okR true, b96 := updateAt st.b96 ptR pt }
      | none => { st with flag := updateAt st.flag okR false })
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qCt : Bytes 1120) (qAead : Bytes 112)
    (next : EnvProg (AeadOpenCmd n_rec n_chg)) (next_res : PMF Bool)
    (st₁ : EnvStore) (js : List (Fin n_rec)) :
    let recSalt := fun j => recipientKdfSalt S (P.recCtx j) (ct j)
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R4Inv sk ct ss recSalt ck chgVt chgSalt st₂ →
      st₂.b1120 (oddReg (r4Base u n_rec n_chg + 1)) = qCt →
      st₂.b112 (oddReg (r4Base u n_rec n_chg + 2)) = qAead →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.recUser j = user ∧ ct j = qCt)) with
          | some j =>
              let qSalt := recipientKdfSalt S (st₁.b152 ctxReg) (ct j)
              if qSalt = recSalt j then openRecFn j (st₁.b152 ctxReg) qAead
              else
                let km := S.hkdfRec qSalt (ss j)
                S.aeadOpen km.1 km.2 (recipientAad (st₁.b152 ctxReg) (ct j)) qAead
          | none =>
              let s := S.xwingDecap (sk user) qCt
              let km := S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) s
              S.aeadOpen km.1 km.2 (recipientAad (st₁.b152 ctxReg) qCt) qAead
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R4Inv sk ct ss recSalt ck chgVt chgSalt st₂' →
        next.eval S on st₂' = next_res) →
      (r4ScanRecLoop P user ctxReg okReg ptReg (r4Base u n_rec n_chg) next js).eval S on st₂ = next_res := by
  intro recSalt
  set B := r4Base u n_rec n_chg
  induction js with
  | nil =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    have hne1 : oddReg (B + 2) ≠ oddReg (B + 3) := oddReg_ne (by omega)
    simp only [r4ScanRecLoop, EnvProg.eval, evalPrim, hinv.1 user, hqCt, hctx, hqAead,
      updateAt_self, updateAt_ne _ hne1]
    cases hopen : S.aeadOpen
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).1
        (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (S.xwingDecap (sk user) qCt)).2
        (recipientAad (st₁.b152 ctxReg) qCt) qAead with
    | none =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r4Inv_scratch_b32 (r4Inv_scratch_b32 (r4Inv_scratch_b32 hinv
          (B + 2) (by omega) _) (B + 3) (by omega) _) (B + 4) (by omega) _
    | some pt =>
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hopen, StoreAgreesOn, updateAt, evenReg_eq_oddReg_iff,
          evenReg_eq_evenReg_iff, ↓reduceIte,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r4Inv_scratch_b32 (r4Inv_scratch_b32 (r4Inv_scratch_b32 hinv
          (B + 2) (by omega) _) (B + 3) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqCt hqAead hnext
    have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
    by_cases hu : P.recUser j = user
    · simp only [r4ScanRecLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqCt, hinv.2.2.1 j, updateAt_self]
      by_cases hct : ct j = qCt
      · have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) = some j := by
          simp [hu, hct]
        have hne_rs : oddReg (r4RecSaltSlot u n_rec j.val) ≠ oddReg (B + 3) :=
          oddReg_ne (by unfold B r4Base r4RecSaltSlot; omega)
        simp only [hct, decide_true, ↓reduceIte, evalPrim, hctx, hqCt, updateAt_self,
          updateAt_ne _ hne_rs, hinv.2.2.2.2.1 j]
        by_cases hs : recipientKdfSalt S (st₁.b152 ctxReg) qCt = recSalt j
        · simp only [hs, decide_true, ↓reduceIte, hOnRec, hctx, hqAead]
          cases hopen : openRecFn j (st₁.b152 ctxReg) qAead with
          | none =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hct, hs, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r4Inv_scratch_b32 hinv (B + 3) (by omega) _
          | some pt =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hct, hs, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r4Inv_scratch_b32 hinv (B + 3) (by omega) _
        · have hne_ss : oddReg j.val ≠ oddReg (B + 3) := oddReg_ne (by unfold B r4Base; omega)
          simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte,
            updateAt_ne _ hne_ss, hinv.2.2.2.1 j, hqAead]
          cases hopen : S.aeadOpen (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).1
              (S.hkdfRec (recipientKdfSalt S (st₁.b152 ctxReg) qCt) (ss j)).2
              (recipientAad (st₁.b152 ctxReg) qCt) qAead with
          | none =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hct, hs, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r4Inv_scratch_b32 (r4Inv_scratch_b32 hinv (B + 3) (by omega) _) (B + 4) (by omega) _
          | some pt =>
            refine hnext _ ?_ ?_
            · simp only [hfind, hct, hs, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
                evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
                hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
                hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
            · exact r4Inv_scratch_b32 (r4Inv_scratch_b32 hinv (B + 3) (by omega) _) (B + 4) (by omega) _
      · have hne : qCt ≠ ct j := fun eq => hct eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih _ (storeAgrees_updateOdd_flag hag _ _) hinv hqCt hqAead ?_
        intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
            rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by simp [hct]
        simpa only [hfind] using hnext st₂'
    · simp only [r4ScanRecLoop, hu, ↓reduceIte]
      refine ih st₂ hag hinv hqCt hqAead ?_
      intro st₂'
      have hfind : (j :: rest).find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) =
          rest.find? (fun j' => decide (P.recUser j' = user ∧ ct j' = qCt)) := by simp [hu]
      simpa only [hfind] using hnext st₂'

private theorem eval_r4ScanChgLoop (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg)
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120) (ss : Fin n_rec → Bytes 32)
    (recSalt : Fin n_rec → Bytes 32) (ck : Fin u → Bytes 32)
    (chgVt : Fin n_chg → Env.Byte) (chgSalt : Fin n_chg → Bytes 32)
    (on : AeadOpenCmd n_rec n_chg → EnvStore → EnvStore)
    (openChgFn : Fin n_chg → Env.Byte → Bytes 24 → Bytes 152 → Bytes 112 → Option (Bytes 96))
    (hOnChg : ∀ j vtR s24R ctxR aeadR okR ptR st,
      on (.openChg j vtR s24R ctxR aeadR okR ptR) st =
      match openChgFn j (st.bytes vtR) (st.b24 s24R) (st.b152 ctxR) (st.b112 aeadR) with
      | some pt => { st with flag := updateAt st.flag okR true, b96 := updateAt st.b96 ptR pt }
      | none => { st with flag := updateAt st.flag okR false })
    (user : Fin u) (ctxReg okReg ptReg : ℕ)
    (qVt : Env.Byte) (qS24 : Bytes 24) (qAead : Bytes 112) (qSalt : Bytes 32)
    (next : EnvProg (AeadOpenCmd n_rec n_chg)) (next_res : PMF Bool)
    (st₁ : EnvStore) (js : List (Fin n_chg)) :
    ∀ st₂ : EnvStore,
      StoreAgreesOn evenReg st₁ st₂ →
      R4Inv sk ct ss recSalt ck chgVt chgSalt st₂ →
      st₂.bytes (oddReg (r4Base u n_rec n_chg + 1)) = qVt →
      st₂.b24 (oddReg (r4Base u n_rec n_chg + 1)) = qS24 →
      st₂.b112 (oddReg (r4Base u n_rec n_chg + 2)) = qAead →
      st₂.b32 (oddReg (r4Base u n_rec n_chg + 3)) = qSalt →
      (∀ st₂',
        let res : Option (Bytes 96) :=
          match js.find? (fun j => decide (P.chgUser j = user ∧ chgSalt j = qSalt)) with
          | some j =>
              if qVt = chgVt j then openChgFn j qVt qS24 (st₁.b152 ctxReg) qAead else none
          | none =>
              let out := S.hkdfChg qSalt (ck user)
              if out.1 = qVt then
                S.aeadOpen out.2.1 out.2.2 (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead
              else none
        let st₁' := match res with
          | some pt => { st₁ with flag := updateAt st₁.flag okReg true, b96 := updateAt st₁.b96 ptReg pt }
          | none => { st₁ with flag := updateAt st₁.flag okReg false }
        StoreAgreesOn evenReg st₁' st₂' →
        R4Inv sk ct ss recSalt ck chgVt chgSalt st₂' →
        next.eval S on st₂' = next_res) →
      (r4ScanChgLoop P user ctxReg okReg ptReg (r4Base u n_rec n_chg) next js).eval S on st₂ = next_res := by
  set B := r4Base u n_rec n_chg
  have hctx_eq : ∀ st₂, StoreAgreesOn evenReg st₁ st₂ → st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg :=
    fun _ hag => hag.2.2.2.2.2.2.2.1 ctxReg
  induction js with
  | nil =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    have hne_vt : oddReg (B + 1) ≠ oddReg (B + 6) := oddReg_ne (by omega)
    simp only [r4ScanChgLoop, EnvProg.eval, evalPrim, evalLocal, hqSalt, hinv.2.1 user,
      updateAt_self, updateAt_ne _ hne_vt, hqVt]
    by_cases hvt : (S.hkdfChg qSalt (ck user)).1 = qVt
    · simp only [hvt, decide_true, ↓reduceIte, hqS24, hctx_eq st₂ hag, hqAead]
      cases hopen : S.aeadOpen (S.hkdfChg qSalt (ck user)).2.1 (S.hkdfChg qSalt (ck user)).2.2
          (changeAad qVt qS24 (st₁.b152 ctxReg)) qAead with
      | none =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r4Inv_scratch_b32 (r4Inv_scratch_bytes hinv (B + 6) (by omega) _) (B + 4) (by omega) _
      | some pt =>
        refine hnext _ ?_ ?_
        · simp only [List.find?_nil, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · exact r4Inv_scratch_b32 (r4Inv_scratch_bytes hinv (B + 6) (by omega) _) (B + 4) (by omega) _
    · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine hnext _ ?_ ?_
      · simp only [List.find?_nil, hvt, ↓reduceIte, StoreAgreesOn, updateAt,
          evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
          hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
          hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · exact r4Inv_scratch_b32 (r4Inv_scratch_bytes hinv (B + 6) (by omega) _) (B + 4) (by omega) _
  | cons j rest ih =>
    intro st₂ hag hinv hqVt hqS24 hqAead hqSalt hnext
    by_cases hu : P.chgUser j = user
    · simp only [r4ScanChgLoop, hu, ↓reduceIte, EnvProg.eval, evalLocal, hqSalt,
        hinv.2.2.2.2.2.2 j, updateAt_self]
      by_cases hs : chgSalt j = qSalt
      · have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) = some j := by
          simp [hu, hs]
        simp only [hs, decide_true, ↓reduceIte, hqVt, hinv.2.2.2.2.2.1 j]
        by_cases hvt : qVt = chgVt j
        · simp only [hvt, decide_true, ↓reduceIte, hOnChg, hqVt, hqS24, hctx_eq st₂ hag, hqAead]
          cases hopen : openChgFn j (chgVt j) qS24 (st₁.b152 ctxReg) qAead with
          | none =>
            refine hnext _ ?_ hinv
            simp only [hfind, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
              evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
              hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
          | some pt =>
            refine hnext _ ?_ hinv
            simp only [hfind, hvt, ↓reduceIte, hopen, StoreAgreesOn, updateAt,
              evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
              hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
              hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
        · simp only [hvt, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine hnext _ ?_ hinv
          simp only [hfind, hvt, ↓reduceIte, StoreAgreesOn, updateAt,
            evenReg_eq_oddReg_iff, evenReg_eq_evenReg_iff,
            hag.1, hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.1,
            hag.2.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2, implies_true, and_self]
      · have hne : qSalt ≠ chgSalt j := fun eq => hs eq.symm
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih _ (storeAgrees_updateOdd_flag hag _ _) hinv hqVt hqS24 hqAead hqSalt ?_
        intro st₂'
        have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
            rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by simp [hs]
        simpa only [hfind] using hnext st₂'
    · simp only [r4ScanChgLoop, hu, ↓reduceIte]
      refine ih st₂ hag hinv hqVt hqS24 hqAead hqSalt ?_
      intro st₂'
      have hfind : (j :: rest).find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) =
          rest.find? (fun j' => decide (P.chgUser j' = user ∧ chgSalt j' = qSalt)) := by simp [hu]
      simpa only [hfind] using hnext st₂'

private theorem eval_r4Prog (S : EnvSuite) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (sk : Fin u → Bytes 32) (ct : Fin n_rec → Bytes 1120)
    (ss : Fin n_rec → Bytes 32) (ck : Fin u → Bytes 32)
    (salt24 : Fin n_chg → Bytes 24) (chgVt : Fin n_chg → Env.Byte)
    (recAead : Fin n_rec → Bytes 112) (chgAead : Fin n_chg → Bytes 112)
    (on : AeadOpenCmd n_rec n_chg → EnvStore → EnvStore)
    (openRecFn : Fin n_rec → Bytes 152 → Bytes 112 → Option (Bytes 96))
    (openChgFn : Fin n_chg → Env.Byte → Bytes 24 → Bytes 152 → Bytes 112 → Option (Bytes 96))
    (hOnRec : ∀ j ctxR aeadR okR ptR st,
      on (.openRec j ctxR aeadR okR ptR) st =
      match openRecFn j (st.b152 ctxR) (st.b112 aeadR) with
      | some pt => { st with flag := updateAt st.flag okR true, b96 := updateAt st.b96 ptR pt }
      | none => { st with flag := updateAt st.flag okR false })
    (hOnChg : ∀ j vtR s24R ctxR aeadR okR ptR st,
      on (.openChg j vtR s24R ctxR aeadR okR ptR) st =
      match openChgFn j (st.bytes vtR) (st.b24 s24R) (st.b152 ctxR) (st.b112 aeadR) with
      | some pt => { st with flag := updateAt st.flag okR true, b96 := updateAt st.b96 ptR pt }
      | none => { st with flag := updateAt st.flag okR false }) :
    let pk := fun i => S.xwingPk (sk i)
    let recSalt := fun j => recipientKdfSalt S (P.recCtx j) (ct j)
    let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
    let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
    let chgEnv := fun j => packChangeEnv (chgVt j) (salt24 j) (chgAead j)
    (r4Prog P sk ct ss recSalt ck salt24 chgVt chgSalt D).eval S on (aeadInitStore recAead chgAead) =
    D.eval S
      (evalScanCore S sk ck P.recUser ct
        (fun j qCtx qAead =>
          let qSalt := recipientKdfSalt S qCtx (ct j)
          if qSalt = recSalt j then openRecFn j qCtx qAead
          else
            let km := S.hkdfRec qSalt (ss j)
            S.aeadOpen km.1 km.2 (recipientAad qCtx (ct j)) qAead)
        P.chgUser chgSalt
        (fun j qVt qS24 qCtx qAead =>
          if qVt = chgVt j then openChgFn j qVt qS24 qCtx qAead else none))
      (envInitStore pk recEnv chgEnv) := by
  intro pk recSalt recEnv chgSalt chgEnv
  let B := r4Base u n_rec n_chg
  unfold r4Prog; dsimp only
  -- Step 1: `forFin u buildUser`
  let UsrInv : ℕ → EnvStore → Prop := fun k st =>
    (∀ i : Fin u, i.val < k → st.b32 (oddReg (r4SkSlot n_rec i.val)) = sk i) ∧
    (∀ i : Fin u, i.val < k → st.b32 (oddReg (r4CkSlot u n_rec i.val)) = ck i) ∧
    (∀ i : Fin u, i.val < k → st.b1216 (evenReg i.val) = pk i) ∧
    (∀ r, (∀ i : Fin u, i.val < k → r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
    (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
    (∀ j : Fin n_chg, st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
    (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
      st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
      st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
      st.b112 (evenReg r) = zeroBytes 112 ∧ st.b152 (evenReg r) = zeroBytes 152 ∧
      st.b1120 (evenReg r) = zeroBytes 1120 ∧ st.b1248 (evenReg r) = zeroBytes 1248 ∧
      st.flag (evenReg r) = false)
  refine eval_forFin_inv S on u _ UsrInv ?_ _ _ _ ?_ ?_
  · intro i p st h
    rcases h with ⟨u1, u2, u3, u4, u5, u6, u7⟩
    refine ⟨_, rfl, ?_⟩
    simp only [evalLocal, evalPrim, updateAt_self]
    refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, fun i' hi' => ?_, fun r hr => ?_, u5, u6, fun r => ?_⟩
    · dsimp only
      rw [updateAt_ne _ (oddReg_ne (by unfold r4SkSlot r4CkSlot; omega))]
      by_cases heq : i' = i
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (oddReg_ne (by unfold r4SkSlot; have := Fin.val_ne_of_ne heq; omega))]
        exact u1 i' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      by_cases heq : i' = i
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (oddReg_ne (by unfold r4CkSlot; have := Fin.val_ne_of_ne heq; omega)),
            updateAt_ne _ (oddReg_ne (by unfold r4CkSlot r4SkSlot; omega))]
        exact u2 i' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      by_cases heq : i' = i
      · subst heq; rw [updateAt_self]
      · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
        exact u3 i' (by have := Fin.val_ne_of_ne heq; omega)
    · dsimp only
      rw [updateAt_ne _ (fun eq => hr i (by omega) (evenReg_inj eq))]
      exact u4 r (fun i' hi' => hr i' (by omega))
    · have h0 := u7 r; dsimp only
      exact ⟨h0.1, h0.2.1, h0.2.2.1,
        by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm, updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
        h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1,
        h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro j; have h : oddReg j.val % 2 = 1 ∧ oddReg j.val / 2 < n_rec := by unfold oddReg; omega
      simp only [aeadInitStore, dite_eq_left h]; exact congrArg recAead (Fin.ext (by dsimp only; unfold oddReg; omega))
    · intro j
      have h1 : ¬ (oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 < n_rec) := by
        unfold oddReg r1ChgKeySlot; omega
      have h2 : oddReg (r1ChgKeySlot n_rec j.val) % 2 = 1 ∧ oddReg (r1ChgKeySlot n_rec j.val) / 2 - n_rec < n_chg := by
        unfold oddReg r1ChgKeySlot; omega
      simp only [aeadInitStore, dite_eq_right h1, dite_eq_left h2]
      exact congrArg chgAead (Fin.ext (by dsimp only; unfold oddReg r1ChgKeySlot; omega))
    · intro r
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      simp [aeadInitStore, evenReg]
  · intro st_u hu
    rcases hu with ⟨u1, u2, u3, u4, u5, u6, u7⟩
    -- Step 2: `forFin n_rec buildRec`
    let RecInv : ℕ → EnvStore → Prop := fun k st =>
      (∀ i : Fin u, st.b32 (oddReg (r4SkSlot n_rec i.val)) = sk i) ∧
      (∀ i : Fin u, st.b32 (oddReg (r4CkSlot u n_rec i.val)) = ck i) ∧
      (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
      (∀ r, (∀ i : Fin u, r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
      (∀ j : Fin n_rec, st.b112 (oddReg j.val) = recAead j) ∧
      (∀ j : Fin n_chg, st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b1120 (oddReg j.val) = ct j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b32 (oddReg j.val) = ss j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b32 (oddReg (r4RecSaltSlot u n_rec j.val)) = recSalt j) ∧
      (∀ j : Fin n_rec, j.val < k → st.b1248 (evenReg j.val) = recEnv j) ∧
      (∀ r, (∀ j : Fin n_rec, j.val < k → r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
      (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
        st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
        st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
        st.b112 (evenReg r) = zeroBytes 112 ∧ st.b152 (evenReg r) = zeroBytes 152 ∧
        st.b1120 (evenReg r) = zeroBytes 1120 ∧ st.flag (evenReg r) = false)
    refine eval_forFin_inv S on n_rec _ RecInv ?_ _ _ _ ?_ ?_
    · intro j p st h
      rcases h with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩
      refine ⟨_, rfl, ?_⟩
      simp only [evalLocal, evalPrim, updateAt_self, r5 j]
      refine ⟨fun i => ?_, fun i => ?_, r3, r4, r5, r6, fun j' hj' => ?_, fun j' hj' => ?_,
        fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_, fun r => ?_⟩
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r4SkSlot r4RecSaltSlot; omega)),
            updateAt_ne _ (oddReg_ne (by unfold r4SkSlot; omega))]; exact r1 i
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r4CkSlot r4RecSaltSlot; omega)),
            updateAt_ne _ (oddReg_ne (by unfold r4CkSlot; omega))]; exact r2 i
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
          exact r7 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        rw [updateAt_ne _ (oddReg_ne (by unfold r4RecSaltSlot; omega))]
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
          exact r8 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (oddReg_ne (by unfold r4RecSaltSlot; have := Fin.val_ne_of_ne heq; omega)),
              updateAt_ne _ (oddReg_ne (by unfold r4RecSaltSlot; omega))]
          exact r9 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        by_cases heq : j' = j
        · subst heq; rw [updateAt_self]
        · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
          exact r10 j' (by have := Fin.val_ne_of_ne heq; omega)
      · dsimp only
        rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq))]
        exact r11 r (fun j' hj' => hr j' (by omega))
      · have h0 := r12 r; dsimp only
        exact ⟨h0.1, h0.2.1, h0.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm, updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
          h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1,
          by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.2.2.2.2.2.1,
          h0.2.2.2.2.2.2.2.2.2⟩
    · exact ⟨fun i => u1 i i.isLt, fun i => u2 i i.isLt, fun i => u3 i i.isLt,
        fun r hr => u4 r (fun i _ => hr i), u5, u6,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
        fun r _ => (u7 r).2.2.2.2.2.2.2.2.2.1,
        fun r => ⟨(u7 r).1, (u7 r).2.1, (u7 r).2.2.1, (u7 r).2.2.2.1, (u7 r).2.2.2.2.1,
          (u7 r).2.2.2.2.2.1, (u7 r).2.2.2.2.2.2.1, (u7 r).2.2.2.2.2.2.2.1,
          (u7 r).2.2.2.2.2.2.2.2.1, (u7 r).2.2.2.2.2.2.2.2.2.2⟩⟩
    · intro st_r hr
      rcases hr with ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11, r12⟩
      -- Step 3: `forFin n_chg buildChg`
      let ChgInv : ℕ → EnvStore → Prop := fun k st =>
        (∀ i : Fin u, st.b32 (oddReg (r4SkSlot n_rec i.val)) = sk i) ∧
        (∀ i : Fin u, st.b32 (oddReg (r4CkSlot u n_rec i.val)) = ck i) ∧
        (∀ i : Fin u, st.b1216 (evenReg i.val) = pk i) ∧
        (∀ r, (∀ i : Fin u, r ≠ i.val) → st.b1216 (evenReg r) = zeroBytes 1216) ∧
        (∀ j : Fin n_rec, st.b1120 (oddReg j.val) = ct j) ∧
        (∀ j : Fin n_rec, st.b32 (oddReg j.val) = ss j) ∧
        (∀ j : Fin n_rec, st.b32 (oddReg (r4RecSaltSlot u n_rec j.val)) = recSalt j) ∧
        (∀ j : Fin n_rec, st.b1248 (evenReg j.val) = recEnv j) ∧
        (∀ r, (∀ j : Fin n_rec, r ≠ j.val) → st.b1248 (evenReg r) = zeroBytes 1248) ∧
        (∀ j : Fin n_chg, st.b112 (oddReg (r1ChgKeySlot n_rec j.val)) = chgAead j) ∧
        (∀ j : Fin n_chg, j.val < k → st.bytes (oddReg j.val) = chgVt j) ∧
        (∀ j : Fin n_chg, j.val < k → st.b32 (oddReg (r4ChgSaltSlot u n_rec j.val)) = chgSalt j) ∧
        (∀ j : Fin n_chg, j.val < k → st.b152 (evenReg j.val) = chgEnv j) ∧
        (∀ r, (∀ j : Fin n_chg, j.val < k → r ≠ j.val) → st.b152 (evenReg r) = zeroBytes 152) ∧
        (∀ r, st.bytes (evenReg r) = 0 ∧ st.b12 (evenReg r) = zeroBytes 12 ∧
          st.b24 (evenReg r) = zeroBytes 24 ∧ st.b32 (evenReg r) = zeroBytes 32 ∧
          st.b64 (evenReg r) = zeroBytes 64 ∧ st.b96 (evenReg r) = zeroBytes 96 ∧
          st.b112 (evenReg r) = zeroBytes 112 ∧ st.b1120 (evenReg r) = zeroBytes 1120 ∧
          st.flag (evenReg r) = false)
      refine eval_forFin_inv S on n_chg _ ChgInv ?_ _ _ _ ?_ ?_
      · intro j p st h
        rcases h with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
        refine ⟨_, rfl, ?_⟩
        simp only [evalLocal, evalPrim, updateAt_self, c10 j]
        refine ⟨fun i => ?_, fun i => ?_, c3, c4, c5, fun j' => ?_, fun j' => ?_, c8, c9, c10,
          fun j' hj' => ?_, fun j' hj' => ?_, fun j' hj' => ?_, fun r hr => ?_, fun r => ?_⟩
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4SkSlot r4ChgSaltSlot; omega))]; exact c1 i
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4CkSlot r4ChgSaltSlot; omega))]; exact c2 i
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4ChgSaltSlot; omega))]; exact c6 j'
        · dsimp only; rw [updateAt_ne _ (oddReg_ne (by unfold r4RecSaltSlot r4ChgSaltSlot; omega))]; exact c7 j'
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (oddReg_ne (Fin.val_ne_of_ne heq))]
            exact c11 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (oddReg_ne (by unfold r4ChgSaltSlot; have := Fin.val_ne_of_ne heq; omega))]
            exact c12 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          by_cases heq : j' = j
          · subst heq; rw [updateAt_self]
          · rw [updateAt_ne _ (fun eq => heq (Fin.ext (evenReg_inj eq)))]
            exact c13 j' (by have := Fin.val_ne_of_ne heq; omega)
        · dsimp only
          rw [updateAt_ne _ (fun eq => hr j (by omega) (evenReg_inj eq))]
          exact c14 r (fun j' hj' => hr j' (by omega))
        · have h0 := c15 r; dsimp only
          exact ⟨by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.1,
            h0.2.1,
            by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.1,
            by rw [updateAt_ne _ (oddReg_ne_evenReg _ _).symm]; exact h0.2.2.2.1,
            h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2⟩
      · exact ⟨r1, r2, r3, r4, fun j => r7 j j.isLt, fun j => r8 j j.isLt, fun j => r9 j j.isLt,
          fun j => r10 j j.isLt, fun r hr => r11 r (fun j _ => hr j), r6,
          fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
          fun r _ => (r12 r).2.2.2.2.2.2.2.1,
          fun r => ⟨(r12 r).1, (r12 r).2.1, (r12 r).2.2.1, (r12 r).2.2.2.1, (r12 r).2.2.2.2.1,
            (r12 r).2.2.2.2.2.1, (r12 r).2.2.2.2.2.2.1, (r12 r).2.2.2.2.2.2.2.2.1,
            (r12 r).2.2.2.2.2.2.2.2.2⟩⟩
      · intro st_fin hfin
        rcases hfin with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, c11, c12, c13, c14, c15⟩
        refine eval_compileProg S evenReg evenReg_inj
          (evalScanCore S sk ck P.recUser ct
            (fun j qCtx qAead =>
              let qSalt := recipientKdfSalt S qCtx (ct j)
              if qSalt = recSalt j then openRecFn j qCtx qAead
              else
                let km := S.hkdfRec qSalt (ss j)
                S.aeadOpen km.1 km.2 (recipientAad qCtx (ct j)) qAead)
            P.chgUser chgSalt
            (fun j qVt qS24 qCtx qAead =>
              if qVt = chgVt j then openChgFn j qVt qS24 qCtx qAead else none))
          on (r4TranslateScan P B)
          (R4Inv sk ct ss recSalt ck chgVt chgSalt)
          (fun _ _ hinv hpres => r4Inv_preservesOff hinv hpres)
          ?_ D (envInitStore pk recEnv chgEnv) st_fin ?_ ?_
        · intro cmd next st₁ st₂ next_res hag hinv hnext
          cases cmd with
          | scanRec user ctxReg envReg okReg ptReg =>
            have henv : st₂.b1248 (evenReg envReg) = st₁.b1248 envReg := hag.2.2.2.2.2.2.2.2.2.2.1 envReg
            simp only [r4TranslateScan, EnvProg.eval, evalPrim, henv]
            cases hunp : unpackRecipientEnv (st₁.b1248 envReg) with
            | none =>
              simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
              refine hnext _ ?_ hinv
              simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            | some p =>
              rcases p with ⟨qCt, qAead⟩
              simp only [updateAt_self, ↓reduceIte]
              refine eval_r4ScanRecLoop S P sk ct ss ck chgVt chgSalt on openRecFn hOnRec
                user ctxReg okReg ptReg qCt qAead next next_res st₁ (List.finRange n_rec) _
                (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b1120 (storeAgrees_updateOdd_flag hag _ _) _ _) _ _)
                (r4Inv_scratch_b1120 hinv (B + 1) (by omega) _)
                (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
              dsimp only; intro st₂' hag' hinv'
              refine hnext st₂' ?_ hinv'
              simpa only [evalScanCore, hunp] using hag'
          | scanChg user ctxReg envReg okReg ptReg =>
            have henv : st₂.b152 (evenReg envReg) = st₁.b152 envReg := hag.2.2.2.2.2.2.2.1 envReg
            have hctx : st₂.b152 (evenReg ctxReg) = st₁.b152 ctxReg := hag.2.2.2.2.2.2.2.1 ctxReg
            simp only [r4TranslateScan, EnvProg.eval, evalPrim, henv]
            cases hunp : unpackChangeEnv (st₁.b152 envReg) with
            | none =>
              simp only [updateAt_self, Bool.false_eq_true, ↓reduceIte, evalLocal]
              refine hnext _ ?_ hinv
              simp only [evalScanCore, hunp]
              exact storeAgrees_updateEven_flag (storeAgrees_updateOdd_flag hag _ _) _ _
            | some p =>
              rcases p with ⟨qVt, qS24, qAead⟩
              simp only [updateAt_self, ↓reduceIte, hctx]
              refine eval_r4ScanChgLoop S P sk ct ss recSalt ck chgVt chgSalt on openChgFn hOnChg
                user ctxReg okReg ptReg qVt qS24 qAead (changeKdfSalt S (st₁.b152 ctxReg) qS24)
                next next_res st₁ (List.finRange n_chg) _
                (storeAgrees_updateOdd_b32 (storeAgrees_updateOdd_b112 (storeAgrees_updateOdd_b24
                  (storeAgrees_updateOdd_bytes (storeAgrees_updateOdd_flag hag _ _) _ _) _ _) _ _) _ _)
                (r4Inv_scratch_b32 (r4Inv_scratch_bytes hinv (B + 1) (by omega) _) (B + 3) (by omega) _)
                (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) (updateAt_self _ _ _) ?_
              dsimp only; intro st₂' hag' hinv'
              refine hnext st₂' ?_ hinv'
              simpa only [evalScanCore, hunp] using hag'
        · refine ⟨fun r => (c15 r).1, fun r => (c15 r).2.1, fun r => (c15 r).2.2.1,
            fun r => (c15 r).2.2.2.1, fun r => (c15 r).2.2.2.2.1, fun r => (c15 r).2.2.2.2.2.1,
            fun r => (c15 r).2.2.2.2.2.2.1, fun r => ?_, fun r => (c15 r).2.2.2.2.2.2.2.1,
            fun r => ?_, fun r => ?_, fun r => (c15 r).2.2.2.2.2.2.2.2⟩
          · simp only [envInitStore]; split_ifs with h
            · exact c13 ⟨r, h⟩ h
            · exact c14 r (fun j _ heq => h (heq ▸ j.isLt))
          · simp only [envInitStore]; split_ifs with h
            · exact c3 ⟨r, h⟩
            · exact c4 r (fun i heq => h (heq ▸ i.isLt))
          · simp only [envInitStore]; split_ifs with h
            · exact c8 ⟨r, h⟩
            · exact c9 r (fun j heq => h (heq ▸ j.isLt))
        · exact ⟨c1, c2, c5, c6, c7, fun j => c11 j j.isLt, fun j => c12 j j.isLt⟩

/-- **PROVED REDUCTION 4 (`randKdfEnv` ↔ `opaqueEnv`)**: exact reduction to the
concrete multi-user `ChaCha20-Poly1305` IND$-CPA + INT-CTXT game
`ChaCha20Poly1305MultiAEAD S`. -/
theorem aead_reduction (S : EnvSuite) (hAead : ChaCha20Poly1305MultiAEAD S)
    (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (t q_D : ℕ)
    (ht : D.work + aeadOverhead u n_rec n_chg q_D ≤ t)
    (hq : D.onlineQueries ≤ q_D) :
    |yes (randKdfEnv S hideRecipients P D) - yes (opaqueEnv S hideRecipients P D)| ≤
      chachaPolyMultiAeadBound (n_rec + n_chg) t q_D := by
  have hsplit : randKdfEnv S hideRecipients P D =
      (uniformPMF (Fin u → Bytes 32)).bind fun sk =>
      (uniformPMF (Bytes 32)).bind fun skAnon =>
      (uniformPMF (Fin n_rec → Bytes 64)).bind fun coins =>
      (uniformPMF (Fin n_rec → Bytes 32)).bind fun ss =>
      (uniformPMF (Fin u → Bytes 32)).bind fun ck =>
      (uniformPMF (Fin n_chg → Bytes 24)).bind fun salt24 =>
      (uniformPMF (Fin n_chg → Env.Byte)).bind fun chgVt =>
      (uniformPMF (Fin n_rec → Bytes 32)).bind fun recKey =>
      (uniformPMF (Fin n_rec → Bytes 12)).bind fun recNonce =>
      (uniformPMF (Fin n_chg → Bytes 32)).bind fun chgKey =>
      (uniformPMF (Fin n_chg → Bytes 12)).bind fun chgNonce =>
        let pk := fun i => S.xwingPk (sk i)
        let ct := hybridCt S hideRecipients pk skAnon P.recUser coins
        let recKm := fun j => (recKey j, recNonce j)
        let chgOut := fun j => (chgVt j, chgKey j, chgNonce j)
        let recAead := fun j =>
          S.aeadSeal (recKey j) (recNonce j) (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
        let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
        let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
        let chgAead := fun j =>
          S.aeadSeal (chgKey j) (chgNonce j) (changeAad (chgVt j) (salt24 j) (P.chgCtx j)) (P.chgPt j)
        let chgEnv := fun j => packChangeEnv (chgVt j) (salt24 j) (chgAead j)
        D.eval S
          (evalScanCore S sk ck P.recUser ct (recHandlerKdf S P.recCtx ct ss recKm recAead)
            P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
          (envInitStore pk recEnv chgEnv) := by
    unfold randKdfEnv
    congr 1; funext sk; congr 1; funext skAnon; congr 1; funext coins
    congr 1; funext ss; congr 1; funext ck; congr 1; funext salt24
    rw [uniformPMF_fin_prod]
    have hcomm : ∀ (f : (Fin n_rec → Bytes 32) → (Fin n_rec → Bytes 12) → (Fin n_chg → Env.Byte) → PMF Bool),
        ((uniformPMF (Fin n_rec → Bytes 32)).bind fun rk =>
         (uniformPMF (Fin n_rec → Bytes 12)).bind fun rn =>
         (uniformPMF (Fin n_chg → Env.Byte)).bind fun vt => f rk rn vt) =
        ((uniformPMF (Fin n_chg → Env.Byte)).bind fun vt =>
         (uniformPMF (Fin n_rec → Bytes 32)).bind fun rk =>
         (uniformPMF (Fin n_rec → Bytes 12)).bind fun rn => f rk rn vt) := by
      intro f
      have h1 : ∀ rk, ((uniformPMF (Fin n_rec → Bytes 12)).bind fun rn =>
          (uniformPMF (Fin n_chg → Env.Byte)).bind fun vt => f rk rn vt) =
          ((uniformPMF (Fin n_chg → Env.Byte)).bind fun vt =>
          (uniformPMF (Fin n_rec → Bytes 12)).bind fun rn => f rk rn vt) := fun rk =>
        PMF.bind_comm _ _ (fun rn vt => f rk rn vt)
      simp_rw [h1]
      exact PMF.bind_comm _ _ (fun rk vt => (uniformPMF (Fin n_rec → Bytes 12)).bind fun rn => f rk rn vt)
    simp only [uniformPMF_fin_prod]
    exact hcomm _
  rw [hsplit]
  unfold opaqueEnv
  refine abs_yes_uniform_bind_le _ _ _ fun sk => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun skAnon => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun coins => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun ss => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun ck => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun salt24 => ?_
  refine abs_yes_uniform_bind_le _ _ _ fun chgVt => ?_
  let pk := fun i => S.xwingPk (sk i)
  let ct := hybridCt S hideRecipients pk skAnon P.recUser coins
  let recSalt := fun j => recipientKdfSalt S (P.recCtx j) (ct j)
  let chgSalt := fun j => changeKdfSalt S (P.chgCtx j) (salt24 j)
  let prog := r4Prog P sk ct ss recSalt ck salt24 chgVt chgSalt D
  have hreal : aeadGameReal S n_rec n_chg P.recCtx ct P.recPt chgVt salt24 P.chgCtx P.chgPt prog =
      (uniformPMF (Fin n_rec → Bytes 32)).bind fun recKey =>
      (uniformPMF (Fin n_rec → Bytes 12)).bind fun recNonce =>
      (uniformPMF (Fin n_chg → Bytes 32)).bind fun chgKey =>
      (uniformPMF (Fin n_chg → Bytes 12)).bind fun chgNonce =>
        let recKm := fun j => (recKey j, recNonce j)
        let chgOut := fun j => (chgVt j, chgKey j, chgNonce j)
        let recAead := fun j =>
          S.aeadSeal (recKey j) (recNonce j) (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
        let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
        let chgAead := fun j =>
          S.aeadSeal (chgKey j) (chgNonce j) (changeAad (chgVt j) (salt24 j) (P.chgCtx j)) (P.chgPt j)
        let chgEnv := fun j => packChangeEnv (chgVt j) (salt24 j) (chgAead j)
        D.eval S
          (evalScanCore S sk ck P.recUser ct (recHandlerKdf S P.recCtx ct ss recKm recAead)
            P.chgUser chgSalt (chgHandlerReal S P.chgCtx salt24 chgOut chgAead))
          (envInitStore pk recEnv chgEnv) := by
    unfold aeadGameReal
    congr 1; funext recKey; congr 1; funext recNonce; congr 1; funext chgKey; congr 1; funext chgNonce
    let recAead := fun j => S.aeadSeal (recKey j) (recNonce j) (recipientAad (P.recCtx j) (ct j)) (P.recPt j)
    let chgAead := fun j => S.aeadSeal (chgKey j) (chgNonce j) (changeAad (chgVt j) (salt24 j) (P.chgCtx j)) (P.chgPt j)
    have h4 := eval_r4Prog S P D sk ct ss ck salt24 chgVt recAead chgAead
      (aeadRealOracle S P.recCtx ct recKey recNonce recAead chgVt salt24 P.chgCtx chgKey chgNonce chgAead)
      (fun j qCtx qAead =>
        if qCtx = P.recCtx j ∧ qAead = recAead j then none
        else S.aeadOpen (recKey j) (recNonce j) (recipientAad qCtx (ct j)) qAead)
      (fun j qVt qS24 qCtx qAead =>
        if qVt = chgVt j ∧ qS24 = salt24 j ∧ qCtx = P.chgCtx j ∧ qAead = chgAead j then none
        else S.aeadOpen (chgKey j) (chgNonce j) (changeAad qVt qS24 qCtx) qAead)
      (fun j ctxR aeadR okR ptR st => by
        simp only [aeadRealOracle]; split_ifs <;> rfl)
      (fun j vtR s24R ctxR aeadR okR ptR st => by
        simp only [aeadRealOracle]; split_ifs <;> rfl)
    rw [h4]
    congr 1
    have hrecEq : (fun j qCtx qAead =>
        let qSalt := recipientKdfSalt S qCtx (ct j)
        if qSalt = recSalt j then
          if qCtx = P.recCtx j ∧ qAead = recAead j then none
          else S.aeadOpen (recKey j) (recNonce j) (recipientAad qCtx (ct j)) qAead
        else
          let km := S.hkdfRec qSalt (ss j)
          S.aeadOpen km.1 km.2 (recipientAad qCtx (ct j)) qAead) =
        recHandlerKdf S P.recCtx ct ss (fun j => (recKey j, recNonce j)) recAead := by
      funext j qCtx qAead
      unfold recHandlerKdf recSalt
      by_cases hc : qCtx = P.recCtx j
      · subst hc; simp only [↓reduceIte, true_and]
      · simp only [hc, false_and, ↓reduceIte]
        by_cases hs : recipientKdfSalt S qCtx (ct j) = recipientKdfSalt S (P.recCtx j) (ct j)
        · simp [hs]
        · simp [hs]
    have hchgEq : (fun j qVt qS24 qCtx qAead =>
        if qVt = chgVt j then
          if qVt = chgVt j ∧ qS24 = salt24 j ∧ qCtx = P.chgCtx j ∧ qAead = chgAead j then none
          else S.aeadOpen (chgKey j) (chgNonce j) (changeAad qVt qS24 qCtx) qAead
        else none) =
        chgHandlerReal S P.chgCtx salt24 (fun j => (chgVt j, chgKey j, chgNonce j)) chgAead := by
      funext j qVt qS24 qCtx qAead
      unfold chgHandlerReal
      by_cases hvt : qVt = chgVt j
      · simp [hvt]
      · have hvt' : chgVt j ≠ qVt := fun eq => hvt eq.symm
        simp [hvt, hvt']
    rw [hrecEq, hchgEq]
  have hideal : aeadGameIdeal S n_rec n_chg prog =
      (uniformPMF (Fin n_rec → Bytes 112)).bind fun recAead =>
      (uniformPMF (Fin n_chg → Bytes 112)).bind fun chgAead =>
        let recEnv := fun j => packRecipientEnv (ct j) (recAead j)
        let chgEnv := fun j => packChangeEnv (chgVt j) (salt24 j) (chgAead j)
        D.eval S
          (evalScanCore S sk ck P.recUser ct (recHandlerOpaque S P.recCtx ct ss)
            P.chgUser chgSalt chgHandlerOpaque)
          (envInitStore pk recEnv chgEnv) := by
    unfold aeadGameIdeal
    congr 1; funext recAead; congr 1; funext chgAead
    have h4 := eval_r4Prog S P D sk ct ss ck salt24 chgVt recAead chgAead
      aeadIdealOracle (fun _ _ _ => none) (fun _ _ _ _ _ => none)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    rw [h4]
    congr 1
    have hchgEq : (fun (j : Fin n_chg) (qVt : Env.Byte) (_ : Bytes 24) (_ : Bytes 152) (_ : Bytes 112) =>
        if qVt = chgVt j then (none : Option (Bytes 96)) else none) = chgHandlerOpaque := by
      funext j qVt qS24 qCtx qAead; unfold chgHandlerOpaque; split_ifs <;> rfl
    exact congrArg (fun f => evalScanCore S sk ck P.recUser ct (recHandlerOpaque S P.recCtx ct ss) P.chgUser chgSalt f) hchgEq
  rw [← hreal, ← hideal]
  have hc := r4Prog_cost P sk ct ss recSalt ck salt24 chgVt chgSalt D
  have hmon : aeadOverhead u n_rec n_chg D.onlineQueries ≤ aeadOverhead u n_rec n_chg q_D := by
    unfold aeadOverhead; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
  exact hAead n_rec n_chg P.recCtx ct P.recPt chgVt salt24 P.chgCtx P.chgPt
    (r4Prog P sk ct ss recSalt ck salt24 chgVt chgSalt D) t q_D (by omega) (by omega)

/-! ## 7. Combined Five-Hybrid Concrete Envelope Bound -/

/-- Common upper bound covering the exact offline reduction work overhead of all
four concrete reductions (`R₁`, `R₂`, `R₃`, `R₄`). -/
def maxReductionOverhead (u n_rec n_chg q_D : ℕ) : ℕ :=
  3 * u + 43 * n_rec + 32 * n_chg + (15 * n_rec + 20 * n_chg + 70) * q_D

/-- Combined concrete envelope security loss for a single world under the four
named standard assumptions in `unlink/Assumptions.lean`. -/
def concreteEnvelopeBound (hideRecipients : Bool) (u n_rec n_chg t_env q_D : ℕ) : ℝ :=
  xwingIndCcaBound u n_rec t_env q_D +
  (if hideRecipients then xwingIkCcaBound u n_rec t_env q_D else 0) +
  hkdfMultiPrfBound (u + n_rec) (n_rec + n_chg) t_env +
  chachaPolyMultiAeadBound (n_rec + n_chg) t_env q_D

/-- **MAIN CONCRETE ENVELOPE THEOREM (`simEnv` ↔ `opaqueEnv`)**:
For every cryptographic suite `S` satisfying the four concrete non-tautological
assumptions `EnvelopeCryptoAssumptions S`, every payload `P` matching
`wallet/src/envelope_v2.rs`, and every concrete metered adversary `D` with
`D.work + maxReductionOverhead u n_rec n_chg q_D ≤ t_env` and
`D.onlineQueries ≤ q_D`, the distinguishing gap between the real wallet
envelopes `simEnv S P D` and the plaintext-independent opaque envelopes
`opaqueEnv S hideRecipients P D` is bounded by `concreteEnvelopeBound`. -/
theorem envelope_five_hybrid_bound (S : EnvSuite) (A : EnvelopeCryptoAssumptions S)
    (hideRecipients : Bool) {u n_rec n_chg : ℕ}
    (P : EnvPayload u n_rec n_chg) (D : EnvProg (ScanCmd u))
    (t_env q_D : ℕ)
    (ht : D.work + maxReductionOverhead u n_rec n_chg q_D ≤ t_env)
    (hq : D.onlineQueries ≤ q_D) :
    |yes (simEnv S P D) - yes (opaqueEnv S hideRecipients P D)| ≤
      concreteEnvelopeBound hideRecipients u n_rec n_chg t_env q_D := by
  have h1 := xwing_indcca_reduction S A.xwingIndCca P D t_env q_D
    (by unfold maxReductionOverhead at ht; unfold indCcaOverhead; omega) hq
  have h2 := xwing_ikcca_reduction S A.xwingIkCca hideRecipients P D t_env q_D
    (by unfold maxReductionOverhead at ht; unfold ikCcaOverhead indCcaOverhead; omega) hq
  have h3 := hkdf_prf_reduction S A.hkdfPrf hideRecipients P D t_env
    (by
      unfold maxReductionOverhead at ht; unfold hkdfPrfOverhead
      have hm := Nat.mul_le_mul_left (15 * n_rec + 20 * n_chg + 70) hq
      omega)
  have h4 := aead_reduction S A.chachaPolyAead hideRecipients P D t_env q_D
    (by unfold maxReductionOverhead at ht; unfold aeadOverhead; omega) hq
  have t1 := abs_sub_le (yes (simEnv S P D)) (yes (randKemEnv S P D))
    (yes (opaqueEnv S hideRecipients P D))
  have t2 := abs_sub_le (yes (randKemEnv S P D)) (yes (anonKemEnv S hideRecipients P D))
    (yes (opaqueEnv S hideRecipients P D))
  have t3 := abs_sub_le (yes (anonKemEnv S hideRecipients P D)) (yes (randKdfEnv S hideRecipients P D))
    (yes (opaqueEnv S hideRecipients P D))
  unfold concreteEnvelopeBound
  linarith

#print axioms simEnv_matches_wallet_encryption
#print axioms opaqueEnv_indep_plaintexts
#print axioms opaqueEnv_indep_all_passive
#print axioms xwing_indcca_reduction
#print axioms xwing_ikcca_reduction
#print axioms hkdf_prf_reduction
#print axioms aead_reduction
#print axioms envelope_five_hybrid_bound

end V2Model.Env
