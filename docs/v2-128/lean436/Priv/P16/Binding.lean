import P10.Public
import P7.Air
import Priv.P12.Decoder

noncomputable section
namespace V2.SimSound
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### 1. List and fixed-width encoding injectivity -/

theorem list_append_eq_of_length_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hl : a.length = c.length) : a = c ∧ b = d := by
  have h1 : (a ++ b).take a.length = (c ++ d).take c.length := by rw [h, hl]
  have h2 : (a ++ b).drop a.length = (c ++ d).drop c.length := by rw [h, hl]
  rw [List.take_left, List.take_left] at h1
  rw [List.drop_left, List.drop_left] at h2
  exact ⟨h1, h2⟩

theorem le32_length (n : ℕ) : (le32 n).length = 4 := rfl
theorem u64_length (n : ℕ) : (u64 n).length = 8 := rfl
theorem addr_length (a : Payment.Address) : (addr a).length = 32 := List.length_ofFn

theorem le32_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le32 a = le32 b) :
    a = b := by
  unfold le32 at h
  have h0 := congrArg (fun l => (l[0]?.getD 0).toNat) h
  have h1 := congrArg (fun l => (l[1]?.getD 0).toNat) h
  have h2 := congrArg (fun l => (l[2]?.getD 0).toNat) h
  have h3 := congrArg (fun l => (l[3]?.getD 0).toNat) h
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UInt8.toNat_ofNat'] at h0 h1 h2 h3
  omega

theorem u64_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : u64 a = u64 b) :
    a = b := by
  unfold u64 at h
  have ⟨hlo, hhi⟩ := list_append_eq_of_length_eq h (by simp [le32_length])
  have e0 := congrArg (fun l => (l[0]?.getD 0).toNat) hlo
  have e1 := congrArg (fun l => (l[1]?.getD 0).toNat) hlo
  have e2 := congrArg (fun l => (l[2]?.getD 0).toNat) hlo
  have e3 := congrArg (fun l => (l[3]?.getD 0).toNat) hlo
  simp only [le32, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UInt8.toNat_ofNat'] at e0 e1 e2 e3
  have h1 := le32_inj (by omega : a / 2 ^ 32 < 2 ^ 32) (by omega : b / 2 ^ 32 < 2 ^ 32) hhi
  omega

theorem addr_inj {a b : Payment.Address} (h : addr a = addr b) : a = b := by
  funext i
  have hi := congrArg (fun l => (l[i.val]?.getD 0).toNat) h
  simp only [addr, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
    UInt8.toNat_ofNat', Fin.eta] at hi
  apply Fin.ext
  have ha := (a i).isLt
  have hb := (b i).isLt
  omega

theorem m31_val_lt (x : M) : x.val < 2 ^ 32 :=
  lt_trans x.val_lt (by decide)

theorem encodeWords_inj {n : ℕ} {a b : Fin n → M} (h : encodeWords a = encodeWords b) :
    a = b := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [encodeWords, List.ofFn_succ, List.flatten_cons, encodeWords, List.ofFn_succ,
      List.flatten_cons] at h
    have ⟨h0, htail⟩ := list_append_eq_of_length_eq h (by simp [le32_length])
    have hv0 : (a 0).val = (b 0).val := le32_inj (m31_val_lt _) (m31_val_lt _) h0
    have heq0 : a 0 = b 0 := ZMod.val_injective _ hv0
    have hrest : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) := ih htail
    funext i
    cases i using Fin.cases with
    | zero => exact heq0
    | succ j => exact congrFun hrest j

/-! ### 2. Field-level binding of `Run.payment` and `publicBytes` -/

theorem payment_binds_fields {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : Strict.Run.payment u₁ v₁ = Strict.Run.payment u₂ v₂) :
    u₁.transfer = u₂.transfer ∧
    u₁.pool = u₂.pool ∧
    u₁.domain = u₂.domain ∧
    v₁.anchorSequence = v₂.anchorSequence ∧
    u₁.asset = u₂.asset ∧
    u₁.anchor = u₂.anchor ∧
    u₁.nullifier = u₂.nullifier ∧
    (u₁.transfer = true → u₁.recipient = u₂.recipient) ∧
    (u₁.transfer = false → u₁.amount = u₂.amount ∧ u₁.destination = u₂.destination) ∧
    u₁.change = u₂.change ∧
    u₁.fee = u₂.fee ∧
    u₁.payout = u₂.payout ∧
    v₁.delivery = v₂.delivery := by
  unfold Strict.Run.payment at h
  simp only [List.append_assoc] at h
  have htag_len : (if u₁.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList.length =
      (if u₂.transfer then "ASP24PT1" else "ASP24WD1").toUTF8.data.toList.length := by
    cases u₁.transfer <;> cases u₂.transfer <;> decide
  obtain ⟨htag, h⟩ := list_append_eq_of_length_eq h htag_len
  have htr : u₁.transfer = u₂.transfer := by
    cases h1 : u₁.transfer <;> cases h2 : u₂.transfer <;> simp [h1, h2] at htag ⊢
    all_goals exact absurd htag (by decide)
  obtain ⟨hpool, h⟩ := list_append_eq_of_length_eq h (by simp [addr_length])
  obtain ⟨hdom, h⟩ := list_append_eq_of_length_eq h (by simp [addr_length])
  obtain ⟨hseq, h⟩ := list_append_eq_of_length_eq h (by simp [u64_length])
  obtain ⟨hasset, h⟩ := list_append_eq_of_length_eq h (by simp [le32_length])
  obtain ⟨hanc, h⟩ := list_append_eq_of_length_eq h (by simp [encodedLength])
  obtain ⟨hnul, h⟩ := list_append_eq_of_length_eq h (by simp [encodedLength])
  have hmid_len :
      (if u₁.transfer then encodeWords u₁.recipient
        else le32 u₁.amount.val ++ addr u₁.destination ++ le32 0).length =
      (if u₂.transfer then encodeWords u₂.recipient
        else le32 u₂.amount.val ++ addr u₂.destination ++ le32 0).length := by
    cases u₁.transfer <;> cases u₂.transfer <;>
      simp [encodedLength, le32_length, addr_length]
  obtain ⟨hmid, h⟩ := list_append_eq_of_length_eq h hmid_len
  obtain ⟨hchg, h⟩ := list_append_eq_of_length_eq h (by simp [encodedLength])
  obtain ⟨hfee, h⟩ := list_append_eq_of_length_eq h (by simp [le32_length])
  obtain ⟨hpay, h⟩ := list_append_eq_of_length_eq h (by simp [addr_length])
  obtain ⟨hdel, _⟩ := list_append_eq_of_length_eq h (by simp [addr_length])
  refine ⟨htr, addr_inj hpool, addr_inj hdom,
    Fin.ext (u64_inj v₁.anchorSequence.isLt v₂.anchorSequence.isLt hseq),
    ZMod.val_injective _ (le32_inj (m31_val_lt _) (m31_val_lt _) hasset),
    encodeWords_inj hanc, encodeWords_inj hnul, ?_, ?_,
    encodeWords_inj hchg,
    ZMod.val_injective _ (le32_inj (m31_val_lt _) (m31_val_lt _) hfee),
    addr_inj hpay, addr_inj hdel⟩
  · intro ht
    rw [ht, ← htr, ht] at hmid
    simp only [↓reduceIte] at hmid
    exact encodeWords_inj hmid
  · intro hf
    rw [hf, ← htr, hf] at hmid
    simp only [Bool.false_eq_true, ↓reduceIte] at hmid
    obtain ⟨hamt, hmid⟩ := list_append_eq_of_length_eq hmid (by simp [le32_length])
    obtain ⟨hdest, _⟩ := list_append_eq_of_length_eq hmid (by simp [addr_length])
    exact ⟨ZMod.val_injective _ (le32_inj (m31_val_lt _) (m31_val_lt _) hamt), addr_inj hdest⟩

theorem state_length (n : ℕ) (root : Payment.Digest) (f : ℕ → Payment.Digest) :
    (state n root f).length = 848 := by
  simp [state, u64_length, encodedLength]

theorem state_binds_fields {n₁ n₂ : ℕ} {r₁ r₂ : Payment.Digest} {f₁ f₂ : ℕ → Payment.Digest}
    (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 64)
    (h : state n₁ r₁ f₁ = state n₂ r₂ f₂) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ ∀ j < 20, f₁ j = f₂ j := by
  unfold state at h
  simp only [List.append_assoc] at h
  obtain ⟨hn, h⟩ := list_append_eq_of_length_eq h (by simp [u64_length])
  obtain ⟨hr, hf⟩ := list_append_eq_of_length_eq h (by simp [encodedLength])
  have hfeq := encodeWords_inj hf
  refine ⟨u64_inj hn₁ hn₂ hn, encodeWords_inj hr, ?_⟩
  intro j hj
  funext k
  have hval := congrFun hfeq (finProdFinEquiv (⟨j, hj⟩, k))
  simpa only [Equiv.symm_apply_apply] using hval

theorem publicBytes_binds_payment {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : publicBytes u₁ v₁ = publicBytes u₂ v₂) :
    Strict.Run.payment u₁ v₁ = Strict.Run.payment u₂ v₂ ∧
    state u₁.appendIndex u₁.current u₁.frontier = state u₂.appendIndex u₂.current u₂.frontier ∧
    state u₁.next u₁.nextRoot u₁.after = state u₂.next u₂.nextRoot u₂.after := by
  unfold publicBytes at h
  simp only [List.append_assoc] at h
  obtain ⟨_, h⟩ := list_append_eq_of_length_eq h rfl
  obtain ⟨hpay, h⟩ := list_append_eq_of_length_eq h
    (by rw [(sizes u₁ v₁).1, (sizes u₂ v₂).1])
  obtain ⟨_, h⟩ := list_append_eq_of_length_eq h (by simp)
  obtain ⟨_, h⟩ := list_append_eq_of_length_eq h (by simp [u64_length])
  obtain ⟨_, h⟩ := list_append_eq_of_length_eq h (by simp [u64_length])
  obtain ⟨hst1, hst2⟩ := list_append_eq_of_length_eq h (by simp [state_length])
  exact ⟨hpay, hst1, hst2⟩

/-! ### 3. Redirect freshness corollaries -/

theorem publicBytes_ne_of_transfer_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : u₁.transfer ≠ u₂.transfer) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).1

theorem publicBytes_ne_of_recipient_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (ht : u₁.transfer = true) (h : u₁.recipient ≠ u₂.recipient) :
    publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h ((payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.1 ht)

theorem publicBytes_ne_of_destination_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (hf : u₁.transfer = false) (h : u₁.destination ≠ u₂.destination) :
    publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h ((payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.2.1 hf).2

theorem publicBytes_ne_of_amount_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (hf : u₁.transfer = false) (h : u₁.amount ≠ u₂.amount) :
    publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h ((payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.2.1 hf).1

theorem publicBytes_ne_of_fee_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : u₁.fee ≠ u₂.fee) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.2.2.2.1

theorem publicBytes_ne_of_nullifier_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : u₁.nullifier ≠ u₂.nullifier) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.1

theorem publicBytes_ne_of_payout_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : u₁.payout ≠ u₂.payout) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.2.2.2.2.1

theorem publicBytes_ne_of_delivery_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : v₁.delivery ≠ v₂.delivery) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.2.2.2.2.2.2.2.2

theorem publicBytes_ne_of_asset_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (h : u₁.asset ≠ u₂.asset) : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂ :=
  fun eq => h (payment_binds_fields (publicBytes_binds_payment eq).1).2.2.2.2.1

/-! ### 4. Canonical statement normalisation for adaptive extraction -/

/-- Normalise a `Payment.Statement` by zeroing unused coordinates (`recipient` on
withdrawals, `amount` on transfers, and `frontier`/`after` at levels `≥ 20`). -/
def normStmt (s : Payment.Statement) : Payment.Statement where
  transfer := s.transfer
  asset := s.asset
  fee := s.fee
  amount := if s.transfer then 0 else s.amount
  anchor := s.anchor
  nullifier := s.nullifier
  recipient := if s.transfer then s.recipient else 0
  change := s.change
  nextRoot := s.nextRoot
  appendIndex := s.appendIndex
  frontier j := if j < 20 then s.frontier j else 0
  after j := if j < 20 then s.after j else 0

theorem normStmt_eq_of_publicBytes_eq {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (hv₁ : Payment.validPublic u₁) (hv₂ : Payment.validPublic u₂)
    (h : publicBytes u₁ v₁ = publicBytes u₂ v₂) :
    normStmt u₁.toStatement = normStmt u₂.toStatement := by
  obtain ⟨hpay, hst1, hst2⟩ := publicBytes_binds_payment h
  have hf := payment_binds_fields hpay
  have ha1 : u₁.appendIndex < 2 ^ 64 := lt_trans hv₁.2.1.2.2.2.1 (by decide)
  have ha2 : u₂.appendIndex < 2 ^ 64 := lt_trans hv₂.2.1.2.2.2.1 (by decide)
  have hn1 : u₁.next < 2 ^ 64 := by
    have := hv₁.2.1.2.2.2.1; have := hv₁.2.1.2.2.2.2.1; omega
  have hn2 : u₂.next < 2 ^ 64 := by
    have := hv₂.2.1.2.2.2.1; have := hv₂.2.1.2.2.2.2.1; omega
  obtain ⟨happ, _, hfront⟩ := state_binds_fields ha1 ha2 hst1
  obtain ⟨_, hnext, hafter⟩ := state_binds_fields hn1 hn2 hst2
  obtain ⟨htr, _, _, _, hasset, hanc, hnul, hrec, hamt, hchg, hfee, _, _⟩ := hf
  rcases u₁ with ⟨⟨tr₁, as₁, fe₁, am₁, an₁, nu₁, re₁, ch₁, nr₁, ai₁, fr₁, af₁⟩, _, _, _, _, _, _, _, _, _⟩
  rcases u₂ with ⟨⟨tr₂, as₂, fe₂, am₂, an₂, nu₂, re₂, ch₂, nr₂, ai₂, fr₂, af₂⟩, _, _, _, _, _, _, _, _, _⟩
  dsimp only at htr hasset hanc hnul hrec hamt hchg hfee happ hnext hfront hafter ⊢
  subst htr hasset hanc hnul hchg hfee happ hnext
  unfold normStmt
  dsimp only
  congr 1
  · cases tr₁
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hamt rfl).1
    · rfl
  · cases tr₁
    · rfl
    · simp only [↓reduceIte]; exact hrec rfl
  · funext j; split_ifs with hj; exact hfront j hj; rfl
  · funext j; split_ifs with hj; exact hafter j hj; rfl

theorem carry_normStmt (s : Payment.Statement) :
    Payment.carry (normStmt s) = Payment.carry s := rfl

theorem digests_normStmt (s : Payment.Statement) (r : ℕ) (z : Payment.State) (k : Fin 10) :
    Payment.digests (normStmt s) r z k = Payment.digests s r z k := by
  unfold Payment.digests
  dsimp only
  by_cases h1 : r % 16 = 11
  · rw [if_pos h1, if_pos h1]
    have htr : (normStmt s).transfer = s.transfer := rfl
    have hrec : (if r / 16 = 28 ∧ (normStmt s).transfer = true then
        z k - algebraMap M F ((normStmt s).recipient k) else 0) =
        (if r / 16 = 28 ∧ s.transfer = true then z k - algebraMap M F (s.recipient k) else 0) := by
      rw [htr]
      by_cases ht : r / 16 = 28 ∧ s.transfer = true
      · rw [if_pos ht, if_pos ht]; simp [normStmt, ht.2]
      · rw [if_neg ht, if_neg ht]
    have haft : (if Payment.carry (normStmt s) < 20 ∧ r / 16 = 33 + Payment.carry (normStmt s) then
        z k - algebraMap M F ((normStmt s).after (Payment.carry (normStmt s)) k) else 0) =
        (if Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s then
        z k - algebraMap M F (s.after (Payment.carry s) k) else 0) := by
      rw [carry_normStmt]
      by_cases hc : Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s
      · rw [if_pos hc, if_pos hc]; simp [normStmt, hc.1]
      · rw [if_neg hc, if_neg hc]
    change _ + _ + (if r / 16 = 28 ∧ (normStmt s).transfer = true then _ else 0) + _ + _ +
        (if Payment.carry (normStmt s) < 20 ∧ r / 16 = 33 + Payment.carry (normStmt s) then _ else 0) =
      _ + _ + (if r / 16 = 28 ∧ s.transfer = true then _ else 0) + _ + _ +
        (if Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s then _ else 0)
    rw [hrec, haft]
    rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : 34 ≤ r / 16 ∧ r / 16 < 54
    · rw [if_pos h2, if_pos h2]
      by_cases h3 : s.appendIndex.testBit (r / 16 - 34) = true
      · change (if s.appendIndex.testBit (r / 16 - 34) = true then _ else _) =
          (if s.appendIndex.testBit (r / 16 - 34) = true then _ else _)
        rw [if_pos h3, if_pos h3]
        by_cases h4 : r % 16 = 12
        · rw [if_pos h4, if_pos h4]
          simp [normStmt, show r / 16 - 34 < 20 by omega]
        · rw [if_neg h4, if_neg h4]
      · change (if s.appendIndex.testBit (r / 16 - 34) = true then _ else _) =
          (if s.appendIndex.testBit (r / 16 - 34) = true then _ else _)
        rw [if_neg h3, if_neg h3]
    · rw [if_neg h2, if_neg h2]

theorem scalar_normStmt (s : Payment.Statement) (r : ℕ) (z : Payment.State) (i : ℕ) :
    Payment.scalar (normStmt s) r z i = Payment.scalar s r z i := by
  unfold Payment.scalar
  by_cases h1 : i = 94
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1]
  have htr : (normStmt s).transfer = s.transfer := rfl
  rw [htr]
  by_cases h2 : r = 508 ∨ s.transfer = true ∧ r = 460
  · rw [if_pos h2, if_pos h2]; rfl
  rw [if_neg h2, if_neg h2]
  by_cases h3 : s.transfer = false ∧ r = 1010
  · rw [if_pos h3, if_pos h3]; simp [normStmt, h3.1]
  · rw [if_neg h3, if_neg h3]

theorem payment_normStmt (s : Payment.Statement) (r : ℕ) (z y x : Payment.State) (i : ℕ) :
    Payment.payment (normStmt s) r z y x i = Payment.payment s r z y x i := by
  unfold Payment.payment
  by_cases h1 : i < 24
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : i < 48
  · rw [if_pos h2, if_pos h2]; rfl
  rw [if_neg h2, if_neg h2]
  by_cases h3 : i < 84
  · rw [if_pos h3, if_pos h3]; rfl
  rw [if_neg h3, if_neg h3]
  by_cases h4 : i < 94
  · rw [dif_pos h4, dif_pos h4]; exact digests_normStmt s r z ⟨i - 84, by omega⟩
  · rw [dif_neg h4, dif_neg h4]; exact scalar_normStmt s r z i

attribute [local irreducible] Payment.poseidon Payment.edge Payment.pattern
  Payment.evaluatePoseidon24Quad Payment.cell Payment.pack Payment.payment in
theorem lanes_normStmt (s : Payment.Statement) :
    Payment.lanes (normStmt s) = Payment.lanes s := by
  funext a i j
  unfold Payment.lanes
  dsimp only
  by_cases h : j.val < 7
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; congr 1; funext k; exact payment_normStmt s _ _ _ _ k

theorem enabled_normStmt (s : Payment.Statement) :
    Payment.enabled (normStmt s) = Payment.enabled s := rfl

attribute [local irreducible] Payment.edge Payment.pattern in
theorem links_normStmt (s : Payment.Statement) :
    Payment.links (normStmt s) = Payment.links s := by
  funext a
  unfold Payment.links
  rfl

attribute [local irreducible] Payment.edge Payment.pattern in
theorem difference_normStmt (s : Payment.Statement) :
    Payment.difference (normStmt s) = Payment.difference s := by
  funext a i
  unfold Payment.difference
  rw [links_normStmt]

attribute [local irreducible] Payment.edge Payment.pattern in
theorem slots_normStmt (s : Payment.Statement) :
    Payment.slots (normStmt s) = Payment.slots s := by
  funext a r side j z
  unfold Payment.slots
  simp only [enabled_normStmt]
  rfl

attribute [local irreducible] Payment.slots in
theorem copyLane_normStmt (s : Payment.Statement) :
    Payment.copyLane (normStmt s) = Payment.copyLane s := by
  funext a r z h
  unfold Payment.copyLane
  rw [slots_normStmt]

attribute [local irreducible] Payment.edge Payment.pattern in
theorem atSlot_normStmt (s : Payment.Statement) :
    Payment.atSlot (normStmt s) = Payment.atSlot s := by
  funext x a side j z
  unfold Payment.atSlot
  simp only [enabled_normStmt]
  rfl

attribute [local irreducible] Payment.atSlot Payment.activeAt in
theorem helperAt_normStmt (s : Payment.Statement) :
    Payment.helperAt (normStmt s) = Payment.helperAt s := by
  funext x a z h
  unfold Payment.helperAt
  rw [atSlot_normStmt]

attribute [local irreducible] Payment.lanes Payment.copyLane Payment.difference Payment.perm in
theorem rows_normStmt (s : Payment.Statement) :
    Payment.rows (normStmt s) = Payment.rows s := by
  funext z t i j
  unfold Payment.rows
  split_ifs with h1 h2 h3
  · exact congrFun (congrFun (congrFun (lanes_normStmt s) _) _) _
  · rfl
  · rw [copyLane_normStmt]
  · rw [copyLane_normStmt]

attribute [local irreducible] Payment.helperAt Payment.evaluatePoseidon24Quad
  Payment.localSelector Payment.block Payment.selector Payment.pack Payment.payment in
theorem atPoint_normStmt (s : Payment.Statement) :
    Payment.atPoint (normStmt s) = Payment.atPoint s := by
  funext z x a j
  unfold Payment.atPoint
  dsimp only
  by_cases h1 : j.val < 7
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : j.val < 31
  · rw [if_pos h2, if_pos h2]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    congr 1
    funext k
    exact payment_normStmt s r.val _ _ _ k
  rw [if_neg h2, if_neg h2]
  by_cases h3 : j.val = 31
  · rw [if_pos h3, if_pos h3, helperAt_normStmt]
  · rw [if_neg h3, if_neg h3, helperAt_normStmt]

attribute [local irreducible] Payment.rows Payment.atPoint Payment.difference in
theorem completeAir_normStmt (s : Payment.Statement) (D : Geometry M F G) :
    Payment.completeAir (normStmt s) D = Payment.completeAir s D := by
  unfold Payment.completeAir
  congr 1
  · funext z theta y mu eta x a
    unfold Payment.terminalAt
    rw [atPoint_normStmt]
  · exact rows_normStmt s
  · exact difference_normStmt s

attribute [local irreducible] Payment.lanes Payment.difference in
theorem relation_normStmt (s : Payment.Statement) (D : Geometry M F G) :
    Payment.relation (normStmt s) D = Payment.relation s D := by
  unfold Payment.relation
  rw [lanes_normStmt, difference_normStmt]

/-! ### 5. Domain separation of initial, transcript, and Merkle keys -/

theorem header_length : header.length = 70 := by decide
theorem reseed_length : reseed.length = 34 := by decide
theorem octets_length (d : Digest) : (octets d).length = 32 := List.length_ofFn

theorem initialKey_ne_of_publicBytes_ne {u₁ u₂ : Payment.Public} {v₁ v₂ : Envelope}
    (hne : publicBytes u₁ v₁ ≠ publicBytes u₂ v₂) (r₁ r₂ : Bytes) :
    header ++ publicBytes u₁ v₁ ++ r₁ ≠ header ++ publicBytes u₂ v₂ ++ r₂ := by
  intro h
  simp only [List.append_assoc] at h
  have h1 := (list_append_eq_of_length_eq h rfl).2
  have h2 := (list_append_eq_of_length_eq h1
    (by rw [(sizes u₁ v₁).2, (sizes u₂ v₂).2])).1
  exact hne h2

theorem shape_props (r : ℕ) (tag : Bytes) (n : ℕ) (h : Exchange.shape r = some (tag, n)) :
    38 + tag.length + n ≠ 2139 ∧
    38 + tag.length + n ≠ 66 ∧
    38 + tag.length + n ≠ 194 ∧
    38 + tag.length + n ≠ 546 ∧
    4 * (n / 4) = n ∧
    (r = 4 → n = 32) ∧
    (r = 31 → n = 40) ∧
    (r = 33 → n = 272) := by
  unfold Exchange.shape at h
  by_cases h1 : r ≤ 3 ∨ 5 ≤ r ∧ r ≤ 15
  · rw [if_pos h1] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, by omega, by omega, by omega⟩
  rw [if_neg h1] at h
  by_cases h2 : r = 4
  · rw [if_pos h2] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, fun _ => rfl, by omega, by omega⟩
  rw [if_neg h2] at h
  by_cases h3 : r = 16
  · rw [if_pos h3] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, by omega, by omega, by omega⟩
  rw [if_neg h3] at h
  by_cases h4 : 17 ≤ r ∧ r ≤ 26
  · rw [if_pos h4] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, by omega, by omega, by omega⟩
  rw [if_neg h4] at h
  by_cases h5 : r = 27
  · rw [if_pos h5] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, by omega, by omega, by omega⟩
  rw [if_neg h5] at h
  by_cases h6 : 50 ≤ r ∧ r ≤ 55
  · rw [if_pos h6] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨by decide, by decide, by decide, by decide, rfl, by omega, by omega, by omega⟩
  rw [if_neg h6] at h
  match r, h with
  | 30, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 31, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 32, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 33, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 34, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 35, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide
  | 49, h => obtain ⟨rfl, rfl⟩ := Option.some.inj h; decide

theorem tripleAt_readAt_len (j r : ℕ) (tail : Bytes) (h : tripleAt j r = .readAt tail) :
    1 ≤ tail.length ∧ tail.length ≤ 4 := by
  unfold tripleAt at h
  by_cases h0 : j = 0
  · rw [if_pos h0] at h; contradiction
  rw [if_neg h0] at h
  by_cases h1 : j = 1
  · rw [if_pos h1] at h; obtain rfl := Op.readAt.inj h; decide
  rw [if_neg h1] at h; obtain rfl := Op.readAt.inj h; decide

theorem foldAt_readAt_len (j r : ℕ) (tail : Bytes) (h : foldAt j r = .readAt tail) :
    1 ≤ tail.length ∧ tail.length ≤ 4 := by
  unfold foldAt at h
  by_cases h0 : j = 0
  · rw [if_pos h0] at h; contradiction
  rw [if_neg h0] at h
  by_cases h1 : j < 3
  · rw [if_pos h1] at h; obtain rfl := Op.readAt.inj h; simp
  rw [if_neg h1] at h; obtain rfl := Op.readAt.inj h; decide

theorem operation_readAt_len (s : Stops) (n : ℕ) (tail : Bytes)
    (h : operation s n = .readAt tail) : 1 ≤ tail.length ∧ tail.length ≤ 4 := by
  unfold operation at h
  by_cases h0 : n = 0
  · rw [if_pos h0] at h; contradiction
  rw [if_neg h0] at h
  by_cases h1 : n < 82
  · rw [if_pos h1] at h; exact tripleAt_readAt_len _ _ _ h
  rw [if_neg h1] at h
  by_cases h2 : n = 82
  · rw [if_pos h2] at h; contradiction
  rw [if_neg h2] at h
  by_cases h3 : n < 131
  · rw [dif_pos h3] at h
    dsimp only at h
    by_cases h3' : (n - 83) % 16 ≤ (s.outside ⟨(n - 83) / 16, by omega⟩).val
    · rw [if_pos h3'] at h; obtain rfl := Op.readAt.inj h; simp
    · rw [if_neg h3'] at h; contradiction
  rw [dif_neg h3] at h
  by_cases h4 : n = 131
  · rw [if_pos h4] at h; obtain rfl := Op.readAt.inj h; simp
  rw [if_neg h4] at h
  by_cases h5 : n = 132
  · rw [if_pos h5] at h; contradiction
  rw [if_neg h5] at h
  by_cases h6 : n = 133
  · rw [if_pos h6] at h; contradiction
  rw [if_neg h6] at h
  by_cases h7 : n < 192
  · rw [if_pos h7] at h; obtain rfl := Op.readAt.inj h; simp
  rw [if_neg h7] at h
  by_cases h8 : n = 192
  · rw [if_pos h8] at h; obtain rfl := Op.readAt.inj h; decide
  rw [if_neg h8] at h
  by_cases h9 : n < 196
  · rw [if_pos h9] at h; exact tripleAt_readAt_len _ _ _ h
  rw [if_neg h9] at h
  by_cases h10 : n < 200
  · rw [if_pos h10] at h; exact foldAt_readAt_len _ _ _ h
  rw [if_neg h10] at h
  by_cases h11 : n < 204
  · rw [if_pos h11] at h; exact foldAt_readAt_len _ _ _ h
  rw [if_neg h11] at h
  by_cases h12 : n = 204
  · rw [if_pos h12] at h; contradiction
  rw [if_neg h12] at h
  by_cases h13 : n < 221
  · rw [if_pos h13] at h
    by_cases h13' : (n - 205) / 2 ≤ s.scan.val
    · rw [if_pos h13'] at h; obtain rfl := Op.readAt.inj h; simp
    · rw [if_neg h13'] at h; contradiction
  rw [if_neg h13] at h
  by_cases h14 : n < 224
  · rw [if_pos h14] at h; exact tripleAt_readAt_len _ _ _ h
  rw [if_neg h14] at h
  exact tripleAt_readAt_len _ _ _ h

theorem contents_length (x : AllWords) (v : Fields) (i : Fin 8) (r n : ℕ) (tag : Bytes)
    (hs : Exchange.shape r = some (tag, n)) :
    (contents x v i r n).length = n := by
  have hp := shape_props r tag n hs
  have hrow (r' m : ℕ) : (rowWords v r' m).length = 4 * m := by
    unfold rowWords
    rw [lengthOf _ 4 (fun _ => rfl)]
    ring
  unfold contents
  split_ifs with h4 h31 h33
  · rw [octets_length, hp.2.2.2.2.2.1 h4]
  · rw [List.length_replicate, hp.2.2.2.2.2.2.1 h31]
  · rw [List.length_append, octets_length, hrow, hp.2.2.2.2.2.2.2 h33]
  · rw [hrow, hp.2.2.2.2.1]

attribute [local irreducible] V2.ZK.Campaign.Seeded.Online.Wire.nodes
  V2.ZK.Campaign.Seeded.Online.stops V2.ZK.Campaign.Seeded.Online.replies

/-- No transcript key in `Wire.absorb` can ever match a Merkle `leaf` or `branch` key. -/
theorem absorb_ne_leaf_and_branch (x : AllWords) (v : Fields) (e : Fin orderF ≃ F)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (i : Fin 8) (j : Fin 245) (k : Bytes)
    (hk : V2.ZK.Campaign.Seeded.Online.Wire.absorb x v e a i j = some k) :
    ¬ leaf k ∧ ∀ l r : Digest, k ≠ branch l r := by
  unfold V2.ZK.Campaign.Seeded.Online.Wire.absorb at hk
  dsimp only at hk
  generalize hdig : (if h : j.val = 0 then V2.ZK.Campaign.Seeded.Online.root (nodes x) i 0
    else V2.ZK.Campaign.Seeded.Online.replies (nodes x) i
      ⟨parentAt (V2.ZK.Campaign.Seeded.Online.stops e (V2.ZK.Campaign.Seeded.Online.replies (nodes x) i)) j.val,
        (backwards _ _ h).trans j.isLt⟩) = d at hk
  clear hdig
  cases hop : operation (V2.ZK.Campaign.Seeded.Online.stops e (V2.ZK.Campaign.Seeded.Online.replies (nodes x) i)) j.val with
  | skip => rw [hop] at hk; contradiction
  | start =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    have hlen : (initialKey a.bytes ++ octets d).length = 2139 := by
      rw [List.length_append, initLength, header_length, octets_length]
    refine ⟨?_, fun l r heq => ?_⟩
    · intro hlf; rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
    · have hl := congrArg List.length heq
      rw [hlen] at hl
      simp only [branch, List.length_append, octets_length, List.length_cons, List.length_nil] at hl
      omega
  | reseedAt =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    refine ⟨?_, fun l r heq => separated l r _ heq.symm⟩
    · intro hlf
      have hlen : (reseed ++ octets d).length = 66 := by
        rw [List.length_append, reseed_length, octets_length]
      rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  | readAt tail =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    have ht := operation_readAt_len _ _ _ hop
    have hlen : (octets d ++ tail).length = 32 + tail.length := by
      rw [List.length_append, octets_length]
    refine ⟨?_, fun l r heq => ?_⟩
    · intro hlf; rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
    · have hl := congrArg List.length heq
      rw [hlen] at hl
      simp only [branch, List.length_append, octets_length, List.length_cons, List.length_nil] at hl
      omega
  | absorb r =>
    rw [hop] at hk
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨⟨tag, n⟩, hs, rfl⟩ := hk
    have hlen : (octets d ++ [0, (160 + r).toUInt8] ++ tag ++ le32 n ++ contents x v i r n).length =
        38 + tag.length + n := by
      simp only [List.length_append, octets_length, le32_length, List.length_cons, List.length_nil,
        contents_length x v i r n tag hs]
      omega
    have hne := shape_props r tag n hs
    refine ⟨?_, fun l r' heq => ?_⟩
    · intro hlf
      rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩
      · rw [hlen] at hl; exact hne.2.2.2.1 hl
      · rw [hlen] at hl; exact hne.2.2.1 hl
    · have hl := congrArg List.length heq
      rw [hlen] at hl
      simp only [branch, List.length_append, octets_length, List.length_cons, List.length_nil] at hl
      exact hne.2.1 hl

theorem absorb_ne_initial (x : AllWords) (v : Fields) (e : Fin orderF ≃ F)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (i : Fin 8) (j : Fin 245) (k : Bytes)
    (hk : V2.ZK.Campaign.Seeded.Online.Wire.absorb x v e a i j = some k)
    (pub' root' : Bytes) (hpub : pub'.length = 2037) (hroot : root'.length = 32)
    (hne : pub' ≠ List.ofFn a.bytes.bytes) :
    header ++ pub' ++ root' ≠ k := by
  have hk0_len : (header ++ pub' ++ root').length = 2139 := by
    simp only [List.length_append, header_length, hpub, hroot]
  unfold V2.ZK.Campaign.Seeded.Online.Wire.absorb at hk
  dsimp only at hk
  generalize hdig : (if h : j.val = 0 then V2.ZK.Campaign.Seeded.Online.root (nodes x) i 0
    else V2.ZK.Campaign.Seeded.Online.replies (nodes x) i
      ⟨parentAt (V2.ZK.Campaign.Seeded.Online.stops e (V2.ZK.Campaign.Seeded.Online.replies (nodes x) i)) j.val,
        (backwards _ _ h).trans j.isLt⟩) = d' at hk
  clear hdig
  cases hop : operation (V2.ZK.Campaign.Seeded.Online.stops e (V2.ZK.Campaign.Seeded.Online.replies (nodes x) i)) j.val with
  | skip => rw [hop] at hk; contradiction
  | start =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    intro heq
    rw [initialKey] at heq
    simp only [List.append_assoc] at heq
    have h1 := (list_append_eq_of_length_eq heq rfl).2
    have h2 := (list_append_eq_of_length_eq h1 (by rw [hpub, List.length_ofFn])).1
    exact hne h2
  | reseedAt =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    intro heq
    have hl := congrArg List.length heq
    rw [hk0_len, List.length_append, reseed_length, octets_length] at hl
    omega
  | readAt tail =>
    rw [hop] at hk
    obtain rfl := Option.some.inj hk
    intro heq
    have ht := operation_readAt_len _ _ _ hop
    have hl := congrArg List.length heq
    rw [hk0_len, List.length_append, octets_length] at hl
    omega
  | absorb r =>
    rw [hop] at hk
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨⟨tag, n⟩, hs, rfl⟩ := hk
    intro heq
    have hl := congrArg List.length heq
    rw [hk0_len] at hl
    simp only [List.length_append, octets_length, le32_length, List.length_cons, List.length_nil,
      contents_length x v i r n tag hs] at hl
    exact (shape_props r tag n hs).1 (by omega)

/-- Any fresh statement `(u', v')` whose `publicBytes` differs from `(a.data, a.envelope)`
has its initial hash key `header ++ publicBytes u' v' ++ root'` deterministically disjoint
from EVERY key in `publicLog x v e (statement a)` (both Merkle tree keys and transcript keys). -/
theorem fresh_initialKey_ne_publicLog (x : AllWords) (v : Fields) (e : Fin orderF ≃ F)
    (a : PublicPayment) (u' : Payment.Public) (v' : Envelope) (root' : Bytes)
    (hroot : root'.length = 32)
    (hfresh : publicBytes u' v' ≠ publicBytes a.data a.envelope)
    (ev : V2.ZK.Campaign.Seeded.Online.Event) (k : Bytes) (d : Digest)
    (hk : publicLog x v e (statement a) ev = some (k, d)) :
    header ++ publicBytes u' v' ++ root' ≠ k := by
  have hk0_len : (header ++ publicBytes u' v' ++ root').length = 2139 := by
    simp only [List.length_append, header_length, (sizes u' v').2, hroot]
  cases ev with
  | inl tb =>
    rcases tb with ⟨t, b⟩
    unfold publicLog at hk
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hk)
    intro heq
    have hl := congrArg List.length heq
    rw [hk0_len] at hl
    unfold tree at hl
    cases hvb : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.vertex.symm b with
    | inl j =>
      rw [hvb] at hl
      simp only [List.length_append, List.length_ofFn, octets_length, List.length_cons,
        List.length_nil] at hl
      have hw : V2.ZK.Hybrid.Lazy.Forest.width t ≤ 512 := by
        unfold V2.ZK.Hybrid.Lazy.Forest.width; split_ifs <;> omega
      omega
    | inr j =>
      rw [hvb] at hl
      simp only [branch, List.length_append, octets_length, List.length_cons, List.length_nil] at hl
      omega
  | inr ij =>
    rcases ij with ⟨i, j⟩
    unfold publicLog at hk
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', hp⟩ := hk
    obtain ⟨rfl, _⟩ := Prod.mk.inj hp
    exact absorb_ne_initial x v e (statement a) i j k' hk' (publicBytes u' v') root'
      (sizes u' v').2 hroot (by rw [statementBytes]; exact hfresh)

#print axioms publicBytes_binds_payment
#print axioms payment_binds_fields
#print axioms normStmt_eq_of_publicBytes_eq
#print axioms completeAir_normStmt
#print axioms relation_normStmt
#print axioms absorb_ne_leaf_and_branch
#print axioms fresh_initialKey_ne_publicLog
end V2.SimSound
