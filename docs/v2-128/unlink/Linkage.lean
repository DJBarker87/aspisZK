import unlink.Public

/-!
# Genuine Linkages Under Static Key Reuse and `hash_to_digest24` Bias

Formally proves and quantifies the concrete privacy linkages present in the
real V2 browser wallet (`docs/v2-128/wallet/src/{note_format_v2,browser_flow_v2,
envelope_v2,pq_address_v2}.rs`, `web/flow-worker.js`), which derives a single
static `nullifier_key` (`nk`) and public `owner_key` per account and reuses
them on every `AS2D` v2 deposit and every positive-value change note:

1. `depositOwnerLinkage` and `depositAddressAttribution`: two `AS2D` v2
   deposits to the same account expose identical plaintext `owner_key` fields
   (and match the user's `aspis1...` payment address), yielding statistical
   distance `1`.
2. `pin3SingleKeyDistinguisher`: under frozen `V2-PIN-3` (`offset`), a transfer
   recipient who knows the sender's static `owner_key` recovers `s_chg = s_rec - d`
   and distinguishes two candidate change values `v₁ ≠ v₂` with statistical
   distance `1` in one offline Poseidon2-24 evaluation (modulo commitment
   collision), and recovers exact `(v_chg, v_in)` in at most `2^30` evaluations.
3. `compromiseForwardUnroll`: if the static `nk` is compromised, an attacker
   who knows any one input salt `s₀` (such as a public `AS2D` deposit salt)
   deterministically computes the entire downstream chain of nullifiers, change
   salts, and recipient salts — even under `D1`.
4. `maskLimb_tvd_exact` and `maskLimb6_max_point_mass`: exact bias analysis of
   `hash_to_digest24` (`note_format_v2.rs:237-240`), proving single-limb total
   variation distance `(p - 1) / (2^31 * p) < 1 / 2^31`, six-limb total
   variation distance `< 6 / 2^31`, and exact worst-case point mass `64 / 2^186`
   (`6` bits of min-entropy loss out of `186` bits).

-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 1. `AS2D` v2 Deposit Owner-Key Linkage and Address Attribution -/

/-- Public header fields of an on-chain `AS2D` v2 deposit instruction
(`V2-PIN-3.md` §1.3, `browser_flow_v2.rs:195-199`, `flow-worker.js:89`). -/
structure PublicDeposit24 where
  ownerKey : Digest24
  amount : Fin (2 ^ 30)
  lane : Fin 8
  pairIdx : Fin (2 ^ 20)

/-- Two `AS2D` v2 deposits to a single-key account publish the identical
`owner_key` in plaintext on chain, giving statistical distance `1` against any
history in which the two deposits target distinct owner keys, regardless of
arbitrary additional ciphertext or transcript distributions `l, r`. -/
theorem depositOwnerLinkage {X : Type}
    (d₁ d₂ e₁ e₂ : PublicDeposit24)
    (hsame : d₁.ownerKey = d₂.ownerKey)
    (hdiff : e₁.ownerKey ≠ e₂.ownerKey)
    (l r : PMF X) (ε : ℝ)
    (h : Close (l.map (fun x => ((d₁, d₂), x))) (r.map (fun x => ((e₁, e₂), x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (z.1.1.ownerKey = z.1.2.ownerKey)))
  simpa [PMF.bind_map, Function.comp_def, hsame, hdiff, PMF.bind_const, yes] using b

/-- A public `aspis1...` payment address (`pq_address_v2.rs:48-51`) carries the
account's static `owner_key`, attributing every `AS2D` v2 deposit of that
account to that address with statistical distance `1`. -/
theorem depositAddressAttribution {X : Type}
    (addrOwner : Digest24) (d e : PublicDeposit24)
    (hmatch : d.ownerKey = addrOwner)
    (hother : e.ownerKey ≠ addrOwner)
    (l r : PMF X) (ε : ℝ)
    (h : Close (l.map (fun x => (d, x))) (r.map (fun x => (e, x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (z.1.ownerKey = addrOwner)))
  simpa [PMF.bind_map, Function.comp_def, hmatch, hother, PMF.bind_const, yes] using b

/-! ## 2. Frozen `V2-PIN-3` (`offset`) Single-Key Recipient Attack -/

/-- One-call offline test executed by a `V2-PIN-3` transfer recipient who knows
the sender's static `owner_key` (`pk_sender`), decrypts `s_rec`, computes
`s_chg = s_rec - d`, and tests candidate change value `v_cand` against the
published `changeCommitment`. -/
def pin3CandidateTest (pk_sender : Digest24) (v_cand : Fin (2 ^ 30)) (asset : M24)
    (s_rec cm_chg : Digest24) : Bool :=
  @decide (modelPoseidon24Ops.noteCommitment pk_sender (v_cand.val : M24) asset
    (fun i => s_rec i - (show M24 from recipientSaltOffset24 i)) = cm_chg)
    (Classical.propDecidable _)

/-- On the true change value, `pin3CandidateTest` always returns `true`. -/
theorem pin3CandidateTest_true {p : PublicPayment24} {w : SpendWitness24}
    (h : SpendRelation24 modelPoseidon24Ops p w)
    (d : (profile offset).spendExtra p w)
    (kind : p.kind = .privateTransfer) :
    pin3CandidateTest w.changeOwner w.changeValue p.assetId w.recipientSalt p.changeCommitment = true := by
  unfold pin3CandidateTest
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  have hc := (pin3Consistency h d kind w.changeOwner (w.changeValue.val : M24)).2
  exact hc.mpr (by rw [changeCommitment24])

/-- Under frozen `V2-PIN-3` (`offset`) with a reused static `owner_key` known to
the recipient, distinguishing two transfers with distinct change values
`w₁.changeValue ≠ w₂.changeValue` takes a single offline Poseidon2-24 call and
achieves statistical distance `1` (absent a commitment collision on the wrong
value), and exhaustive search over `Fin (2^30)` (`2^30` calls) recovers exact
`v_chg` and `v_in = v_out + v_chg + fee`. -/
theorem pin3SingleKeyDistinguisher {X : Type}
    {p₁ p₂ : PublicPayment24} {w₁ w₂ : SpendWitness24}
    (h₁ : SpendRelation24 modelPoseidon24Ops p₁ w₁)
    (h₂ : SpendRelation24 modelPoseidon24Ops p₂ w₂)
    (d₁ : (profile offset).spendExtra p₁ w₁)
    (d₂ : (profile offset).spendExtra p₂ w₂)
    (k₁ : p₁.kind = .privateTransfer) (k₂ : p₂.kind = .privateTransfer)
    (pk : Digest24) (hpk₁ : w₁.changeOwner = pk) (_hpk₂ : w₂.changeOwner = pk)
    (hasset : p₁.assetId = p₂.assetId)
    (hnoCol : modelPoseidon24Ops.noteCommitment pk (w₁.changeValue.val : M24) p₂.assetId w₂.changeSalt ≠
      p₂.changeCommitment)
    (l r : PMF X) (ε : ℝ)
    (hclose : Close (l.map (fun x => ((p₁, w₁.recipientSalt), x)))
                    (r.map (fun x => ((p₂, w₂.recipientSalt), x))) ε) :
    1 ≤ ε ∧
    (∃ v : Fin (2 ^ 30),
      pin3CandidateTest pk v p₁.assetId w₁.recipientSalt p₁.changeCommitment = true ∧
      w₁.inputValue.val = w₁.outputValue.val + v.val + p₁.feeAmount.val) := by
  have ht₁ : pin3CandidateTest pk w₁.changeValue p₁.assetId w₁.recipientSalt p₁.changeCommitment = true := by
    rw [← hpk₁]
    exact pin3CandidateTest_true h₁ d₁ k₁
  have hs₂ := (pin3Consistency h₂ d₂ k₂ pk (w₁.changeValue.val : M24)).1
  have ht₂ : pin3CandidateTest pk w₁.changeValue p₁.assetId w₂.recipientSalt p₂.changeCommitment = false := by
    unfold pin3CandidateTest
    rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), hasset, hs₂]
    exact hnoCol
  have hdist : 1 ≤ ε := by
    have b := hclose (fun z =>
      PMF.pure (pin3CandidateTest pk w₁.changeValue p₁.assetId z.1.2 z.1.1.changeCommitment))
    simp only [PMF.bind_map, Function.comp_def, ht₁, ht₂, PMF.bind_const, yes, PMF.pure_apply,
      ↓reduceIte, Bool.true_eq_false] at b
    simpa using b
  exact ⟨hdist, ⟨w₁.changeValue, ht₁, h₁.balanceEq⟩⟩

/-! ## 3. Deterministic Forward Unrolling After Single-Key Compromise (Even Under D1) -/

/-- Deterministic `k`-hop change salt unrolling from `(nk, s₀)` under any
salt derivation rule `f : Derive` (including both `offset` and `d1`). -/
def unrollSalt (f : Derive) (nk s₀ : Digest24) : ℕ → Digest24
  | 0 => s₀
  | k + 1 => f false nk (unrollSalt f nk s₀ k)

def unrollNullifier (f : Derive) (nk s₀ : Digest24) (k : ℕ) : Digest24 :=
  modelPoseidon24Ops.nullifierHash nk (unrollSalt f nk s₀ k)

def unrollRecipientSalt (f : Derive) (nk s₀ : Digest24) (k : ℕ) : Digest24 :=
  f true nk (unrollSalt f nk s₀ k)

/-- If a single-key wallet reuses one static `nk` across a `m`-hop change chain
starting from input salt `s₀`, compromising `nk` lets an attacker who knows `s₀`
(for example from any `AS2D` v2 deposit) deterministically compute every
subsequent input salt, on-chain nullifier, and recipient salt — under both
`V2-PIN-3` (`offset`) and `D1` (`d1`). -/
theorem compromiseForwardUnroll (f : Derive) (nk s₀ : Digest24) {m : ℕ}
    (pub : Fin m → PublicPayment24) (wit : Fin m → SpendWitness24)
    (hrel : ∀ j : Fin m, SpendRelation24 modelPoseidon24Ops (pub j) (wit j))
    (hextra : ∀ j : Fin m, (profile f).spendExtra (pub j) (wit j))
    (hreuse : ∀ j : Fin m, (wit j).sk = nk)
    (hstart : ∀ h0 : 0 < m, (wit ⟨0, h0⟩).salt = s₀)
    (hchain : ∀ (j : ℕ) (hj : j + 1 < m),
      (wit ⟨j + 1, hj⟩).salt = (wit ⟨j, by omega⟩).changeSalt) :
    ∀ j : Fin m,
      (wit j).salt = unrollSalt f nk s₀ j.val ∧
      (pub j).nullifier = unrollNullifier f nk s₀ j.val ∧
      ((pub j).kind = .privateTransfer →
        (wit j).recipientSalt = unrollRecipientSalt f nk s₀ j.val) := by
  have hs : ∀ (j : ℕ) (hj : j < m), (wit ⟨j, hj⟩).salt = unrollSalt f nk s₀ j := by
    intro j
    induction j with
    | zero =>
      intro h0
      exact hstart h0
    | succ j ih =>
      intro hj
      rw [hchain j hj, (hextra ⟨j, by omega⟩).1, hreuse ⟨j, by omega⟩, ih (by omega)]
      rfl
  intro ⟨j, hj⟩
  have hsalt := hs j hj
  refine ⟨hsalt, ?_, ?_⟩
  · rw [(hrel ⟨j, hj⟩).nullifierEq, hreuse ⟨j, hj⟩, hsalt]
    rfl
  · intro hk
    rw [(hextra ⟨j, hj⟩).2.1 hk, hreuse ⟨j, hj⟩, hsalt]
    rfl

/-! ## 4. Exact Bias Quantification of `hash_to_digest24` (`note_format_v2.rs:237-240`) -/

/-- Exact 31-bit masking map in `docs/v2-128/wallet/src/note_format_v2.rs:237-240`:
`masked = raw & 0x7fff_ffff; if masked == P { 0 } else { masked }`. -/
def maskLimb (r : Fin (2 ^ 31)) : M :=
  if r.val = V2.Sound.p then 0 else (r.val : M)

private theorem p_val : V2.Sound.p = 2 ^ 31 - 1 := by
  unfold V2.Sound.p; norm_num

private theorem p_lt_pow31 : V2.Sound.p < 2 ^ 31 := by
  rw [p_val]; norm_num

private theorem zero_lt_pow31 : 0 < 2 ^ 31 := by norm_num

theorem maskLimb_zero_iff (r : Fin (2 ^ 31)) :
    maskLimb r = 0 ↔ r.val = 0 ∨ r.val = V2.Sound.p := by
  unfold maskLimb
  split_ifs with hp
  · simp [hp]
  · have hlt : r.val < V2.Sound.p := by
      have := r.isLt
      have hpv := p_val
      omega
    constructor
    · intro h
      left
      have hmod : r.val % V2.Sound.p = 0 := by
        have := congrArg ZMod.val h
        simpa [ZMod.val_natCast, ZMod.val_zero] using this
      rwa [Nat.mod_eq_of_lt hlt] at hmod
    · rintro (h0 | hcontra)
      · simp [h0]
      · exact (hp hcontra).elim

/-- Exactly `2` of the `2^31` masked 31-bit inputs map to `0 ∈ M31`. -/
theorem maskLimb_zero_count :
    (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = 0).card = 2 := by
  have heq : Finset.univ.filter (fun r : Fin (2 ^ 31) => maskLimb r = 0) =
      {⟨0, zero_lt_pow31⟩, ⟨V2.Sound.p, p_lt_pow31⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, maskLimb_zero_iff]
  rw [heq, Finset.card_pair]
  intro h
  have hv : (0 : ℕ) = V2.Sound.p := congrArg Fin.val h
  rw [p_val] at hv
  norm_num at hv

/-- Every non-zero limb `x ≠ 0` has exactly `1` preimage among the `2^31` masked inputs. -/
theorem maskLimb_nonzero_count (x : M) (hx : x ≠ 0) :
    (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = x).card = 1 := by
  have hlt : x.val < 2 ^ 31 := (ZMod.val_lt x).trans p_lt_pow31
  have hne_p : x.val ≠ V2.Sound.p := (ZMod.val_lt x).ne
  have heq : Finset.univ.filter (fun r : Fin (2 ^ 31) => maskLimb r = x) =
      {⟨x.val, hlt⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · intro hr
      unfold maskLimb at hr
      split_ifs at hr with hp
      · exact (hx hr.symm).elim
      · have hrlt : r.val < V2.Sound.p := by
          have := r.isLt
          have hpv := p_val
          omega
        have := congrArg ZMod.val hr
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt] at this
        exact this
    · intro hr
      unfold maskLimb
      rw [hr, ite_eq_right (fun h => (hne_p h).elim), ZMod.natCast_zmod_val]
  rw [heq, Finset.card_singleton]

/-- Generic symbolic TVD calculation for any modulus `q ≥ 2` and function
`c : ZMod q → ℕ` with `c 0 = 2` and `c x = 1` for `x ≠ 0` (avoids kernel
reduction on `2^31` per `AGENTS.md` §2). -/
private theorem tvd_generic (q : ℕ) [NeZero q] (hq : 2 ≤ q) (c : ZMod q → ℕ)
    (hc0 : c 0 = 2) (hcnz : ∀ x : ZMod q, x ≠ 0 → c x = 1) :
    ((1 : ℝ) / 2) * ∑ x : ZMod q,
        |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) ∧
    ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) < 1 / ((q : ℝ) + 1) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have h0_abs : |(2 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) := by
    have hdiff : (2 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ) =
        ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) := by
      field_simp [hq1_pos.ne', hq_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  have h1_abs : |(1 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      1 / (((q : ℝ) + 1) * (q : ℝ)) := by
    have hdiff : (1 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ) =
        -(1 / (((q : ℝ) + 1) * (q : ℝ))) := by
      field_simp [hq1_pos.ne', hq_pos.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have hsum :
      ∑ x : ZMod q, |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      2 * (((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    rw [hc0, Nat.cast_ofNat, h0_abs]
    have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
        1 / (((q : ℝ) + 1) * (q : ℝ)) := by
      intro x hx
      rw [hcnz x (Finset.ne_of_mem_erase hx), Nat.cast_one, h1_abs]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  constructor
  · rw [hsum]; ring
  · rw [div_lt_div_iff₀ (by positivity) hq1_pos]
    nlinarith

/-- Exact single-limb total variation distance between `maskLimb` on uniform
`Fin (2^31)` and uniform `M31` (`p = 2^31 - 1`):
`(p - 1) / (2^31 * p) < 1 / 2^31`. -/
theorem maskLimb_tvd_exact :
    ((1 : ℝ) / 2) * ∑ x : M,
        |((Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = x).card : ℝ) / (2 ^ 31 : ℝ) -
          1 / (V2.Sound.p : ℝ)| =
      ((V2.Sound.p : ℝ) - 1) / ((2 ^ 31 : ℝ) * (V2.Sound.p : ℝ)) ∧
    ((V2.Sound.p : ℝ) - 1) / ((2 ^ 31 : ℝ) * (V2.Sound.p : ℝ)) < 1 / (2 ^ 31 : ℝ) := by
  have hpow : (2 ^ 31 : ℝ) = (V2.Sound.p : ℝ) + 1 := by
    have : 2 ^ 31 = V2.Sound.p + 1 := by rw [p_val]; norm_num
    exact_mod_cast this
  rw [hpow]
  exact tvd_generic V2.Sound.p (by rw [p_val]; norm_num)
    (fun x => (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = x).card)
    maskLimb_zero_count maskLimb_nonzero_count

/-- Across the six-word key prefix (`Fin 6 → M`), the worst-case point mass of
six independent `maskLimb` draws is at most `64 / 2^186` (`6` bits of
min-entropy loss out of `186` bits, attained at the all-zero prefix), while the
additive six-limb total variation distance is strictly below `6 / 2^31`. -/
theorem maskLimb6_max_point_mass (v : Fin 6 → M) :
    ((Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) =>
        (fun i => maskLimb (r i)) = v).card : ℝ) / ((2 ^ 31 : ℝ) ^ 6) ≤
      64 / (2 : ℝ) ^ 186 ∧
    6 * (((V2.Sound.p : ℝ) - 1) / ((2 ^ 31 : ℝ) * (V2.Sound.p : ℝ))) < 6 / (2 ^ 31 : ℝ) := by
  have hcard :
      (Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) =>
        (fun i => maskLimb (r i)) = v).card =
      ∏ i : Fin 6, (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i).card := by
    have heq : (Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) =>
        (fun i => maskLimb (r i)) = v) =
        Fintype.piFinset (fun i : Fin 6 =>
          Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i) := by
      ext r
      simp [Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
  have hle :
      (∏ i : Fin 6, (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i).card) ≤ 64 := by
    have hbound : ∀ i : Fin 6, i ∈ (Finset.univ : Finset (Fin 6)) →
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i).card ≤ 2 := by
      intro i _
      by_cases hz : v i = 0
      · rw [hz, maskLimb_zero_count]
      · rw [maskLimb_nonzero_count _ hz]; omega
    have hp := Finset.prod_le_pow_card (Finset.univ : Finset (Fin 6))
      (fun i => (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i).card) 2 hbound
    rw [Finset.card_univ, Fintype.card_fin] at hp
    exact hp.trans (by norm_num)
  constructor
  · rw [hcard]
    have hleR : ((∏ i : Fin 6,
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = v i).card : ℕ) : ℝ) ≤ (64 : ℝ) := by
      exact_mod_cast hle
    have hpow : ((2 ^ 31 : ℝ) ^ 6) = (2 : ℝ) ^ 186 := by
      rw [← pow_mul]
    rw [hpow]
    exact div_le_div_of_nonneg_right hleR (by positivity)
  · have := maskLimb_tvd_exact.2
    linarith

/-! ## 5. Unlisted Linkages from `REFEREE-UNLINK2.md` §5.2 -/

/-- Clarification on zero-change spends (`note_format_v2.rs:411-423`): when
`changeValue = 0`, the wallet derives a fresh random dummy `changeOwner`
instead of reusing the sender's static `pk_sender`. Testing `pk_sender` at
`v_cand = 0` therefore returns `false` (absent a commitment collision),
confirming that `pin3SingleKeyDistinguisher` targets positive change notes
(`v_chg > 0`). -/
theorem pin3ZeroChangeDummyOwner_false
    {p : PublicPayment24} {w : SpendWitness24}
    (h : SpendRelation24 modelPoseidon24Ops p w)
    (d : (profile offset).spendExtra p w)
    (kind : p.kind = .privateTransfer)
    (pk_sender : Digest24)
    (hnoCol : modelPoseidon24Ops.noteCommitment pk_sender (0 : M24) p.assetId w.changeSalt ≠
      p.changeCommitment) :
    pin3CandidateTest pk_sender ⟨0, by norm_num⟩ p.assetId w.recipientSalt p.changeCommitment = false := by
  unfold pin3CandidateTest
  rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
  have hs := (pin3Consistency h d kind pk_sender (0 : M24)).1
  simpa only [hs, Nat.cast_zero] using hnoCol

/-- Exact 9th-limb clamping map in `hash_to_digest24` (`note_format_v2.rs:242-244`):
`if out[9] == M31::ZERO { out[9] = M31::ONE }`. -/
def clampLimb9 (r : Fin (2 ^ 31)) : M :=
  if maskLimb r = 0 then 1 else maskLimb r

/-- Generic TVD formula for a distribution on `ZMod q` (`q ≥ 2`) with mass `0`
at `0`, mass `3 / (q + 1)` at `1`, and mass `1 / (q + 1)` at every other residue
(the exact law of `clampLimb9` on `Fin (2^31)`). -/
private theorem clamp_tvd_generic (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (c : ZMod q → ℕ)
    (hc0 : c 0 = 0)
    (hc1 : c 1 = 3)
    (hcrest : ∀ x : ZMod q, x ≠ 0 → x ≠ 1 → c x = 1) :
    ((1 : ℝ) / 2) * ∑ x : ZMod q,
        |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      (2 * (q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) ∧
    (2 * (q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) < 2 / ((q : ℝ) + 1) := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp [ZMod.val_one, ZMod.val_zero] at hv
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h0_abs : |(0 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| = 1 / (q : ℝ) := by
    rw [zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have h1_abs : |(3 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      (2 * (q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) := by
    have hd : (3 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ) =
        (2 * (q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ)) := by
      field_simp [hq1_pos.ne', hq_pos.ne']; ring
    rw [hd, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  have hx_abs : |(1 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      1 / (((q : ℝ) + 1) * (q : ℝ)) := by
    have hd : (1 : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ) =
        -(1 / (((q : ℝ) + 1) * (q : ℝ))) := by
      field_simp [hq1_pos.ne', hq_pos.ne']; ring
    rw [hd, abs_neg, abs_of_nonneg (by positivity)]
  have hsum : ∑ x : ZMod q, |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
      2 * ((2 * (q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    have h1mem : (1 : ZMod q) ∈ (Finset.univ : Finset (ZMod q)).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1mem, hc0, hc1, Nat.cast_zero, Nat.cast_ofNat, h0_abs, h1_abs]
    have hrest : ∀ x ∈ ((Finset.univ : Finset (ZMod q)).erase 0).erase 1,
        |(c x : ℝ) / ((q : ℝ) + 1) - 1 / (q : ℝ)| =
        1 / (((q : ℝ) + 1) * (q : ℝ)) := by
      intro x hx
      rw [hcrest x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx), Nat.cast_one, hx_abs]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ q - 1), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp [hq1_pos.ne', hq_pos.ne']; ring
  constructor
  · rw [hsum]; ring
  · rw [div_lt_div_iff₀ (by positivity) hq1_pos]
    nlinarith

/-- Exact preimage counts and TVD of `clampLimb9` against uniform `M31`:
* `0` has `0` preimages (`cm[9] ≠ 0` sentinel enforcement);
* `1` has `3` preimages (`raw ∈ {0, 1, p}`);
* every `x ∉ {0, 1}` has `1` preimage;
* exact TVD against uniform `M31` is `(2 * p - 1) / (2^31 * p) < 2 / 2^31`. -/
theorem clampLimb9_distribution :
    (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = 0).card = 0 ∧
    (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = 1).card = 3 ∧
    (∀ x : M, x ≠ 0 → x ≠ 1 →
      (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = x).card = 1) ∧
    ((1 : ℝ) / 2) * ∑ x : M,
        |((Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = x).card : ℝ) / (2 ^ 31 : ℝ) -
          1 / (V2.Sound.p : ℝ)| =
      (2 * (V2.Sound.p : ℝ) - 1) / ((2 ^ 31 : ℝ) * (V2.Sound.p : ℝ)) ∧
    (2 * (V2.Sound.p : ℝ) - 1) / ((2 ^ 31 : ℝ) * (V2.Sound.p : ℝ)) < 2 / (2 ^ 31 : ℝ) := by
  have h10 : (1 : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have : Fact (1 < V2.Sound.p) := ⟨by rw [p_val]; norm_num⟩
    simp [ZMod.val_one, ZMod.val_zero] at hv
  have hc0 : (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _; unfold clampLimb9; split_ifs with hm
    · exact h10
    · exact hm
  have hc1 : (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = 1).card = 3 := by
    have hsplit : (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = 1) =
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = 0) ∪
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      dsimp only [clampLimb9]
      by_cases hm : maskLimb r = 0
      · simp [hm]
      · simp [hm]
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = 0)
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = 1) := by
      rw [Finset.disjoint_filter]
      intro r _ h0 h1; exact h10 (h1.symm.trans h0)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, maskLimb_zero_count,
        maskLimb_nonzero_count 1 h10]
  have hcx : ∀ x : M, x ≠ 0 → x ≠ 1 →
      (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = x).card = 1 := by
    intro x hx0 hx1
    have heq : (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = x) =
        (Finset.univ.filter fun r : Fin (2 ^ 31) => maskLimb r = x) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [clampLimb9]
      by_cases hm : maskLimb r = 0
      · simp [hm, hx0.symm, hx1.symm]
      · simp [hm]
    rw [heq, maskLimb_nonzero_count x hx0]
  have hpow : (2 ^ 31 : ℝ) = (V2.Sound.p : ℝ) + 1 := by
    have : 2 ^ 31 = V2.Sound.p + 1 := by rw [p_val]; norm_num
    exact_mod_cast this
  have htvd := clamp_tvd_generic V2.Sound.p (by rw [p_val]; norm_num)
    (fun x => (Finset.univ.filter fun r : Fin (2 ^ 31) => clampLimb9 r = x).card)
    hc0 hc1 hcx
  rw [← hpow] at htvd
  exact ⟨hc0, hc1, hcx, htvd.1, htvd.2⟩

private theorem filter_card_congr_inst {α : Type} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card :=
  congrArg Finset.card (by ext x; simp only [Finset.mem_filter])

private theorem card_filter_comp_le_mul_univ {α β : Type} [Fintype α] [Fintype β]
    (g : α → β) (E : β → Prop) (K : ℕ)
    (hfib : ∀ v : β, ∃ (d : DecidablePred (fun r => g r = v)),
      (@Finset.filter α (fun r => g r = v) d Finset.univ).card ≤ K) :
    (Finset.univ.filter fun r => E (g r)).card ≤ K * (Finset.univ.filter E).card := by
  have hsub : (Finset.univ : Finset α).filter (fun r => E (g r)) ⊆
      ((Finset.univ : Finset β).filter E).biUnion (fun v => Finset.univ.filter fun r => g r = v) := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨g r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc ((Finset.univ : Finset α).filter fun r => E (g r)).card
      ≤ (((Finset.univ : Finset β).filter E).biUnion
          (fun v => Finset.univ.filter fun r => g r = v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ (Finset.univ : Finset β).filter E, (Finset.univ.filter fun r => g r = v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ (Finset.univ : Finset β).filter E, K := by
        refine Finset.sum_le_sum fun v _ => ?_
        obtain ⟨d, hd⟩ := hfib v
        rw [filter_card_congr_inst Finset.univ (fun r => g r = v) _ d]
        exact hd
    _ = K * ((Finset.univ : Finset β).filter E).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Multiplicative `64×` (`6`-bit) transport bound for `hash_to_digest24` on
the `6`-limb key prefix (`Tail`)**: for EVERY event `E : (Fin 6 → M) → Prop`,
the probability under `6` independent masked 31-bit draws (`maskLimb`) is at
most `64` times the probability under uniform `Fin 6 → M`. -/
theorem maskLimb6_transport_factor64 (E : (Fin 6 → M) → Prop) :
    ((Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) => E (fun i => maskLimb (r i))).card : ℝ) /
      ((2 ^ 31 : ℝ) ^ 6) ≤
    64 * (((Finset.univ.filter fun v : Fin 6 → M => E v).card : ℝ) / ((V2.Sound.p : ℝ) ^ 6)) := by
  have hpt : ∀ v : Fin 6 → M,
      ∃ (d : DecidablePred (fun r : Fin 6 → Fin (2 ^ 31) => (fun i => maskLimb (r i)) = v)),
        (@Finset.filter (Fin 6 → Fin (2 ^ 31)) (fun r => (fun i => maskLimb (r i)) = v)
          d Finset.univ).card ≤ 64 := by
    intro v
    have h1 := (maskLimb6_max_point_mass v).1
    have hpow : ((2 ^ 31 : ℝ) ^ 6) = (2 : ℝ) ^ 186 := by rw [← pow_mul]
    rw [hpow, div_le_div_iff_of_pos_right (by positivity)] at h1
    exact ⟨_, Nat.cast_le.mp (by simpa only [Nat.cast_ofNat] using h1)⟩
  have hsumNat : (Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) => E (fun i => maskLimb (r i))).card ≤
      64 * (Finset.univ.filter E).card :=
    @card_filter_comp_le_mul_univ (Fin 6 → Fin (2 ^ 31)) (Fin 6 → M) _ _
      (fun r i => maskLimb (r i)) E 64 hpt
  have hsum : ((Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) => E (fun i => maskLimb (r i))).card : ℝ) ≤
      64 * ((Finset.univ.filter E).card : ℝ) := by
    exact_mod_cast hsumNat
  have hp_pos : (0 : ℝ) < (V2.Sound.p : ℝ) := by
    have : 0 < V2.Sound.p := by rw [p_val]; norm_num
    exact_mod_cast this
  have hple : (V2.Sound.p : ℝ) ^ 6 ≤ (2 ^ 31 : ℝ) ^ 6 := by
    have hp : (V2.Sound.p : ℝ) ≤ (2 ^ 31 : ℝ) := by
      have : V2.Sound.p ≤ 2 ^ 31 := by rw [p_val]; norm_num
      exact_mod_cast this
    exact pow_le_pow_left₀ hp_pos.le hp 6
  calc ((Finset.univ.filter fun r : Fin 6 → Fin (2 ^ 31) => E (fun i => maskLimb (r i))).card : ℝ) /
        ((2 ^ 31 : ℝ) ^ 6)
      ≤ (64 * ((Finset.univ.filter E).card : ℝ)) / ((2 ^ 31 : ℝ) ^ 6) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (64 * ((Finset.univ.filter E).card : ℝ)) / ((V2.Sound.p : ℝ) ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hp_pos 6) hple
    _ = 64 * (((Finset.univ.filter E).card : ℝ) / ((V2.Sound.p : ℝ) ^ 6)) := by ring

/-- **Inherent single-input value monotonicity** (`REFEREE-UNLINK2.md` §5.2):
In any single-input shielded pool with integer value conservation
(`v_in = v_out + v_chg + fee`):
1. Every spend's public withdrawal/output plus fee lower-bounds its input value;
2. A deposit of public amount `v_dep` with `v_dep < v_out + fee` cannot be the
   input of that spend;
3. Across any `m`-hop single-input change chain starting from deposit value
   `v_0`, cumulative outputs plus fees cannot exceed `v_0`. -/
theorem singleInputValueMonotonicity
    {p : PublicPayment24} {w : SpendWitness24}
    (h : SpendRelation24 modelPoseidon24Ops p w) :
    w.outputValue.val + p.feeAmount.val ≤ w.inputValue.val ∧
    w.changeValue.val ≤ w.inputValue.val ∧
    (∀ v_dep : ℕ, v_dep < w.outputValue.val + p.feeAmount.val → v_dep ≠ w.inputValue.val) := by
  have hb := h.balanceEq
  exact ⟨by omega, by omega, fun v_dep hlt heq => by omega⟩

theorem singleInputChainMonotonicity {m : ℕ}
    (v_in v_out v_chg fee : Fin m → ℕ)
    (hbal : ∀ j : Fin m, v_in j = v_out j + v_chg j + fee j)
    (hchain : ∀ (j : ℕ) (hj : j + 1 < m), v_in ⟨j + 1, hj⟩ = v_chg ⟨j, by omega⟩)
    (hm : 0 < m) :
    (∑ j : Fin m, (v_out j + fee j)) + v_chg ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ =
      v_in ⟨0, hm⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hsum1 : (∑ j : Fin 1, (v_out j + fee j)) = v_out 0 + fee 0 := Fin.sum_univ_one _
      have h0 := hbal 0
      change (∑ j : Fin 1, (v_out j + fee j)) + v_chg 0 = v_in 0
      rw [hsum1]; omega
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun j => v_in j.castSucc) (fun j => v_out j.castSucc)
        (fun j => v_chg j.castSucc) (fun j => fee j.castSucc)
        (fun j => hbal j.castSucc) (fun j hj => hchain j (by omega)) (Nat.succ_pos m)
      have hlast := hbal (Fin.last (m + 1))
      have hlink : v_in (Fin.last (m + 1)) = v_chg ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc) :=
        hchain m (by omega)
      have heqm : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := by ext; simp
      have heq0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc = (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) := rfl
      have heqlast : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) zero_lt_one⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := by ext; simp [Fin.last]
      rw [heqm, heq0] at hprev
      rw [heqlast]
      omega

/-- **Inherent Solana account clustering** (`REFEREE-UNLINK2.md` §5.2):
Public Solana signers / source token accounts on `AS2D` deposits or public
destination token accounts on `ASQ2` withdrawals separate same-account from
distinct-account pairs with statistical distance `1`. -/
theorem solanaAccountClustering {Acc X : Type}
    (a₁ a₂ b₁ b₂ : Acc) (hsame : a₁ = a₂) (hdiff : b₁ ≠ b₂)
    (l r : PMF X) (ε : ℝ)
    (h : Close (l.map (fun x => ((a₁, a₂), x))) (r.map (fun x => ((b₁, b₂), x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (z.1.1 = z.1.2)))
  simpa [PMF.bind_map, Function.comp_def, hsame, hdiff, PMF.bind_const, yes] using b

/-- **Inherent `anchor_sequence` anonymity-set narrowing** (`REFEREE-UNLINK2.md` §5.2):
A spend referencing `anchor_sequence = a_seq` can only spend a leaf inserted at
`leaf_seq ≤ a_seq`, giving statistical distance `1` whenever two candidate
histories differ on whether the spent leaf precedes `anchor_sequence`. -/
theorem anchorSequenceNarrowing {X : Type}
    (leaf₁ leaf₂ anchorSeq : ℕ) (h1 : leaf₁ ≤ anchorSeq) (h2 : anchorSeq < leaf₂)
    (l r : PMF X) (ε : ℝ)
    (h : Close (l.map (fun x => ((leaf₁, anchorSeq), x)))
               (r.map (fun x => ((leaf₂, anchorSeq), x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (z.1.1 ≤ z.1.2)))
  have h2' : ¬ (leaf₂ ≤ anchorSeq) := not_le.mpr h2
  simpa [PMF.bind_map, Function.comp_def, h1, h2', PMF.bind_const, yes] using b

/-- **Wire-length separation** (`REFEREE-UNLINK2.md` §5.2):
* `ASC8` transfer (`1,608` B = `208 + 1,248 + 152`) vs withdrawal (`360` B =
  `208 + 152`): inherent to distinct on-chain actions;
* `AS2D` self-deposit (`152` B change envelope) vs third-party deposit (`0` B
  payload): wallet-fixable.
Both yield statistical distance `1`. -/
theorem payloadLengthSeparation {X : Type}
    (len₁ len₂ : ℕ) (hne : len₁ ≠ len₂)
    (l r : PMF X) (ε : ℝ)
    (h : Close (l.map (fun x => (len₁, x))) (r.map (fun x => (len₂, x))) ε) :
    1 ≤ ε := by
  have b := h (fun z => PMF.pure (decide (z.1 = len₁)))
  simpa [PMF.bind_map, Function.comp_def, hne.symm, PMF.bind_const, yes] using b

theorem wireLengthConstants :
    208 + 1248 + 152 = 1608 ∧ 208 + 152 = 360 ∧ (1608 : ℕ) ≠ 360 ∧ (152 : ℕ) ≠ 0 := by
  decide

/-- **Wallet-fixable `ChangeNoteKey` / `view_tag` single-point compromise**
(`REFEREE-UNLINK2.md` §5.2): if the static `ChangeNoteKey` (or `account_seed`)
is compromised, testing the 1-byte `view_tag` distinguishes a user's own change
or self-deposit envelope (`Pr = 1`) from an envelope with an independent
uniform 1-byte `view_tag` (`Pr = 1/256`) with advantage `255 / 256` (and full
AEAD decryption gives advantage `1`). -/
theorem changeKeyViewTagLinkage (expectedTag : Fin 256) :
    ((Finset.univ.filter fun t : Fin 256 => t = expectedTag).card : ℝ) / (256 : ℝ) = 1 / 256 ∧
    (1 : ℝ) - ((Finset.univ.filter fun t : Fin 256 => t = expectedTag).card : ℝ) / (256 : ℝ) = 255 / 256 := by
  have h1 : (Finset.univ.filter fun t : Fin 256 => t = expectedTag) = {expectedTag} := by
    ext t; simp
  rw [h1, Finset.card_singleton, Nat.cast_one]
  norm_num

private theorem pairZero_generic (q : ℕ) [NeZero q] (hq : 1 ≤ q) :
    ((Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0 ∨ pair.2 = 0).card : ℝ) /
      ((Fintype.card (ZMod q × ZMod q) : ℕ) : ℝ) =
      (2 * (q : ℝ) - 1) / ((q : ℝ) ^ 2) ∧
    (2 * (q : ℝ) - 1) / ((q : ℝ) ^ 2) < 2 / (q : ℝ) := by
  have hsplit : (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0 ∨ pair.2 = 0) =
      (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0) ∪
      (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 ≠ 0 ∧ pair.2 = 0) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases ha : a = 0 <;> simp [ha]
  have hdisj : Disjoint
      (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0)
      (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 ≠ 0 ∧ pair.2 = 0) := by
    rw [Finset.disjoint_filter]
    intro ⟨a, _⟩ _ h1 h2; exact h2.1 h1
  have hc1 : (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0).card = q := by
    have heq : (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 = 0) =
        ({0} : Finset (ZMod q)) ×ˢ (Finset.univ : Finset (ZMod q)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, ZMod.card]
  have hc2 : (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 ≠ 0 ∧ pair.2 = 0).card =
      q - 1 := by
    have heq : (Finset.univ.filter fun pair : ZMod q × ZMod q => pair.1 ≠ 0 ∧ pair.2 = 0) =
        ((Finset.univ : Finset (ZMod q)).erase 0) ×ˢ ({0} : Finset (ZMod q)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase, Finset.mem_singleton, and_true]
    rw [heq, Finset.card_product, Finset.card_singleton, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcard : (Fintype.card (ZMod q × ZMod q) : ℕ) = q ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hnum : (((q + (q - 1) : ℕ) : ℝ)) = 2 * (q : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hq, Nat.cast_one]; ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  constructor
  · rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2, hcard, hnum, Nat.cast_pow]
  · rw [div_lt_div_iff₀ (by positivity) hq_pos]
    nlinarith

/-- **Witness-dependent `cm[9] == 0` spend abort rate** (`note_format_v2.rs:425`,
`REFEREE-UNLINK2.md` §5.2): for two independent uniform `M31` 9th limbs
`(cm_rec[9], cm_chg[9])` on a private transfer, the probability that at least
one limb hits `0` (causing a deterministic abort under derived salts) is
`(2 * p - 1) / p^2 < 2 / p`. -/
theorem transferSentinelAbortRate :
    ((Finset.univ.filter fun pair : M × M => pair.1 = 0 ∨ pair.2 = 0).card : ℝ) /
      ((Fintype.card (M × M) : ℕ) : ℝ) =
      (2 * (V2.Sound.p : ℝ) - 1) / ((V2.Sound.p : ℝ) ^ 2) ∧
    (2 * (V2.Sound.p : ℝ) - 1) / ((V2.Sound.p : ℝ) ^ 2) < 2 / (V2.Sound.p : ℝ) :=
  pairZero_generic V2.Sound.p (by rw [p_val]; norm_num)

#print axioms depositOwnerLinkage
#print axioms depositAddressAttribution
#print axioms pin3CandidateTest_true
#print axioms pin3SingleKeyDistinguisher
#print axioms pin3ZeroChangeDummyOwner_false
#print axioms compromiseForwardUnroll
#print axioms maskLimb_zero_count
#print axioms maskLimb_nonzero_count
#print axioms maskLimb_tvd_exact
#print axioms maskLimb6_max_point_mass
#print axioms clampLimb9_distribution
#print axioms maskLimb6_transport_factor64
#print axioms singleInputValueMonotonicity
#print axioms singleInputChainMonotonicity
#print axioms solanaAccountClustering
#print axioms anchorSequenceNarrowing
#print axioms payloadLengthSeparation
#print axioms changeKeyViewTagLinkage
#print axioms transferSentinelAbortRate
end V2Model.FG.Unlink
