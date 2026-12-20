import P8.Strategy
import P8.Agreement
import P5.Joint
import P7.Air
import P7.Balance
import P7.Campaign
import P7.Contexts
import P7.Rank
import P7.Seeds
import P7.Sites
import P7.Spend
import P7.Tables
import P7.Transfer
import P5.Tree
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 7 (`docs/v2-128/lean/P7/*.lean` and modified `P5/*.lean`).

Part 1 (F5 — Validation, Spend, CompleteAir, Tables, Reserve, Transfer):
  - `f5_validation_accept_and_reject_probe`: concrete valid transfer and withdrawal
    `Payment.Public` records accepted by `validate` and `checkedAir` (`validatedLayout`,
    `withdrawal`, `frontier`), plus three invalid records rejected (`none`).
  - `f5_spend_conservation_and_noWrap_probe`: concrete non-wrapping maximal addition
    (`2^30 - 1 + 2^30 - 1 = 2^31 - 2 < p`), `conservationNat`, `binaryRange`, and
    `Payment.spend` instantiation.
  - `f5_completeAir_endpoint_and_tables_probe`: joint instantiation of `completeAir`,
    `validatedLayout`, `endpoint`, `finalTests`, `directions`, `recordedErrors`, and
    `tables` over `probeGeometry` and `probeCodes`.
  - `f5_air_atPoint_poseidon_agreement` checks the packed residual and the
    first intermediate word at the non-Boolean point with final coordinates 1 and 2.
  - `f5_reserve_response_vs_oracleOffer_probe`: witnesses `Reserve.response = none` on an
    unmatched length-33 squeeze (`responseLaw`) while `Reserve.oracleOffer` supplies
    `(w 0).1`.
  - `f5_strict_paymentBound_probe`: joint instantiation of `Strict.paymentBound`
    over `probeGeometry` and `probeCodes`.

Part 2 (F8 — Extra Sites, Tree Seeds, Balance Correction):
  - `f8_sites_and_tapes_probe`: concrete instantiation of `Forest.seedSiteInj`,
    `Forest.countOther` (`525,144` non-tree, `151,520,064 < 2^28` total), and `tapesLaw`.
  - `f8_seeds_product_law_probe`: concrete instantiation of `Forest.masters`, `treeKeys`,
    `different`, and `Forest.seeds` on distinct nonces.
  - `f8_seeds_duplicate_nonce_diagnostic`: witnesses collision of `firstKey` and `secondKey`
    when two attempts share a nonce, showing `Function.Injective a.nonce` is load-bearing.
  - `f8_balance_correction_probe`: concrete instantiation of `lastInactive`, `available`,
    `unitColumn`, `adjusted`, `selectedUnchanged`, and `balancedLaw`.

Part 3 (F9 — Points, RankScreen, Pencils):
  - `f9_points_and_rankScreen_joint_probe`: concrete instantiation of `Trial.helpers`,
    `Trial.eta`, `Trial.etaHidden`, `Trial.helperPair`, `Honest.budgets`, and
    `Honest.rankScreen` on a non-degenerate `2 × 2` polynomial matrix `[[X_0, 1], [0, X_1]]`
    over `M` with `Predict` at `a = 1 / p`.
  - `f9_pencils_and_right_probe`: joint instantiation of `Trial.right`.

Part 4 (Campaign Privacy — Adaptive Hybrid, Contexts, Exact Reads):
  - `campaign_adaptive_hybrid_joint_probe`: concrete non-degenerate adaptive `Plan`
    (`menu` of 2 items, state-dependent `choose`, distinct transitions) instantiating
    `Campaign.hybrid` and `Campaign.campaign`.
  - `campaign_contexts_one_and_many_probe`: joint instantiation of `Campaign.one` and
    `Campaign.many` from `Context.proof`.
  - `campaign_reads_exact_probe`: exact arithmetic verification of `Campaign.reads` at
    `n = 1` (`2^96`), `n = 8` (`2^96 + 7 * 2^28`), and `n = 0` (Nat truncated subtraction).
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P7

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.Referee.Sound

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p7DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p7Addr (b : Fin 256) : Payment.Address := fun _ => b

private theorem p7Addr_one_ne_zero : p7Addr 1 ≠ 0 := by
  intro h
  have := congrFun h 0
  change (1 : Fin 256) = 0 at this
  exact absurd this (by decide)

/-! ### Part 1: F5 Probes -/

section F5Probes

private def validWithdrawalPublic : Payment.Public where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 0
  change _ := 4
  nextRoot _ := 5
  appendIndex := 0
  frontier j := emptyAt j
  after j := if j = 0 then (fun _ => 7) else emptyAt j
  pool := p7Addr 1
  domain := p7Addr 1
  payout := p7Addr 1
  destination := p7Addr 1
  livePool := p7Addr 1
  liveDomain := p7Addr 1
  sequenceNumber := 0
  next := 1
  current := emptyAt 20

private def validTransferZeroFeePublic : Payment.Public where
  transfer := true
  asset := 1
  fee := 0
  amount := 0
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 3
  change _ := 4
  nextRoot _ := 5
  appendIndex := 0
  frontier j := emptyAt j
  after j := if j = 0 then (fun _ => 9) else emptyAt j
  pool := p7Addr 1
  domain := p7Addr 1
  payout := 0
  destination := 0
  livePool := p7Addr 1
  liveDomain := p7Addr 1
  sequenceNumber := 0
  next := 1
  current := emptyAt 20

private theorem validWithdrawal_ok :
    validPublic validWithdrawalPublic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨p7Addr_one_ne_zero, p7Addr_one_ne_zero, by decide, ?_, ?_⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h p7Addr_one_ne_zero
    · intro _; exact ⟨by decide, by decide, p7Addr_one_ne_zero⟩
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hc : carry validWithdrawalPublic.toStatement = 0 := by
      unfold carry validWithdrawalPublic; decide
    rw [hc] at hne ⊢
    simp [validWithdrawalPublic, hne]
  · refine ⟨by decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hne : j ≠ 0 := by
      intro hz; subst hz; exact absurd hbit (by decide)
    simp [validWithdrawalPublic, hne]

private theorem validTransfer_ok :
    validPublic validTransferZeroFeePublic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨p7Addr_one_ne_zero, p7Addr_one_ne_zero, by decide, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro h; exact absurd h (by decide)
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hc : carry validTransferZeroFeePublic.toStatement = 0 := by
      unfold carry validTransferZeroFeePublic; decide
    rw [hc] at hne ⊢
    simp [validTransferZeroFeePublic, hne]
  · refine ⟨by decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hne : j ≠ 0 := by
      intro hz; subst hz; exact absurd hbit (by decide)
    simp [validTransferZeroFeePublic, hne]

theorem f5_validation_accept_and_reject_probe :
    let badZeroAmount := { validWithdrawalPublic with amount := 0 }
    let badZeroFeePayout := { validTransferZeroFeePublic with payout := p7Addr 1 }
    let badOverflowIdx := { validWithdrawalPublic with appendIndex := 2 ^ 20, sequenceNumber := 2 ^ 20, next := 2 ^ 20 + 1 }
    validate validWithdrawalPublic = some validWithdrawalPublic.toStatement ∧
    validate validTransferZeroFeePublic = some validTransferZeroFeePublic.toStatement ∧
    RowLayout probeGeometry (completeAir validWithdrawalPublic.toStatement probeGeometry)
      Payment.perm (Payment.relation validWithdrawalPublic.toStatement probeGeometry) ∧
    validate badZeroAmount = none ∧
    validate badZeroFeePayout = none ∧
    validate badOverflowIdx = none := by
  intro badZeroAmount badZeroFeePayout badOverflowIdx
  have hw : validate validWithdrawalPublic = some validWithdrawalPublic.toStatement :=
    (validated _ _).mpr ⟨validWithdrawal_ok, rfl⟩
  have ht : validate validTransferZeroFeePublic = some validTransferZeroFeePublic.toStatement :=
    (validated _ _).mpr ⟨validTransfer_ok, rfl⟩
  have hchk : checkedAir probeGeometry validWithdrawalPublic =
      some (completeAir validWithdrawalPublic.toStatement probeGeometry) := by
    unfold checkedAir; rw [hw]; rfl
  refine ⟨hw, ht, (validatedLayout probeGeometry validWithdrawalPublic _ hchk).2, ?_, ?_, ?_⟩
  · unfold validate
    rw [if_neg]
    rintro ⟨hp, _⟩
    exact absurd (hp.2.2.2.2 rfl).1 (by decide)
  · unfold validate
    rw [if_neg]
    rintro ⟨hp, _⟩
    exact p7Addr_one_ne_zero (hp.2.2.2.1.mp rfl)
  · unfold validate
    rw [if_neg]
    rintro ⟨_, htr, _⟩
    exact absurd htr.2.2.2.1 (by decide)

theorem f5_spend_conservation_and_noWrap_probe
    (a : Witness M)
    (hv : Valid (Payment.relation validWithdrawalPublic.toStatement probeGeometry) a) :
    let mMax : M := ((2 ^ 30 - 1 : ℕ) : M)
    let mSum : M := mMax + mMax
    mSum.val = mMax.val + mMax.val ∧
    mSum.val = 2 ^ 31 - 2 ∧
    (∃ input paid change : M, input.val < 2 ^ 30 ∧ paid.val < 2 ^ 30 ∧ change.val < 2 ^ 30 ∧
      paid = validWithdrawalPublic.amount ∧ 0 < paid.val ∧
      input.val = paid.val + change.val + validWithdrawalPublic.fee.val) := by
  intro mMax mSum
  have hlt : mMax.val < 2 ^ 30 := by
    unfold mMax
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold p; omega)]
    omega
  have heq : algebraMap M F mSum - algebraMap M F mMax - algebraMap M F mMax = 0 := by
    unfold mSum; rw [map_add]; ring
  have hnw := Payment.noWrap hlt hlt heq
  have hval : mMax.val = 2 ^ 30 - 1 := by
    unfold mMax; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold p; omega)]
  have hw : validate validWithdrawalPublic = some validWithdrawalPublic.toStatement :=
    (validated _ _).mpr ⟨validWithdrawal_ok, rfl⟩
  obtain ⟨input, paid, change, hi, hp, hc, _, _, _, hwd, hcons⟩ :=
    Payment.spend probeGeometry a validWithdrawalPublic hw hv
  obtain ⟨hpaid, hpos⟩ := hwd rfl
  exact ⟨hnw, by omega, ⟨input, paid, change, hi, hp, hc, hpaid, hpos, hcons⟩⟩

theorem f5_completeAir_endpoint_and_tables_probe
    (P : Prover probeGeometry Record.excluded) (w : Coins probeGeometry Record.excluded) :
    let T := run probeGeometry Record.excluded P w
    let s := validWithdrawalPublic.toStatement
    let A := completeAir s probeGeometry
    (∀ v, InCode probeGeometry v → EndpointLaw probeGeometry A Record.excluded w v) ∧
    Tables probeGeometry A Record.excluded T w
      (Payment.strategy probeGeometry s probeCodes P) Payment.booleanRows (Payment.links s) := by
  intro T s A
  exact ⟨fun _ hv => Payment.endpoint s probeGeometry w hv,
         Payment.registration probeGeometry s probeCodes P w⟩

theorem f5_reserve_response_vs_oracleOffer_probe
    (d : Noise p7DecodeF 1) (w : Exchange.Group p7DecodeF 1) :
    let u : User := fun _ _ => List.replicate 33 (1 : UInt8)
    Exchange.response p7DecodeF u d w 0 = none ∧
    Exchange.exposed p7DecodeF u d w 0 = (w 0).1 := by
  intro u
  have hno : proposed p7DecodeF u 0 (past 0 (exposed p7DecodeF u d w)) = none := rfl
  have honce : Exchange.once (proposed p7DecodeF u) 0 (past 0 (exposed p7DecodeF u d w)) = none := by
    unfold Exchange.once
    rw [if_neg (by rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j.val hj), hno]
  refine ⟨?_, ?_⟩
  · unfold Exchange.response; rw [honce]; rfl
  · have hr := oracleOffer p7DecodeF u d w 0
    simpa [honce] using hr

private def p7Bits21 (n : ℕ) : List Bool :=
  (List.range 21).map fun k => decide ((n / 2 ^ k) % 2 = 1)

private def p7Layout : Layout M F G Bytes where
  path i := p7Bits21 (i.1.val * 4 + i.2.val)
  foldedPath i := p7Bits21 i.val
  height _ := by simp [p7Bits21]
  foldedHeight _ := by simp [p7Bits21]
  distinct _ _ h := by
    have hlt : ∀ a : Line₁, a.1.val * 4 + a.2.val < 2 ^ 21 := fun a => by omega
    have heq : ∀ a b : ℕ, a < 2 ^ 21 → b < 2 ^ 21 → p7Bits21 a = p7Bits21 b → a = b := by
      intro a b ha hb hab
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 21
      · have hk' := congrArg (fun l => l[k]?) hab
        simp only [p7Bits21, List.getElem?_map, List.getElem?_range hk, Option.map_some,
          Option.some.injEq] at hk'
        simpa only [Nat.testBit_eq_decide_div_mod_eq] using hk'
      · have h1 : a / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2 : b / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]
    have hnum := heq _ _ (hlt _) (hlt _) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  foldedDistinct a b h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 21
    · have hk' := congrArg (fun l => l[k]?) h
      simp only [p7Bits21, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.some.injEq] at hk'
      simpa only [Nat.testBit_eq_decide_div_mod_eq] using hk'
    · have h1 : a.val / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : a.val < 2 ^ 21) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : b.val / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : b.val < 2 ^ 21) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]
  zero := []
  c1 _ _ := (fun _ => 0, 0)
  c2 _ _ _ := 0
  fold _ _ := 0

theorem f5_strict_paymentBound_probe
    (u : User) (order : Scan)
    (pack : Packing (v2 p7DecodeF) (Game probeGeometry Record.excluded))
    (rest : Auxiliary probeGeometry (Raw (v2 p7DecodeF)))
    (bch : BCH25_Theorem_4_6 G)
    (hreg : ∀ (z : Exchange.Trace) (log : Log Bytes (Raw (v2 p7DecodeF)))
      (w : Lift p7DecodeF u 0 z log) (r : Strict.Claim probeGeometry 0)
      (data : PathData (Raw (v2 p7DecodeF))),
      let g := grouped (v2 p7DecodeF) (Game probeGeometry Record.excluded) pack
      let rd := readPrefix probeGeometry p7Layout g Payload.decode rest
      let f := Strict.submission probeGeometry r w validWithdrawalPublic.toStatement
      Strict.submittedBytes p7DecodeF probeGeometry pack (fun _ => none) validWithdrawalPublic z r →
      Paths probeGeometry Record.excluded f.w p7Layout f.roots f.leaves log →
      Clean (fun _ _ _ => False) log →
      Decoded probeGeometry g rd data log (completed probeGeometry p7Layout f) f.w →
      ∃ bits perm, Tables probeGeometry f.A Record.excluded (completed probeGeometry p7Layout f) f.w
        (combine probeGeometry rd data) bits perm) :
    prob (event fun y => Strict.failed p7DecodeF probeGeometry pack p7Layout
      order (fun _ => none) validWithdrawalPublic 0 (byteRun u 0 [] y)) ≤
      (0 : ℚ) * (RO.factor * readLimit) + J 0 ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R :=
  Strict.paymentBound probeGeometry p7Layout order (fun _ => none) validWithdrawalPublic
    u p7DecodeF pack rest probeCodes bch 0 hreg

end F5Probes

/-! ### Part 2: F8 Probes -/

section F8Probes

theorem f8_sites_and_tapes_probe :
    Function.Injective Forest.seedSite ∧
    Fintype.card Forest.NonTree = 525144 ∧
    Fintype.card Forest.All = 151520064 ∧
    Fintype.card Forest.All < 2 ^ 28 ∧
    ((uniformOfFintype (Forest.Expanders → RO.Digest)).bind (fun h =>
        PMF.pure (Forest.tapes h).1) =
     (uniformOfFintype (Fin 21345 → PrivateDraws.Pair)).bind fun x =>
     (uniformOfFintype (Fin 8250 → PrivateDraws.Pair)).bind fun _ =>
     (uniformOfFintype (Fin 3072 → PrivateDraws.Pair)).bind fun _ => PMF.pure x) :=
  ⟨Forest.seedSiteInj, Forest.countOther.1, Forest.countOther.2.1, Forest.countOther.2.2,
   Forest.tapesLaw (fun x _ _ => PMF.pure x)⟩

private def p7DistinctInputs : Forest.Inputs where
  binding i := ⟨i.val + 100, by unfold radix; omega⟩
  nonce i := ⟨i.val + 1, by unfold radix; omega⟩
  secret i := ⟨i.val + 200, by unfold radix; omega⟩
  statement := ⟨42, by unfold radix; omega⟩
  fingerprints _ := 7

private def p7DuplicateNonceInputs : Forest.Inputs :=
  { p7DistinctInputs with
    binding _ := ⟨100, by unfold radix; omega⟩
    nonce _ := ⟨1, by unfold radix; omega⟩
    secret _ := ⟨200, by unfold radix; omega⟩ }

theorem f8_seeds_product_law_probe :
    Function.Injective (Forest.firstKey p7DistinctInputs) ∧
    (∀ x, Function.Injective (Forest.secondKey p7DistinctInputs x)) ∧
    (∀ x j, Forest.secondKey p7DistinctInputs x j ∉ Set.range (Forest.firstKey p7DistinctInputs)) ∧
    Forest.ProductLaw (Forest.firstKey p7DistinctInputs) (Forest.secondKey p7DistinctInputs)
      (fun x y => PMF.pure (x 0, y (0, 0))) := by
  have hinj : Function.Injective p7DistinctInputs.nonce := by
    intro i j h
    have hv := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at hv
    exact Fin.ext (by omega)
  exact ⟨Forest.masters p7DistinctInputs hinj,
         Forest.treeKeys p7DistinctInputs hinj,
         Forest.different p7DistinctInputs,
         Forest.seeds p7DistinctInputs hinj (fun x y => PMF.pure (x 0, y (0, 0)))⟩

/-- Diagnostic: when two attempts share a nonce (with equal binding and secret), both
    `firstKey` and `secondKey` collide across attempts, demonstrating that `Function.Injective a.nonce`
    is load-bearing in `Forest.seeds`. -/
theorem f8_seeds_duplicate_nonce_diagnostic (x : Fin 8 → RO.Digest) (hx : x 0 = x 1) :
    ¬ Function.Injective (Forest.firstKey p7DuplicateNonceInputs) ∧
    ¬ Function.Injective (Forest.secondKey p7DuplicateNonceInputs x) := by
  constructor
  · intro hinj
    have h01 : Forest.firstKey p7DuplicateNonceInputs 0 = Forest.firstKey p7DuplicateNonceInputs 1 :=
      Subtype.ext rfl
    exact absurd (hinj h01) (by decide)
  · intro hinj
    have h01 : Forest.secondKey p7DuplicateNonceInputs x (0, 0) =
        Forest.secondKey p7DuplicateNonceInputs x (1, 0) := by
      apply Subtype.ext
      change Forest.seed p7DuplicateNonceInputs (x 0) (0, 0) =
        Forest.seed p7DuplicateNonceInputs (x 1) (1, 0)
      rw [hx]
      rfl
    have heq := hinj h01
    exact absurd (congrArg Prod.fst heq) (by decide)

private def p7Points : Points where
  x _ := 1
  t _ := 1
  node _ := 1
  kappa := 1
  alpha := 1
  beta := 1
  g _ := 1

theorem f8_balance_correction_probe (x : V F 2378 × V F 280) (y : V F 3) :
    Concrete.inactive 1023 = true ∧
    (∀ i : Fin 3, Concrete.balance ((Concrete.blocks p7Points).spare (Pi.single (lastSlot i) 1)) =
      Pi.single i 1) ∧
    Concrete.balance ((Concrete.blocks p7Points).random (Concrete.adjust y)) = y ∧
    (Concrete.corrected p7Points x).val.2 = x.2 ∧
    (uniformOfFintype (V F 3072)).map ((Concrete.corrected p7Points).comp PrivateDraws.take) =
      uniformOfFintype ((Concrete.blocks p7Points).balanced Concrete.balance) :=
  ⟨lastInactive, unitColumn p7Points, adjusted p7Points y, selectedUnchanged p7Points x,
   balancedLaw p7Points⟩

end F8Probes

/-! ### Part 3: F9 Probes -/

section F9Probes

private def p7Node : Line₁ → M := fun _ => 1

private theorem p7Chance_eq_card (S : M × M → Prop)
    (hcard : ({u : M × M | S u} : Finset (M × M)).card = Fintype.card M) :
    chance (uniformOfFintype (M × M)) S ≤ 1 / (Fintype.card M : ℝ) := by
  unfold chance avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_prod, Nat.cast_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  have hpos : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine le_of_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp [hpos]

private theorem p7Predict_pair :
    Honest.Predict (uniformOfFintype (M × M))
      (fun (a : M × M) (j : Fin 2) => if j.val = 0 then a.1 else a.2)
      (1 / (Fintype.card M : ℝ)) := by
  intro j g hg
  match j with
  | ⟨0, _⟩ =>
    have hconst : ∀ u v : M × M, u.2 = v.2 → g u = g v := fun u v h =>
      hg u v (fun i hi => by
        match i with
        | ⟨0, _⟩ => exact (lt_irrefl _ hi).elim
        | ⟨1, _⟩ => exact h)
    let f : M → M := fun y => g (0, y)
    have hgf : ∀ u : M × M, g u = f u.2 := fun u => hconst u (0, u.2) rfl
    apply p7Chance_eq_card
    trans (Finset.univ.image (fun y : M => (f y, y))).card
    · apply congrArg Finset.card
      ext ⟨x, y⟩; simp [hgf, eq_comm]
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_univ]
  | ⟨1, _⟩ =>
    have hconst : ∀ u v : M × M, g u = g v := fun u v =>
      hg u v (fun i hi => by
        match i with
        | ⟨0, _⟩ => exact absurd hi (by intro h; change (1 : ℕ) < 0 at h; omega)
        | ⟨1, _⟩ => exact (lt_irrefl _ hi).elim)
    let c : M := g (0, 0)
    have hgf : ∀ u : M × M, g u = c := fun u => hconst u (0, 0)
    apply p7Chance_eq_card
    trans (Finset.univ.image (fun x : M => (x, c))).card
    · apply congrArg Finset.card
      ext ⟨x, y⟩; simp [hgf, eq_comm]
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ]

theorem f9_points_and_rankScreen_joint_probe :
    let P : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) M) :=
      ![![MvPolynomial.X 0, 1], ![0, MvPolynomial.X 1]]
    (∃ s : Screen (uniformOfFintype (M × M)) M ((M × M) → Prop) 2 2 (1 / (Fintype.card M : ℝ)),
      Nonempty (Honest.Chain s) ∧
      ∀ a, ¬Honest.Chain.fails s a →
        (P.map (MvPolynomial.eval (fun j : Fin 2 => if j.val = 0 then a.1 else a.2))).rank = 2) ∧
    (∀ a b : Trial.Pool, Trial.remaining a = Trial.remaining b →
      Trial.model p7DecodeF p7Node a = Trial.model p7DecodeF p7Node b) ∧
    (∀ g : Trial.Rest → F,
      chance (uniformOfFintype Trial.Pool) (fun i => g (Trial.remaining i) = value p7DecodeF 21 i.2) ≤
        ZK.atom radix orderF) ∧
    (let w := 10 + 55 + 10 + 27 + 3 * 1024
     let v := 3 * 1024 + 55 + 7 + 6
     5 * w = 15870 ∧ w + 64 * 6 + 84 * 3 + 14 * v = 47770 ∧
     w + 128 * 6 + 168 * 3 + 21 * v = 70386 ∧ (4 + 8 + 12) * 21 * 255 = 128520) := by
  intro P
  let degRow : Fin 2 → ℕ := fun _ => 1
  have hentries : ∀ i j : Fin 2, (P i j).totalDegree ≤ degRow i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P, degRow]
  have hdet : (P.map (MvPolynomial.eval (fun _ : Fin 2 => (1 : M)))).det ≠ 0 := by
    simp [P, Matrix.det_fin_two]
  have hscr := Honest.rankScreen p7Predict_pair P degRow hentries (by decide : ∑ i : Fin 2, degRow i ≤ 2)
    (fun _ => 1) hdet
  refine ⟨by simpa [Fintype.card_fin] using hscr,
          Trial.etaHidden p7DecodeF p7Node,
          Trial.eta p7DecodeF,
          Honest.budgets⟩

theorem f9_pencils_and_right_probe
    (r : Trial.Rest) (hpass : (Concrete.blocks (Trial.pointsOf p7DecodeF p7Node r)).Pass) :
    let O := Concrete.blocks (Trial.pointsOf p7DecodeF p7Node r)
    ∃ D : V F 270 →ₗ[F] O.balanced Concrete.balance,
      (∀ u, O.openings Concrete.balance (D u) = 0) ∧
      (maskPart O Concrete.balance).comp D = LinearMap.id :=
  Trial.right p7DecodeF p7Node r hpass

end F9Probes

/-! ### Part 4: Campaign Privacy Probes -/

section CampaignProbes

private def p7AdaptivePlan : Campaign.Plan Bool Bool Bool where
  menu := [false, true]
  choose _ s := if s then ⟨1, by decide⟩ else ⟨0, by decide⟩
  real item s := PMF.pure (xor item s)
  sim item s := PMF.pure (xor item s)
  finish s := PMF.pure s

theorem campaign_adaptive_hybrid_joint_probe :
    Close (Campaign.run p7AdaptivePlan p7AdaptivePlan.real 8 0 false)
      (Campaign.run p7AdaptivePlan p7AdaptivePlan.sim 8 0 false)
      (8 * (0 : ℝ)) ∧
    Close ((PMF.uniformOfFintype Bool).bind (Campaign.run p7AdaptivePlan p7AdaptivePlan.real 8 0))
      ((PMF.uniformOfFintype Bool).bind (Campaign.run p7AdaptivePlan p7AdaptivePlan.sim 8 0))
      (Campaign.bound 8 (2 ^ 96) 0 0 radix orderF) := by
  have hsingle0 : ∀ j l, 0 ≤ j → j + l + 1 = 0 + 8 → ∀ x,
      Close ((Campaign.step p7AdaptivePlan p7AdaptivePlan.real j x).bind
          (Campaign.run p7AdaptivePlan p7AdaptivePlan.real l (j + 1)))
        ((Campaign.step p7AdaptivePlan p7AdaptivePlan.sim j x).bind
          (Campaign.run p7AdaptivePlan p7AdaptivePlan.real l (j + 1))) 0 :=
    fun _ _ _ _ _ => Close.same _
  have hsingleC : ∀ j l, j + l + 1 = 8 → ∀ x,
      Close ((Campaign.step p7AdaptivePlan p7AdaptivePlan.real j x).bind
          (Campaign.run p7AdaptivePlan p7AdaptivePlan.real l (j + 1)))
        ((Campaign.step p7AdaptivePlan p7AdaptivePlan.sim j x).bind
          (Campaign.run p7AdaptivePlan p7AdaptivePlan.real l (j + 1)))
        (min 1 (ZK.charge (Campaign.reads 8 (2 ^ 96) 0 0) radix orderF)) := by
    intro _ _ _ _
    refine (Close.same _).mono (le_min zero_le_one ?_)
    unfold ZK.charge oracle tail ZK.atom cap
    positivity
  exact ⟨Campaign.hybrid p7AdaptivePlan 8 0 0 hsingle0 false,
         Campaign.campaign p7AdaptivePlan 8 (2 ^ 96) 0 0 radix orderF
           (PMF.uniformOfFintype Bool) hsingleC⟩

theorem campaign_contexts_one_and_many_probe
    {View S I : Type} [Fintype S] (d : Campaign.Plan S I View)
    (n q k p : ℕ) (start : PMF S)
    (ctx : ∀ j l, j + l + 1 = n → ∀ x, Campaign.Context View (Campaign.reads n q k p)
      ((Campaign.step d d.real j x).bind (Campaign.run d d.real l (j + 1)))
      ((Campaign.step d d.sim j x).bind (Campaign.run d d.real l (j + 1)))) :
    Close (start.bind (Campaign.run d d.real n 0)) (start.bind (Campaign.run d d.sim n 0))
      (Campaign.bound n q k p radix orderF) :=
  Campaign.many d n q k p start ctx

theorem campaign_reads_exact_probe (q k p : ℕ) :
    Campaign.reads 1 (2 ^ 96) 0 0 = 2 ^ 96 ∧
    Campaign.reads 8 (2 ^ 96) 0 0 = 2 ^ 96 + 7 * 2 ^ 28 ∧
    Campaign.reads 0 q k p = q + 1369 * k + 2 ^ 28 * p ∧
    Campaign.bound 0 q k p radix orderF = 0 := by
  refine ⟨by decide, by decide, by simp [Campaign.reads], ?_⟩
  simp [Campaign.bound]

end CampaignProbes

#print axioms f5_validation_accept_and_reject_probe
#print axioms f5_spend_conservation_and_noWrap_probe
#print axioms f5_completeAir_endpoint_and_tables_probe
#print axioms Payment.f5_air_atPoint_poseidon_agreement
#print axioms f5_reserve_response_vs_oracleOffer_probe
#print axioms f5_strict_paymentBound_probe
#print axioms f8_sites_and_tapes_probe
#print axioms f8_seeds_product_law_probe
#print axioms f8_seeds_duplicate_nonce_diagnostic
#print axioms f8_balance_correction_probe
#print axioms f9_points_and_rankScreen_joint_probe
#print axioms f9_pencils_and_right_probe
#print axioms campaign_adaptive_hybrid_joint_probe
#print axioms campaign_contexts_one_and_many_probe
#print axioms campaign_reads_exact_probe

end V2.Referee.P7
