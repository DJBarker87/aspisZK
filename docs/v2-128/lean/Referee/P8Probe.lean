import P8.Agreement
import P8.Interactive
import P8.ReaderGap
import P8.TreeInputs
import P8.Context
import P8.Publication
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 8 (`docs/v2-128/lean/P8/*.lean` and modified `P5`–`P7` files).

Part 1 (F5 — Poseidon off-cube fix, partial sums, adaptive strategy, interactive bound, ReaderGap):
  - `f5_atPoint_nonzero_nonbool_probe`: verifies `Payment.atPoint` at a non-Boolean point with
    nonzero state opening `a 0 0 = 7`, `a 0 24 = 11` and nonzero block/local selectors, checking
    exact nonlinear S-box combination `11 + (7 - c0 + 2*c4)^5 = 799,527,518 (mod p)` against
    `evaluatePoseidon24Quad` (distinct from the old linear-average value `1,636,471,889`).
  - `f5_partial_sums_and_interactive_probe`: joint instantiation of `Payment.individual`,
    `Payment.booleanTotal`, `Payment.answersAt`, `Payment.partialChain`, `Payment.semanticChain`,
    `Payment.registration`, and `Payment.interactive` over `probeGeometry` and `probeCodes`.
  - `f5_readerGap_obstruction_probe`: concrete witness of `Strict.unchanged` and
    `Strict.incompatible`, confirming that `ReaderGap` exploits `Auxiliary` being unconstrained
    at `.masked` in `Decoded`.

Part 2 (F8 — Master-draw seed derivation without nonce injectivity, row-0 D balance, stopped bound):
  - `f8_master_derivation_and_treeLaw_probe`: instantiates `Derivation.prior`, `Derivation.cached`,
    `Derivation.treeRequest`, `Derivation.treeLaw`, `Derivation.saltInput`, and
    `Derivation.differentDomain` on a length-3 history with no nonce-injectivity assumption for
    `cached`/`treeLaw`.
  - `f8_balance_row0_and_projection_probe`: checks `Concrete.correctionRow` (`1023, 1023, 0`) and
    `trialProjection`.
  - `f8_cachedStopped_and_seedComparison_probe`: instantiates `cachedStopped` and
    `Campaign.seedComparison` on a concrete `Trial.Family` and valid witness.

Part 3 (Campaign Privacy — Offset, Directions, PaymentContext, Allocation, Exact Crossings):
  - `campaign_offset_and_paymentDirections_probe`: instantiates `Concrete.offsetLaw`,
    `Payment.maskResponse`, and `Trial.paymentDirections`.
  - `campaign_paymentContext_and_allocation_probe`: instantiates `Observer.allocation`,
    `Observer.canAllocate`, and `Campaign.paymentContext` on a concrete `Program`, `alloc`,
    and `Wiring`.
  - `campaign_crossings_and_exactFormula_probe`: instantiates `Campaign.fieldSize`,
    `Campaign.ceiling`, `Campaign.remainder`, and `Campaign.crossings`.

Part 4 (F9 — Rank compression, 91-dim maskW projection, unrestricted upper bound, publication):
  - `f9_rank_compression_and_interval_probe`: instantiates `Concrete.extension`,
    `Concrete.spareLower`, `Concrete.jointUpper`, and `Concrete.rankInterval` on a concrete
    `Points` with `p.g 0 = 1, p.g 1 = Y`.
  - `f9_predictWords_and_fromRanks_probe`: instantiates `Trial.predictWords` on an injection
    `Fin 4 ↪ Fin 22` and `Trial.fromRanks`.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P8

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.Referee.Sound

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p8DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p8Node : Line₁ → M := fun _ => 0

private def p8Statement : Payment.Statement where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 0
  change _ := 3
  nextRoot _ := 2
  appendIndex := 0
  frontier _ _ := 0
  after _ _ := 0

/-! ### Part 1: F5 Probes -/

section F5Probes

/-- Nonzero opening setting `z[0] = 7` and `aux[0] = 11` (all other entries 0). -/
private def nonzeroOpening : Payment.Opening := fun b c =>
  if b = 0 ∧ c = baseCol ⟨0, by decide⟩ then (7 : F)
  else if b = 0 ∧ c = baseCol ⟨24, by decide⟩ then (11 : F)
  else 0

/-- Second non-Boolean test point: `x = (1, 0, 0, 0, 0, 0, 0, 0, 1, 2)` (block 32 < 57,
    so `block x = 1`, and local rows 2, 3 get weights `-1`, `2`). -/
private def secondNonBoolPoint : Fin 10 → F := fun i =>
  if i.val = 0 then 1 else if i.val = 8 then 1 else if i.val = 9 then 2 else 0

private theorem block_secondNonBool : Payment.block secondNonBoolPoint = 1 := by
  unfold Payment.block
  rw [Finset.sum_eq_single (⟨32, by decide⟩ : Fin 57)]
  · unfold Payment.blockSelector
    simp only [Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero]
    norm_num [secondNonBoolPoint, Nat.testBit, Nat.shiftRight_eq_div_pow]
  · intro r _ hne
    unfold Payment.blockSelector
    have hex : ∃ k : Fin 6,
        (if r.val.testBit (5 - k.val) then secondNonBoolPoint ⟨k.val, by omega⟩
         else 1 - secondNonBoolPoint ⟨k.val, by omega⟩) = 0 := by
      by_cases h5 : r.val.testBit 5 = false
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp [h5, secondNonBoolPoint]
      · have h5t : r.val.testBit 5 = true := Bool.eq_true_of_not_eq_false h5
        have hex2 : ∃ j : Fin 5, r.val.testBit (4 - j.val) = true := by
          by_contra! h
          apply hne
          apply Fin.ext
          apply Nat.eq_of_testBit_eq
          intro b
          by_cases hb5 : b = 5
          · subst hb5
            rw [h5t]
            decide
          · by_cases hlt : b < 5
            · have := h ⟨4 - b, by omega⟩
              simp only [show 4 - (4 - b) = b by omega] at this
              have h32 : Nat.testBit 32 b = false := by
                interval_cases b <;> decide
              rw [Bool.eq_false_iff.mpr this, h32]
            · have hge : 6 ≤ b := by omega
              have hrlt : r.val < 2 ^ b := lt_of_lt_of_le (show r.val < 2 ^ 6 by omega)
                (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
              have h32lt : 32 < 2 ^ b := lt_of_lt_of_le (by decide : 32 < 2 ^ 6)
                (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
              rw [Nat.testBit_lt_two_pow hrlt, Nat.testBit_lt_two_pow h32lt]
        obtain ⟨j, hj⟩ := hex2
        refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        have hsub : 5 - (j.val + 1) = 4 - j.val := by omega
        rw [hsub, if_pos hj]
        simp [secondNonBoolPoint, show j.val + 1 ≠ 8 by omega, show j.val + 1 ≠ 9 by omega]
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  · simp

/-- Exact nonlinear off-cube agreement probe with nonzero state opening `z[0] = 7, aux[0] = 11`
    at `x = (1,0,0,0,0,0,0,0,1,2)`: `atPoint` lane 6 evaluates `fourRounds` with mixed round
    constants `c = -intRC + 2*intRC(4+·)` inside the fifth power, yielding
    `u = 11 + (7 - c0 + 2*c4)^5 = 799,527,518 (mod p)` in word 0 of the aux residual
    (distinct from the old linear-average value `1,636,471,889`). -/
theorem f5_atPoint_nonzero_nonbool_probe (z : Challenges F) :
    let c : Payment.State := fun i => -Payment.intRC i + 2 * Payment.intRC (4 + i)
    let st0 : Payment.State := Payment.readState nonzeroOpening 0
    let c0 : M := ((Payment.partialConstants[0]?.getD 0 : ℕ) : M)
    let c4 : M := ((Payment.partialConstants[4]?.getD 0 : ℕ) : M)
    let u : M := (11 : M) + ((7 : M) - c0 + 2 * c4) ^ 5
    Payment.atPoint p8Statement z secondNonBoolPoint nonzeroOpening 6 =
      Payment.pack (Payment.fourRounds c st0).2 0 ∧
    (Payment.fourRounds c st0).2 0 = algebraMap M F u ∧
    u.val = 799527518 := by
  intro c st0 c0 c4 u
  have hb : Payment.block secondNonBoolPoint = 1 := block_secondNonBool
  have hlo : Payment.localSelector secondNonBoolPoint 2 = -1 ∧
      Payment.localSelector secondNonBoolPoint 3 = 2 ∧
      Payment.localSelector secondNonBoolPoint 4 = 0 ∧
      Payment.localSelector secondNonBoolPoint 5 = 0 := by
    simp only [Payment.localSelector, Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero]
    norm_num [secondNonBoolPoint, Nat.testBit, Nat.shiftRight_eq_div_pow]
  obtain ⟨h2, h3, h4, h5⟩ := hlo
  have hrc : Payment.quadRC (Payment.localSelector secondNonBoolPoint) = c := by
    funext i
    simp [Payment.quadRC, h2, h3, h4, h5, c]
  refine ⟨?_, ?_, by decide⟩
  · rw [Payment.poseidonAt _ _ _ _ _ (by decide)]
    simp only [Payment.evaluatePoseidon24Quad, if_neg (by decide : ¬ (6 : Fin 33).val < 6),
      hrc, hb, h2, h3, h4, h5, add_zero, one_mul, show (-1 : F) + 2 = 1 by ring]
    rfl
  · change st0 24 - Payment.internalRound (c 0) st0 (st0 0) 0 = _
    have hs0 : st0 0 = 7 := by
      simp [st0, Payment.readState, nonzeroOpening]
    have hs24 : st0 24 = 11 := by
      simp [st0, Payment.readState, nonzeroOpening, baseCol]
    have hrest : ∀ j : Fin 24, j.val ≠ 0 → st0 j.val = 0 := by
      intro j hj
      have hj27 : j.val % 27 = j.val := Nat.mod_eq_of_lt (by omega)
      have hb0 : baseCol ⟨j.val % 27, by omega⟩ ≠ baseCol 0 := by
        intro he
        have := congrArg Fin.val he
        simp [baseCol, hj27] at this
        exact hj (congrArg Fin.val this)
      have hb24 : baseCol ⟨j.val % 27, by omega⟩ ≠ baseCol 24 := by
        intro he
        have := congrArg Fin.val he
        simp [baseCol, hj27] at this
        omega
      change nonzeroOpening 0 (baseCol ⟨j.val % 27, by omega⟩) = 0
      unfold nonzeroOpening
      rw [if_neg (fun h => hb0 h.2), if_neg (fun h => hb24 h.2)]
    have hsum : (∑ j : Fin 24, if j.val = 0 then (7 + c 0) ^ 5 else st0 j.val) =
        (7 + c 0) ^ 5 := by
      rw [Finset.sum_eq_single (0 : Fin 24)]
      · simp
      · intro j _ hj
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        rw [if_neg hne, hrest j hne]
      · simp
    simp only [Payment.internalRound, hs24, hs0, if_true]
    rw [hsum]
    have hring : (11 : F) - ((7 + c 0) ^ 5 - 2 * (7 + c 0) ^ 5) = 11 + (7 + c 0) ^ 5 := by ring
    rw [hring]
    simp only [c, u, Payment.intRC, c0, c4, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_natCast]
    ring

/-- Joint instantiation of `Payment.individual`, `Payment.registration`, and
    `Payment.interactive` over `probeGeometry` and `probeCodes` for a concrete adaptive prover. -/
theorem f5_partial_sums_and_interactive_probe
    (P : Prover probeGeometry Record.excluded) (scan : Scan)
    (bch : BCH25_Theorem_4_6 G) (w : Coins probeGeometry Record.excluded)
    (v : Tuple F) :
    Payment.Individual (Payment.summand p8Statement (data probeGeometry v)
      (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)) ∧
    Tables probeGeometry (Payment.completeAir p8Statement probeGeometry) Record.excluded
      (run probeGeometry Record.excluded P w) w
      (Payment.strategy probeGeometry p8Statement probeCodes P)
      Payment.booleanRows (Payment.links p8Statement) ∧
    (prob (event fun u : Coins probeGeometry Record.excluded =>
      Unexplained probeGeometry (Payment.completeAir p8Statement probeGeometry)
        Record.excluded (run probeGeometry Record.excluded P u) u scan
        Payment.perm (Payment.relation p8Statement probeGeometry)) ≤ R ∧
      R < unit133) :=
  ⟨Payment.individual p8Statement (data probeGeometry v) (w .copy) (w .theta)
      (w .equality) (w .mu) (w .eta),
   Payment.registration probeGeometry p8Statement probeCodes P w,
   Payment.interactive probeGeometry p8Statement probeCodes P scan bch⟩

/-- Concrete instantiation of `Strict.unchanged` and `Strict.incompatible` (`P8/ReaderGap.lean`):
    changing `aux` at `.masked` preserves `Decoded` while making `Tables` impossible whenever
    a listed in-code candidate exists. -/
theorem f5_readerGap_obstruction_probe
    {X : Type} (layout : Layout M F G Bytes)
    (g : Sampler (Game probeGeometry Record.excluded) X)
    (aux : Auxiliary probeGeometry X) (calls : PathData X)
    (l : Log Bytes X) (T : Messages M F G) (w : Coins probeGeometry Record.excluded)
    (hdec : Decoded probeGeometry g (readPrefix probeGeometry layout g Payload.decode aux)
      calls l T w)
    (v : Tuple F) (hv : listed probeGeometry T v) (hc : InCode probeGeometry v) :
    Decoded probeGeometry g
      (readPrefix probeGeometry layout g Payload.decode (Strict.changed probeGeometry aux T))
      calls l T w ∧
    ¬ ∃ bits links, Tables probeGeometry (Payment.completeAir p8Statement probeGeometry)
      Record.excluded T w
      (combine probeGeometry
        (readPrefix probeGeometry layout g Payload.decode (Strict.changed probeGeometry aux T))
        calls) bits links :=
  ⟨Strict.unchanged probeGeometry layout g aux calls l T w hdec,
   Strict.incompatible probeGeometry layout g aux calls T w
     (Payment.completeAir p8Statement probeGeometry) v hv hc⟩

end F5Probes

/-! ### Part 2: F8 Probes -/

section F8Probes

private def p8DerivPub : Forest.Derivation.Public where
  bytes i := (i.val % 251).toUInt8
  fingerprints i := (i.val + 1).toUInt8

private def p8Hist3 : Hybrid.Lazy.History Bytes radix 3 where
  base _ := 0
  prior i := [i.val.toUInt8]

/-- Joint instantiation of master-draw seed derivation without any nonce-injectivity assumption:
    `Derivation.treeLaw`, `Derivation.saltInput`, and `Derivation.differentDomain` on a
    length-3 history (`56 + 80 * (3 + 1) = 376`). -/
theorem f8_master_derivation_and_treeLaw_probe
    (x : Forest.Derivation.Tape) (y : Forest.Derivation.Outputs → RO.Digest)
    (b : Forest.Payload) (t : Forest.Tree) (i : Forest.Leaf) :
    Close (Hybrid.experiment (fun w : Forest.Derivation.Tape =>
      PMF.pure (Forest.Derivation.salts (Forest.Derivation.derive p8DerivPub p8Hist3 w).1)))
      ((uniformOfFintype (Forest.Tree → RO.Digest)).bind PMF.pure)
      ((376 : ℝ) / radix) ∧
    Forest.key (Forest.Derivation.label x y) b (t, .inl i) =
      octets (x (Forest.Derivation.treeIndex t)) ++ le32 i ∧
    (∀ slot k site, Forest.Derivation.request p8DerivPub 0 x slot = some k →
      Forest.key (Forest.Derivation.label x y) b site ≠ k) := by
  refine ⟨?_, Forest.Derivation.saltInput x y b t i,
    fun slot k site hr => Forest.Derivation.differentDomain p8DerivPub 0 x slot k hr _ b site⟩
  have h := Forest.Derivation.treeLaw p8Hist3 p8DerivPub (fun u => PMF.pure u)
  have hnum : (56 + 80 * ((↑(3 : ℕ) : ℝ) + 1)) / (radix : ℝ) = (376 : ℝ) / radix := by norm_num
  rw [hnum] at h
  exact h

/-- Verification of V2's exact balancing rows (`1023` for `H1, H2`, `0` for `D`) and
    `trialProjection`. -/
theorem f8_balance_row0_and_projection_probe :
    Concrete.correctionRow 0 = 1023 ∧
    Concrete.correctionRow 1 = 1023 ∧
    Concrete.correctionRow 2 = 0 ∧
    (∀ i : Trial.Pool, ∀ y : Balanced ((Trial.model p8DecodeF p8Node i).pub),
      (trialProjection p8DecodeF p8Node i).project y.val = y) :=
  ⟨rfl, rfl, rfl, fun i y => (trialProjection p8DecodeF p8Node i).fixes y⟩

private def p8ConstFamily : Trial.Family p8Statement probeGeometry := fun _ _ _ =>
  { batch := 0
    active := 0
    t := 0
    z := ((0, 0), (0, 0))
    theta := 0
    y := 0
    mu := 0 }

/-- Joint instantiation of `Campaign.seedComparison` (stopped observations after cached
    master-seed derivation) on `p8ConstFamily` and `p8Hist3`. -/
theorem f8_cachedStopped_and_seedComparison_probe
    (v : ValidTrace (Payment.relation p8Statement probeGeometry)) :
    let d := Trial.model p8DecodeF p8Node
    let c := Trial.payment p8Statement p8DecodeF p8Node probeGeometry p8ConstFamily
    let air := Payment.relation p8Statement probeGeometry
    let μ := uniformOfFintype Trial.Pool
    let enc : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → PMF Unit :=
      fun _ _ _ _ => PMF.pure ()
    let err : List Reason → Bool → PMF Unit := fun _ _ => PMF.pure ()
    let bad : List Reason → PMF Unit := fun _ => PMF.pure ()
    Close (Hybrid.experiment (fun t : Forest.Derivation.Tape =>
      PrivateDraws.seeded p8DecodeF (publicData d) (trialProjection p8DecodeF p8Node)
        (Honest.data d air c v) enc err bad μ (Honest.guard d)
        (Forest.Derivation.derive p8DerivPub p8Hist3 t).1))
      (retry μ (Honest.guard d) (simulated (publicData d) enc err) 8 [])
      ((56 + 80 * ((3 : ℝ) + 1)) / radix + (samplingCost + 8 * (272 * atom radix orderF))) :=
  Campaign.seedComparison p8Hist3 p8DecodeF p8Node p8Statement probeGeometry p8ConstFamily v
    (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) p8DerivPub

end F8Probes

/-! ### Part 3: Campaign Privacy & Context Probes -/

section CampaignProbes

private def p8BasisPoints : Concrete.Points where
  x := 0
  t := 0
  node := 0
  kappa := 0
  alpha := 0
  beta := 0
  g := fun i =>
    if i.val = 0 then 1
    else if i.val = 1 then AdjoinRoot.root (quadratic F)
    else 0

private theorem p8BasisPair_surj : Function.Surjective (Concrete.basisPair p8BasisPoints) := by
  intro z
  refine ⟨(coord field_tower.1.ne_zero z 0, coord field_tower.1.ne_zero z 1), ?_⟩
  exact Concrete.recover z

/-- Joint instantiation of `Concrete.offsetLaw`, `Payment.maskResponse`, and
    `Trial.paymentDirections`. -/
theorem campaign_offset_and_paymentDirections_probe
    (q : V G 1024) (a : V F 414) (u : Fin 280 → F)
    (v : ValidTrace (Payment.relation p8Statement probeGeometry)) :
    (Concrete.displacement p8BasisPoints q a ∈ LinearMap.range (Concrete.blocks p8BasisPoints).whole ∧
      Concrete.balance (Concrete.displacement p8BasisPoints q a) = 0) ∧
    Payment.coefficients 0 (Payment.maskFunction u) = Honest.positive u ∧
    (∃ L : V M 8250 → Trial.Rest → Module.End F (V F 270),
      ∀ x (i : Trial.Pool), (Trial.model p8DecodeF p8Node i).ready →
        ¬Helpers.singular (uniformOfFintype Trial.Pool) (Trial.helpers p8DecodeF) i →
        Directions (Trial.model p8DecodeF p8Node) (Payment.relation p8Statement probeGeometry)
          (Trial.payment p8Statement p8DecodeF p8Node probeGeometry p8ConstFamily) v i x
          (value p8DecodeF 21 i.2) (L x (Trial.remaining i))) :=
  ⟨Concrete.offsetLaw p8BasisPoints p8BasisPair_surj q a,
   Payment.maskResponse 0 u,
   Trial.paymentDirections p8Statement p8DecodeF p8Node probeGeometry p8ConstFamily v⟩

/-- Joint instantiation of `Observer.allocation`, `Observer.canAllocate`, and
    `Campaign.paymentContext` using an explicit `Program`, `alloc`, and `Wiring`. -/
theorem campaign_paymentContext_and_allocation_probe
    (v : ValidTrace (Payment.relation p8Statement probeGeometry)) :
    let h : Hybrid.Lazy.History Bytes radix 0 := { base := fun _ => 0, prior := Fin.elim0 }
    let pg : Program Bytes radix Hybrid.internal := { input := fun _ _ => none, causal := fun _ _ _ _ => rfl }
    let alloc : Hybrid.Labels Hybrid.internal radix ≃
        Observer.Draw × Hybrid.Labels Observer.remainingSlots radix :=
      Observer.canAllocate.some
    let sess : Unit → Hybrid.Lazy.Session Bytes Unit Unit radix Observer.remainingSlots 0 :=
      fun _ => {
        hide := fun _ => false
        saved := fun _ _ => none
        start := fun _ => ()
        ask := fun _ => []
        update := fun _ _ => ()
        finish := fun _ => PMF.pure ()
        abort := PMF.pure () }
    let pc := Campaign.paymentCircuit p8DecodeF p8Node p8Statement probeGeometry p8ConstFamily v
      (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) sess pg alloc (fun _ => ())
    Fintype.card (Hybrid.Labels Hybrid.internal radix) =
      Fintype.card (Observer.Draw × Hybrid.Labels Observer.remainingSlots radix) ∧
    Campaign.Context Unit 0 (Hybrid.experiment (execute h pc))
      (simulator h (Trial.model p8DecodeF p8Node) (uniformOfFintype Trial.Pool)
        (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ()) sess) := by
  intro h pg alloc sess pc
  refine ⟨Observer.allocation, Campaign.paymentContext h p8DecodeF p8Node p8Statement probeGeometry
    p8ConstFamily v (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) sess pg alloc (fun _ => ())
    (by decide : 0 + 0 ≤ 0 + 1) ?_⟩
  intro b
  exact {
    pin := fun _ => ⟨0, by decide⟩
    field := fun _ _ => 0
    separate := fun _ _ _ _ _ h1 => by cases h1
    protects := fun _ _ _ h1 => by cases h1
    start := fun _ => rfl
    publicEntry := fun _ _ _ h1 => by cases h1
    hidden := fun _ _ _ h1 => by cases h1 }

/-- Exact formula and threshold crossing verification for `Campaign.bound`. -/
theorem campaign_crossings_and_exactFormula_probe :
    orderF = (2 ^ 31 - 1) ^ 5 ∧
    ⌈(radix : ℝ) / orderF⌉₊ = 2535301206359416914826800145153 ∧
    radix % orderF = 381116250383543610507298442165971595567872 ∧
    Campaign.bound 7 (2 ^ 96) 0 0 radix orderF < dy 128 ∧
    dy 128 < Campaign.bound 8 (2 ^ 96) 0 0 radix orderF ∧
    Campaign.bound 61680 0 0 0 radix orderF < dy 128 ∧
    dy 128 < Campaign.bound 61681 0 0 0 radix orderF :=
  ⟨Campaign.fieldSize, Campaign.ceiling, Campaign.remainder,
   Campaign.crossings.1, Campaign.crossings.2.1, Campaign.crossings.2.2.1, Campaign.crossings.2.2.2⟩

end CampaignProbes

/-! ### Part 4: F9 Probes -/

section F9Probes

/-- Joint instantiation of `Concrete.spareLower`, `Concrete.jointUpper`, and
    `Concrete.rankInterval` on `p8BasisPoints`. -/
theorem f9_rank_compression_and_interval_probe :
    Module.finrank F G = 2 ∧
    2 * (Concrete.helperMatrix p8BasisPoints).rank + (Concrete.maskW p8BasisPoints).rank ≤
      Module.finrank F (LinearMap.range (Concrete.blocks p8BasisPoints).spare) ∧
    (Concrete.jointMatrix p8BasisPoints).rank ≤
      2 * (Concrete.unrestricted p8BasisPoints).rank + 92 ∧
    (209 ≤ (Concrete.helperMatrix p8BasisPoints).rank →
      91 ≤ (Concrete.maskW p8BasisPoints).rank →
      (Concrete.unrestricted p8BasisPoints).rank ≤ 209 →
      509 ≤ Module.finrank F (LinearMap.range (Concrete.blocks p8BasisPoints).spare) ∧
      (Concrete.jointMatrix p8BasisPoints).rank ≤ 510 ∧
      (Concrete.blocks p8BasisPoints).Pass) :=
  ⟨Concrete.extension,
   Concrete.spareLower p8BasisPoints p8BasisPair_surj,
   Concrete.jointUpper p8BasisPoints p8BasisPair_surj,
   fun h d u => Concrete.rankInterval p8BasisPoints p8BasisPair_surj h d u⟩

private def p8FourCoords : Fin 4 ↪ Fin 22 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Joint instantiation of `Trial.predictWords` and `Trial.fromRanks`. -/
theorem f9_predictWords_and_fromRanks_probe
    {E : Type}
    (lines : Screen (uniformOfFintype Trial.Pool) M E 21 128520 (1 / (2097152 - 20)))
    (trace : Screen (uniformOfFintype Trial.Pool) M E 65 15870 (Rate.density / V2.Sound.base))
    (helper : Screen (uniformOfFintype Trial.Pool) F E 18 47770 V2.Sound.accepted)
    (mask : Screen (uniformOfFintype Trial.Pool) F E 18 70386 V2.Sound.accepted)
    (hl : Chain lines) (ht : Chain trace) (hh : Chain helper) (hm : Chain mask)
    (cert : ∀ i, (Trial.model p8DecodeF p8Node i).circle ≠ none →
      (Trial.model p8DecodeF p8Node i).scan ≠ none →
      ¬Chain.fails lines i → ¬Chain.fails trace i → ¬Chain.fails helper i →
      ¬Chain.fails mask i → Trial.ranks (Trial.pointsOf p8DecodeF p8Node (Trial.remaining i))) :
    Predict (uniformOfFintype Trial.Pool) (fun i k => value p8DecodeF (p8FourCoords k) i.2)
      (V2.Sound.atom : ℝ) ∧
    9387089 / 10000000 < chance (uniformOfFintype Trial.Pool)
      (fun i => Honest.guard (Trial.model p8DecodeF p8Node) i = .inr (some i)) ∧
    yes (retry (uniformOfFintype Trial.Pool) (Honest.guard (Trial.model p8DecodeF p8Node))
      noPublication 8 []) < 1992 / 10 ^ 13 :=
  let fr := Trial.fromRanks p8DecodeF p8Node lines trace helper mask hl ht hh hm cert
  ⟨Trial.predictWords p8DecodeF p8FourCoords, fr.1, fr.2⟩

end F9Probes

#print axioms f5_atPoint_nonzero_nonbool_probe
#print axioms f5_partial_sums_and_interactive_probe
#print axioms f5_readerGap_obstruction_probe
#print axioms f8_master_derivation_and_treeLaw_probe
#print axioms f8_balance_row0_and_projection_probe
#print axioms f8_cachedStopped_and_seedComparison_probe
#print axioms campaign_offset_and_paymentDirections_probe
#print axioms campaign_paymentContext_and_allocation_probe
#print axioms campaign_crossings_and_exactFormula_probe
#print axioms f9_rank_compression_and_interval_probe
#print axioms f9_predictWords_and_fromRanks_probe

end V2.Referee.P8
