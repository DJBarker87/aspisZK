import AspisHonestOpeningW10
import AspisHonestCommittedWords
import AspisHonestOpeningConstruction

/-! W12 Goal 1: correspondence between the opening rows and mixed-field committed words
of the pinned Rust prover (`prove_from_semantics` in `crates/aspis-r1-cost-probe/src/prover.rs`
and `encode_lane` in `host_commitment.rs` at `ca8ecf2f3c4`) and the `ho` / `hw` premises
of `OpeningW10.match_of_rows`.

Scope boundary (stated plainly):
- `crates/aspis-r1-cost-probe` has no Charon/Aeneas extraction in this build closure.
  The definitions below are direct Lean transcriptions of the pinned Rust loops
  (`powers`, `opening_row`/`opening_batch`, `opening_inactive`, `Weights::materialize_at`,
  `round`, `fold`/`fold_group`, `eval_message`, and `encode_lane`'s mixed M31/QM31 split).
- `rustC1Word`/`rustC2Word` use `exactInitialEncoder` on each lane; the refinement of
  `EncodingDomain::encode` to `exactInitialEncoder` and byte serialization of `publish_compact`
  remain separate source-level obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.OpeningRustW12
open FS FS2 FS2.Duplex AspisV8R19.SourceDuplexStep AspisWideTower AspisR1
open AspisV8R15.ExactTowerBase AspisV8R19.DuplexFrames
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open HonestTranscriptW5 HonestSemanticReadW5 HonestOpeningReadW5 ComposeW8
open HonestOpeningClaims HonestOpeningFolds OpeningW10
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### Generic polymorphic cores (compiled over abstract `Field K`, never unfolding `WideExact`) -/

section GenericCore
variable {K : Type} [Field K]

theorem fin_foldl_add {n : Nat} (f : Fin n → K) (init : K) :
    Fin.foldl n (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc, add_assoc]

def rustPowers (N : Nat) (x : K) (i : Fin N) : K := x ^ i.val

def rustOpeningRow (m : Fin 29 → Fin 1024 → K) (gp : Fin 29 → K) (row : Fin 1024) : K :=
  Fin.foldl 29 (fun acc lane => acc + gp lane * m lane row) 0

def rustOpeningBatch (m : Fin 29 → Fin 1024 → K) (gamma : K) : Fin 1024 → K :=
  fun row => rustOpeningRow m (rustPowers 29 gamma) row

theorem rustOpeningBatch_generic (m : Fin 29 → Fin 1024 → K) (gamma : K) :
    rustOpeningBatch m gamma = JointFunctionalBinding.batch gamma m := by
  funext row
  unfold rustOpeningBatch rustOpeningRow rustPowers JointFunctionalBinding.batch
  rw [fin_foldl_add, zero_add, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro lane _
  rfl

def rustOpeningInactive {n : Nat} (q : Fin n → K) (r0 : Fin n → K) : K :=
  Fin.foldl n (fun acc row => acc + q row * r0 row) 0

theorem rustOpeningInactive_generic {n : Nat} (q r0 : Fin n → K) :
    rustOpeningInactive q r0 = RawFunctionalWeights.rowMap (RingHom.id K) r0 q := by
  unfold rustOpeningInactive
  rw [fin_foldl_add, zero_add]
  rfl

def rustMaterializeAt {n : Nat} (r : Fin 7 → Fin n → K) (kp : Fin 7 → K) (j : Fin n) : K :=
  Fin.foldl 7 (fun acc kind => acc + kp kind * r kind j) 0

def rustMaterialize {n : Nat} (r : Fin 7 → Fin n → K) (kappa : K) : Fin n → K :=
  fun j => rustMaterializeAt r (rustPowers 7 kappa) j

theorem rustMaterialize_generic {n : Nat} (r : Fin 7 → Fin n → K) (kappa : K) :
    rustMaterialize r kappa =
      FunctionalWeights.weights
        (RawFunctionalWeights.rawFunctionals (RingHom.id K) r)
        (RawFunctionalWeights.rawBaseFunctional (RingHom.id K) r) kappa := by
  funext j
  unfold rustMaterialize rustMaterializeAt rustPowers
    FunctionalWeights.weights FunctionalWeights.weightedMap
  rw [fin_foldl_add, zero_add, Fin.sum_univ_succ]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  congr 1
  · change r 0 j = ∑ x : Fin n, (Pi.single (M := fun _ : Fin n => K) j 1 x) * r 0 x
    symm
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    change r k.succ j = ∑ x : Fin n, (Pi.single (M := fun _ : Fin n => K) j 1 x) * r ⟨k.val + 1, by omega⟩ x
    symm
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

def rustPerm : Fin 4 → Fin 4 := ![0, 3, 2, 1]

def rustRound {n : Nat} (qtr : K) (q w : Fin (4 * n) → K) : Fin 7 → K :=
  fun i =>
    (Fin.foldl n (fun acc d =>
      acc + Fin.foldl 4 (fun acc s =>
        acc + Fin.foldl 4 (fun acc t =>
          acc + if s.val + (rustPerm t).val = i.val then
            q (AspisR1.childIndex d s) * w (AspisR1.childIndex d t)
          else 0) 0) 0) 0) * qtr

theorem rustRound_generic {n : Nat} (q w : Fin (4 * n) → K) (i : Fin 7) :
    rustRound (RoundPairing.quarter : K) q w i =
      (RoundPairing.roundPolynomial q w).coeff i.val := by
  unfold rustRound RoundPairing.roundPolynomial
  simp only [fin_foldl_add, zero_add, Finset.sum_mul]
  change _ = Polynomial.lcoeff K i.val _
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  have hp : (rustPerm t).val = (4 - t.val) % 4 := RoundPairing.sourcePerm_val t
  rw [hp]
  split_ifs <;> ring

def rustFoldGroup {n : Nat} (qtr : K) (q : Fin (4 * n) → K) (alpha : K)
    (dual : Bool) (d : Fin n) : K :=
  if dual then
    (q (AspisR1.childIndex d 0) + alpha *
      (q (AspisR1.childIndex d 3) + alpha *
        (q (AspisR1.childIndex d 2) + alpha *
          q (AspisR1.childIndex d 1)))) * qtr
  else
    q (AspisR1.childIndex d 0) + alpha *
      (q (AspisR1.childIndex d 1) + alpha *
        (q (AspisR1.childIndex d 2) + alpha *
          q (AspisR1.childIndex d 3)))

def rustFold {n : Nat} (qtr : K) (q : Fin (4 * n) → K) (alpha : K)
    (dual : Bool) : Fin n → K :=
  rustFoldGroup qtr q alpha dual

theorem rustFold_primal_generic {n : Nat} (qtr : K) (q : Fin (4 * n) → K) (alpha : K) :
    rustFold qtr q alpha false = RoundPairing.primalFold alpha q := by
  funext d
  rw [RoundPairing.primalFold_horner]
  rfl

theorem rustFold_dual_generic {n : Nat} (w : Fin (4 * n) → K) (alpha : K) :
    rustFold (RoundPairing.quarter : K) w alpha true = RoundPairing.dualFold alpha w := by
  funext d
  rw [RoundPairing.dualFold_horner]
  unfold rustFold rustFoldGroup RoundPairing.dualHorner
  simp only [ite_true]
  exact mul_comm _ _

def rustEvalPair {half : Nat} (q : Fin (2 * half) → K) (basis : Nat → K) (y : K) : K :=
  Fin.foldl half (fun acc k => acc + q ⟨2 * k.val, by omega⟩ * basis k.val) 0 +
  y * Fin.foldl half (fun acc k => acc + q ⟨2 * k.val + 1, by omega⟩ * basis k.val) 0

theorem rustEvalPair_generic {half : Nat} (q : Fin (2 * half) → K) (basis : Nat → K) (y : K) :
    rustEvalPair q basis y =
      ∑ r : Fin (2 * half), q r * (basis (r.val / 2) * if r.val % 2 = 0 then 1 else y) := by
  unfold rustEvalPair
  rw [fin_foldl_add, fin_foldl_add, zero_add, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h2 :
      (∑ r : Fin (2 * half), q r * (basis (r.val / 2) * if r.val % 2 = 0 then 1 else y)) =
      ∑ k : Fin half, ∑ b : Fin 2,
        q ⟨2 * k.val + b.val, by omega⟩ *
          (basis ((2 * k.val + b.val) / 2) *
            if (2 * k.val + b.val) % 2 = 0 then 1 else y) := by
    let e : Fin half × Fin 2 ≃ Fin (2 * half) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
        left_inv := fun p => by ext <;> dsimp <;> omega
        right_inv := fun r => by ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  rw [h2]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_two]
  have h0 : (2 * k.val) / 2 = k.val := by omega
  have h1 : (2 * k.val + 1) / 2 = k.val := by omega
  have hm0 : (2 * k.val) % 2 = 0 := by omega
  have hm1 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, h0, h1, hm0, hm1, ite_true,
    show (1 : Nat) ≠ 0 by decide, ite_false]
  ring

theorem rustEvalMessage_generic
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (q : Fin 1024 → K) (x y : K) :
    rustEvalPair (half := 512) q (AspisCircleTensorBinding.naturalLineValue x) y =
      ∑ r : Fin 1024, q r * SelectedCircleWeightModel.circleWeight x y r.val := by
  rw [rustEvalPair_generic (half := 512)]
  apply Finset.sum_congr rfl
  intro r _
  rfl

theorem sum_congr_fun {n : Nat} (f g : Fin n → K) (h : ∀ r, f r = g r) :
    ∑ r : Fin n, f r = ∑ r : Fin n, g r :=
  Finset.sum_congr rfl (fun r _ => h r)

end GenericCore

/-! ### 1. `weights.rs:5`: QUARTER constant at `WideExact` -/

def rustQuarterM31 : M31Exact := (536870912 : M31Exact)

def rustQuarter : WideExact := ExactBaseProjection.embed rustQuarterM31

theorem rustQuarterM31_eq : rustQuarterM31 = (4 : M31Exact)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h : (536870912 : M31Exact) * 4 = ((536870912 * 4 : Nat) : M31Exact) := by
    rw [Nat.cast_mul]; rfl
  rw [rustQuarterM31, h]
  have h2 : 536870912 * 4 = AspisCircleGroupOrder.P + 1 := by
    change 536870912 * 4 = 2147483647 + 1; norm_num
  rw [h2, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

theorem rustQuarter_eq : rustQuarter = RoundPairing.quarter := by
  unfold rustQuarter RoundPairing.quarter
  rw [rustQuarterM31_eq, map_inv₀, map_ofNat]

/-! ### 2. Instantiations at `WideExact` -/

theorem rustOpeningBatch_eq (m : Coeffs) (gamma : WideExact) :
    rustOpeningBatch (tuple m) gamma = batch m gamma :=
  rustOpeningBatch_generic (tuple m) gamma

theorem rustOpeningInactive_eq (m : Coeffs) (r : Rows) (gamma : WideExact) :
    rustOpeningInactive (rustOpeningBatch (tuple m) gamma) (raw r 0) = row28 m r gamma := by
  rw [rustOpeningBatch_eq, rustOpeningInactive_generic]
  rfl

theorem rustMaterialize_eq (r : Rows) (kappa : WideExact) :
    rustMaterialize (raw r) kappa = HonestOpeningFolds.weights r kappa :=
  rustMaterialize_generic (raw r) kappa

theorem rustRound_eq {n : Nat} (q w : Fin (4 * n) → WideExact) :
    rustRound rustQuarter q w = coefficients (RoundPairing.roundPolynomial q w) := by
  funext i
  rw [rustQuarter_eq]
  exact rustRound_generic q w i

theorem rustFold_primal_eq {n : Nat} (q : Fin (4 * n) → WideExact) (alpha : WideExact) :
    rustFold rustQuarter q alpha false = RoundPairing.primalFold alpha q :=
  rustFold_primal_generic rustQuarter q alpha

theorem rustFold_dual_eq {n : Nat} (w : Fin (4 * n) → WideExact) (alpha : WideExact) :
    rustFold rustQuarter w alpha true = RoundPairing.dualFold alpha w := by
  rw [rustQuarter_eq]
  exact rustFold_dual_generic w alpha

attribute [local irreducible] rustEvalPair rustOpeningInactive rustOpeningBatch rustMaterialize rustRound rustFold

def rustEvalMessage (q : Fin 1024 → WideExact) (x y : WideExact) : WideExact :=
  rustEvalPair (half := 512) q (AspisCircleTensorBinding.naturalLineValue x) y

theorem rustEvalMessage_eq (q : Fin 1024 → WideExact) (x y : WideExact) :
    rustEvalMessage q x y =
      ∑ r : Fin 1024, q r * SelectedCircleWeightModel.circleWeight x y r.val :=
  rustEvalMessage_generic q x y

theorem row5_eq (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 : WideExact) (r : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 5 r).val =
      SelectedCircleWeightModel.circleWeight (HonestOpeningRows.circles z0 z1 0).val.1
        (HonestOpeningRows.circles z0 z1 0).val.2 r.val := rfl

theorem row6_eq (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 : WideExact) (r : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 6 r).val =
      SelectedCircleWeightModel.circleWeight (HonestOpeningRows.circles z0 z1 1).val.1
        (HonestOpeningRows.circles z0 z1 1).val.2 r.val := rfl

theorem lowDot_eq_sum {n : Nat} (a b : Fin n → SemanticCoefficientCodec.LowWide) :
    (lowDot a b).val = ∑ r : Fin n, (a r).val * (b r).val := rfl

theorem rustEvalMessage_row26 (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 : WideExact) (l : Fin 29) :
    rustEvalMessage (tuple m l)
      (HonestOpeningRows.circles z0 z1 0).val.1 (HonestOpeningRows.circles z0 z1 0).val.2 =
      (row26 m (HonestOpeningRows.rows cs z0 z1) l).val := by
  rw [rustEvalMessage_eq, row26, value, lowDot_eq_sum]
  exact sum_congr_fun _ _ (fun r => congrArg ((m l r).val * ·) (row5_eq cs z0 z1 r).symm)

theorem rustEvalMessage_row27 (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 : WideExact) (l : Fin 29) :
    rustEvalMessage (tuple m l)
      (HonestOpeningRows.circles z0 z1 1).val.1 (HonestOpeningRows.circles z0 z1 1).val.2 =
      (row27 m (HonestOpeningRows.rows cs z0 z1) l).val := by
  rw [rustEvalMessage_eq, row27, value, lowDot_eq_sum]
  exact sum_congr_fun _ _ (fun r => congrArg ((m l r).val * ·) (row6_eq cs z0 z1 r).symm)

/-! ### 3. Full Rust opening payloads (`ho`) -/

def rustRow26 (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 : WideExact) :
    CircleRecordCodec.Payload 1 :=
  fun l => ⟨rustEvalMessage (tuple m l)
    (HonestOpeningRows.circles z0 z1 0).val.1 (HonestOpeningRows.circles z0 z1 0).val.2,
    by rw [rustEvalMessage_row26 m cs z0 z1 l]; exact (row26 m (HonestOpeningRows.rows cs z0 z1) l).property⟩

def rustRow27 (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 : WideExact) :
    OpeningRecordCodec.Payload .gamma :=
  fun l => ⟨rustEvalMessage (tuple m l)
    (HonestOpeningRows.circles z0 z1 1).val.1 (HonestOpeningRows.circles z0 z1 1).val.2,
    by rw [rustEvalMessage_row27 m cs z0 z1 l]; exact (row27 m (HonestOpeningRows.rows cs z0 z1) l).property⟩

def rustPayloads (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (rt : State) : SelectedOpeningData.Payloads :=
  let rr := HonestOpeningRows.rows cs z0 z1
  let q := rustOpeningBatch (tuple m) gamma
  let w := rustMaterialize (raw rr) kappa
  let q1 := rustFold (n := 256) rustQuarter q alpha0 false
  let w1 := rustFold (n := 256) rustQuarter w alpha0 true
  ⟨row25 m rr, rustRow26 m cs z0 z1, rustRow27 m cs z0 z1,
    (rustOpeningInactive (K := WideExact) q (raw rr 0) : WideExact),
    rustRound (n := 256) rustQuarter q w,
    (rt, rustRound (n := 64) rustQuarter q1 w1),
    rustFold (n := 64) rustQuarter q1 alpha1 false⟩

theorem rustPayloads_eq_ho (m : Coeffs) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (rt : State) :
    rustPayloads m cs z0 z1 gamma kappa alpha0 alpha1 rt =
      payloads m (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 rt := by
  unfold rustPayloads payloads
  have h26 : rustRow26 m cs z0 z1 = row26 m (HonestOpeningRows.rows cs z0 z1) := by
    funext l; apply Subtype.ext; exact rustEvalMessage_row26 m cs z0 z1 l
  have h27 : rustRow27 m cs z0 z1 = row27 m (HonestOpeningRows.rows cs z0 z1) := by
    funext l; apply Subtype.ext; exact rustEvalMessage_row27 m cs z0 z1 l
  have h28 : rustOpeningInactive (rustOpeningBatch (tuple m) gamma)
      (raw (HonestOpeningRows.rows cs z0 z1) 0) =
      row28 m (HonestOpeningRows.rows cs z0 z1) gamma :=
    rustOpeningInactive_eq m _ gamma
  have h29 : rustRound (n := 256) rustQuarter (rustOpeningBatch (tuple m) gamma)
      (rustMaterialize (raw (HonestOpeningRows.rows cs z0 z1)) kappa) =
      first m (HonestOpeningRows.rows cs z0 z1) gamma kappa := by
    rw [rustOpeningBatch_eq, rustMaterialize_eq, rustRound_eq]; rfl
  have h30 : (rt, rustRound (n := 64) rustQuarter
      (rustFold (n := 256) rustQuarter (rustOpeningBatch (tuple m) gamma) alpha0 false)
      (rustFold (n := 256) rustQuarter (rustMaterialize (raw (HonestOpeningRows.rows cs z0 z1)) kappa) alpha0 true)) =
      second m (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 rt := by
    rw [rustOpeningBatch_eq, rustMaterialize_eq, rustFold_primal_eq, rustFold_dual_eq, rustRound_eq]; rfl
  have h31 : rustFold (n := 64) rustQuarter
      (rustFold (n := 256) rustQuarter (rustOpeningBatch (tuple m) gamma) alpha0 false) alpha1 false =
      final m gamma alpha0 alpha1 := by
    rw [rustOpeningBatch_eq, rustFold_primal_eq, rustFold_primal_eq]; rfl
  dsimp only
  rw [h26, h27, h28, h29, h30, h31]

/-! ### 4. `host_commitment.rs:332-345`: mixed M31/QM31 committed words (`hw`) -/

def mixedCoeffs (mBase : Fin 26 → InitialMessage M31Exact)
    (mC2 : Fin 2 → InitialMessage QM31Exact) (m28 : InitialMessage QM31Exact) : Coeffs :=
  fun l i =>
    if hb : l.val < 26 then
      lowOf (algebraMap M31Exact QM31Exact (mBase ⟨l.val, hb⟩ i))
    else if l.val = 26 then
      lowOf (mC2 0 i)
    else if l.val = 27 then
      lowOf (mC2 1 i)
    else
      lowOf (m28 i)

def rustC1Word (mBase : Fin 26 → InitialMessage M31Exact)
    (m28 : InitialMessage QM31Exact) : LiteralTranscript.C1Word :=
  fun i => (fun l => exactInitialEncoder (mBase l) i, exactInitialEncoder m28 i)

def rustC2Word (mC2 : Fin 2 → InitialMessage QM31Exact) : LiteralTranscript.C2Word :=
  fun i l => exactInitialEncoder (mC2 l) i

theorem rustWords_eq_hw (mBase : Fin 26 → InitialMessage M31Exact)
    (mC2 : Fin 2 → InitialMessage QM31Exact) (m28 : InitialMessage QM31Exact) :
    LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (rustC1Word mBase m28) (rustC2Word mC2) =
      HonestOpeningMatches.W (mixedCoeffs mBase mC2 m28) := by
  funext l i
  unfold LiteralTypedWords.word HonestOpeningMatches.W rustC1Word rustC2Word
  split_ifs with hb h26 h27
  · have hm : tuple (mixedCoeffs mBase mC2 m28) l =
        fun r => ExactBaseProjection.embed (mBase ⟨l.val, hb⟩ r) := by
      funext r
      simp only [tuple, mixedCoeffs, dif_pos hb, lowOf]
      exact DFunLike.congr_fun HonestCommittedWords.field_comp (mBase ⟨l.val, hb⟩ r)
    rw [hm, HonestEncoderMap.encoder ExactBaseProjection.embed]
  · have hm : tuple (mixedCoeffs mBase mC2 m28) l =
        fun r => LiteralOpeningView.eK (mC2 0 r) := by
      funext r
      simp only [tuple, mixedCoeffs, dif_neg hb, if_pos h26, lowOf]
    rw [hm, HonestEncoderMap.encoder LiteralOpeningView.eK]
    rfl
  · have hm : tuple (mixedCoeffs mBase mC2 m28) l =
        fun r => LiteralOpeningView.eK (mC2 1 r) := by
      funext r
      simp only [tuple, mixedCoeffs, dif_neg hb, if_neg h26, if_pos h27, lowOf]
    rw [hm, HonestEncoderMap.encoder LiteralOpeningView.eK]
    rfl
  · have hm : tuple (mixedCoeffs mBase mC2 m28) l =
        fun r => LiteralOpeningView.eK (m28 r) := by
      funext r
      simp only [tuple, mixedCoeffs, dif_neg hb, if_neg h26, if_neg h27, lowOf]
    rw [hm, HonestEncoderMap.encoder LiteralOpeningView.eK]

/-! ### 5. Composed `OpeningW10.match_of_rows` with `ho` and `hw` discharged -/

theorem match_of_rust_rows
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hs : SemRows stored H pub step semRule root c1 c2)
    (mBase : Fin 26 → InitialMessage M31Exact)
    (mC2 : Fin 2 → InitialMessage QM31Exact) (m28 : InitialMessage QM31Exact)
    (rt : State) (q : Fin 22 → Fin 262144) (sp : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    let m := mixedCoeffs mBase mC2 m28
    let o := rustPayloads m (lowChallenges stored H pub step semRule root c1 c2 hs)
      (g stored H pub step 25) (g stored H pub step 26)
      (g stored H pub step 27) (g stored H pub step 28)
      (g stored H pub step 29) (g stored H pub step 30) rt
    let p := PackedW10.result q root sp o (rustC1Word mBase m28) (rustC2Word mC2)
      (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs
    MatchW9.MatchW9 (dataOf stored H pub step o semRule p q) q
      (batch m (g stored H pub step 27)) :=
  OpeningW10.match_of_rows stored H pub step semRule root c1 c2 hs
    (mixedCoeffs mBase mC2 m28)
    (rustPayloads (mixedCoeffs mBase mC2 m28)
      (lowChallenges stored H pub step semRule root c1 c2 hs)
      (g stored H pub step 25) (g stored H pub step 26)
      (g stored H pub step 27) (g stored H pub step 28)
      (g stored H pub step 29) (g stored H pub step 30) rt)
    rt q sp (rustC1Word mBase m28) (rustC2Word mC2) s n0 n1 n2 pairs
    (rustPayloads_eq_ho (mixedCoeffs mBase mC2 m28)
      (lowChallenges stored H pub step semRule root c1 c2 hs)
      (g stored H pub step 25) (g stored H pub step 26)
      (g stored H pub step 27) (g stored H pub step 28)
      (g stored H pub step 29) (g stored H pub step 30) rt)
    (rustWords_eq_hw mBase mC2 m28)

#print axioms rustQuarterM31_eq
#print axioms rustQuarter_eq
#print axioms rustOpeningBatch_eq
#print axioms rustOpeningInactive_eq
#print axioms rustMaterialize_eq
#print axioms rustRound_eq
#print axioms rustFold_primal_eq
#print axioms rustFold_dual_eq
#print axioms rustEvalMessage_eq
#print axioms rustEvalMessage_row26
#print axioms rustEvalMessage_row27
#print axioms rustPayloads_eq_ho
#print axioms rustWords_eq_hw
#print axioms match_of_rust_rows
end AspisRefine.OpeningRustW12
