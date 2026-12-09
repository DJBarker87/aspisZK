import AspisRefusalRealG34

/-! # Circle Coupling Lemma & Exact Real Circle Law (`circleSample4` vs `circleOf`)

Establishes the exact relationship between the model's real circle sampler
`PVSim.Causal.circleSample4` (`CausalArith4.lean:84-97`) and G34's simplified `circleOf`:

1. `realRep` is a ring isomorphism from `CausalArith4`'s `(Q4, qone4, qa4, qn4, qs4, qm4, qpow4)`
   to `QM31`, and `qpow4 · (P^4 - 2)` is exact field inversion on `QM31 \ {0}`.
2. Bad set `circleBad t := 1 + t^2 = 0 ∨ t.im = 0`:
   - `circleBad t ↔ t.im = 0` (since `-qm31R` is non-square in `CM31`).
   - Exact cardinality `(Finset.univ.filter circleBad).card = P^2` (hence `≤ P^2 + 2`).
3. **(i) Agreement off `circleBad`**: for `¬ circleBad t`, `realCircle second t = circleOf fallback t`
   for ANY `second : Bool` and ANY `fallback : QM31 × QM31`.
4. **Exact law of `(z0, z1)` under `circleSample4`**:
   - The two fallback parameters `u = (0,0,1,0)` and `1 + u = (1,0,1,0)` lie off `circleBad` and
     produce DISTINCT fallback points `fb0 ≠ fb1`.
   - Under uniform `t ∈ QM31`, `realCircle second t` hits `fb_second` with preimage size `P^2 + 1`,
     every other image point with preimage size `1`, and every non-image point with size `0`.
   - Exact equal-points count: `|{(t0, t1) | realCircle false t0 = realCircle true t1}| = P^4 + P^2`,
     so `failFrac (z0 = z1) = (P^4 + P^2) / P^8 = 1 / P^4 + 1 / P^6`.
5. **(ii) Challenge coupling**: for `¬ circleBad x.t0 ∧ ¬ circleBad x.t1`,
   `toRealPublicChallenges7 x = toPublicChallenges7 fallback x` for ANY `fallback`.
6. **(iii) Refusal coupling**:
   `failFrac (RefusedReal badPole) ≤ failFrac (Refused fallback badPole) + 2 * P^2 / P^4`
   and `≤ failFrac (Refused fallback badPole) + 2 * (P^2 + 2) / P^4`.
7. Invariance of `realModelTraceGuard`, `realModelGuard4`, `realModelNonDegenerateCheck` under
   changing `later` and `rho`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators
open Finset

namespace AspisCPT.Circle

open FieldInstance54
open PVSim.Causal PVSim.Semantic
open ManySpend.Quick
open AspisG33.Generic AspisG34.Pin3
open AspisG34.Generic (failFrac failFrac_mono failFrac_or_le failFrac_prod_fst failFrac_prod_snd)

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. `realRep` Ring Isomorphism with `CausalArith4` Arithmetic -/

theorem realRep_eq_limbs (q : Q4) : realRep q = limbsToQM31 q :=
  FieldInstanceVb.rep54 q

theorem m31Res_f4 (n : ℕ) : m31Res (f4 n) = (n : M31) := by
  rw [FieldInstanceVb.m31Res_cast]
  change (((n % P : ℕ) : M31)) = (n : M31)
  exact ZMod.natCast_mod n P

theorem m31Res_fa4 (a b : F4) : m31Res (fa4 a b) = m31Res a + m31Res b := by
  unfold fa4
  rw [m31Res_f4, Nat.cast_add, ← FieldInstanceVb.m31Res_cast, ← FieldInstanceVb.m31Res_cast]

theorem m31Res_fm4 (a b : F4) : m31Res (fm4 a b) = m31Res a * m31Res b := by
  unfold fm4
  rw [m31Res_f4, Nat.cast_mul, ← FieldInstanceVb.m31Res_cast, ← FieldInstanceVb.m31Res_cast]

theorem m31Res_fn4 (a : F4) : m31Res (fn4 a) = - m31Res a := by
  unfold fn4
  rw [m31Res_f4, Nat.cast_sub (le_of_lt a.isLt), ZMod.natCast_self, zero_sub,
    ← FieldInstanceVb.m31Res_cast]

theorem m31Res_fs4 (a b : F4) : m31Res (fs4 a b) = m31Res a - m31Res b := by
  unfold fs4
  rw [m31Res_fa4, m31Res_fn4, sub_eq_add_neg]

theorem realRep_zero : realRep PVSim.Semantic.zero = 0 := by
  rw [realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, PVSim.Semantic.zero]

theorem realRep_qone4 : realRep qone4 = 1 := by
  rw [realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, qone4]

theorem realRep_qa4 (a b : Q4) : realRep (qa4 a b) = realRep a + realRep b := by
  rw [realRep_eq_limbs, realRep_eq_limbs, realRep_eq_limbs]
  have hcoord : ∀ i : Fin 4, m31Res (qa4 a b i) = m31Res (a i) + m31Res (b i) := by
    intro i
    change m31Res (f4 ((a i).val + (b i).val)) = m31Res (a i) + m31Res (b i)
    exact m31Res_fa4 (a i) (b i)
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, hcoord]

theorem realRep_qn4 (a : Q4) : realRep (qn4 a) = - realRep a := by
  rw [realRep_eq_limbs, realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, qn4, m31Res_fn4]

theorem realRep_qs4 (a b : Q4) : realRep (qs4 a b) = realRep a - realRep b := by
  unfold qs4
  rw [realRep_qa4, realRep_qn4, sub_eq_add_neg]

theorem realRep_qm4 (a b : Q4) : realRep (qm4 a b) = realRep a * realRep b := by
  have hlimb : ∀ q : Q4, PTOP.GuardModel.limb (realRep q) = fun i => m31Res (q i) := by
    intro q; funext i; rw [realRep_eq_limbs]; fin_cases i <;> rfl
  have hqm : ∀ i : Fin 4, m31Res (qm4 a b i) =
      AspisG34.Generic.qmul4 (PTOP.GuardModel.limb (realRep a))
        (PTOP.GuardModel.limb (realRep b)) i := by
    intro i
    have h2 : m31Res (2 : F4) = (2 : M31) := by rw [FieldInstanceVb.m31Res_cast]; rfl
    have h1 : m31Res (1 : F4) = (1 : M31) := by rw [FieldInstanceVb.m31Res_cast]; rfl
    rw [hlimb, hlimb]
    fin_cases i <;>
      simp [qm4, ca4, cm4, AspisG34.Generic.qmul4, m31Res_fa4, m31Res_fs4, m31Res_fm4, h2, h1] <;>
      ring
  have hmul := AspisG34.Pin3.qmul4_limb (realRep a) (realRep b)
  rw [realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  · exact (hqm 0).trans (congrFun hmul 0)
  · exact (hqm 1).trans (congrFun hmul 1)
  · exact (hqm 2).trans (congrFun hmul 2)
  · exact (hqm 3).trans (congrFun hmul 3)

theorem realRep_qpow4 (a : Q4) : ∀ n : ℕ, realRep (qpow4 a n) = (realRep a) ^ n
  | 0 => by simp [qpow4, realRep_qone4]
  | n + 1 => by simp [qpow4, realRep_qm4, realRep_qpow4 a n, pow_succ]

theorem qm31_pow_card_sub_two (z : QM31) (hz : z ≠ 0) : z ^ (P ^ 4 - 2) = z⁻¹ := by
  have hfermat : z ^ (Fintype.card QM31 - 1) = 1 := FiniteField.pow_card_sub_one_eq_one z hz
  rw [qm31_card] at hfermat
  have hexp : P ^ 4 - 1 = (P ^ 4 - 2) + 1 := by unfold P; norm_num
  rw [hexp, pow_succ] at hfermat
  exact eq_inv_of_mul_eq_one_left hfermat

theorem realRep_circleMap4 (t : Q4) (hden : (1 : QM31) + (realRep t) ^ 2 ≠ 0) :
    (realRep (circleMap4 t).1, realRep (circleMap4 t).2) =
      (((1 : QM31) - (realRep t) ^ 2) / ((1 : QM31) + (realRep t) ^ 2),
       (2 * realRep t) / ((1 : QM31) + (realRep t) ^ 2)) := by
  unfold circleMap4
  dsimp only
  have hsq : realRep (qm4 t t) = (realRep t) ^ 2 := by rw [realRep_qm4, pow_two]
  have hinv : realRep (qpow4 (qa4 qone4 (qm4 t t)) (P ^ 4 - 2)) =
      ((1 : QM31) + (realRep t) ^ 2)⁻¹ := by
    rw [realRep_qpow4, realRep_qa4, realRep_qone4, hsq]
    exact qm31_pow_card_sub_two _ hden
  apply Prod.ext <;> dsimp only
  · rw [realRep_qm4, realRep_qs4, realRep_qone4, hsq, hinv, div_eq_mul_inv]
  · rw [realRep_qm4, realRep_qa4, hinv, div_eq_mul_inv, two_mul]

/-! ## 2. Exact Bad Set `circleBad` (`1 + t^2 = 0 ∨ t.im = 0`) -/

def circleBad (t : QM31) : Prop := (1 : QM31) + t ^ 2 = 0 ∨ t.im = 0

theorem two_ne_zero_cm31 : (2 : CM31) ≠ 0 := by
  intro h
  have hre : (2 : M31) = 0 := congrArg QuadraticAlgebra.re h
  have hne : (2 : M31) ≠ 0 := by decide
  exact hne hre

theorem two_ne_zero_qm31 : (2 : QM31) ≠ 0 := by
  intro h
  exact two_ne_zero_cm31 (congrArg QuadraticAlgebra.re h)

theorem pole_imp_im_eq_zero (t : QM31) (h : (1 : QM31) + t ^ 2 = 0) : t.im = 0 := by
  by_contra him
  have hsq : t ^ 2 = ⟨t.re * t.re + qm31R * (t.im * t.im), t.re * t.im + t.im * t.re⟩ := by
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> simp <;> ring
  have him0 : t.re * t.im + t.im * t.re = 0 := by
    have := congrArg QuadraticAlgebra.im h
    rw [hsq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, zero_add] at this
    exact this
  have h2re : (2 : CM31) * t.re * t.im = 0 := by
    have : (2 : CM31) * t.re * t.im = t.re * t.im + t.im * t.re := by ring
    rw [this]; exact him0
  have hre0 : t.re = 0 := by
    rcases mul_eq_zero.mp h2re with h2r | h0
    · rcases mul_eq_zero.mp h2r with h2 | hr
      · exact absurd h2 two_ne_zero_cm31
      · exact hr
    · exact absurd h0 him
  have hre_eq : (1 : CM31) + qm31R * (t.im * t.im) = 0 := by
    have := congrArg QuadraticAlgebra.re h
    rw [hsq, hre0, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one] at this
    simpa using this
  apply cm31_neg_qm31R_not_isSquare
  refine ⟨t.im⁻¹, ?_⟩
  have hmul : (-qm31R) * (t.im * t.im) = 1 := by
    have : qm31R * (t.im * t.im) = -1 := eq_neg_of_add_eq_zero_right hre_eq
    calc (-qm31R) * (t.im * t.im) = -(qm31R * (t.im * t.im)) := by ring
      _ = -(-1) := by rw [this]
      _ = 1 := neg_neg 1
  calc -qm31R = (-qm31R) * (t.im * t.im) * (t.im⁻¹ * t.im⁻¹) := by
        rw [mul_assoc, show (t.im * t.im) * (t.im⁻¹ * t.im⁻¹) = (t.im * t.im⁻¹) * (t.im * t.im⁻¹) by ring,
          mul_inv_cancel₀ him, mul_one, mul_one]
    _ = 1 * (t.im⁻¹ * t.im⁻¹) := by rw [hmul]
    _ = t.im⁻¹ * t.im⁻¹ := one_mul _

theorem circleBad_iff_im_eq_zero (t : QM31) : circleBad t ↔ t.im = 0 := by
  constructor
  · rintro (hp | hi)
    · exact pole_imp_im_eq_zero t hp
    · exact hi
  · exact Or.inr

theorem circleBad_card_eq : (Finset.univ.filter circleBad).card = P ^ 2 := by
  let e : _root_.Equiv (Fin P × Fin P) {t : QM31 // circleBad t} :=
    { toFun := fun p => ⟨⟨⟨m31Res p.1, m31Res p.2⟩, 0⟩, (circleBad_iff_im_eq_zero _).mpr rfl⟩
      invFun := fun t => (m31Res.symm t.val.re.re, m31Res.symm t.val.re.im)
      left_inv := fun p => by
        cases p; simp
      right_inv := fun t => by
        apply Subtype.ext
        apply QuadraticAlgebra.ext
        · apply QuadraticAlgebra.ext <;> simp
        · exact ((circleBad_iff_im_eq_zero t.val).mp t.property).symm }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, ← sq, Fintype.card_subtype] at hc
  exact hc.symm

theorem circleBad_card_le : (Finset.univ.filter circleBad).card ≤ P ^ 2 + 2 := by
  rw [circleBad_card_eq]; omega

theorem circleBad_failFrac_eq :
    failFrac circleBad = ((P : NNRat) ^ 2) / ((P : NNRat) ^ 4) := by
  rw [failFrac_eq_filter_card, circleBad_card_eq, qm31_card]
  push_cast; rfl

theorem circleBad_failFrac_le :
    failFrac circleBad ≤ (((P : NNRat) ^ 2 + 2)) / ((P : NNRat) ^ 4) := by
  rw [circleBad_failFrac_eq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-! ## 3. Exact Model Circle Map `circleSample4` and Agreement Off `circleBad` -/

/-- The `Q4 → Circle4` rational-map + fallback core of `CausalArith4.circleSample4`. -/
def circleSample4OfQ (second : Bool) (t : Q4) : Circle4 :=
  (circleTry4 t).getD ((circleTry4 (fallbackParameter4 second)).getD (qone4, PVSim.Semantic.zero))

theorem circleSample4_eq_ofQ (second : Bool) (answer : AspisV8R19.SourceDuplexStep.State) :
    circleSample4 second answer = circleSample4OfQ second (PVSim.Semantic.sample answer) := rfl

/-- Model circle map transported to `QM31 → QM31 × QM31` via `realRep`. -/
def realCircle (second : Bool) (t : QM31) : QM31 × QM31 :=
  let p := circleSample4OfQ second (realRep.symm t)
  (realRep p.1, realRep p.2)

theorem q4_im_zero_iff (t : Q4) : (t 2 = 0 ∧ t 3 = 0) ↔ (realRep t).im = 0 := by
  rw [realRep_eq_limbs]
  constructor
  · rintro ⟨h2, h3⟩
    apply QuadraticAlgebra.ext
    · change m31Res (t 2) = 0; rw [h2]; exact map_zero m31Res
    · change m31Res (t 3) = 0; rw [h3]; exact map_zero m31Res
  · intro him
    have hre : m31Res (t 2) = 0 := congrArg QuadraticAlgebra.re him
    have him' : m31Res (t 3) = 0 := congrArg QuadraticAlgebra.im him
    exact ⟨m31Res.injective (hre.trans (map_zero m31Res).symm),
           m31Res.injective (him'.trans (map_zero m31Res).symm)⟩

theorem q4_den_zero_iff (t : Q4) :
    qa4 qone4 (qm4 t t) = PVSim.Semantic.zero ↔ (1 : QM31) + (realRep t) ^ 2 = 0 := by
  constructor
  · intro h
    have h1 := congrArg realRep h
    rw [realRep_qa4, realRep_qone4, realRep_qm4, ← pow_two, realRep_zero] at h1
    exact h1
  · intro h
    apply realRep.injective
    rw [realRep_qa4, realRep_qone4, realRep_qm4, ← pow_two, realRep_zero]
    exact h

theorem circleTry4_eq_some_off_bad (t : Q4) (ht : ¬ circleBad (realRep t)) :
    circleTry4 t = some (circleMap4 t) := by
  have h1 : (1 : QM31) + (realRep t) ^ 2 ≠ 0 := fun h => ht (Or.inl h)
  have h2 : (realRep t).im ≠ 0 := fun h => ht (Or.inr h)
  have h1' : qa4 qone4 (qm4 t t) ≠ PVSim.Semantic.zero := fun h => h1 ((q4_den_zero_iff t).mp h)
  have h2' : ¬ (t 2 = 0 ∧ t 3 = 0) := fun h => h2 ((q4_im_zero_iff t).mp h)
  simp [circleTry4, h1', h2']

theorem circleTry4_eq_none_of_bad (t : Q4) (ht : circleBad (realRep t)) :
    circleTry4 t = none := by
  have h2 : (realRep t).im = 0 := (circleBad_iff_im_eq_zero _).mp ht
  have h2' : t 2 = 0 ∧ t 3 = 0 := (q4_im_zero_iff t).mpr h2
  simp [circleTry4, h2']

/-- **Circle Coupling Lemma (Part i)**: off `circleBad = {t | 1 + t^2 = 0 ∨ t.im = 0}`,
the model's `circleSample4` computes the EXACT same rational map as G34's `circleOf`, for
ANY `second : Bool` and ANY `fallback : QM31 × QM31`. -/
theorem realCircle_eq_circleOf_off_bad (second : Bool) (fallback : QM31 × QM31)
    (t : QM31) (ht : ¬ circleBad t) :
    realCircle second t = circleOf fallback t := by
  unfold realCircle circleSample4OfQ
  have hrt : realRep (realRep.symm t) = t := realRep.apply_symm_apply t
  have htry : circleTry4 (realRep.symm t) = some (circleMap4 (realRep.symm t)) :=
    circleTry4_eq_some_off_bad (realRep.symm t) (by rwa [hrt])
  rw [htry, Option.getD_some]
  have hden : (1 : QM31) + t ^ 2 ≠ 0 := fun h => ht (Or.inl h)
  rw [realRep_circleMap4 (realRep.symm t) (by rwa [hrt]), hrt]
  simp [circleOf, hden]

/-! ## 4. Exact Law of `(z0, z1)` and Exact `z0 = z1` Bound under `circleSample4` -/

def fbParam (second : Bool) : QM31 := realRep (fallbackParameter4 second)

theorem fbParam_not_bad (second : Bool) : ¬ circleBad (fbParam second) := by
  rw [circleBad_iff_im_eq_zero, fbParam, realRep_eq_limbs]
  intro h
  have h2 : m31Res (fallbackParameter4 second 2) = 0 := congrArg QuadraticAlgebra.re h
  have h1 : fallbackParameter4 second 2 = (1 : F4) := by simp [fallbackParameter4]
  rw [h1] at h2
  have h10 : (1 : M31) = 0 := by
    have hm : m31Res (1 : F4) = (1 : M31) := by rw [FieldInstanceVb.m31Res_cast]; rfl
    rw [← hm]; exact h2
  exact one_ne_zero h10

theorem fbParam_ne : fbParam false ≠ fbParam true := by
  intro h
  have h0 : fallbackParameter4 false 0 = fallbackParameter4 true 0 :=
    congrFun (realRep.injective h) 0
  have hv : (0 : F4) = (1 : F4) := by simpa [fallbackParameter4] using h0
  exact absurd (congrArg Fin.val hv) (by decide)

theorem realCircle_of_bad (second : Bool) (t : QM31) (ht : circleBad t) :
    realCircle second t = realCircle second (fbParam second) := by
  unfold realCircle circleSample4OfQ
  have hrt : realRep (realRep.symm t) = t := realRep.apply_symm_apply t
  have htry_t : circleTry4 (realRep.symm t) = none :=
    circleTry4_eq_none_of_bad (realRep.symm t) (by rwa [hrt])
  have hrfb : realRep.symm (fbParam second) = fallbackParameter4 second :=
    realRep.symm_apply_apply _
  have htry_fb : circleTry4 (fallbackParameter4 second) =
      some (circleMap4 (fallbackParameter4 second)) :=
    circleTry4_eq_some_off_bad _ (fbParam_not_bad second)
  rw [htry_t, hrfb, htry_fb, Option.getD_none, Option.getD_some, Option.getD_some]

theorem realCircle_fallback_ne :
    realCircle false (fbParam false) ≠ realCircle true (fbParam true) := by
  rw [realCircle_eq_circleOf_off_bad false (0, 0) _ (fbParam_not_bad false),
      realCircle_eq_circleOf_off_bad true (0, 0) _ (fbParam_not_bad true)]
  intro heq
  have h0 : (1 : QM31) + (fbParam false) ^ 2 ≠ 0 := fun h => fbParam_not_bad false (Or.inl h)
  have h1 : (1 : QM31) + (fbParam true) ^ 2 ≠ 0 := fun h => fbParam_not_bad true (Or.inl h)
  exact fbParam_ne (circleOf_inj_off_poles two_ne_zero_qm31 (0, 0) h0 h1 heq)

theorem realCircle_eq_iff (t0 t1 : QM31) :
    realCircle false t0 = realCircle true t1 ↔
      (circleBad t0 ∧ t1 = fbParam false) ∨
      (t0 = fbParam true ∧ circleBad t1) ∨
      (¬ circleBad t0 ∧ ¬ circleBad t1 ∧ t0 = t1) := by
  by_cases h0 : circleBad t0 <;> by_cases h1 : circleBad t1
  · -- both bad: fb0 ≠ fb1
    rw [realCircle_of_bad false t0 h0, realCircle_of_bad true t1 h1]
    constructor
    · intro heq; exact absurd heq realCircle_fallback_ne
    · rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨hn0, _, _⟩)
      · exact absurd h1 (fbParam_not_bad false)
      · exact absurd h0 (fbParam_not_bad true)
      · exact absurd h0 hn0
  · -- t0 bad, t1 good
    rw [realCircle_of_bad false t0 h0,
        realCircle_eq_circleOf_off_bad false (0, 0) _ (fbParam_not_bad false),
        realCircle_eq_circleOf_off_bad true (0, 0) t1 h1]
    constructor
    · intro heq
      have hden0 : (1 : QM31) + (fbParam false) ^ 2 ≠ 0 := fun h => fbParam_not_bad false (Or.inl h)
      have hden1 : (1 : QM31) + t1 ^ 2 ≠ 0 := fun h => h1 (Or.inl h)
      exact Or.inl ⟨h0, (circleOf_inj_off_poles two_ne_zero_qm31 (0, 0) hden0 hden1 heq).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨hn0, _, _⟩)
      · rfl
      · exact absurd h0 (fbParam_not_bad true)
      · exact absurd h0 hn0
  · -- t0 good, t1 bad
    rw [realCircle_of_bad true t1 h1,
        realCircle_eq_circleOf_off_bad false (0, 0) t0 h0,
        realCircle_eq_circleOf_off_bad true (0, 0) _ (fbParam_not_bad true)]
    constructor
    · intro heq
      have hden0 : (1 : QM31) + t0 ^ 2 ≠ 0 := fun h => h0 (Or.inl h)
      have hden1 : (1 : QM31) + (fbParam true) ^ 2 ≠ 0 := fun h => fbParam_not_bad true (Or.inl h)
      exact Or.inr (Or.inl ⟨circleOf_inj_off_poles two_ne_zero_qm31 (0, 0) hden0 hden1 heq, h1⟩)
    · rintro (⟨hb0, _⟩ | ⟨rfl, _⟩ | ⟨_, hn1, _⟩)
      · exact absurd hb0 h0
      · rfl
      · exact absurd h1 hn1
  · -- both good
    rw [realCircle_eq_circleOf_off_bad false (0, 0) t0 h0,
        realCircle_eq_circleOf_off_bad true (0, 0) t1 h1]
    constructor
    · intro heq
      have hden0 : (1 : QM31) + t0 ^ 2 ≠ 0 := fun h => h0 (Or.inl h)
      have hden1 : (1 : QM31) + t1 ^ 2 ≠ 0 := fun h => h1 (Or.inl h)
      exact Or.inr (Or.inr ⟨h0, h1, circleOf_inj_off_poles two_ne_zero_qm31 (0, 0) hden0 hden1 heq⟩)
    · rintro (⟨hb0, _⟩ | ⟨_, hb1⟩ | ⟨_, _, rfl⟩)
      · exact absurd hb0 h0
      · exact absurd hb1 h1
      · rfl

/-- Exact preimage cardinality of `realCircle second`: `P^2 + 1` at its fallback point,
at most `1` elsewhere. -/
theorem realCircle_preimage_card_fallback (second : Bool) :
    (Finset.univ.filter (fun t : QM31 =>
      realCircle second t = realCircle second (fbParam second))).card = P ^ 2 + 1 := by
  have hset : Finset.univ.filter (fun t : QM31 =>
      realCircle second t = realCircle second (fbParam second)) =
      insert (fbParam second) (Finset.univ.filter circleBad) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro heq
      by_cases ht : circleBad t
      · exact Or.inr ht
      · left
        rw [realCircle_eq_circleOf_off_bad second (0, 0) t ht,
            realCircle_eq_circleOf_off_bad second (0, 0) _ (fbParam_not_bad second)] at heq
        exact circleOf_inj_off_poles two_ne_zero_qm31 (0, 0)
          (fun h => ht (Or.inl h)) (fun h => fbParam_not_bad second (Or.inl h)) heq
    · rintro (rfl | ht)
      · rfl
      · exact realCircle_of_bad second t ht
  rw [hset, Finset.card_insert_of_notMem, circleBad_card_eq]
  simp [fbParam_not_bad]

theorem realCircle_preimage_card_other (second : Bool) (z : QM31 × QM31)
    (hz : z ≠ realCircle second (fbParam second)) :
    (Finset.univ.filter (fun t : QM31 => realCircle second t = z)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have ha' : ¬ circleBad a := fun h => hz (ha.symm.trans (realCircle_of_bad second a h))
  have hb' : ¬ circleBad b := fun h => hz (hb.symm.trans (realCircle_of_bad second b h))
  have heq : circleOf (0, 0) a = circleOf (0, 0) b := by
    rw [← realCircle_eq_circleOf_off_bad second (0, 0) a ha',
        ← realCircle_eq_circleOf_off_bad second (0, 0) b hb', ha, hb]
  exact circleOf_inj_off_poles two_ne_zero_qm31 (0, 0)
    (fun h => ha' (Or.inl h)) (fun h => hb' (Or.inl h)) heq

/-- Exact number of pairs `(t0, t1) ∈ QM31 × QM31` producing equal circle points under the
model's real `circleSample4` map: `P^4 + P^2` out of `P^8`. -/
theorem realEqCircle_card_eq :
    (Finset.univ.filter (fun p : QM31 × QM31 =>
      realCircle false p.1 = realCircle true p.2)).card = P ^ 4 + P ^ 2 := by
  let S1 : Finset (QM31 × QM31) := Finset.univ.filter (fun p => circleBad p.1 ∧ p.2 = fbParam false)
  let S2 : Finset (QM31 × QM31) := Finset.univ.filter (fun p => p.1 = fbParam true ∧ circleBad p.2)
  let S3 : Finset (QM31 × QM31) := Finset.univ.filter (fun p => ¬ circleBad p.1 ∧ ¬ circleBad p.2 ∧ p.1 = p.2)
  have hunion : Finset.univ.filter (fun p : QM31 × QM31 =>
      realCircle false p.1 = realCircle true p.2) = (S1 ∪ S2) ∪ S3 := by
    ext p
    simp only [S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [realCircle_eq_iff]
    tauto
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact fbParam_not_bad true (h2.1 ▸ h1.1)
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with ⟨hb0, _⟩ | ⟨_, hb1⟩
    · exact h3.1 hb0
    · exact h3.2.1 hb1
  have hc1 : S1.card = P ^ 2 := by
    let e : _root_.Equiv {t : QM31 // circleBad t} {p : QM31 × QM31 // circleBad p.1 ∧ p.2 = fbParam false} :=
      { toFun := fun t => ⟨(t.val, fbParam false), ⟨t.property, rfl⟩⟩
        invFun := fun p => ⟨p.val.1, p.property.1⟩
        left_inv := fun _ => by apply Subtype.ext; rfl
        right_inv := fun p => by apply Subtype.ext; apply Prod.ext; rfl; exact p.property.2.symm }
    have hc := Fintype.card_congr e
    simpa [S1, Fintype.card_subtype, circleBad_card_eq] using hc.symm
  have hc2 : S2.card = P ^ 2 := by
    let e : _root_.Equiv {t : QM31 // circleBad t} {p : QM31 × QM31 // p.1 = fbParam true ∧ circleBad p.2} :=
      { toFun := fun t => ⟨(fbParam true, t.val), ⟨rfl, t.property⟩⟩
        invFun := fun p => ⟨p.val.2, p.property.2⟩
        left_inv := fun _ => by apply Subtype.ext; rfl
        right_inv := fun p => by apply Subtype.ext; apply Prod.ext; exact p.property.1.symm; rfl }
    have hc := Fintype.card_congr e
    simpa [S2, Fintype.card_subtype, circleBad_card_eq] using hc.symm
  have hc3 : S3.card = P ^ 4 - P ^ 2 := by
    let e : _root_.Equiv {t : QM31 // ¬ circleBad t} {p : QM31 × QM31 // ¬ circleBad p.1 ∧ ¬ circleBad p.2 ∧ p.1 = p.2} :=
      { toFun := fun t => ⟨(t.val, t.val), ⟨t.property, t.property, rfl⟩⟩
        invFun := fun p => ⟨p.val.1, p.property.1⟩
        left_inv := fun _ => by apply Subtype.ext; rfl
        right_inv := fun p => by apply Subtype.ext; apply Prod.ext; rfl; exact p.property.2.2 }
    have hc := Fintype.card_congr e
    have hnot : (Finset.univ.filter (fun t : QM31 => ¬ circleBad t)).card = P ^ 4 - P ^ 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset QM31)) circleBad
      rw [circleBad_card_eq, Finset.card_univ, qm31_card] at htot
      omega
    simpa [S3, Fintype.card_subtype, hnot] using hc.symm
  rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]
  have hle : P ^ 2 ≤ P ^ 4 := by unfold P; norm_num
  omega

/-- Exact equal-circle-points refusal fraction on `AttemptChallenge` under `circleSample4`. -/
theorem realEqCircle_failFrac_eq :
    failFrac (fun x : AttemptChallenge => realCircle false x.t0 = realCircle true x.t1) =
      (((P : NNRat) ^ 4 + (P : NNRat) ^ 2)) / ((P : NNRat) ^ 8) := by
  rw [failFrac_of_t01 (fun t0 t1 => realCircle false t0 = realCircle true t1),
      failFrac_eq_filter_card]
  have hcard : (Finset.univ.filter (fun p : QM31 × QM31 =>
      realCircle false p.1 = realCircle true p.2)).card = P ^ 4 + P ^ 2 := realEqCircle_card_eq
  rw [hcard, Fintype.card_prod, qm31_card]
  push_cast
  ring

/-! ## 5. Challenge Coupling & Refusal Coupling (Parts ii and iii) -/

/-- `PublicChallenges7` built using the model's REAL `circleSample4` map (`circleSample4OfQ`). -/
def toRealPublicChallenges7 (x : AttemptChallenge) : PVSim.Causal.PublicChallenges7 where
  lambda := realRep.symm x.lam
  chi := realRep.symm x.chi
  later := []
  alpha := List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))
  z0 := circleSample4OfQ false (realRep.symm x.t0)
  z1 := circleSample4OfQ true (realRep.symm x.t1)
  gamma := PTOP.Satisfier.ext.symm x.gamma
  kappa := PTOP.Satisfier.ext.symm x.kappa
  alpha0 := PTOP.Satisfier.ext.symm x.alpha0
  alpha1 := PTOP.Satisfier.ext.symm x.alpha1
  queries := List.ofFn (fun i : Fin 22 => (x.queries i).val)
  rho := realRep.symm 0

def realIssuedOf (x : AttemptChallenge) :
    PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  ManySpend.Quick.realIssued (toRealPublicChallenges7 x)

/-- **Circle Coupling Lemma (Part ii)**: for `t0` and `t1` both outside `circleBad`,
the model's real challenges equal `toPublicChallenges7 fallback x` for ANY `fallback`. -/
theorem toRealPublicChallenges7_eq_off_bad (fallback : QM31 × QM31) (x : AttemptChallenge)
    (h0 : ¬ circleBad x.t0) (h1 : ¬ circleBad x.t1) :
    toRealPublicChallenges7 x = toPublicChallenges7 fallback x := by
  have hz0 : circleSample4OfQ false (realRep.symm x.t0) =
      (realRep.symm (circleOf fallback x.t0).1, realRep.symm (circleOf fallback x.t0).2) := by
    have heq := realCircle_eq_circleOf_off_bad false fallback x.t0 h0
    unfold realCircle at heq
    apply Prod.ext
    · exact (realRep.symm_apply_eq.mpr (congrArg Prod.fst heq).symm).symm
    · exact (realRep.symm_apply_eq.mpr (congrArg Prod.snd heq).symm).symm
  have hz1 : circleSample4OfQ true (realRep.symm x.t1) =
      (realRep.symm (circleOf fallback x.t1).1, realRep.symm (circleOf fallback x.t1).2) := by
    have heq := realCircle_eq_circleOf_off_bad true fallback x.t1 h1
    unfold realCircle at heq
    apply Prod.ext
    · exact (realRep.symm_apply_eq.mpr (congrArg Prod.fst heq).symm).symm
    · exact (realRep.symm_apply_eq.mpr (congrArg Prod.snd heq).symm).symm
  unfold toRealPublicChallenges7 toPublicChallenges7
  dsimp only
  rw [hz0, hz1]

/-- Real-map refusal event on `AttemptChallenge`, using `circleSample4` (`toRealPublicChallenges7`
and `realCircle`). -/
def RefusedReal (badPole : QM31 → Finset QM31) (x : AttemptChallenge) : Prop :=
  let ch := toRealPublicChallenges7 x
  x.chi ∈ badPole x.lam ∨
  realCircle false x.t0 = realCircle true x.t1 ∨
  ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
  ¬ PTOP.GuardModel.early16 (realIssuedOf x) ∨
  ¬ PTOP.GuardModel.earlySearch (realIssuedOf x) ∨
  ManySpend.Quick.realModelTraceGuard ch = false ∨
  ManySpend.Quick.realModelGuard4 ch = false ∨
  ManySpend.Quick.realModelNonDegenerateCheck ch = false

theorem refusedReal_imp_refused_or_bad (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (x : AttemptChallenge) (h : RefusedReal badPole x) :
    Refused fallback badPole x ∨ circleBad x.t0 ∨ circleBad x.t1 := by
  by_cases h0 : circleBad x.t0
  · exact Or.inr (Or.inl h0)
  · by_cases h1 : circleBad x.t1
    · exact Or.inr (Or.inr h1)
    · left
      have hch : toRealPublicChallenges7 x = toPublicChallenges7 fallback x :=
        toRealPublicChallenges7_eq_off_bad fallback x h0 h1
      have hiss : realIssuedOf x = issuedOf fallback x := by
        unfold realIssuedOf issuedOf; rw [hch]
      have hcirc : (realCircle false x.t0 = realCircle true x.t1) ↔
          (circleOf fallback x.t0 = circleOf fallback x.t1) := by
        rw [realCircle_eq_circleOf_off_bad false fallback x.t0 h0,
            realCircle_eq_circleOf_off_bad true fallback x.t1 h1]
      unfold RefusedReal at h
      unfold Refused
      dsimp only at h ⊢
      rw [hch, hiss, hcirc] at h
      exact h

/-- **Circle Coupling Lemma (Part iii, exact)**:
`failFrac (RefusedReal badPole) ≤ failFrac (Refused fallback badPole) + 2 * P^2 / P^4`. -/
theorem failFrac_refusedReal_le_exact (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31) :
    failFrac (RefusedReal badPole) ≤
      failFrac (Refused fallback badPole) + 2 * ((P : NNRat) ^ 2) / ((P : NNRat) ^ 4) := by
  have hmono : failFrac (RefusedReal badPole) ≤
      failFrac (fun x : AttemptChallenge =>
        Refused fallback badPole x ∨ circleBad x.t0 ∨ circleBad x.t1) :=
    failFrac_mono (RefusedReal badPole) _ (refusedReal_imp_refused_or_bad fallback badPole)
  have hu1 := failFrac_or_le (Refused fallback badPole)
    (fun x : AttemptChallenge => circleBad x.t0 ∨ circleBad x.t1)
  have hu2 := failFrac_or_le (fun x : AttemptChallenge => circleBad x.t0)
    (fun x : AttemptChallenge => circleBad x.t1)
  have ht0 : failFrac (fun x : AttemptChallenge => circleBad x.t0) =
      ((P : NNRat) ^ 2) / ((P : NNRat) ^ 4) := by
    rw [failFrac_of_t01 (fun t0 _ => circleBad t0),
        failFrac_prod_fst (A := QM31) (B := QM31) circleBad, circleBad_failFrac_eq]
  have ht1 : failFrac (fun x : AttemptChallenge => circleBad x.t1) =
      ((P : NNRat) ^ 2) / ((P : NNRat) ^ 4) := by
    rw [failFrac_of_t01 (fun _ t1 => circleBad t1),
        failFrac_prod_snd (A := QM31) (B := QM31) circleBad, circleBad_failFrac_eq]
  calc failFrac (RefusedReal badPole)
      ≤ failFrac (Refused fallback badPole) +
          (failFrac (fun x : AttemptChallenge => circleBad x.t0) +
           failFrac (fun x : AttemptChallenge => circleBad x.t1)) :=
        hmono.trans (hu1.trans (add_le_add le_rfl hu2))
    _ = failFrac (Refused fallback badPole) + 2 * ((P : NNRat) ^ 2) / ((P : NNRat) ^ 4) := by
        rw [ht0, ht1]; ring

/-- **Circle Coupling Lemma (Part iii, Lead Update 19:05 form)**:
`failFrac (RefusedReal badPole) ≤ failFrac (Refused fallback badPole) + 2 * (P^2 + 2) / P^4`. -/
theorem failFrac_refusedReal_le (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31) :
    failFrac (RefusedReal badPole) ≤
      failFrac (Refused fallback badPole) + 2 * ((P : NNRat) ^ 2 + 2) / ((P : NNRat) ^ 4) := by
  refine (failFrac_refusedReal_le_exact fallback badPole).trans ?_
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity))

/-! ## 6. Invariance of Post-Query Guards under `later` and `rho` -/

private theorem guards_irrel_challenge_eta {Ch : Type}
    (c : PTOP.GuardModel.Public Ch) (ch' : Ch) (eta' : QM31) :
    let c' := {c with challenge := ch', eta := eta'}
    (PTOP.GuardModel.traceGuard c ↔ PTOP.GuardModel.traceGuard c') ∧
    (PTOP.GuardModel.guard4Fixed c ↔ PTOP.GuardModel.guard4Fixed c') ∧
    (PTOP.GuardModel.NonDegenerate c ↔ PTOP.GuardModel.NonDegenerate c') := by
  intro c'
  have hbal : PTOP.GuardModel.balancedRaw c = PTOP.GuardModel.balancedRaw c' := by
    funext p r; rfl
  have htg : PTOP.GuardModel.traceGuard c ↔ PTOP.GuardModel.traceGuard c' := by
    unfold PTOP.GuardModel.traceGuard PTOP.GuardModel.covered
    simp only [hbal]
  have hown : PTOP.GuardModel.ownMatrix c = PTOP.GuardModel.ownMatrix c' := by
    funext i j; unfold PTOP.GuardModel.ownMatrix; simp only [hbal]
  have hownK : PTOP.GuardModel.ownK c = PTOP.GuardModel.ownK c' := by
    funext r j; unfold PTOP.GuardModel.ownK; simp only [hbal]
  have hgam : c.gamma = c'.gamma := rfl
  have hcc : PTOP.GuardModel.compensation c = PTOP.GuardModel.compensation c' := by
    funext lane
    unfold PTOP.GuardModel.compensation PTOP.GuardModel.gammaDet
    rw [hgam]
  have hsl : PTOP.GuardModel.semanticLinear c = PTOP.GuardModel.semanticLinear c' := by
    funext lane row round; unfold PTOP.GuardModel.semanticLinear; rfl
  have hpc : PTOP.GuardModel.polyCoefficient c = PTOP.GuardModel.polyCoefficient c' := by
    funext lane row round k; unfold PTOP.GuardModel.polyCoefficient; simp only [hsl]
  have hsp : PTOP.GuardModel.semanticPrefix c = PTOP.GuardModel.semanticPrefix c' := by
    funext row round; unfold PTOP.GuardModel.semanticPrefix; rfl
  have hse : PTOP.GuardModel.semantics c = PTOP.GuardModel.semantics c' := by
    funext lane row coord; unfold PTOP.GuardModel.semantics; simp only [hsp, hpc]
  have hin : PTOP.GuardModel.inactive c = PTOP.GuardModel.inactive c' := by
    funext row; rfl
  have hsem : PTOP.GuardModel.balancedSemantics c = PTOP.GuardModel.balancedSemantics c' := by
    funext lane row; unfold PTOP.GuardModel.balancedSemantics; simp only [hin, hse]
  have hcomp : PTOP.GuardModel.compensated c = PTOP.GuardModel.compensated c' := by
    funext l r
    unfold PTOP.GuardModel.compensated
    simp only [hcc, hsem]
  have hres : PTOP.GuardModel.semanticResidual c = PTOP.GuardModel.semanticResidual c' := by
    funext j
    unfold PTOP.GuardModel.semanticResidual
    simp only [hown, hbal, hcomp]
  have hinterp : PTOP.GuardModel.interpolation c = PTOP.GuardModel.interpolation c' := by
    funext f d q; rfl
  have himat : PTOP.GuardModel.interpolationMatrix c = PTOP.GuardModel.interpolationMatrix c' := by
    funext f i j
    unfold PTOP.GuardModel.interpolationMatrix
    simp only [hinterp]
  have hwt : PTOP.GuardModel.weightAtFixed c = PTOP.GuardModel.weightAtFixed c' := by
    funext kind row; rfl
  have hpw : PTOP.GuardModel.publicWeightFixed c = PTOP.GuardModel.publicWeightFixed c' := by
    funext j
    unfold PTOP.GuardModel.publicWeightFixed
    simp only [hwt]; rfl
  have hfw : PTOP.GuardModel.foldedWeightFixed c = PTOP.GuardModel.foldedWeightFixed c' := by
    funext j
    unfold PTOP.GuardModel.foldedWeightFixed
    simp only [hpw]; rfl
  have htc : PTOP.GuardModel.tailColumnFixed c = PTOP.GuardModel.tailColumnFixed c' := by
    funext j k
    unfold PTOP.GuardModel.tailColumnFixed
    simp only [hwt, hpw, hfw]; rfl
  have hftail : PTOP.GuardModel.familyTailFixed c = PTOP.GuardModel.familyTailFixed c' := by
    funext f ch d k
    unfold PTOP.GuardModel.familyTailFixed
    simp only [htc]; rfl
  have hrtail : PTOP.GuardModel.reducedTailFixed c = PTOP.GuardModel.reducedTailFixed c' := by
    funext f ch d
    unfold PTOP.GuardModel.reducedTailFixed
    simp only [himat, hinterp, hftail]
  have hmat : PTOP.GuardModel.matricesFixed c = PTOP.GuardModel.matricesFixed c' := by
    change PTOP.EndLink.GuardMatrices.mk
        (fun r => decide (PTOP.GuardModel.inactive c r))
        PTOP.GuardModel.paddingRows
        (fun j => PTOP.GuardModel.ownK c (PTOP.GuardModel.paddingRows j))
        (fun j => (PTOP.GuardModel.semanticCell j).1)
        (fun _ j => PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j))
        (PTOP.GuardModel.pair (c.gamma ^ 27))
        (PTOP.GuardModel.pair (c.gamma ^ 28))
        (PTOP.GuardModel.semanticResidual c)
        (fun family d => PTOP.GuardModel.interpolation c family d.val)
        (fun channel d => PTOP.GuardModel.reducedTailFixed c 0 channel (22 + d.val))
        (fun channel d => PTOP.GuardModel.reducedTailFixed c 1 channel (22 + d.val)) =
      PTOP.EndLink.GuardMatrices.mk
        (fun r => decide (PTOP.GuardModel.inactive c' r))
        PTOP.GuardModel.paddingRows
        (fun j => PTOP.GuardModel.ownK c' (PTOP.GuardModel.paddingRows j))
        (fun j => (PTOP.GuardModel.semanticCell j).1)
        (fun _ j => PTOP.GuardModel.balancedRaw c' 0 (PTOP.GuardModel.ownRows j))
        (PTOP.GuardModel.pair (c'.gamma ^ 27))
        (PTOP.GuardModel.pair (c'.gamma ^ 28))
        (PTOP.GuardModel.semanticResidual c')
        (fun family d => PTOP.GuardModel.interpolation c' family d.val)
        (fun channel d => PTOP.GuardModel.reducedTailFixed c' 0 channel (22 + d.val))
        (fun channel d => PTOP.GuardModel.reducedTailFixed c' 1 channel (22 + d.val))
    rw [hin, hownK, hbal, hgam, hres, hinterp, hrtail]
  have hg4 : PTOP.GuardModel.guard4Fixed c ↔ PTOP.GuardModel.guard4Fixed c' := by
    unfold PTOP.GuardModel.guard4Fixed; rw [hmat]
  exact ⟨htg, hg4, Iff.rfl⟩

theorem realModelGuards_irrel_later_rho (ch₁ ch₂ : PVSim.Causal.PublicChallenges7)
    (halpha : ch₁.alpha = ch₂.alpha)
    (hz0 : ch₁.z0 = ch₂.z0) (hz1 : ch₁.z1 = ch₂.z1)
    (hgamma : ch₁.gamma = ch₂.gamma) (hkappa : ch₁.kappa = ch₂.kappa)
    (ha0 : ch₁.alpha0 = ch₂.alpha0) (ha1 : ch₁.alpha1 = ch₂.alpha1)
    (hq : ch₁.queries = ch₂.queries) :
    ManySpend.Quick.realModelTraceGuard ch₁ = ManySpend.Quick.realModelTraceGuard ch₂ ∧
    ManySpend.Quick.realModelGuard4 ch₁ = ManySpend.Quick.realModelGuard4 ch₂ ∧
    ManySpend.Quick.realModelNonDegenerateCheck ch₁ =
      ManySpend.Quick.realModelNonDegenerateCheck ch₂ := by
  have heq_gen : ∀ (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
      (qp : Nat → QM31 × QM31) (fp : Nat → WideE × WideE),
      let c₁ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp ch₁
      let c₂ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp ch₂
      {c₁ with challenge := c₂.challenge, eta := c₂.eta} = c₂ := by
    intro g qp fp
    unfold PTOP.ComposeArithmetic22P.challengeOf22
    simp only [halpha, hz0, hz1, hgamma, hkappa, ha0, ha1, hq]
  have heq : {ManySpend.Quick.realIssued ch₁ with
      challenge := (ManySpend.Quick.realIssued ch₂).challenge,
      eta := (ManySpend.Quick.realIssued ch₂).eta} =
      ManySpend.Quick.realIssued ch₂ :=
    heq_gen _ _ _
  have h3 := guards_irrel_challenge_eta (ManySpend.Quick.realIssued ch₁)
    (ManySpend.Quick.realIssued ch₂).challenge (ManySpend.Quick.realIssued ch₂).eta
  rw [heq] at h3
  rcases h3 with ⟨htg, hg4, hnd⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold ManySpend.Quick.realModelTraceGuard; exact decide_eq_decide.mpr htg
  · unfold ManySpend.Quick.realModelGuard4; exact decide_eq_decide.mpr hg4
  · unfold ManySpend.Quick.realModelNonDegenerateCheck; exact decide_eq_decide.mpr hnd

#print axioms realCircle_eq_circleOf_off_bad
#print axioms realEqCircle_failFrac_eq
#print axioms toRealPublicChallenges7_eq_off_bad
#print axioms failFrac_refusedReal_le_exact
#print axioms failFrac_refusedReal_le
#print axioms realModelGuards_irrel_later_rho

end AspisCPT.Circle
