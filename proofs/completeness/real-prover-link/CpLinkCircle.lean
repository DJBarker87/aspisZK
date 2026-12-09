import PlatformWord
import AspisRefusalRealG34
import CausalArith4
import CausalTranscript5

/-!
# Circle Map Agreement, Guard `later`/`rho` Invariance, and Row-31 Query Embedding (`CpLinkCircle`)

Pure helper lemmas for `CpLinkRefusal`:
1. `realRep` ring homomorphisms with `CausalArith4` (`qa4`, `qn4`, `qs4`, `qm4`, `qpow4`)
   and `realRep_circleMap4`.
2. `pole_imp_im_eq_zero` and `circleSample4_eq_circleOf_of_im_ne_zero`: whenever
   `(realRep (Semantic.sample ans)).im ≠ 0`, the model's `circleSample4 second ans`
   agrees identically with G34's `circleOf fallback (realRep (Semantic.sample ans))`
   (for both `second = false` and `second = true` and any `fallback`).
3. `RefusedReal` (G34 `Refused` with the real `circleSample4` map) and exact equivalence
   `refusedReal_iff_refused_of_good` whenever `x.t0.im ≠ 0 ∧ x.t1.im ≠ 0`.
4. `realModelGuards_irrel_later_rho`: `realModelTraceGuard`, `realModelGuard4`, and
   `realModelNonDegenerateCheck` are invariant under changing `lambda`, `chi`, `later`, `rho`.
5. `scanPairs5_accepted_spec` and `queriesEmbOfList`: extracts `Fin 22 ↪ Fin (4 * 65536)`
   from any accepting `QueryReceipt5` with `List.ofFn (fun i => (emb i).val) = qs`.

32-bit compliant: no `System.Platform.numBits = 64`, no `PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace CpLink

open FieldInstance54
open AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Semantic
open ManySpend.Quick
open AspisG33.Generic AspisG34.Pin3

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. `realRep` Ring Homomorphisms with `CausalArith4` -/

theorem realRep_eq_limbs (q : Q4) : realRep q = limbsToQM31 q :=
  FieldInstanceVb.rep54 q

theorem m31Res_f4 (n : ℕ) : m31Res (f4 n) = (n : M31) := by
  rw [FieldInstanceVb.m31Res_cast]
  change ((n % P : ℕ) : M31) = (n : M31)
  have hP : (P : M31) = 0 := by simp [M31]
  have hdiv := Nat.div_add_mod n P
  have hcast : ((P * (n / P) + n % P : ℕ) : M31) = (n : M31) := congrArg Nat.cast hdiv
  push_cast at hcast
  simpa [hP] using hcast

theorem m31Res_fa4 (a b : F4) : m31Res (fa4 a b) = m31Res a + m31Res b := by
  unfold fa4; rw [m31Res_f4, FieldInstanceVb.m31Res_cast, FieldInstanceVb.m31Res_cast]; push_cast; rfl

theorem m31Res_fm4 (a b : F4) : m31Res (fm4 a b) = m31Res a * m31Res b := by
  unfold fm4; rw [m31Res_f4, FieldInstanceVb.m31Res_cast, FieldInstanceVb.m31Res_cast]; push_cast; rfl

theorem m31Res_fn4 (a : F4) : m31Res (fn4 a) = - m31Res a := by
  unfold fn4; rw [m31Res_f4, FieldInstanceVb.m31Res_cast]
  have hle : a.val ≤ P := le_of_lt a.isLt
  have hadd : ((P - a.val + a.val : ℕ) : M31) = (P : M31) := congrArg Nat.cast (Nat.sub_add_cancel hle)
  have hP : (P : M31) = 0 := by simp [M31]
  push_cast at hadd
  have h0 : ((P - a.val : ℕ) : M31) + (a.val : M31) = 0 := by simpa [hP] using hadd
  exact eq_neg_of_add_eq_zero_left h0

theorem m31Res_fs4 (a b : F4) : m31Res (fs4 a b) = m31Res a - m31Res b := by
  unfold fs4; rw [m31Res_fa4, m31Res_fn4, sub_eq_add_neg]

theorem realRep_zero : realRep Semantic.zero = 0 := by
  rw [realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, Semantic.zero]

theorem realRep_qone4 : realRep qone4 = 1 := by
  rw [realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, qone4]

theorem realRep_qa4 (a b : Q4) : realRep (qa4 a b) = realRep a + realRep b := by
  rw [realRep_eq_limbs, realRep_eq_limbs, realRep_eq_limbs]
  have hcoord : ∀ i : Fin 4, m31Res (qa4 a b i) = m31Res (a i) + m31Res (b i) := by
    intro i; exact m31Res_fa4 (a i) (b i)
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, hcoord]

theorem realRep_qn4 (a : Q4) : realRep (qn4 a) = - realRep a := by
  rw [realRep_eq_limbs, realRep_eq_limbs]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [limbsToQM31, qn4, m31Res_fn4]

theorem realRep_qs4 (a b : Q4) : realRep (qs4 a b) = realRep a - realRep b := by
  unfold qs4; rw [realRep_qa4, realRep_qn4, sub_eq_add_neg]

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
      ((1 - (realRep t) ^ 2) / (1 + (realRep t) ^ 2),
       (2 * realRep t) / (1 + (realRep t) ^ 2)) := by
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

/-! ## 2. `circleSample4` Agreement with `circleOf fallback` Off `t.im = 0` -/

theorem two_ne_zero_cm31 : (2 : CM31) ≠ 0 := by
  intro h
  have hre : (2 : M31) = 0 := congrArg QuadraticAlgebra.re h
  exact (by decide : (2 : M31) ≠ 0) hre

theorem pole_imp_im_eq_zero (t : QM31) (h : (1 : QM31) + t ^ 2 = 0) : t.im = 0 := by
  have hsq : t ^ 2 = ⟨t.re * t.re + qm31R * (t.im * t.im), t.re * t.im + t.im * t.re⟩ := by
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> simp <;> ring
  have him0 : t.re * t.im + t.im * t.re = 0 := by
    have := congrArg QuadraticAlgebra.im h
    rw [hsq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, zero_add] at this
    exact this
  have him : (2 : CM31) * t.re * t.im = 0 := by linear_combination him0
  by_contra hne
  have hre0 : t.re = 0 := by
    rcases mul_eq_zero.mp him with h2a | h_im
    · exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero_cm31
    · exact absurd h_im hne
  have hre : (1 : CM31) + qm31R * (t.im * t.im) = 0 := by
    have := congrArg QuadraticAlgebra.re h
    rw [hsq, hre0, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one] at this
    simpa using this
  have hr0 : qm31R ≠ 0 := by
    intro hz
    have : (2 : M31) = 0 := congrArg QuadraticAlgebra.re hz
    exact (by decide : (2 : M31) ≠ 0) this
  have hsq' : t.im * t.im = - qm31R⁻¹ := by
    have h1 : qm31R * (t.im * t.im) = -1 := eq_neg_of_add_eq_zero_right hre
    calc t.im * t.im = qm31R⁻¹ * (qm31R * (t.im * t.im)) := by rw [inv_mul_cancel_left₀ hr0]
      _ = qm31R⁻¹ * (-1) := by rw [h1]
      _ = - qm31R⁻¹ := by ring
  have hsq2 : (t.im * qm31R) ^ 2 = - qm31R := by
    calc (t.im * qm31R) ^ 2 = (t.im * t.im) * (qm31R * qm31R) := by ring
      _ = (- qm31R⁻¹) * (qm31R * qm31R) := by rw [hsq']
      _ = -(qm31R⁻¹ * qm31R) * qm31R := by ring
      _ = - qm31R := by rw [inv_mul_cancel₀ hr0]; ring
  exact cm31_neg_qm31R_not_isSquare ⟨t.im * qm31R, by simpa [pow_two] using hsq2.symm⟩

/-- Exact real-circle map matching `CausalArith4.circleSample4` on `t : QM31`. -/
def circleSample4OfQ (second : Bool) (t : Q4) : Circle4 :=
  (circleTry4 t).getD ((circleTry4 (fallbackParameter4 second)).getD (qone4, Semantic.zero))

def realCircleOf (second : Bool) (t : QM31) : QM31 × QM31 :=
  let c := circleSample4OfQ second (realRep.symm t)
  (realRep c.1, realRep c.2)

theorem circleSample4_eq_circleSample4OfQ (second : Bool) (ans : State) :
    circleSample4 second ans = circleSample4OfQ second (Semantic.sample ans) := rfl

theorem circleTry4_eq_some_of_im_ne_zero (t : Q4) (him : (realRep t).im ≠ 0) :
    circleTry4 t = some (circleMap4 t) := by
  have hden : (1 : QM31) + (realRep t) ^ 2 ≠ 0 :=
    fun h => him (pole_imp_im_eq_zero (realRep t) h)
  have h1 : qa4 qone4 (qm4 t t) ≠ Semantic.zero := by
    intro h
    apply hden
    have h' := congrArg realRep h
    rw [realRep_qa4, realRep_qone4, realRep_qm4, realRep_zero, ← sq] at h'
    exact h'
  have h2 : ¬ (t 2 = 0 ∧ t 3 = 0) := by
    rintro ⟨ht2, ht3⟩
    apply him
    rw [realRep_eq_limbs]
    ext
    · change m31Res (t 2) = 0; rw [ht2]; simp [FieldInstanceVb.m31Res_cast]
    · change m31Res (t 3) = 0; rw [ht3]; simp [FieldInstanceVb.m31Res_cast]
  unfold circleTry4
  simp [h1, h2]

/-- Whenever `t.im ≠ 0`, `realCircleOf second t = circleOf fallback t` for every `second` and `fallback`. -/
theorem realCircleOf_eq_circleOf_of_im_ne_zero (second : Bool) (fallback : QM31 × QM31)
    (t : QM31) (him : t.im ≠ 0) :
    realCircleOf second t = circleOf fallback t := by
  have hden : (1 : QM31) + t ^ 2 ≠ 0 := fun h => him (pole_imp_im_eq_zero t h)
  have him' : (realRep (realRep.symm t)).im ≠ 0 := by simpa using him
  unfold realCircleOf circleSample4OfQ
  rw [circleTry4_eq_some_of_im_ne_zero (realRep.symm t) him', Option.getD_some]
  rw [realRep_circleMap4 (realRep.symm t) (by simpa using hden)]
  simp only [Equiv.apply_symm_apply, circleOf, hden, ↓reduceIte]

/-- Direct form on raw `circleSample4`: whenever `(realRep (Semantic.sample ans)).im ≠ 0`,
`circleSample4 second ans` equals `(realRep.symm (circleOf fallback t).1, realRep.symm (circleOf fallback t).2)`. -/
theorem circleSample4_eq_circleOf_of_im_ne_zero (second : Bool) (fallback : QM31 × QM31)
    (ans : State) (him : (realRep (Semantic.sample ans)).im ≠ 0) :
    let t := realRep (Semantic.sample ans)
    let p := circleOf fallback t
    circleSample4 second ans = (realRep.symm p.1, realRep.symm p.2) := by
  intro t p
  have h := realCircleOf_eq_circleOf_of_im_ne_zero second fallback t him
  unfold realCircleOf at h
  have hsam : realRep.symm t = Semantic.sample ans := realRep.symm_apply_apply _
  rw [hsam] at h
  have hcs : circleSample4 second ans = circleSample4OfQ second (Semantic.sample ans) := rfl
  rw [hcs]
  apply Prod.ext
  · exact (realRep.symm_apply_eq.mpr (congrArg Prod.fst h).symm).symm
  · exact (realRep.symm_apply_eq.mpr (congrArg Prod.snd h).symm).symm

/-! ## 3. `RefusedReal` (Real Circle Map) and Guard Invariance under `later` and `rho` -/

/-- `PublicChallenges7` built from `AttemptChallenge` using the model's real circle map `circleSample4`. -/
def toRealPublicChallenges7 (x : AttemptChallenge) : PublicChallenges7 where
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

/-- Real challenge-side refusal predicate on `AttemptChallenge`: identical to G34's `Refused`,
except circle points use the model's actual `realCircleOf` / `circleSample4`. -/
def RefusedReal (badPole : QM31 → Finset QM31) (x : AttemptChallenge) : Prop :=
  let ch := toRealPublicChallenges7 x
  x.chi ∈ badPole x.lam ∨
  realCircleOf false x.t0 = realCircleOf true x.t1 ∨
  ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
  ¬ PTOP.GuardModel.early16 (realIssued ch) ∨
  ¬ PTOP.GuardModel.earlySearch (realIssued ch) ∨
  realModelTraceGuard ch = false ∨
  realModelGuard4 ch = false ∨
  realModelNonDegenerateCheck ch = false

theorem toRealPublicChallenges7_eq_of_im_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (h0 : x.t0.im ≠ 0) (h1 : x.t1.im ≠ 0) :
    toRealPublicChallenges7 x = toPublicChallenges7 fallback x := by
  have hz0 : circleSample4OfQ false (realRep.symm x.t0) =
      (realRep.symm (circleOf fallback x.t0).1, realRep.symm (circleOf fallback x.t0).2) := by
    have h := realCircleOf_eq_circleOf_of_im_ne_zero false fallback x.t0 h0
    unfold realCircleOf at h
    ext1
    · exact (realRep.symm_apply_eq).mpr (congrArg Prod.fst h).symm |>.symm
    · exact (realRep.symm_apply_eq).mpr (congrArg Prod.snd h).symm |>.symm
  have hz1 : circleSample4OfQ true (realRep.symm x.t1) =
      (realRep.symm (circleOf fallback x.t1).1, realRep.symm (circleOf fallback x.t1).2) := by
    have h := realCircleOf_eq_circleOf_of_im_ne_zero true fallback x.t1 h1
    unfold realCircleOf at h
    ext1
    · exact (realRep.symm_apply_eq).mpr (congrArg Prod.fst h).symm |>.symm
    · exact (realRep.symm_apply_eq).mpr (congrArg Prod.snd h).symm |>.symm
  unfold toRealPublicChallenges7 toPublicChallenges7
  simp only [hz0, hz1]

/-- Outside the circle rejection event (`x.t0.im = 0 ∨ x.t1.im = 0`), `RefusedReal` and G34's
`Refused fallback` are literally equivalent. -/
theorem refusedReal_iff_refused_of_good (fallback : QM31 × QM31)
    (badPole : QM31 → Finset QM31) (x : AttemptChallenge)
    (h0 : x.t0.im ≠ 0) (h1 : x.t1.im ≠ 0) :
    RefusedReal badPole x ↔ Refused fallback badPole x := by
  unfold RefusedReal Refused issuedOf
  rw [toRealPublicChallenges7_eq_of_im_ne_zero fallback x h0 h1,
      realCircleOf_eq_circleOf_of_im_ne_zero false fallback x.t0 h0,
      realCircleOf_eq_circleOf_of_im_ne_zero true fallback x.t1 h1]

/-- `realCircleOf false x.t0 = realCircleOf true x.t1` iff `circleSample4OfQ` agrees on `Q4`. -/
theorem realCircleOf_eq_iff_circleSample4OfQ (t0 t1 : QM31) :
    realCircleOf false t0 = realCircleOf true t1 ↔
      circleSample4OfQ false (realRep.symm t0) = circleSample4OfQ true (realRep.symm t1) := by
  unfold realCircleOf
  constructor
  · intro h
    have h1 := realRep.injective (congrArg Prod.fst h)
    have h2 := realRep.injective (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  · intro h; rw [h]

private theorem guards_irrel_challenge_eta {Ch : Type}
    (c : PTOP.GuardModel.Public Ch) (ch' : Ch) (eta' : QM31) :
    let c' := {c with challenge := ch', eta := eta'}
    (PTOP.GuardModel.traceGuard c ↔ PTOP.GuardModel.traceGuard c') ∧
    (PTOP.GuardModel.guard4Fixed c ↔ PTOP.GuardModel.guard4Fixed c') ∧
    (PTOP.GuardModel.NonDegenerate c ↔ PTOP.GuardModel.NonDegenerate c') := by
  intro c'
  have hbal : PTOP.GuardModel.balancedRaw c = PTOP.GuardModel.balancedRaw c' := by funext p r; rfl
  have htg : PTOP.GuardModel.traceGuard c ↔ PTOP.GuardModel.traceGuard c' := by
    unfold PTOP.GuardModel.traceGuard PTOP.GuardModel.covered; simp only [hbal]
  have hown : PTOP.GuardModel.ownMatrix c = PTOP.GuardModel.ownMatrix c' := by
    funext i j; unfold PTOP.GuardModel.ownMatrix; simp only [hbal]
  have hownK : PTOP.GuardModel.ownK c = PTOP.GuardModel.ownK c' := by
    funext r j; unfold PTOP.GuardModel.ownK; simp only [hbal]
  have hgam : c.gamma = c'.gamma := rfl
  have hcc : PTOP.GuardModel.compensation c = PTOP.GuardModel.compensation c' := by
    funext lane; unfold PTOP.GuardModel.compensation PTOP.GuardModel.gammaDet; rw [hgam]
  have hsl : PTOP.GuardModel.semanticLinear c = PTOP.GuardModel.semanticLinear c' := by
    funext lane row round; unfold PTOP.GuardModel.semanticLinear; rfl
  have hpc : PTOP.GuardModel.polyCoefficient c = PTOP.GuardModel.polyCoefficient c' := by
    funext lane row round k; unfold PTOP.GuardModel.polyCoefficient; simp only [hsl]
  have hsp : PTOP.GuardModel.semanticPrefix c = PTOP.GuardModel.semanticPrefix c' := by
    funext row round; unfold PTOP.GuardModel.semanticPrefix; rfl
  have hse : PTOP.GuardModel.semantics c = PTOP.GuardModel.semantics c' := by
    funext lane row coord; unfold PTOP.GuardModel.semantics; simp only [hsp, hpc]
  have hin : PTOP.GuardModel.inactive c = PTOP.GuardModel.inactive c' := by funext row; rfl
  have hsem : PTOP.GuardModel.balancedSemantics c = PTOP.GuardModel.balancedSemantics c' := by
    funext lane row; unfold PTOP.GuardModel.balancedSemantics; simp only [hin, hse]
  have hcomp : PTOP.GuardModel.compensated c = PTOP.GuardModel.compensated c' := by
    funext l r; unfold PTOP.GuardModel.compensated; simp only [hcc, hsem]
  have hres : PTOP.GuardModel.semanticResidual c = PTOP.GuardModel.semanticResidual c' := by
    funext j; unfold PTOP.GuardModel.semanticResidual; simp only [hown, hbal, hcomp]
  have hinterp : PTOP.GuardModel.interpolation c = PTOP.GuardModel.interpolation c' := by
    funext f d q; rfl
  have himat : PTOP.GuardModel.interpolationMatrix c = PTOP.GuardModel.interpolationMatrix c' := by
    funext f i j; unfold PTOP.GuardModel.interpolationMatrix; simp only [hinterp]
  have hwt : PTOP.GuardModel.weightAtFixed c = PTOP.GuardModel.weightAtFixed c' := by
    funext kind row; rfl
  have hpw : PTOP.GuardModel.publicWeightFixed c = PTOP.GuardModel.publicWeightFixed c' := by
    funext j; unfold PTOP.GuardModel.publicWeightFixed; simp only [hwt]; rfl
  have hfw : PTOP.GuardModel.foldedWeightFixed c = PTOP.GuardModel.foldedWeightFixed c' := by
    funext j; unfold PTOP.GuardModel.foldedWeightFixed; simp only [hpw]; rfl
  have htc : PTOP.GuardModel.tailColumnFixed c = PTOP.GuardModel.tailColumnFixed c' := by
    funext j k; unfold PTOP.GuardModel.tailColumnFixed; simp only [hwt, hpw, hfw]; rfl
  have hftail : PTOP.GuardModel.familyTailFixed c = PTOP.GuardModel.familyTailFixed c' := by
    funext f ch d k; unfold PTOP.GuardModel.familyTailFixed; simp only [htc]; rfl
  have hrtail : PTOP.GuardModel.reducedTailFixed c = PTOP.GuardModel.reducedTailFixed c' := by
    funext f ch d; unfold PTOP.GuardModel.reducedTailFixed; simp only [himat, hinterp, hftail]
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

/-- `realModelTraceGuard`, `realModelGuard4`, and `realModelNonDegenerateCheck` depend only on
`(alpha, z0, z1, gamma, kappa, alpha0, alpha1, queries)` — independent of `lambda`, `chi`,
`later`, and `rho`. -/
theorem realModelGuards_irrel_later_rho (ch₁ ch₂ : PublicChallenges7)
    (halpha : ch₁.alpha = ch₂.alpha)
    (hz0 : ch₁.z0 = ch₂.z0) (hz1 : ch₁.z1 = ch₂.z1)
    (hgamma : ch₁.gamma = ch₂.gamma) (hkappa : ch₁.kappa = ch₂.kappa)
    (ha0 : ch₁.alpha0 = ch₂.alpha0) (ha1 : ch₁.alpha1 = ch₂.alpha1)
    (hq : ch₁.queries = ch₂.queries) :
    realModelTraceGuard ch₁ = realModelTraceGuard ch₂ ∧
    realModelGuard4 ch₁ = realModelGuard4 ch₂ ∧
    realModelNonDegenerateCheck ch₁ = realModelNonDegenerateCheck ch₂ := by
  have heq_gen : ∀ (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
      (qp : Nat → QM31 × QM31) (fp : Nat → WideE × WideE),
      let c₁ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp ch₁
      let c₂ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp ch₂
      {c₁ with challenge := c₂.challenge, eta := c₂.eta} = c₂ := by
    intro g qp fp
    unfold PTOP.ComposeArithmetic22P.challengeOf22
    simp only [halpha, hz0, hz1, hgamma, hkappa, ha0, ha1, hq]
  have heq : {realIssued ch₁ with
      challenge := (realIssued ch₂).challenge,
      eta := (realIssued ch₂).eta} = realIssued ch₂ :=
    heq_gen _ _ _
  have h3 := guards_irrel_challenge_eta (realIssued ch₁)
    (realIssued ch₂).challenge (realIssued ch₂).eta
  rw [heq] at h3
  rcases h3 with ⟨htg, hg4, hnd⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold realModelTraceGuard; exact decide_eq_decide.mpr htg
  · unfold realModelGuard4; exact decide_eq_decide.mpr hg4
  · unfold realModelNonDegenerateCheck; exact decide_eq_decide.mpr hnd

/-! ## 4. Row-31 Query Sampler Acceptance Yields an Exact `Fin 22 ↪ Fin (4 * 65536)` -/

private theorem queryWords5_lt (s : State) : ∀ w ∈ queryWords5 s, w < 4 * 65536 := by
  intro w hw
  unfold queryWords5 at hw
  rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

private theorem scanWords5_inv :
    ∀ (ws qs : List Nat),
      (∀ w ∈ ws, w < 4 * 65536) →
      qs.Nodup → (∀ u ∈ qs, u < 4 * 65536) →
      let res := scanWords5 ws qs
      res.1.Nodup ∧ (∀ u ∈ res.1, u < 4 * 65536) ∧ (res.2 = true → res.1.length = 22)
  | [], qs, _, hnd, hlt => ⟨hnd, hlt, fun h => by cases h⟩
  | w :: ws, qs, hw, hnd, hlt => by
      dsimp only [scanWords5]
      split_ifs with hlen hmem
      · exact ⟨hnd, hlt, fun _ => hlen⟩
      · exact scanWords5_inv ws qs (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hnd hlt
      · have hnd' : (qs ++ [w]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab; exact hmem ha
        have hlt' : ∀ u ∈ qs ++ [w], u < 4 * 65536 := by
          intro u hu
          rcases List.mem_append.mp hu with hq | hw'
          · exact hlt u hq
          · simp only [List.mem_singleton] at hw'
            rw [hw']; exact hw w (List.mem_cons_self ..)
        exact scanWords5_inv ws (qs ++ [w])
          (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hnd' hlt'

private theorem scanPairs5_accepted_inv :
    ∀ (ps : List Pair5) (qs : List Nat) (st : State) (out : List Nat) (st' : State),
      qs.Nodup → (∀ u ∈ qs, u < 4 * 65536) →
      scanPairs5 ps qs st = .accepted out st' →
      out.length = 22 ∧ out.Nodup ∧ (∀ u ∈ out, u < 4 * 65536)
  | [], qs, st, out, st', hnd, hlt, h => by
      unfold scanPairs5 at h
      split_ifs at h with hlen
      · cases h; exact ⟨hlen, hnd, hlt⟩
  | p :: ps, qs, st, out, st', hnd, hlt, h => by
      unfold scanPairs5 at h
      have hinv := scanWords5_inv (queryWords5 p.squeezed) qs (queryWords5_lt p.squeezed) hnd hlt
      dsimp only at h
      split_ifs at h with hdone
      · cases h; exact ⟨hinv.2.2 hdone, hinv.1, hinv.2.1⟩
      · exact scanPairs5_accepted_inv ps _ p.advanced out st' hinv.1 hinv.2.1 h

/-- Any accepting `QueryReceipt5` produces 22 distinct query indices `< 4 * 65536`. -/
theorem queryReceipt5_accepted_spec (qr : QueryReceipt5) (qs : List Nat) (st : State)
    (h : qr.outcome = .accepted qs st) :
    qs.length = 22 ∧ qs.Nodup ∧ (∀ u ∈ qs, u < 4 * 65536) :=
  scanPairs5_accepted_inv qr.pairs [] qr.absorbed qs st List.nodup_nil (fun _ hx => by cases hx) h

/-- Convert a list of 22 distinct query indices `< 4 * 65536` into `Fin 22 ↪ Fin (4 * 65536)`
(falling back to `defaultQueries` on invalid lists). -/
def queriesEmbOfList (qs : List Nat) : Fin 22 ↪ Fin (4 * 65536) :=
  if h : qs.length = 22 ∧ qs.Nodup ∧ (∀ u ∈ qs, u < 4 * 65536) then
    { toFun := fun i => ⟨qs[i.val]'(by omega), h.2.2 _ (List.getElem_mem ..)⟩
      inj' := fun i j hij => by
        have hval : qs[i.val]'(by omega) = qs[j.val]'(by omega) := congrArg Fin.val hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff h.2.1).mp hval) }
  else
    defaultQueries

theorem list_ofFn_queriesEmbOfList (qs : List Nat)
    (h : qs.length = 22 ∧ qs.Nodup ∧ (∀ u ∈ qs, u < 4 * 65536)) :
    List.ofFn (fun i : Fin 22 => (queriesEmbOfList qs i).val) = qs := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, queriesEmbOfList, dif_pos h, Function.Embedding.coeFn_mk]

#print axioms realCircleOf_eq_circleOf_of_im_ne_zero
#print axioms circleSample4_eq_circleOf_of_im_ne_zero
#print axioms refusedReal_iff_refused_of_good
#print axioms realModelGuards_irrel_later_rho
#print axioms queryReceipt5_accepted_spec
#print axioms list_ofFn_queriesEmbOfList

end CpLink
end
