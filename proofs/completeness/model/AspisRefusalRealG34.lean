import QuickRealSatisfier
import GuardModelNonVacuityCharts
import GuardModelNonVacuityPadding
import AspisRefusalBoundG33
import AspisRefusalGenericG34

/-! # G34: Real-Event Refusal Bound on Frozen Pin (`pin3`)

Replaces G33's arithmetic-only summary lemmas with a theorem whose left-hand side is the REAL
refusal fraction over the finite challenge space `AttemptChallenge` (`lam, chi, alpha, t0, t1,
gamma, kappa, alpha0, alpha1, queries : Fin 22 ↪ Fin 262144`):

1. `AttemptChallenge`, `toPublicChallenges7`, `issuedOf`, `Refused`: concrete finite challenge space
   and real refusal predicate (disjunction of `pole`, `eqCircle`, `ExtraFullRank`, `early16`,
   `earlySearch`, `realModelTraceGuard = false`, `realModelGuard4 = false`,
   `realModelNonDegenerateCheck = false`), with proved equivalence `refused_iff_real_guards`.
2. Eight real-event guards CLOSED unconditionally on `AttemptChallenge` (no witness hypotheses,
   no free-number premises):
   - `row0Inactive_real_failFrac_eq_zero` (`= 0`)
   - `g4e_f0_chart_real_failFrac_eq_zero` (`= 0`, via `nativeLineNode_injective_fin262144`)
   - `g4e_f1_chart_real_failFrac_le` (`≤ 693 / 262143`, via `cheb2_nativeLineNode_injective_fin65536`
     and G33's `coset4_pin3_fail_fraction`)
   - `nonDegenerate_real_failFrac_le` (`≤ 2 / P^4`)
   - `g4c_real_failFrac_eq` (`= 1 / P^4`)
   - `eqCircle_real_failFrac_le` (`≤ 3 / P^4`)
   - `pole_real_failFrac_le` (`≤ 4096 / P^4`)
   - `extraMask_real_failFrac_le` (`≤ 42 / P`)
3. `real_perAttempt_refusal_union_bound`: bounds `failFrac (Refused fallback badPole)` by
   `closedRefusalBound` (`≤ 3 / 1000`) plus SEVEN explicit individual real-event `failFrac` terms
   for the remaining open guards (`early16`, `earlySearch`, `traceGuard`, `G4a`, `G4b`, `G4d`,
   `G4eTailPass`).
4. `real_eightAttempt_refusal_bound`: over the product space `Fin 8 → AttemptChallenge`
   (eight independent uniform challenge tuples, stated explicitly in the type), proves
   `failFrac (AllEightRefused) ≤ p ^ 8`. The transport from the random oracle to this product law
   is a separate open step and has no number attached here. -/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section
open scoped BigOperators
open Finset

namespace AspisG34.Pin3

open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. Finite per-attempt challenge tuple space `AttemptChallenge` -/

/-- Full per-attempt public challenge tuple drawn in an honest attempt at frozen `pin3`:
- `(lam, chi)` (rows 0, 1)
- `alpha : Fin 10 → QM31` (rows 15..24)
- `(t0, t1) : QM31 × QM31` (rational circle parameters for `z0, z1`, rows 25, 26)
- `gamma, kappa, alpha0, alpha1 : WideE` (rows 27..30)
- `queries : Fin 22 ↪ Fin 262144` (22 distinct query indices, row 31). -/
structure AttemptChallenge where
  lam     : QM31
  chi     : QM31
  alpha   : Fin 10 → QM31
  t0      : QM31
  t1      : QM31
  gamma   : WideE
  kappa   : WideE
  alpha0  : WideE
  alpha1  : WideE
  queries : Fin 22 ↪ Fin (4 * 65536)

/-- Grouped product carrier for clean Fintype, projection, and Fubini transport. -/
abbrev ChallengeCarrier :=
  (QM31 × QM31) ×
  (Fin 10 → QM31) ×
  (QM31 × QM31) ×
  WideE ×
  (WideE × WideE) ×
  WideE ×
  (Fin 22 ↪ Fin (4 * 65536))

def attemptEquivCarrier : _root_.Equiv AttemptChallenge ChallengeCarrier where
  toFun x := ((x.lam, x.chi), x.alpha, (x.t0, x.t1), x.gamma, (x.kappa, x.alpha0), x.alpha1, x.queries)
  invFun p :=
    { lam := p.1.1
      chi := p.1.2
      alpha := p.2.1
      t0 := p.2.2.1.1
      t1 := p.2.2.1.2
      gamma := p.2.2.2.1
      kappa := p.2.2.2.2.1.1
      alpha0 := p.2.2.2.2.1.2
      alpha1 := p.2.2.2.2.2.1
      queries := p.2.2.2.2.2.2 }
  left_inv x := by cases x; rfl
  right_inv p := by
    rcases p with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, _⟩
    rfl

instance : Fintype AttemptChallenge := Fintype.ofEquiv ChallengeCarrier attemptEquivCarrier.symm

def defaultQueries : Fin 22 ↪ Fin (4 * 65536) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

instance : Nonempty (Fin 22 ↪ Fin (4 * 65536)) := ⟨defaultQueries⟩

instance : Nonempty AttemptChallenge :=
  ⟨⟨0, 0, fun _ => 0, 0, 0, 0, 0, 0, 0, defaultQueries⟩⟩

/-! ### Clean single-component projection helpers on `AttemptChallenge` -/

theorem failFrac_dec_irrel {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    @failFrac α _ P d₁ = @failFrac α _ P d₂ := by
  unfold failFrac
  congr 2
  congr 1
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter]

theorem failFrac_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    @failFrac α _ P d₁ = ((@Finset.filter α P d₂ Finset.univ).card : NNRat) / (Fintype.card α : NNRat) := by
  rw [failFrac_dec_irrel P d₁ d₂]
  rfl

theorem failFrac_of_lamChi (P : QM31 → QM31 → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.lam x.chi)]
    [d₂ : DecidablePred (fun p : QM31 × QM31 => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.lam x.chi) d₁ =
      @failFrac (QM31 × QM31) _ (fun p => P p.1 p.2) d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ (x.lam, x.chi))]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_fst (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun p => P p.1 p.2)
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans (failFrac_dec_irrel _ _ _))

theorem failFrac_of_alpha (P : (Fin 10 → QM31) → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.alpha)]
    [d₂ : DecidablePred P] :
    @failFrac AttemptChallenge _ (fun x => P x.alpha) d₁ = @failFrac _ _ P d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ x.alpha)]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_snd (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.1)
  have h2 := failFrac_prod_fst (A := Fin 10 → QM31)
    (B := (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    P
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans ((failFrac_dec_irrel _ _ _).trans (h2.trans (failFrac_dec_irrel _ _ _))))

theorem failFrac_of_t01 (P : QM31 → QM31 → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.t0 x.t1)]
    [d₂ : DecidablePred (fun p : QM31 × QM31 => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.t0 x.t1) d₁ =
      @failFrac (QM31 × QM31) _ (fun p => P p.1 p.2) d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ (x.t0, x.t1))]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_snd (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.1.1 q.2.1.2)
  have h2 := failFrac_prod_snd (A := Fin 10 → QM31)
    (B := (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.1.1 q.1.2)
  have h3 := failFrac_prod_fst (A := QM31 × QM31)
    (B := WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun p => P p.1 p.2)
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans ((failFrac_dec_irrel _ _ _).trans
    (h2.trans ((failFrac_dec_irrel _ _ _).trans (h3.trans (failFrac_dec_irrel _ _ _))))))

theorem failFrac_of_gamma (P : WideE → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.gamma)]
    [d₂ : DecidablePred P] :
    @failFrac AttemptChallenge _ (fun x => P x.gamma) d₁ = @failFrac _ _ P d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ x.gamma)]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_snd (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.1)
  have h2 := failFrac_prod_snd (A := Fin 10 → QM31)
    (B := (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.1)
  have h3 := failFrac_prod_snd (A := QM31 × QM31)
    (B := WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.1)
  have h4 := failFrac_prod_fst (A := WideE)
    (B := (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    P
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans ((failFrac_dec_irrel _ _ _).trans
    (h2.trans ((failFrac_dec_irrel _ _ _).trans (h3.trans ((failFrac_dec_irrel _ _ _).trans
      (h4.trans (failFrac_dec_irrel _ _ _))))))))

theorem failFrac_of_kappaAlpha0 (P : WideE → WideE → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.kappa x.alpha0)]
    [d₂ : DecidablePred (fun p : WideE × WideE => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.kappa x.alpha0) d₁ =
      @failFrac (WideE × WideE) _ (fun p => P p.1 p.2) d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ (x.kappa, x.alpha0))]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_snd (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.2.1.1 q.2.2.2.1.2)
  have h2 := failFrac_prod_snd (A := Fin 10 → QM31)
    (B := (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.1.1 q.2.2.1.2)
  have h3 := failFrac_prod_snd (A := QM31 × QM31)
    (B := WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.1.1 q.2.1.2)
  have h4 := failFrac_prod_snd (A := WideE)
    (B := (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.1.1 q.1.2)
  have h5 := failFrac_prod_fst (A := WideE × WideE)
    (B := WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun p => P p.1 p.2)
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans ((failFrac_dec_irrel _ _ _).trans
    (h2.trans ((failFrac_dec_irrel _ _ _).trans (h3.trans ((failFrac_dec_irrel _ _ _).trans
      (h4.trans ((failFrac_dec_irrel _ _ _).trans (h5.trans (failFrac_dec_irrel _ _ _))))))))))

theorem failFrac_of_queries (P : (Fin 22 ↪ Fin (4 * 65536)) → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.queries)]
    [d₂ : DecidablePred P] :
    @failFrac AttemptChallenge _ (fun x => P x.queries) d₁ = @failFrac _ _ P d₂ := by
  rw [failFrac_dec_irrel _ d₁ (fun x => d₂ x.queries)]
  rw [← failFrac_equiv attemptEquivCarrier.symm]
  have h1 := failFrac_prod_snd (A := QM31 × QM31)
    (B := (Fin 10 → QM31) × (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.2.2.2)
  have h2 := failFrac_prod_snd (A := Fin 10 → QM31)
    (B := (QM31 × QM31) × WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.2.2)
  have h3 := failFrac_prod_snd (A := QM31 × QM31)
    (B := WideE × (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2.2)
  have h4 := failFrac_prod_snd (A := WideE)
    (B := (WideE × WideE) × WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2.2)
  have h5 := failFrac_prod_snd (A := WideE × WideE)
    (B := WideE × (Fin 22 ↪ Fin (4 * 65536)))
    (fun q => P q.2)
  have h6 := failFrac_prod_snd (A := WideE)
    (B := Fin 22 ↪ Fin (4 * 65536))
    P
  exact (failFrac_dec_irrel _ _ _).trans (h1.trans ((failFrac_dec_irrel _ _ _).trans
    (h2.trans ((failFrac_dec_irrel _ _ _).trans (h3.trans ((failFrac_dec_irrel _ _ _).trans
      (h4.trans ((failFrac_dec_irrel _ _ _).trans (h5.trans ((failFrac_dec_irrel _ _ _).trans
        (h6.trans (failFrac_dec_irrel _ _ _))))))))))))

/-! ## 2. Mapping `AttemptChallenge` to `PublicChallenges7` and `realIssued` -/

def toPublicChallenges7 (fallback : QM31 × QM31) (x : AttemptChallenge) :
    PVSim.Causal.PublicChallenges7 where
  lambda := realRep.symm x.lam
  chi := realRep.symm x.chi
  later := []
  alpha := List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))
  z0 := let p := circleOf fallback x.t0; (realRep.symm p.1, realRep.symm p.2)
  z1 := let p := circleOf fallback x.t1; (realRep.symm p.1, realRep.symm p.2)
  gamma := PTOP.Satisfier.ext.symm x.gamma
  kappa := PTOP.Satisfier.ext.symm x.kappa
  alpha0 := PTOP.Satisfier.ext.symm x.alpha0
  alpha1 := PTOP.Satisfier.ext.symm x.alpha1
  queries := List.ofFn (fun i : Fin 22 => (x.queries i).val)
  rho := realRep.symm 0

def issuedOf (fallback : QM31 × QM31) (x : AttemptChallenge) :
    PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  ManySpend.Quick.realIssued (toPublicChallenges7 fallback x)

theorem issuedOf_alpha (fallback : QM31 × QM31) (x : AttemptChallenge) (i : Fin 10) :
    (issuedOf fallback x).alpha i = x.alpha i := by
  unfold issuedOf
  change realRep ((List.ofFn (fun j : Fin 10 => realRep.symm (x.alpha j))).getD i.val _) = x.alpha i
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem issuedOf_gamma (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).gamma = x.gamma := by
  unfold issuedOf
  change PTOP.Satisfier.ext (PTOP.Satisfier.ext.symm x.gamma) = x.gamma
  exact PTOP.Satisfier.ext.apply_symm_apply x.gamma

theorem issuedOf_kappa (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).kappa = x.kappa := by
  unfold issuedOf
  change PTOP.Satisfier.ext (PTOP.Satisfier.ext.symm x.kappa) = x.kappa
  exact PTOP.Satisfier.ext.apply_symm_apply x.kappa

theorem issuedOf_alpha0 (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).alpha0 = x.alpha0 := by
  unfold issuedOf
  change PTOP.Satisfier.ext (PTOP.Satisfier.ext.symm x.alpha0) = x.alpha0
  exact PTOP.Satisfier.ext.apply_symm_apply x.alpha0

theorem issuedOf_queries (fallback : QM31 × QM31) (x : AttemptChallenge) (i : Fin 22) :
    (issuedOf fallback x).queries i = (x.queries i).val := by
  unfold issuedOf
  change (List.ofFn (fun j : Fin 22 => (x.queries j).val)).getD i.val 0 = (x.queries i).val
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem issuedOf_node (fallback : QM31 × QM31) (x : AttemptChallenge) (n : Nat) :
    (issuedOf fallback x).node n = algebraMap M31 WideE (nativeLineNode n) := by
  unfold issuedOf
  exact quick_node_embedding PTOP.R2L.Compile.unissuedPublic realRep PTOP.Satisfier.ext
    (toPublicChallenges7 fallback x) n

/-! ## 3. Exact `ExtraFullRank` predicate and closed `≤ 42 / P` bound on `AttemptChallenge` -/

/-- Exact model of `prover.extra_mask_full_rank a b`: the `4 × 5` M31 limb matrix of
`[a^15, b^2, b^3, b^18, b^19]` has rank 4. -/
def ExtraFullRank (a b : QM31) : Prop :=
  (Matrix.of (fun (i : Fin 4) (j : Fin 5) =>
    PTOP.GuardModel.limb (![a ^ 15, b ^ 2, b ^ 3, b ^ 18, b ^ 19] j) i)).rank = 4

theorem qmul4_limb (x y : QM31) :
    qmul4 (PTOP.GuardModel.limb x) (PTOP.GuardModel.limb y) = PTOP.GuardModel.limb (x * y) := by
  funext i
  fin_cases i <;>
    simp [qmul4, PTOP.GuardModel.limb, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qm31R] <;>
    ring

theorem qpow4_limb (x : QM31) : ∀ n : ℕ,
    qpow4 (PTOP.GuardModel.limb x) n = PTOP.GuardModel.limb (x ^ n)
  | 0 => by
    funext i
    fin_cases i <;>
      simp [qpow4, qone4, PTOP.GuardModel.limb, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | n + 1 => by
    rw [qpow4, qpow4_limb x n, qmul4_limb, pow_succ]

theorem not_extraFullRank_imp_det_zero (a b : QM31) (h : ¬ ExtraFullRank a b) :
    (extraBMinorAt (PTOP.GuardModel.limb b)).det = 0 := by
  set A := Matrix.of (fun (i : Fin 4) (j : Fin 5) =>
    PTOP.GuardModel.limb (![a ^ 15, b ^ 2, b ^ 3, b ^ 18, b ^ 19] j) i)
  have hle : A.rank ≤ 4 := by
    simpa using Matrix.rank_le_card_height A
  have hlt : A.rank < 4 := lt_of_le_of_ne hle h
  have hsub : A.submatrix id (![1, 2, 3, 4] : Fin 4 → Fin 5) =
      extraBMinorAt (PTOP.GuardModel.limb b) := by
    ext i j
    fin_cases j
    · change PTOP.GuardModel.limb (b ^ 2) i = qpow4 (PTOP.GuardModel.limb b) 2 i
      rw [qpow4_limb]
    · change PTOP.GuardModel.limb (b ^ 3) i = qpow4 (PTOP.GuardModel.limb b) 3 i
      rw [qpow4_limb]
    · change PTOP.GuardModel.limb (b ^ 18) i = qpow4 (PTOP.GuardModel.limb b) 18 i
      rw [qpow4_limb]
    · change PTOP.GuardModel.limb (b ^ 19) i = qpow4 (PTOP.GuardModel.limb b) 19 i
      rw [qpow4_limb]
  by_contra hd
  rw [← hsub] at hd
  have hu : IsUnit (A.submatrix id (![1, 2, 3, 4] : Fin 4 → Fin 5)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr := Matrix.rank_of_isUnit _ hu
  have hs := Matrix.rank_submatrix_le A id (![1, 2, 3, 4] : Fin 4 → Fin 5)
  rw [hr, Fintype.card_fin] at hs
  omega

def qm31EquivLimbs : _root_.Equiv QM31 (Fin 4 → M31) where
  toFun := PTOP.GuardModel.limb
  invFun w := ⟨⟨w 0, w 1⟩, ⟨w 2, w 3⟩⟩
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv w := by funext i; fin_cases i <;> rfl

def fin10LastEquiv : _root_.Equiv (Fin 10 → QM31) (QM31 × (Fin 9 → QM31)) where
  toFun f := (f ⟨9, by omega⟩, fun i => f ⟨i.val, by omega⟩)
  invFun p i := if h : i.val < 9 then p.2 ⟨i.val, h⟩ else p.1
  left_inv f := by
    funext i
    by_cases h : i.val < 9
    · simp [h]
    · have hi : i = ⟨9, by omega⟩ := Fin.ext (show i.val = 9 by have := i.isLt; omega)
      simp [hi]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i; simp [i.isLt]

theorem extraMask_real_failFrac_le :
    failFrac (fun x : AttemptChallenge => ¬ ExtraFullRank (x.alpha 8) (x.alpha 9)) ≤
      (42 : NNRat) / (FieldInstance54.P : NNRat) := by
  have hmono : failFrac (fun x : AttemptChallenge => ¬ ExtraFullRank (x.alpha 8) (x.alpha 9)) ≤
      failFrac (fun x : AttemptChallenge => (extraBMinorAt (PTOP.GuardModel.limb (x.alpha 9))).det = 0) :=
    failFrac_mono _ _ fun x hx => not_extraFullRank_imp_det_zero (x.alpha 8) (x.alpha 9) hx
  refine hmono.trans ?_
  rw [failFrac_of_alpha (fun a => (extraBMinorAt (PTOP.GuardModel.limb (a 9))).det = 0)]
  rw [← failFrac_equiv fin10LastEquiv.symm]
  have hlast : ∀ q : QM31 × (Fin 9 → QM31),
      (fin10LastEquiv.symm q) 9 = q.1 := fun q => by
    change (if h : (9 : ℕ) < 9 then q.2 ⟨9, h⟩ else q.1) = q.1
    simp
  have hcongr1 : failFrac (fun q : QM31 × (Fin 9 → QM31) =>
      (extraBMinorAt (PTOP.GuardModel.limb ((fin10LastEquiv.symm q) 9))).det = 0) =
      failFrac (fun q : QM31 × (Fin 9 → QM31) =>
        (extraBMinorAt (PTOP.GuardModel.limb q.1)).det = 0) :=
    failFrac_congr _ _ fun q => by rw [hlast q]
  rw [hcongr1]
  have hfst := failFrac_prod_fst (A := QM31) (B := Fin 9 → QM31)
      (fun b => (extraBMinorAt (PTOP.GuardModel.limb b)).det = 0)
  rw [(failFrac_dec_irrel _ _ _).trans hfst]
  rw [← failFrac_equiv qm31EquivLimbs.symm]
  have hcongr2 : failFrac (fun w : Fin 4 → M31 =>
      (extraBMinorAt (PTOP.GuardModel.limb (qm31EquivLimbs.symm w))).det = 0) =
      failFrac (fun w : Fin 4 → M31 => (extraBMinorAt w).det = 0) :=
    failFrac_congr _ _ fun w => by
      have hlimb : PTOP.GuardModel.limb (qm31EquivLimbs.symm w) = w :=
        qm31EquivLimbs.apply_symm_apply w
      rw [hlimb]
  rw [hcongr2]
  exact (failFrac_dec_irrel _ _ _).trans_le (extraBMinor_zero_failFrac FieldInstance54.m31PrimeFact)

/-! ## 4. Injectivity of `nativeLineNode` on `Fin 2^18` and `cheb2 ∘ nativeLineNode` on `Fin 2^16` -/

theorem rev18_eq_binSum (n : ℕ) :
    Native.rev18 n = binSum 18 (fun i => n.testBit (17 - i.val)) := by
  unfold Native.rev18 binSum
  let revEquiv : _root_.Equiv (Fin 18) (Fin 18) :=
    { toFun := fun i => ⟨17 - i.val, by omega⟩
      invFun := fun i => ⟨17 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  refine Fintype.sum_equiv revEquiv _ _ fun i => ?_
  have h1 : 17 - (17 - i.val) = i.val := by omega
  simp [revEquiv, h1]

theorem rev18_lt (n : ℕ) : Native.rev18 n < 2 ^ 18 := by
  rw [rev18_eq_binSum]
  exact binSum_lt 18 _

theorem rev18_injective {a b : ℕ} (ha : a < 2 ^ 18) (hb : b < 2 ^ 18)
    (h : Native.rev18 a = Native.rev18 b) : a = b := by
  rw [rev18_eq_binSum, rev18_eq_binSum] at h
  have hbits := binSum_inj 18 _ _ h
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 18
  · have := congrFun hbits ⟨17 - k, by omega⟩
    simpa [show 17 - (17 - k) = k by omega] using this
  · have ha0 : a.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb0 : b.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha0, hb0]

theorem rev18_four_mul_lt (k : ℕ) : Native.rev18 (4 * k) < 2 ^ 16 := by
  have heq : Native.rev18 (4 * k) = binSum 16 (fun i => k.testBit (15 - i.val)) := by
    rw [rev18_eq_binSum]
    unfold binSum
    change (∑ i : Fin (16 + 2), if (4 * k).testBit (17 - i.val) then 2 ^ i.val else 0) = _
    rw [Fin.sum_univ_add]
    have hlow : ∀ i : Fin 16,
        (4 * k).testBit (17 - i.val) = k.testBit (15 - i.val) := by
      intro i
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hsub : 17 - i.val = 2 + (15 - i.val) := by omega
      rw [hsub, pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_div_mul_left _ _ (by omega : 0 < 4)]
    have hhi : ∑ i : Fin 2, (if (4 * k).testBit (17 - (16 + i.val)) then 2 ^ (16 + i.val) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have htb : (4 * k).testBit (17 - (16 + i.val)) = false := by
        fin_cases i
        · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
        · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
      simp [htb]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun i _ => by rw [hlow i]
  rw [heq]
  exact binSum_lt 16 _

theorem circleGen_pow_ne_zero (e : ℕ) : circleGen ^ e ≠ 0 := by
  intro h0
  have hn := circleGen_pow_norm e
  rw [h0] at hn
  simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, mul_zero, add_zero] at hn
  exact (by decide : (0 : M31) ≠ 1) hn

theorem circleGen_pow_re_eq_imp_dvd (a b : ℕ) (h : (circleGen ^ a).re = (circleGen ^ b).re) :
    (b ≤ a ∧ 2 ^ 31 ∣ (a - b)) ∨ (a ≤ b ∧ 2 ^ 31 ∣ (b - a)) ∨ 2 ^ 31 ∣ (a + b) := by
  set u := circleGen ^ a
  set v := circleGen ^ b
  have hu := circleGen_pow_norm a
  have hv := circleGen_pow_norm b
  have him_sq : u.im * u.im = v.im * v.im := by
    have : u.re * u.re + u.im * u.im = v.re * v.re + v.im * v.im := hu.trans hv.symm
    rw [h] at this
    exact add_left_cancel this
  have him_or : u.im = v.im ∨ u.im = -v.im := by
    have hfac : (u.im - v.im) * (u.im + v.im) = 0 := by linear_combination him_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases him_or with him | him
  · have huv : circleGen ^ a = circleGen ^ b := QuadraticAlgebra.ext h him
    rcases le_total b a with hle | hle
    · left
      refine ⟨hle, ?_⟩
      by_contra hndvd
      have hne1 := circleGen_pow_ne_one_of_not_dvd hndvd
      have hmul : circleGen ^ b * circleGen ^ (a - b) = circleGen ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact huv
      exact hne1 (mul_left_cancel₀ (circleGen_pow_ne_zero b) hmul)
    · right; left
      refine ⟨hle, ?_⟩
      by_contra hndvd
      have hne1 := circleGen_pow_ne_one_of_not_dvd hndvd
      have hmul : circleGen ^ a * circleGen ^ (b - a) = circleGen ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact huv.symm
      exact hne1 (mul_left_cancel₀ (circleGen_pow_ne_zero a) hmul)
  · right; right
    by_contra hndvd
    have hne1 := circleGen_pow_ne_one_of_not_dvd hndvd
    have hprod1 : circleGen ^ (a + b) = 1 := by
      rw [pow_add]
      apply QuadraticAlgebra.ext
      · change (u * v).re = 1
        rw [cm31_re_mul, h, him]
        linear_combination hv
      · change (u * v).im = 0
        rw [cm31_im_mul, h, him]
        ring
    exact hne1 hprod1

theorem nativeLineNode_eq_circleGen_re (n : ℕ) :
    nativeLineNode n = (circleGen ^ (2048 + 8192 * Native.rev18 n)).re := by
  have hexp : (1024 + 4096 * Native.rev18 n) * 2 = 2048 + 8192 * Native.rev18 n := by ring
  rw [nativeLineNode_eq_sq_re, circlePower_eq_pow, ← pow_mul, hexp]

theorem cheb2_nativeLineNode_eq_circleGen_re (n : ℕ) :
    let u := nativeLineNode n
    2 * (2 * u * u - 1) * (2 * u * u - 1) - 1 =
      (circleGen ^ (8192 + 32768 * Native.rev18 n)).re := by
  dsimp only
  set z := circleGen ^ (2048 + 8192 * Native.rev18 n)
  have hz_norm : z.re * z.re + z.im * z.im = 1 := circleGen_pow_norm _
  have hu : nativeLineNode n = z.re := nativeLineNode_eq_circleGen_re n
  have hc1 : 2 * z.re * z.re - 1 = (z ^ 2).re := by
    rw [sq, sq_re_of_norm z hz_norm]
  have hz2_norm : (z ^ 2).re * (z ^ 2).re + (z ^ 2).im * (z ^ 2).im = 1 := by
    rw [sq]; exact cm31_mul_norm z z hz_norm hz_norm
  have hc2 : 2 * (z ^ 2).re * (z ^ 2).re - 1 = ((z ^ 2) ^ 2).re := by
    rw [sq (z ^ 2), sq_re_of_norm (z ^ 2) hz2_norm]
  have hexp : (2048 + 8192 * Native.rev18 n) * (2 * 2) = 8192 + 32768 * Native.rev18 n := by ring
  have hpow : (z ^ 2) ^ 2 = circleGen ^ (8192 + 32768 * Native.rev18 n) := by
    rw [show z = circleGen ^ (2048 + 8192 * Native.rev18 n) from rfl, ← pow_mul, ← pow_mul, hexp]
  rw [hu, hc1, hc2, hpow]

/-- `nativeLineNode` is strictly injective on `Fin (4 * 65536)` (`Fin 262144`). -/
theorem nativeLineNode_injective_fin262144 :
    Function.Injective (fun n : Fin (4 * 65536) => nativeLineNode n.val) := by
  intro a b h
  dsimp only at h
  rw [nativeLineNode_eq_circleGen_re, nativeLineNode_eq_circleGen_re] at h
  have hdvd := circleGen_pow_re_eq_imp_dvd _ _ h
  have hra := rev18_lt a.val
  have hrb := rev18_lt b.val
  rcases hdvd with ⟨hle, ⟨k, hk⟩⟩ | ⟨hle, ⟨k, hk⟩⟩ | ⟨k, hk⟩
  · have hrev : Native.rev18 a.val = Native.rev18 b.val := by omega
    exact Fin.ext (rev18_injective a.isLt b.isLt hrev)
  · have hrev : Native.rev18 a.val = Native.rev18 b.val := by omega
    exact Fin.ext (rev18_injective a.isLt b.isLt hrev)
  · omega

/-- `cheb2 (nativeLineNode (4 * k))` is strictly injective on `k : Fin 65536`. -/
theorem cheb2_nativeLineNode_injective_fin65536 :
    Function.Injective (fun k : Fin 65536 =>
      let u := nativeLineNode (4 * k.val)
      2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) := by
  intro a b h
  dsimp only at h
  rw [cheb2_nativeLineNode_eq_circleGen_re, cheb2_nativeLineNode_eq_circleGen_re] at h
  have hdvd := circleGen_pow_re_eq_imp_dvd _ _ h
  have hra := rev18_four_mul_lt a.val
  have hrb := rev18_four_mul_lt b.val
  have ha4 : 4 * a.val < 2 ^ 18 := by omega
  have hb4 : 4 * b.val < 2 ^ 18 := by omega
  rcases hdvd with ⟨hle, ⟨k, hk⟩⟩ | ⟨hle, ⟨k, hk⟩⟩ | ⟨k, hk⟩
  · have hrev : Native.rev18 (4 * a.val) = Native.rev18 (4 * b.val) := by omega
    have h4eq := rev18_injective ha4 hb4 hrev
    exact Fin.ext (by omega)
  · have hrev : Native.rev18 (4 * a.val) = Native.rev18 (4 * b.val) := by omega
    have h4eq := rev18_injective ha4 hb4 hrev
    exact Fin.ext (by omega)
  · omega

/-! ## 5. Closing `G4e` `f0_chart` (`= 0`) and `f1_chart` (`≤ 693 / 262143`) on `AttemptChallenge` -/

theorem issuedOf_interpolation0 (fallback : QM31 × QM31) (x : AttemptChallenge) (d q : Fin 22) :
    (matricesFixed (issuedOf fallback x)).interpolation 0 d q =
      PTOP.ProtocolRecords.lineBasis d.val (nativeLineNode (x.queries q).val) := by
  change PTOP.GuardModel.interpolation (issuedOf fallback x) 0 d.val q = _
  unfold PTOP.GuardModel.interpolation
  simp only [↓reduceIte, issuedOf_queries, issuedOf_node]
  rfl

theorem issuedOf_interpolation1 (fallback : QM31 × QM31) (x : AttemptChallenge) (d q : Fin 22) :
    (matricesFixed (issuedOf fallback x)).interpolation 1 d q =
      PTOP.ProtocolRecords.lineBasis d.val
        (let u := nativeLineNode (4 * ((x.queries q).val / 4))
         2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) := by
  change PTOP.GuardModel.interpolation (issuedOf fallback x) 1 d.val q = _
  unfold PTOP.GuardModel.interpolation
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, issuedOf_queries, issuedOf_node]
  exact lineBasis_four_mul d.val (nativeLineNode (4 * ((x.queries q).val / 4)))

/-- `G4e` `family = 0` interpolation chart ALWAYS passes on 22 distinct query indices. -/
theorem g4e_f0_chart_always_holds (fallback : QM31 × QM31) (x : AttemptChallenge) :
    PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0) := by
  have heq : (matricesFixed (issuedOf fallback x)).interpolation 0 =
      fun d q => PTOP.ProtocolRecords.lineBasis d.val (nativeLineNode (x.queries q).val) :=
    funext fun d => funext fun q => issuedOf_interpolation0 fallback x d q
  rw [heq]
  exact scheduled_lineBasis (by decide) (fun q => nativeLineNode (x.queries q).val)
    (fun i j h => x.queries.injective (nativeLineNode_injective_fin262144 h))

theorem g4e_f0_chart_real_failFrac_eq_zero (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0)) = 0 :=
  failFrac_of_forall_not _ fun x h => h (g4e_f0_chart_always_holds fallback x)

/-- `G4e` `family = 1` interpolation chart passes whenever `x.queries` has no 4-coset collision. -/
theorem g4e_f1_chart_of_no_coset4 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hno : ¬ HasCoset4CollisionN x.queries) :
    PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1) := by
  have heq : (matricesFixed (issuedOf fallback x)).interpolation 1 =
      fun d q => PTOP.ProtocolRecords.lineBasis d.val
        (let u := nativeLineNode (4 * ((x.queries q).val / 4))
         2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) :=
    funext fun d => funext fun q => issuedOf_interpolation1 fallback x d q
  rw [heq]
  refine scheduled_lineBasis (by decide) _ ?_
  intro i j hij
  have hcos : (⟨(x.queries i).val / 4, by omega⟩ : Fin 65536) =
      ⟨(x.queries j).val / 4, by omega⟩ :=
    cheb2_nativeLineNode_injective_fin65536 hij
  by_contra hne
  exact hno ⟨i, j, hne, congrArg Fin.val hcos⟩

theorem g4e_f1_chart_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)) ≤
      (693 : NNRat) / 262143 := by
  have hmono : failFrac (fun x : AttemptChallenge =>
        ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)) ≤
      failFrac (fun x : AttemptChallenge => HasCoset4CollisionN x.queries) :=
    failFrac_mono _ _ fun x hx => by
      by_contra hno
      exact hx (g4e_f1_chart_of_no_coset4 fallback x hno)
  refine hmono.trans ?_
  rw [failFrac_of_queries (fun q => HasCoset4CollisionN q)]
  exact (failFrac_eq_filter_card _ _ (Classical.decPred _)).trans_le coset4_pin3_fail_fraction

/-! ## 6. Lifting the remaining five G33 closed guards to `AttemptChallenge` -/

theorem row0Inactive_real_failFrac_eq_zero (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.row0Inactive (matricesFixed (issuedOf fallback x))) = 0 :=
  failFrac_of_forall_not _ fun x h => h (fixed_row0Inactive (issuedOf fallback x))

theorem nonDegenerate_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x)) ≤
      (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  have hcongr : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x)) =
      failFrac (fun x : AttemptChallenge => x.kappa.im = 0 ∨ x.alpha0.im = 0) := by
    refine failFrac_congr _ _ fun x => ?_
    change ¬ NonDegenerateValues (issuedOf fallback x).kappa (issuedOf fallback x).alpha0 ↔ _
    rw [issuedOf_kappa, issuedOf_alpha0]
    exact not_nonDegenerateValues_iff x.kappa x.alpha0
  rw [hcongr, failFrac_of_kappaAlpha0 (fun a b => a.im = 0 ∨ b.im = 0)]
  exact (failFrac_eq_filter_card _ _ _).trans_le nonDegenerate_pin3_fail_fraction

theorem g4c_real_failFrac_eq (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x))) =
      (1 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  have hcongr : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x))) =
      failFrac (fun x : AttemptChallenge =>
        pair (x.gamma ^ 27) 0 * pair (x.gamma ^ 28) 1 - pair (x.gamma ^ 27) 1 * pair (x.gamma ^ 28) 0 = 0) := by
    refine failFrac_congr _ _ fun x => ?_
    rw [g4c_pin3_iff_im_ne_zero, issuedOf_gamma, not_not, ← g4c_det_eq_zero_iff]
  rw [hcongr, failFrac_of_gamma (fun γ =>
    pair (γ ^ 27) 0 * pair (γ ^ 28) 1 - pair (γ ^ 27) 1 * pair (γ ^ 28) 0 = 0)]
  exact (failFrac_eq_filter_card _ _ _).trans g4c_pin3_fail_fraction

theorem eqCircle_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => circleOf fallback x.t0 = circleOf fallback x.t1) ≤
      (3 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  rw [failFrac_of_t01 (fun t0 t1 => circleOf fallback t0 = circleOf fallback t1)]
  refine failFrac_fubini_le (A := QM31) (B := QM31)
    (fun t0 t1 => circleOf fallback t0 = circleOf fallback t1) _ fun t0 => ?_
  have hsym : failFrac (fun t1 : QM31 => circleOf fallback t0 = circleOf fallback t1) =
      failFrac (fun t1 : QM31 => circleOf fallback t1 = circleOf fallback t0) :=
    failFrac_congr _ _ fun _ => eq_comm
  rw [hsym]
  exact (failFrac_eq_filter_card _ _ _).trans_le
    (eqCircle_pin3_fail_fraction fallback (circleOf fallback t0))

theorem pole_real_failFrac_le (badPole : QM31 → Finset QM31)
    (hbad : ∀ lam : QM31, (badPole lam).card ≤ 4096) :
    failFrac (fun x : AttemptChallenge => x.chi ∈ badPole x.lam) ≤
      (4096 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  rw [failFrac_of_lamChi (fun lam chi => chi ∈ badPole lam)]
  refine failFrac_fubini_le (A := QM31) (B := QM31) (fun lam chi => chi ∈ badPole lam) _ fun lam => ?_
  unfold failFrac
  have hf : Finset.univ.filter (fun chi : QM31 => chi ∈ badPole lam) = badPole lam := by
    apply Finset.ext
    intro chi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf]
  exact pole_pin3_fail_fraction_4096 (badPole lam) (hbad lam)

/-! ## 7. Splitting `G4e` into charts + tail and real refusal predicate equivalence -/

attribute [local irreducible] PTOP.EndLink.tailColumns

def tailColumnsStep (g : GuardMatrices M31 QM31 WideE)
    (b : SearchState WideE 21) (fc : Fin 2 × Fin 3) : SearchState WideE 21 :=
  tailColumns b (if fc.1 = 0 then List.ofFn (g.tails0 fc.2) else List.ofFn (g.tails1 fc.2))

/-- The tail-rank condition of `G4e`, separated from the two interpolation-chart checks. -/
def G4eTailPass (g : GuardMatrices M31 QM31 WideE) : Prop :=
  let bFinal := ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (Fin 2 × Fin 3)).foldl
    (tailColumnsStep g) (emptyState WideE 21)
  bFinal.rank = 18 ∧ bFinal.used 0 = true

theorem tailColumns_of_not_lt (b : SearchState WideE 21) (hb : ¬ b.rank < 18) :
    ∀ vs : List (Fin 21 → WideE), tailColumns b vs = b
  | [] => by unfold tailColumns; rfl
  | _ :: _ => by unfold tailColumns; simp [hb]

theorem foldl_tailColumnsStep_of_not_lt (g : GuardMatrices M31 QM31 WideE) :
    ∀ (xs : List (Fin 2 × Fin 3)) (b : SearchState WideE 21), ¬ b.rank < 18 →
      xs.foldl (tailColumnsStep g) b = b
  | [], _, _ => rfl
  | fc :: rest, b, hb => by
    simp only [List.foldl_cons, tailColumnsStep, tailColumns_of_not_lt b hb]
    exact foldl_tailColumnsStep_of_not_lt g rest b hb

theorem tailBlocks_of_charts (g : GuardMatrices M31 QM31 WideE)
    (h0 : scheduledChart (g.interpolation 0))
    (h1 : scheduledChart (g.interpolation 1)) :
    ∀ (xs : List (Fin 2 × Fin 3)) (b : SearchState WideE 21),
      let bf := xs.foldl (tailColumnsStep g) b
      (bf.rank = 18 ∧ bf.used 0 = true) → tailBlocks g b xs
  | [], b, h => h
  | (fam, ch) :: rest, b, h => by
    unfold tailBlocks
    by_cases hlt : b.rank < 18
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, tailBlocks_of_charts g h0 h1 rest _ h⟩
      fin_cases fam
      · exact h0
      · exact h1
    · simp only [hlt, ↓reduceIte]
      simpa [foldl_tailColumnsStep_of_not_lt g ((fam, ch) :: rest) b hlt] using h

theorem g4e_of_charts_and_tail (g : GuardMatrices M31 QM31 WideE)
    (h0 : scheduledChart (g.interpolation 0))
    (h1 : scheduledChart (g.interpolation 1))
    (ht : G4eTailPass g) : PTOP.EndLink.G4e g := by
  unfold PTOP.EndLink.G4e
  exact tailBlocks_of_charts g h0 h1 [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
    (emptyState WideE 21) ht

/-- Real per-attempt refusal event on `AttemptChallenge`: the disjunction of all challenge-side
refusal guards (pole test, equal circle points, `extra_mask_full_rank`, `early16`, `round_guard3`,
`realModelTraceGuard = false`, `realModelGuard4 = false`, `realModelNonDegenerateCheck = false`). -/
def Refused (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31) (x : AttemptChallenge) : Prop :=
  let ch := toPublicChallenges7 fallback x
  x.chi ∈ badPole x.lam ∨
  circleOf fallback x.t0 = circleOf fallback x.t1 ∨
  ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
  ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
  ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x) ∨
  ManySpend.Quick.realModelTraceGuard ch = false ∨
  ManySpend.Quick.realModelGuard4 ch = false ∨
  ManySpend.Quick.realModelNonDegenerateCheck ch = false

private theorem not_and6_iff (A B C D E F : Prop) :
    ¬ (A ∧ B ∧ C ∧ D ∧ E ∧ F) ↔ ¬ A ∨ ¬ B ∨ ¬ C ∨ ¬ D ∨ ¬ E ∨ ¬ F := by
  tauto

private theorem or8_expand6_iff
    (a b c d e f g1 g2 g3 g4 g5 g6 h : Prop) :
    (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ (g1 ∨ g2 ∨ g3 ∨ g4 ∨ g5 ∨ g6) ∨ h) ↔
    (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g1 ∨ g2 ∨ g3 ∨ g4 ∨ g5 ∨ g6 ∨ h) := by
  tauto

/-- Proved equivalence decomposing `Refused` into the exact individual real guards. -/
theorem refused_iff_real_guards (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (x : AttemptChallenge) :
    Refused fallback badPole x ↔
      x.chi ∈ badPole x.lam ∨
      circleOf fallback x.t0 = circleOf fallback x.t1 ∨
      ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x) ∨
      ¬ PTOP.EndLink.row0Inactive (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4e (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x) := by
  have htg : ManySpend.Quick.realModelTraceGuard (toPublicChallenges7 fallback x) = false ↔
      ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x) := by
    unfold ManySpend.Quick.realModelTraceGuard issuedOf; exact decide_eq_false_iff_not
  have hg4 : ManySpend.Quick.realModelGuard4 (toPublicChallenges7 fallback x) = false ↔
      ¬ PTOP.EndLink.row0Inactive (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x)) ∨
      ¬ PTOP.EndLink.G4e (matricesFixed (issuedOf fallback x)) := by
    unfold ManySpend.Quick.realModelGuard4 PTOP.GuardModel.guard4Fixed PTOP.EndLinkPivot.Guard4PassAt issuedOf
    exact decide_eq_false_iff_not.trans (not_and6_iff _ _ _ _ _ _)
  have hnd : ManySpend.Quick.realModelNonDegenerateCheck (toPublicChallenges7 fallback x) = false ↔
      ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x) := by
    unfold ManySpend.Quick.realModelNonDegenerateCheck issuedOf; exact decide_eq_false_iff_not
  unfold Refused
  dsimp only
  rw [htg, hg4, hnd]
  exact or8_expand6_iff _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## 8. Main Real-Event Union Bound and 8-Attempt Product-Space Bound -/

/-- Sum of the eight CLOSED real-event guard bounds on `AttemptChallenge`:
`pole (4096/P^4) + eqCircle (3/P^4) + extraMask (42/P) + row0Inactive (0) + G4c (1/P^4) +
G4e f0_chart (0) + G4e f1_chart (693/262143) + NonDegenerate (2/P^4)`. -/
def closedRefusalBound : NNRat :=
  (4096 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
  (3 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
  (42 : NNRat) / (FieldInstance54.P : NNRat) +
  (1 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
  (693 : NNRat) / 262143 +
  (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)

theorem closedRefusalBound_le_three_thousandths :
    closedRefusalBound ≤ (3 : NNRat) / 1000 := by
  have hPge : (1000000000 : NNRat) ≤ (FieldInstance54.P : NNRat) := by
    unfold FieldInstance54.P; norm_num
  have hP4ge : (1000000000 : NNRat) ^ 4 ≤ (FieldInstance54.P : NNRat) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hPge 4
  have hPpos : (0 : NNRat) < (FieldInstance54.P : NNRat) := lt_of_lt_of_le (by positivity) hPge
  have hP4pos : (0 : NNRat) < (FieldInstance54.P : NNRat) ^ 4 := pow_pos hPpos 4
  have h_p4 : (4102 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) ≤ (1 : NNRat) / 1000000 := by
    rw [div_le_div_iff₀ hP4pos (by positivity)]
    calc (4102 : NNRat) * 1000000 ≤ (1000000000 : NNRat) ^ 4 := by norm_num
      _ ≤ 1 * (FieldInstance54.P : NNRat) ^ 4 := by simpa using hP4ge
  have h_p1 : (42 : NNRat) / (FieldInstance54.P : NNRat) ≤ (1 : NNRat) / 1000000 := by
    rw [div_le_div_iff₀ hPpos (by positivity)]
    calc (42 : NNRat) * 1000000 ≤ (1000000000 : NNRat) := by norm_num
      _ ≤ 1 * (FieldInstance54.P : NNRat) := by simpa using hPge
  have h_c4 : (693 : NNRat) / 262143 ≤ (2998 : NNRat) / 1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hrew : closedRefusalBound =
      (4102 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
      (42 : NNRat) / (FieldInstance54.P : NNRat) +
      (693 : NNRat) / 262143 := by
    unfold closedRefusalBound
    ring
  rw [hrew]
  calc (4102 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) +
        (42 : NNRat) / (FieldInstance54.P : NNRat) +
        (693 : NNRat) / 262143
      ≤ (1 : NNRat) / 1000000 + (1 : NNRat) / 1000000 + (2998 : NNRat) / 1000000 :=
        add_le_add (add_le_add h_p4 h_p1) h_c4
    _ = (3 : NNRat) / 1000 := by norm_num

private theorem failFrac_union7_le {α : Type*} [Fintype α]
    (Q4 Q5 Q6 Q8 Q9 Q11 Q14 : α → Prop)
    [DecidablePred Q4] [DecidablePred Q5] [DecidablePred Q6] [DecidablePred Q8]
    [DecidablePred Q9] [DecidablePred Q11] [DecidablePred Q14]
    [DecidablePred (fun x => ((Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x)) ∨ ((Q9 x ∨ Q11 x) ∨ Q14 x))] :
    failFrac (fun x => ((Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x)) ∨ ((Q9 x ∨ Q11 x) ∨ Q14 x)) ≤
      failFrac Q4 + failFrac Q5 + failFrac Q6 + failFrac Q8 +
      failFrac Q9 + failFrac Q11 + failFrac Q14 := by
  have ha := failFrac_or_le (fun x => (Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x))
    (fun x => (Q9 x ∨ Q11 x) ∨ Q14 x)
  have hb := failFrac_or_le (fun x => Q4 x ∨ Q5 x) (fun x => Q6 x ∨ Q8 x)
  have hc := failFrac_or_le (fun x => Q9 x ∨ Q11 x) Q14
  have h45 := failFrac_or_le Q4 Q5
  have h68 := failFrac_or_le Q6 Q8
  have h911 := failFrac_or_le Q9 Q11
  set f4 := failFrac Q4
  set f5 := failFrac Q5
  set f6 := failFrac Q6
  set f8 := failFrac Q8
  set f9 := failFrac Q9
  set f11 := failFrac Q11
  set f14 := failFrac Q14
  have hA : failFrac (fun x => (Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x)) ≤ (f4 + f5) + (f6 + f8) :=
    hb.trans (add_le_add h45 h68)
  have hB : failFrac (fun x => (Q9 x ∨ Q11 x) ∨ Q14 x) ≤ (f9 + f11) + f14 :=
    hc.trans (add_le_add h911 (le_refl f14))
  calc failFrac (fun x => ((Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x)) ∨ ((Q9 x ∨ Q11 x) ∨ Q14 x))
      ≤ failFrac (fun x => (Q4 x ∨ Q5 x) ∨ (Q6 x ∨ Q8 x)) +
        failFrac (fun x => (Q9 x ∨ Q11 x) ∨ Q14 x) := (failFrac_dec_irrel _ _ _).trans_le ha
    _ ≤ ((f4 + f5) + (f6 + f8)) + ((f9 + f11) + f14) := add_le_add hA hB
    _ = f4 + f5 + f6 + f8 + f9 + f11 + f14 := by ring

/-- **Main G34 real-event per-attempt union bound**:
The exact fraction of challenge tuples in `AttemptChallenge` that are refused is bounded by
`closedRefusalBound` (`≤ 3 / 1000`, all 8 closed guards discharged) plus the SEVEN individual
real-event `failFrac` terms for the remaining open guards (`early16`, `earlySearch`, `traceGuard`,
`G4a`, `G4b`, `G4d`, `G4eTailPass`). No free-number premises and no bundled `epsResidual`. -/
theorem real_perAttempt_refusal_union_bound
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096) :
    failFrac (Refused fallback badPole) ≤
      closedRefusalBound +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.early16 (issuedOf fallback x)) +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)) +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))) +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))) +
      failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) +
      failFrac (fun x : AttemptChallenge => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) := by
  let P1 : AttemptChallenge → Prop := fun x => x.chi ∈ badPole x.lam
  let P2 : AttemptChallenge → Prop := fun x => circleOf fallback x.t0 = circleOf fallback x.t1
  let P3 : AttemptChallenge → Prop := fun x => ¬ ExtraFullRank (x.alpha 8) (x.alpha 9)
  let P4 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.early16 (issuedOf fallback x)
  let P5 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)
  let P6 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)
  let P7 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.row0Inactive (matricesFixed (issuedOf fallback x))
  let P8 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))
  let P9 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))
  let P10 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x))
  let P11 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))
  let P12 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0)
  let P13 : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)
  let P14 : AttemptChallenge → Prop := fun x => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))
  let P15 : AttemptChallenge → Prop := fun x => ¬ PTOP.GuardModel.NonDegenerate (issuedOf fallback x)
  let ClosedEv : AttemptChallenge → Prop := fun x =>
    ((P1 x ∨ P2 x) ∨ (P3 x ∨ P7 x)) ∨ ((P10 x ∨ P12 x) ∨ (P13 x ∨ P15 x))
  let OpenEv : AttemptChallenge → Prop := fun x =>
    ((P4 x ∨ P5 x) ∨ (P6 x ∨ P8 x)) ∨ ((P9 x ∨ P11 x) ∨ P14 x)
  have hsplit : ∀ x : AttemptChallenge, Refused fallback badPole x → ClosedEv x ∨ OpenEv x := by
    intro x hx
    rw [refused_iff_real_guards] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | hg4e | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · by_cases h0 : PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 0)
      · by_cases h1 : PTOP.EndLink.scheduledChart ((matricesFixed (issuedOf fallback x)).interpolation 1)
        · by_cases ht : G4eTailPass (matricesFixed (issuedOf fallback x))
          · exact False.elim (hg4e (g4e_of_charts_and_tail _ h0 h1 ht))
          · exact Or.inr (Or.inr (Or.inr ht))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr h0)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  have hClosed : failFrac ClosedEv ≤ closedRefusalBound := by
    have ha := failFrac_or_le (fun x => (P1 x ∨ P2 x) ∨ (P3 x ∨ P7 x))
      (fun x => (P10 x ∨ P12 x) ∨ (P13 x ∨ P15 x))
    have hb := failFrac_or_le (fun x => P1 x ∨ P2 x) (fun x => P3 x ∨ P7 x)
    have hc := failFrac_or_le (fun x => P10 x ∨ P12 x) (fun x => P13 x ∨ P15 x)
    have h12 := failFrac_or_le P1 P2
    have h37 := failFrac_or_le P3 P7
    have h1012 := failFrac_or_le P10 P12
    have h1315 := failFrac_or_le P13 P15
    have b1 := pole_real_failFrac_le badPole hpole
    have b2 := eqCircle_real_failFrac_le fallback
    have b3 := extraMask_real_failFrac_le
    have b7 := row0Inactive_real_failFrac_eq_zero fallback
    have b10 := g4c_real_failFrac_eq fallback
    have b12 := g4e_f0_chart_real_failFrac_eq_zero fallback
    have b13 := g4e_f1_chart_real_failFrac_le fallback
    have b15 := nonDegenerate_real_failFrac_le fallback
    have hL : failFrac (fun x => (P1 x ∨ P2 x) ∨ (P3 x ∨ P7 x)) ≤
        (4096 : NNRat) / (P : NNRat) ^ 4 + (3 : NNRat) / (P : NNRat) ^ 4 + (42 : NNRat) / (P : NNRat) := by
      calc failFrac (fun x => (P1 x ∨ P2 x) ∨ (P3 x ∨ P7 x))
          ≤ failFrac (fun x => P1 x ∨ P2 x) + failFrac (fun x => P3 x ∨ P7 x) := hb
        _ ≤ (failFrac P1 + failFrac P2) + (failFrac P3 + failFrac P7) := add_le_add h12 h37
        _ ≤ ((4096 : NNRat) / (P : NNRat) ^ 4 + (3 : NNRat) / (P : NNRat) ^ 4) +
            ((42 : NNRat) / (P : NNRat) + 0) :=
            add_le_add (add_le_add b1 b2) (add_le_add b3 (le_of_eq b7))
        _ = (4096 : NNRat) / (P : NNRat) ^ 4 + (3 : NNRat) / (P : NNRat) ^ 4 + (42 : NNRat) / (P : NNRat) := by ring
    have hR : failFrac (fun x => (P10 x ∨ P12 x) ∨ (P13 x ∨ P15 x)) ≤
        (1 : NNRat) / (P : NNRat) ^ 4 + (693 : NNRat) / 262143 + (2 : NNRat) / (P : NNRat) ^ 4 := by
      calc failFrac (fun x => (P10 x ∨ P12 x) ∨ (P13 x ∨ P15 x))
          ≤ failFrac (fun x => P10 x ∨ P12 x) + failFrac (fun x => P13 x ∨ P15 x) := hc
        _ ≤ (failFrac P10 + failFrac P12) + (failFrac P13 + failFrac P15) := add_le_add h1012 h1315
        _ ≤ ((1 : NNRat) / (P : NNRat) ^ 4 + 0) +
            ((693 : NNRat) / 262143 + (2 : NNRat) / (P : NNRat) ^ 4) :=
            add_le_add (add_le_add (le_of_eq b10) (le_of_eq b12)) (add_le_add b13 b15)
        _ = (1 : NNRat) / (P : NNRat) ^ 4 + (693 : NNRat) / 262143 + (2 : NNRat) / (P : NNRat) ^ 4 := by ring
    calc failFrac ClosedEv
        ≤ failFrac (fun x => (P1 x ∨ P2 x) ∨ (P3 x ∨ P7 x)) +
          failFrac (fun x => (P10 x ∨ P12 x) ∨ (P13 x ∨ P15 x)) := ha
      _ ≤ ((4096 : NNRat) / (P : NNRat) ^ 4 + (3 : NNRat) / (P : NNRat) ^ 4 + (42 : NNRat) / (P : NNRat)) +
          ((1 : NNRat) / (P : NNRat) ^ 4 + (693 : NNRat) / 262143 + (2 : NNRat) / (P : NNRat) ^ 4) :=
          add_le_add hL hR
      _ = closedRefusalBound := by unfold closedRefusalBound; ring
  have hOpen : failFrac OpenEv ≤
      failFrac P4 + failFrac P5 + failFrac P6 + failFrac P8 + failFrac P9 + failFrac P11 + failFrac P14 :=
    failFrac_union7_le P4 P5 P6 P8 P9 P11 P14
  have hstep : failFrac (Refused fallback badPole) ≤
      closedRefusalBound + (failFrac P4 + failFrac P5 + failFrac P6 + failFrac P8 +
        failFrac P9 + failFrac P11 + failFrac P14) :=
    (failFrac_mono _ _ hsplit).trans ((failFrac_or_le ClosedEv OpenEv).trans (add_le_add hClosed hOpen))
  have hassoc : ∀ a b c d e f g h : NNRat,
      a + (b + c + d + e + f + g + h) = a + b + c + d + e + f + g + h := fun _ _ _ _ _ _ _ _ => by ring
  exact hstep.trans_eq (hassoc _ _ _ _ _ _ _ _)

/-- Real-event per-attempt refusal bound with EACH open guard as its OWN explicit hypothesis
about that guard's real failing fraction on `AttemptChallenge`. -/
theorem real_perAttempt_refusal_bound_of_open_guards
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pEarly16 pGuard3 pTrace pG4a pG4b pG4d pG4eTail : NNRat)
    (hEarly16 : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.early16 (issuedOf fallback x)) ≤ pEarly16)
    (hGuard3  : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hTrace   : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)) ≤ pTrace)
    (hG4a     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLinkPivot.G4aAt 0 (matricesFixed (issuedOf fallback x))) ≤ pG4a)
    (hG4b     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))) ≤ pG4b)
    (hG4d     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail) :
    failFrac (Refused fallback badPole) ≤
      (3 : NNRat) / 1000 + pEarly16 + pGuard3 + pTrace + pG4a + pG4b + pG4d + pG4eTail := by
  calc failFrac (Refused fallback badPole)
      ≤ closedRefusalBound +
        failFrac (fun x => ¬ early16 (issuedOf fallback x)) +
        failFrac (fun x => ¬ earlySearch (issuedOf fallback x)) +
        failFrac (fun x => ¬ traceGuard (issuedOf fallback x)) +
        failFrac (fun x => ¬ G4aAt 0 (matricesFixed (issuedOf fallback x))) +
        failFrac (fun x => ¬ G4b (matricesFixed (issuedOf fallback x))) +
        failFrac (fun x => ¬ G4d (matricesFixed (issuedOf fallback x))) +
        failFrac (fun x => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) :=
          real_perAttempt_refusal_union_bound fallback badPole hpole
    _ ≤ (3 : NNRat) / 1000 + pEarly16 + pGuard3 + pTrace + pG4a + pG4b + pG4d + pG4eTail := by
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add closedRefusalBound_le_three_thousandths hEarly16)
            hGuard3) hTrace) hG4a) hG4b) hG4d) hG4eTail

/-- **Real-event 8-attempt product-space bound**: over `Fin 8 → AttemptChallenge` (eight
independent uniform per-attempt challenge tuples, stated explicitly in the type), the exact
fraction of 8-tuples for which all 8 attempts are refused equals `(failFrac Refused)^8 ≤ p^8`.
NOTE: Transport from the random-oracle transcript distribution to this independent product law
`Fin 8 → AttemptChallenge` is a separate open obligation and has no number attached here. -/
theorem real_eightAttempt_refusal_bound
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (p : NNRat) (hp : failFrac (Refused fallback badPole) ≤ p) :
    failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback badPole (xs k)) ≤
      p ^ 8 :=
  failFrac_eightAttempt_le (Refused fallback badPole) p hp

#print axioms nativeLineNode_injective_fin262144
#print axioms cheb2_nativeLineNode_injective_fin65536
#print axioms g4e_f0_chart_real_failFrac_eq_zero
#print axioms g4e_f1_chart_real_failFrac_le
#print axioms extraMask_real_failFrac_le
#print axioms row0Inactive_real_failFrac_eq_zero
#print axioms nonDegenerate_real_failFrac_le
#print axioms g4c_real_failFrac_eq
#print axioms eqCircle_real_failFrac_le
#print axioms pole_real_failFrac_le
#print axioms refused_iff_real_guards
#print axioms closedRefusalBound_le_three_thousandths
#print axioms real_perAttempt_refusal_union_bound
#print axioms real_perAttempt_refusal_bound_of_open_guards
#print axioms real_eightAttempt_refusal_bound

end AspisG34.Pin3
end
