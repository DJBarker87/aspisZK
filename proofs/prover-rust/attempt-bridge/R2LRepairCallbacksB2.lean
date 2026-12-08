import R2LRepairCallbacksA2
import R2LRepairCallbacksB1
import Pin3RedoRoundPoly
import Pin3RedoPointClaims
import Pin3RedoCompose
import RecordJoin42
import R2LGlueMidStages

/-!
# Stage 7 Callback Equivalences Part 2 (`R2LRepairCallbacksB2`)

Closes `roundValues` and `terminalOk` in Work Order Item 3 via one unified symbolic bridge:
1. `hostEvalCompose_eq_oracle`: proves that `Pin3Redo.hostEvalCompose` on any canonical
   29-column table aligned with `colsM : Columns PTOP.Satisfier.F 10` and `dc` aligned with
   `extraCoefficients Native.g.order Native.g.first (colsM 28)` equals `EarlyRows.oracle` for
   `Native.g`, `I3.terminal40 ... sp`, `semanticChallenges22 MRepF (restrictSemantic21 sem)`,
   and `eta`, at any length-10 point `pt : List PTOP.Satisfier.F`.
2. `s57Arith4_roundValues_eq`: proves `(s57Arith4 ...).roundValues` equals
   `(liftArith421 (arithmetic423 ...)).roundValues` for all `r < 10` and `alpha.length = r`,
   directly via `Pin3Redo.round_poly_spec` + `hostEvalCompose_eq_oracle` + `cube_eq_sum_bitsListB2`
   (zero `sampleSumPolynomial` kernel unfolding).
3. `s57Arith4_terminalOk_eq`: proves `(s57Arith4 ...).terminalOk` equals
   `(liftArith421 (arithmetic423 ...)).terminalOk` for all `alpha.length = 10` and `running : Q4`,
   directly via `Pin3Redo.point_claims_spec` + `Pin3Redo.ComposeSpecAt` + `hostEvalCompose_eq_oracle`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

attribute [local irreducible] I3.encodeColumns42 I3.encodedLane42
  I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial
  Pin3Redo.hostEvalCompose

/-! ## 1. Small Alignment & Cube Helpers -/

private theorem mrepF_symm_absQM31_eq_qm31ToQ4_b2 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    MRepF.symm (absQM31 q) = qm31ToQ4 q := by
  funext k
  apply Fin.ext
  have h1 := qm31_rep_limbs_val q k
  have h2 : (qm31ToQ4 q k).val =
      match k with
      | ⟨0, _⟩ => q.c0.a.val % 2147483647
      | ⟨1, _⟩ => q.c0.b.val % 2147483647
      | ⟨2, _⟩ => q.c1.a.val % 2147483647
      | ⟨3, _⟩ => q.c1.b.val % 2147483647 := by
    fin_cases k <;> rfl
  rw [show (MRepF.symm (absQM31 q) k).val = (MRep.symm (absQM31 q) k).val from rfl, h1, h2]
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  rcases hq with ⟨⟨h0, h1'⟩, ⟨h2', h3'⟩⟩
  unfold CanonM31 at h0 h1' h2' h3'
  rw [hP] at h0 h1' h2' h3'
  fin_cases k <;> simp [Nat.mod_eq_of_lt, h0, h1', h2', h3']

private theorem absQM31_q4ToQM31_eq_mrepF_b2 (x : Q4) :
    absQM31 (q4ToQM31 x) = MRepF x := by
  have h := mrepF_symm_absQM31_eq_qm31ToQ4_b2 (q4ToQM31 x) (q4ToQM31_canon x)
  rw [qm31ToQ4_q4ToQM31] at h
  exact MRepF.symm_apply_eq.mp h

private theorem mrepF_symm_congr_b2 (a b : PTOP.Satisfier.F) (h : a = b) :
    MRepF.symm a = MRepF.symm b := by subst h; rfl

private theorem canon_m31_eq_of_abs_eq_b2 {a b : aspis_core.field.M31}
    (ca : CanonM31 a) (cb : CanonM31 b) (h : absM31 a = absM31 b) : a = b := by
  have hv := congrArg ZMod.val h
  unfold absM31 at hv
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ca, Nat.mod_eq_of_lt cb] at hv
  exact UScalar.eq_of_val_eq hv

private theorem canon_qm31_eq_of_abs_eq_b2 {q1 q2 : aspis_core.field.QM31}
    (c1 : CanonQM31 q1) (c2 : CanonQM31 q2) (h : absQM31 q1 = absQM31 q2) :
    q1 = q2 := by
  rcases q1 with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases q2 with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rcases c1 with ⟨⟨ca0, ca1⟩, ⟨ca2, ca3⟩⟩
  rcases c2 with ⟨⟨cb0, cb1⟩, ⟨cb2, cb3⟩⟩
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  have e0 := canon_m31_eq_of_abs_eq_b2 ca0 cb0 (congrArg QuadraticAlgebra.re hre)
  have e1 := canon_m31_eq_of_abs_eq_b2 ca1 cb1 (congrArg QuadraticAlgebra.im hre)
  have e2 := canon_m31_eq_of_abs_eq_b2 ca2 cb2 (congrArg QuadraticAlgebra.re him)
  have e3 := canon_m31_eq_of_abs_eq_b2 ca3 cb3 (congrArg QuadraticAlgebra.im him)
  subst e0 e1 e2 e3
  rfl

theorem rowBits42_eq_physEquiv (r : Fin 1024) :
    I3.rowBits42 r = TracePhysP.physEquiv r := by
  funext i
  change decide (r.val / 2 ^ (9 - i.val) % 2 ≠ 0) = R0P.rowBits r i
  unfold R0P.rowBits
  have htest : r.val.testBit (9 - i.val) = decide (r.val / 2 ^ (9 - i.val) % 2 ≠ 0) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases Nat.mod_two_eq_zero_or_one (r.val / 2 ^ (9 - i.val)) with
    | inl h => simp [h]
    | inr h => simp [h]
  exact htest.symm

private theorem usize_10_val_any : (10#usize).val = 10 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalar.val, h]
  | inr h => simp [UScalar.val, h]

private theorem usize_1024_val_any : (1024#usize).val = 1024 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalar.val, h]
  | inr h => simp [UScalar.val, h]

private theorem list_getElem!_irrel_any {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited α) :
    @getElem! (List α) Nat α (fun a i => i < a.length) List.instGetElem?NatLtLength h1 l i =
    @getElem! (List α) Nat α (fun a i => i < a.length) List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem baseWord42_canon (z : AspisV8R15.ExactTowerBase.M31Exact) :
    CanonM31 (I3.baseWord42 z) := by
  unfold CanonM31 I3.baseWord42
  exact ZMod.val_lt z

private theorem emittedRep42_canon (x : PTOP.Satisfier.F) :
    CanonQM31 (I3.emittedRep42 x) :=
  ⟨⟨baseWord42_canon x.re.re, baseWord42_canon x.re.im⟩,
   ⟨baseWord42_canon x.im.re, baseWord42_canon x.im.im⟩⟩

private theorem q4ToQM31_eq_emittedRep42 (q : Q4) :
    q4ToQM31 q = I3.emittedRep42 (MRepF q) := by
  apply canon_qm31_eq_of_abs_eq_b2 (q4ToQM31_canon q) (emittedRep42_canon (MRepF q))
  rw [absQM31_q4ToQM31_eq_mrepF_b2, I3.abs_emittedRep42]

private def bitsListB2 : Nat → Nat → List PTOP.Satisfier.F
  | 0, _ => []
  | n + 1, a => (if a / 2 ^ n % 2 = 0 then (0 : PTOP.Satisfier.F) else 1) :: bitsListB2 n (a % 2 ^ n)

private theorem bitsListB2_length (n a : Nat) : (bitsListB2 n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [bitsListB2, ih]

private theorem bitsListB2_getD (n a k : Nat) (hk : k < n) (ha : a < 2 ^ n) :
    (bitsListB2 n a).getD k 0 = if a / 2 ^ (n - 1 - k) % 2 = 0 then 0 else 1 := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp [bitsListB2]
    | succ k' =>
      have hk' : k' < n := by omega
      have hmod : a % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      have h1 := ih (a % 2 ^ n) k' hk' hmod
      have hbit : (a % 2 ^ n) / 2 ^ (n - 1 - k') % 2 = a / 2 ^ (n - 1 - k') % 2 := by
        have hdiv : 2 ^ (n - 1 - k' + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        have hpow : 2 ^ (n - 1 - k' + 1) = 2 ^ (n - 1 - k') * 2 := by rw [pow_succ]
        rw [hpow] at hdiv
        obtain ⟨q, hq⟩ := hdiv
        have hpos : 0 < 2 ^ (n - 1 - k') := Nat.two_pow_pos _
        have hsplit : a = 2 ^ (n - 1 - k') * (2 * (q * (a / 2 ^ n))) + a % 2 ^ n := by
          calc a = 2 ^ n * (a / 2 ^ n) + a % 2 ^ n := (Nat.div_add_mod a (2 ^ n)).symm
            _ = (2 ^ (n - 1 - k') * 2 * q) * (a / 2 ^ n) + a % 2 ^ n := by rw [hq]
            _ = 2 ^ (n - 1 - k') * (2 * (q * (a / 2 ^ n))) + a % 2 ^ n := by ring
        have hdiv_eq : a / 2 ^ (n - 1 - k') = 2 * (q * (a / 2 ^ n)) + (a % 2 ^ n) / 2 ^ (n - 1 - k') := by
          conv_lhs => rw [hsplit]
          exact Nat.mul_add_div hpos _ _
        rw [hdiv_eq, Nat.mul_add_mod]
      have hget : (bitsListB2 (n + 1) a).getD (k' + 1) 0 = (bitsListB2 n (a % 2 ^ n)).getD k' 0 := rfl
      rw [hget, h1, show n + 1 - 1 - (k' + 1) = n - 1 - k' by omega, hbit]

private theorem cube_eq_sum_bitsListB2 (n : Nat) (f : List PTOP.Satisfier.F → PTOP.Satisfier.F) :
    cube n f = ∑ a ∈ Finset.range (2 ^ n), f (bitsListB2 n a) := by
  induction n generalizing f with
  | zero =>
    simp [cube, bitsListB2]
  | succ n ih =>
    unfold cube
    rw [ih (fun s => f (0 :: s)), ih (fun s => f (1 :: s))]
    rw [pow_succ, mul_comm, two_mul, Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro a ha
      have ha' : a < 2 ^ n := Finset.mem_range.mp ha
      simp [bitsListB2, Nat.div_eq_of_lt ha', Nat.mod_eq_of_lt ha']
    · apply Finset.sum_congr rfl
      intro a ha
      have ha' : a < 2 ^ n := Finset.mem_range.mp ha
      have hdiv : (2 ^ n + a) / 2 ^ n = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt ha']
      have hmod : (2 ^ n + a) % 2 ^ n = a := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt ha']
      simp [bitsListB2, hdiv, hmod]

/-! ## 2. Master Symbolic Bridge: `hostEvalCompose = oracle` -/

theorem columns_abs_eq_encodeColumns42
    (columns : I3.QColumns) (colsM : Columns PTOP.Satisfier.F 10)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = colsM l (TracePhysP.physEquiv r))
    (l : Fin 29) (r : Fin 1024) :
    Pin3Fold.absQM31 (columns.val[l.val]!).val[r.val]! =
      Pin3Fold.absQM31 ((I3.encodeColumns42 colsM).val[l.val]!).val[r.val]! := by
  have henc_lane : (I3.encodeColumns42 colsM).val[l.val]! = I3.encodedLane42 (colsM l) := by
    have h1 := I3.encodeColumns42_lane colsM l
    have hl_lt : l.val < (I3.encodeColumns42 colsM).val.length := by
      rw [(I3.encodeColumns42 colsM).property]; exact l.isLt
    rw [Array.getElem!_Nat_eq] at h1
    rw [list_getElem!_irrel_any (I3.encodeColumns42 colsM).val l.val hl_lt _ _]
    exact h1
  rw [henc_lane]
  have hcell : absQM31 ((I3.encodedLane42 (colsM l)).val[r.val]!) = colsM l (I3.rowBits42 r) :=
    I3.encodedLane42_cell (colsM l) r
  have h_lhs : Pin3Fold.absQM31 (columns.val[l.val]!).val[r.val]! =
      absQM31 (columns.val[l.val]!).val[r.val]! := rfl
  have h_rhs : Pin3Fold.absQM31 ((I3.encodedLane42 (colsM l)).val[r.val]!) =
      absQM31 ((I3.encodedLane42 (colsM l)).val[r.val]!) := rfl
  rw [h_lhs, h_rhs, hcols_val l r, ← rowBits42_eq_physEquiv r, ← hcell]

theorem mle_columns_eq_early_mle
    (columns : I3.QColumns) (colsM : Columns PTOP.Satisfier.F 10)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = colsM l (TracePhysP.physEquiv r))
    (pt : List PTOP.Satisfier.F) (w : Fin 3) (l : Fin 29) :
    Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint (fun i => pt.getD i 0) w) =
      EarlyRows.mle (colsM l) (claimPoints Native.g.shift pt w) := by
  let coord : Nat → Polynomial PTOP.Satisfier.F := fun i => Polynomial.C (pt.getD i 0)
  have hc : ∀ i : Fin 10, (coord i.val).eval 0 = pt.getD i.val 0 := fun i => by simp [coord]
  have h1 : Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint (fun i => pt.getD i 0) w) =
      Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 ((I3.encodeColumns42 colsM).val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint (fun i => pt.getD i 0) w) := by
    unfold Pin3Fold.mle
    apply Finset.sum_congr rfl
    intro row hrow
    have hlt : row < 1024 := by simpa using Finset.mem_range.mp hrow
    have hcell := columns_abs_eq_encodeColumns42 columns colsM hcols_val l ⟨row, hlt⟩
    exact congrArg (Pin3Fold.eqWeight 10 (Pin3Fold.stmtPoint (fun i => pt.getD i 0) w) row * ·) hcell
  have h2 : (I3.claimAtPolynomial (I3.encodeColumns42 colsM) (fun i : Fin 10 => coord i.val) w.val l.val).eval 0 =
      Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 ((I3.encodeColumns42 colsM).val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint (fun i => pt.getD i 0) w) := by
    have h := Pin3Redo.claimAtPolynomial_eval_eq_mle (I3.encodeColumns42 colsM) coord 0 w l
    have hptf : (fun i => (coord i).eval 0) = fun i => pt.getD i 0 := funext fun i => by simp [coord]
    rw [hptf] at h
    exact h
  have h3 : (I3.claimAtPolynomial (I3.encodeColumns42 colsM) (fun i : Fin 10 => coord i.val) w.val l.val).eval 0 =
      EarlyRows.mle (colsM l) (claimPoints Native.g.shift pt w) := by
    simp only [I3.claimAtPolynomial, dite_eq_left w.isLt, dite_eq_left l.isLt]
    exact I3.lane_encoding42 colsM (I3.statementPolynomial (fun i : Fin 10 => coord i.val) w)
      (claimPoints Native.g.shift pt w) 0
      (I3.statement_coordinates42_of_record Native.g.shift Native.shift_coordinates coord pt 0 hc w) l
  rw [h1, ← h2, h3]

/-- Helper constructing the emitted `Challenges` record from `sem : Semantic.Success`. -/
def s57ChallengesOf (sem : Semantic.Success) : aspis_core.state_only_prefix.r0.Challenges :=
  { lambda := q4ToQM31 sem.lambda
    chi := q4ToQM31 sem.chi
    theta := q4ToQM31 (sem.later.getD 0 Semantic.zero)
    zc := Array.from
      ((List.range 10).map fun i => q4ToQM31 (sem.later.getD (i + 1) Semantic.zero))
      (by simp)
    mu := q4ToQM31 (sem.later.getD 11 Semantic.zero)
    eta := q4ToQM31 (sem.later.getD 12 Semantic.zero) }

private theorem s57ChallengesOf_zc_at (sem : Semantic.Success) (i : Fin 10)
    (inst : Inhabited aspis_core.field.QM31) :
    absQM31 (@getElem! (Array aspis_core.field.QM31 10#usize) Nat aspis_core.field.QM31 _ _
      inst (s57ChallengesOf sem).zc i.val) =
      MRepF (sem.later.getD (i.val + 1) Semantic.zero) := by
  rw [@Array.getElem!_Nat_eq aspis_core.field.QM31 inst 10#usize]
  simp only [s57ChallengesOf, Array.from_val]
  rw [getElem!_pos _ i.val (by simp), List.getElem_map, List.getElem_range]
  exact absQM31_q4ToQM31_eq_mrepF_b2 _

/-- **Master Stage 7 Symbolic Bridge (`hostEvalCompose_eq_oracle`)**:
For any 29-column table `f : Fin 29 → Nat → Pin3Fold.QM31Exact` agreeing with
`colsM : Columns PTOP.Satisfier.F 10` on all `(l : Fin 29, r : Fin 1024)` (independent of
`Inhabited` instances!), any `dc` aligned with `extraCoefficients Native.g.order Native.g.first (colsM 28)`,
any `sem : Semantic.Success`, and any length-10 point `pt : List PTOP.Satisfier.F`,
`Pin3Redo.hostEvalCompose` at the `Pin3Fold.mle` claims equals `EarlyRows.oracle` for `Native.g`
and `I3.terminal40 ... sp`. -/
theorem hostEvalCompose_eq_oracle
    (sp : I3.DigestPublic)
    (f : Fin 29 → Nat → Pin3Fold.QM31Exact) (colsM : Columns PTOP.Satisfier.F 10)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (sem : Semantic.Success)
    (hf_val : ∀ (l : Fin 29) (r : Fin 1024),
      f l r.val = colsM l (TracePhysP.physEquiv r))
    (hdc_val : ∀ k : Fin 56,
      absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (colsM 28) k)
    (pt : List PTOP.Satisfier.F) (hpt_len : pt.length = 10) :
    Pin3Redo.hostEvalCompose sp (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc
      (fun k l => Pin3Fold.mle 10 (f l) (Pin3Fold.stmtPoint (fun i => pt.getD i 0) k))
      (fun i => pt.getD i.val 0) =
    oracle Native.g.w (extraCoefficients Native.g.order Native.g.first) Native.g.shift
      (I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base)) sp)
      (semanticChallenges22 MRepF (restrictSemantic21 sem))
      (MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero)) colsM pt := by
  let c := s57ChallengesOf sem
  let eta := q4ToQM31 (sem.later.getD 12 Semantic.zero)
  let coord : Nat → Polynomial PTOP.Satisfier.F := fun i => Polynomial.C (pt.getD i 0)
  have hc : ∀ i : Fin 10, (coord i.val).eval 0 = pt.getD i.val 0 := fun i => by simp [coord]
  have hptf : (fun i => (coord i).eval 0) = fun i => pt.getD i 0 := funext fun i => by simp [coord]
  have hclaims_eq :
      (fun (k : Fin 3) (l : Fin 29) =>
        Pin3Fold.mle 10 (f l) (Pin3Fold.stmtPoint (fun i => pt.getD i 0) k)) =
      (fun (k : Fin 3) (l : Fin 29) =>
        Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 ((I3.encodeColumns42 colsM).val[l.val]!).val[row]!)
          (Pin3Fold.stmtPoint (fun i => (coord i).eval 0) k)) := by
    funext k l
    rw [hptf]
    unfold Pin3Fold.mle
    apply Finset.sum_congr rfl
    intro row hrow
    have hlt : row < 1024 := by simpa using Finset.mem_range.mp hrow
    have henc_lane : (I3.encodeColumns42 colsM).val[l.val]! = I3.encodedLane42 (colsM l) := by
      have h1 := I3.encodeColumns42_lane colsM l
      have hl_lt : l.val < (I3.encodeColumns42 colsM).val.length := by
        rw [(I3.encodeColumns42 colsM).property]; exact l.isLt
      rw [Array.getElem!_Nat_eq] at h1
      rw [list_getElem!_irrel_any (I3.encodeColumns42 colsM).val l.val hl_lt _ _]
      exact h1
    have hcell : f l row = Pin3Fold.absQM31 ((I3.encodeColumns42 colsM).val[l.val]!).val[row]! := by
      rw [henc_lane, hf_val l ⟨row, hlt⟩, ← rowBits42_eq_physEquiv ⟨row, hlt⟩]
      exact (I3.encodedLane42_cell (colsM l) ⟨row, hlt⟩).symm
    exact congrArg (Pin3Fold.eqWeight 10 (Pin3Fold.stmtPoint (fun i => pt.getD i 0) k) row * ·) hcell
  have hsum := Pin3Redo.actualOracleSum_eval_eq_hostEvalCompose sp (I3.encodeColumns42 colsM) c eta dc coord 0
  have hpt_fin : (fun i : Fin 10 => (coord i.val).eval 0) = fun i : Fin 10 => pt.getD i.val 0 :=
    funext fun i => by simp [coord]
  rw [hclaims_eq, ← hpt_fin, ← hsum, Pin3Redo.actualOracleSum_eq_sum]
  unfold oracle
  have hmask : (I3.actualMaskPolynomial (I3.encodeColumns42 colsM) coord).eval 0 = mask Native.g.w colsM pt :=
    (I3.mask_match41 Native.g.w colsM (I3.encodeColumns42 colsM) pt coord 0
      (I3.maskWeights42_on_points Native.g.w Native.weights_record pt hpt_len coord 0 hc)
      (I3.maskClaims42_canonical colsM pt coord 0 hc)).symm
  let pub' : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22 :=
    { Native.g with
      challenge := semanticChallenges22 MRepF (restrictSemantic21 sem)
      eta := MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero) }
  have hterm_pub := I3.terminal_match42_of_record PTOP.Satisfier.base sp pub' Native.shift_coordinates
    colsM pt coord 0 hc
  have hc_match :
      (I3.actualTerminalPolynomial sp (I3.encodeColumns42 colsM) c coord).eval 0 =
      (I3.actualTerminalPolynomial sp (I3.encodeColumns42 colsM)
        (I3.emittedChallenge42 pub'.challenge pub'.eta) coord).eval 0 := by
    have hlam : c.lambda = (I3.emittedChallenge42 pub'.challenge pub'.eta).lambda := by
      change q4ToQM31 sem.lambda = I3.emittedRep42 (MRepF sem.lambda)
      exact q4ToQM31_eq_emittedRep42 sem.lambda
    have hchi : absQM31 c.chi = absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).chi := by
      change absQM31 (q4ToQM31 sem.chi) = absQM31 (I3.emittedRep42 (MRepF sem.chi))
      rw [absQM31_q4ToQM31_eq_mrepF_b2, I3.abs_emittedRep42]
    have htheta : absQM31 c.theta = absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).theta := by
      change absQM31 (q4ToQM31 (sem.later.getD 0 Semantic.zero)) =
        absQM31 (I3.emittedRep42 (MRepF (sem.later.getD 0 Semantic.zero)))
      rw [absQM31_q4ToQM31_eq_mrepF_b2, I3.abs_emittedRep42]
    have hmu : absQM31 c.mu = absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).mu := by
      change absQM31 (q4ToQM31 (sem.later.getD 11 Semantic.zero)) =
        absQM31 (I3.emittedRep42 (MRepF (sem.later.getD 11 Semantic.zero)))
      rw [absQM31_q4ToQM31_eq_mrepF_b2, I3.abs_emittedRep42]
    have hzc : (fun i : Fin 10 => absQM31 (@getElem! (Array aspis_core.field.QM31 10#usize) Nat aspis_core.field.QM31 _ _
          I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence c.zc i.val)) =
        (fun i : Fin 10 => absQM31 (@getElem! (Array aspis_core.field.QM31 10#usize) Nat aspis_core.field.QM31 _ _
          I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence
          (I3.emittedChallenge42 pub'.challenge pub'.eta).zc i.val)) := by
      funext i
      rw [s57ChallengesOf_zc_at sem i I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence]
      exact (I3.emittedArray42_cell pub'.challenge.zc 10#usize rfl i).symm
    unfold I3.actualTerminalPolynomial
    exact congrArg (Polynomial.eval 0) (by
      rw [hlam, hchi, htheta, hmu]
      exact congrArg (fun zf => I3.completeTerminalPolynomial sp
        (I3.emittedChallenge42 pub'.challenge pub'.eta).lambda
        (absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).chi)
        (absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).theta)
        (absQM31 (I3.emittedChallenge42 pub'.challenge pub'.eta).mu) zf
        (I3.actualSelectedPolynomial (I3.encodeColumns42 colsM) (fun i : Fin 10 => coord i.val)) coord) hzc)
  have heta_eq : absQM31 eta = MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero) :=
    absQM31_q4ToQM31_eq_mrepF_b2 _
  have hextra : (I3.actualExtraPolynomial dc coord).eval 0 =
      extraL (extraCoefficients Native.g.order Native.g.first) (pt.getD (10 - 2) 0) (pt.getD (10 - 1) 0) (colsM 28) := by
    have h8 : (10 - 2 : Nat) = 8 := rfl
    have h9 : (10 - 1 : Nat) = 9 := rfl
    rw [h8, h9]
    have hact : (I3.actualExtraPolynomial dc coord).eval 0 =
        (I3.extraSidePolynomial dc 0).eval (pt.getD 8 0) +
        (I3.extraSidePolynomial dc 1).eval (pt.getD 9 0) := by
      unfold I3.actualExtraPolynomial I3.extraPolynomial
      rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_comp]
      dsimp only [coord]
      rw [Polynomial.eval_C, Polynomial.eval_C]
    rw [hact, I3.extraSidePolynomial_eval, I3.extraSidePolynomial_eval]
    simp only [extraL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hdc_len : dc.val.length = 1024 := by rw [dc.property, usize_1024_val_any]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.zero_mul, Nat.zero_add]
      exact congrArg (· * (pt.getD 8 0) ^ i.val)
        ((congrArg absQM31 (list_getElem!_irrel_any dc.val i.val (by omega) _ _)).trans
          (hdc_val ⟨i.val, by omega⟩))
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.one_mul]
      exact congrArg (· * (pt.getD 9 0) ^ i.val)
        ((congrArg absQM31 (list_getElem!_irrel_any dc.val (28 + i.val) (by omega) _ _)).trans
          (hdc_val ⟨28 + i.val, by omega⟩))
  rw [hmask, heta_eq, hc_match, ← hterm_pub, hextra]

private theorem mle_congr_lt10 {R : Type} [CommRing R] (f g z1 z2 : Nat → R)
    (hf : ∀ row < 1024, f row = g row) (hz : ∀ c < 10, z1 c = z2 c) :
    Pin3Fold.mle 10 f z1 = Pin3Fold.mle 10 g z2 := by
  unfold Pin3Fold.mle Pin3Fold.eqWeight
  apply Finset.sum_congr rfl
  intro row hrow
  have hlt : row < 1024 := by simpa using Finset.mem_range.mp hrow
  rw [hf row hlt]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  rw [hz c (Finset.mem_range.mp hc)]

private theorem stmtPoint_congr_lt10 (p q : Nat → Pin3Fold.QM31Exact)
    (hpq : ∀ i < 10, p i = q i) (k : Fin 3) (c : Nat) (hc : c < 10) :
    Pin3Fold.stmtPoint p k c = Pin3Fold.stmtPoint q k c := by
  have hcarry : ∀ d ≤ 10, Pin3Fold.succCarry 10 p d = Pin3Fold.succCarry 10 q d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      simp only [Pin3Fold.succCarry, ih (by omega), hpq (10 - 1 - d) (by omega)]
  fin_cases k
  · exact hpq c hc
  · change Pin3Fold.succPoint 10 p c = Pin3Fold.succPoint 10 q c
    unfold Pin3Fold.succPoint
    rw [ite_eq_left hc, ite_eq_left hc, hpq c hc, hcarry (10 - 1 - c) (by omega)]
  · change Pin3Fold.absorbedPoint p c = Pin3Fold.absorbedPoint q c
    unfold Pin3Fold.absorbedPoint
    rw [hpq c hc]

theorem mle_stmtPoint_congr_lt10 (f p q : Nat → Pin3Fold.QM31Exact)
    (hpq : ∀ i < 10, p i = q i) (k : Fin 3) :
    Pin3Fold.mle 10 f (Pin3Fold.stmtPoint p k) = Pin3Fold.mle 10 f (Pin3Fold.stmtPoint q k) :=
  mle_congr_lt10 f f (Pin3Fold.stmtPoint p k) (Pin3Fold.stmtPoint q k) (fun _ _ => rfl)
    (fun c hc => stmtPoint_congr_lt10 p q hpq k c hc)

/-! ## 3. Stage 7 `roundValues` Equivalence -/

theorem s57Arith4_roundValues_eq
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (colsM : Columns PTOP.Satisfier.F 10) (sem : Semantic.Success)
    (hcols_len : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = colsM l (TracePhysP.physEquiv r))
    (hdc_val : ∀ k : Fin 56,
      absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (colsM 28) k)
    (alpha : List Q4) (r : Nat) (hr : r < 10) (halpha : alpha.length = r) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let term := I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base)) sp
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).roundValues
        (columns, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero)) alpha r =
      fun k => MRepF.symm
        (cube (9 - r) (fun s => oracle Native.g.w (extraCoefficients Native.g.order Native.g.first)
          Native.g.shift term (semanticChallenges22 MRepF (restrictSemantic21 sem))
          (MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero)) colsM
          (alpha.map MRepF ++ Native.g.nodes k :: s))) := by
  intro sp term
  funext j
  unfold s57Arith4
  dsimp only
  let cs : Nat → Pin3Fold.QM31Exact := fun i =>
    Pin3Fold.absQM31 (q4ToQM31 (alpha.getD i Semantic.zero))
  let p := Pin3Redo.hostRoundPoly sp columns (s57ChallengesOf sem)
    (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc cs r
  let q := Classical.choose (Pin3Con.exists_canon_qm31 (p.eval (j.val : Pin3Fold.QM31Exact)))
  have hq_spec := Classical.choose_spec (Pin3Con.exists_canon_qm31 (p.eval (j.val : Pin3Fold.QM31Exact)))
  have hq_can : CanonQM31 q := hq_spec.1
  have hq_abs : absQM31 q = p.eval (j.val : PTOP.Satisfier.F) := hq_spec.2
  change qm31ToQ4 q = _
  rw [← mrepF_symm_absQM31_eq_qm31ToQ4_b2 q hq_can]
  apply mrepF_symm_congr_b2
  rw [hq_abs]
  have hrp := (Pin3Redo.round_poly_spec sp columns (s57ChallengesOf sem)
    (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc).eval_eq cs r (j.val : PTOP.Satisfier.F) hr
  rw [hrp, cube_eq_sum_bitsListB2]
  apply Finset.sum_congr rfl
  intro a ha
  have ha_lt : a < 2 ^ (9 - r) := Finset.mem_range.mp ha
  let pt : List PTOP.Satisfier.F := alpha.map MRepF ++ Native.g.nodes j :: bitsListB2 (9 - r) a
  have hpt_len : pt.length = 10 := by
    simp only [pt, List.length_append, List.length_map, List.length_cons, bitsListB2_length, halpha]
    omega
  have hlen_m : (alpha.map MRepF).length = r := by rw [List.length_map, halpha]
  have hsp_lt10 : ∀ i < 10, Pin3Fold.samplePoint 10 cs r (j.val : PTOP.Satisfier.F) a i = pt.getD i 0 := by
    intro i hi10
    unfold Pin3Fold.samplePoint
    by_cases hlt : i < r
    · rw [ite_eq_left hlt]
      have hcs : cs i = MRepF (alpha.getD i Semantic.zero) := absQM31_q4ToQM31_eq_mrepF_b2 _
      rw [hcs]
      have hi_len : i < (alpha.map MRepF).length := by omega
      have hi_a : i < alpha.length := by omega
      dsimp only [pt]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi_len, List.getElem?_map,
        List.getElem?_eq_getElem hi_a, Option.map_some, Option.getD_some, Option.getD_some]
    · by_cases heq : i = r
      · subst heq
        rw [ite_eq_right hlt, ite_eq_left rfl]
        dsimp only [pt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (alpha.map MRepF).length ≤ i),
          hlen_m, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rfl
      · rw [ite_eq_right hlt, ite_eq_right heq]
        have hidx : i - r = (i - r - 1) + 1 := by omega
        have hsub : 10 - 1 - i = (9 - r) - 1 - (i - r - 1) := by omega
        dsimp only [pt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (alpha.map MRepF).length ≤ i),
          hlen_m, hidx, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD,
          bitsListB2_getD (9 - r) a (i - r - 1) (by omega) ha_lt, hsub]
  let f_col : Fin 29 → Nat → Pin3Fold.QM31Exact := fun l row =>
    if h : row < 1024 then colsM l (TracePhysP.physEquiv ⟨row, h⟩) else 0
  refine (congrArg₂ (Pin3Redo.hostEvalCompose sp (s57ChallengesOf sem)
    (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc) ?_ ?_).trans
    (hostEvalCompose_eq_oracle sp f_col colsM dc sem (fun l r => by simp [f_col, r.isLt]) hdc_val pt hpt_len)
  · funext k l
    apply mle_congr_lt10
    · intro row hrow
      have hl_lt : l.val < columns.val.length := by rw [columns.property]; exact l.isLt
      have hr_lt : row < (columns.val[l.val]!).val.length := by rw [hcols_len l.val l.isLt]; exact hrow
      simp only [f_col, dite_eq_left hrow]
      change absQM31 _ = colsM l (TracePhysP.physEquiv ⟨row, hrow⟩)
      rw [list_getElem!_irrel_any columns.val l.val hl_lt _ _]
      rw [list_getElem!_irrel_any (columns.val[l.val]!).val row hr_lt _ _]
      exact hcols_val l ⟨row, hrow⟩
    · intro c hc
      exact stmtPoint_congr_lt10 _ _ hsp_lt10 k c hc
  · funext i
    exact hsp_lt10 i.val i.isLt

/-! ## 4. Stage 7 `terminalOk` Equivalence -/

theorem s57Arith4_terminalOk_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (colsM : Columns PTOP.Satisfier.F 10) (sem : Semantic.Success)
    (hcols_shape : Pin3Fold.ColumnShape columns)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = colsM l (TracePhysP.physEquiv r))
    (hdc_val : ∀ k : Fin 56,
      absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (colsM 28) k)
    (hcomp : Pin3Redo.ComposeSpecAt realComposeInst
      (I3.publicOf32 payment compiled, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero), dc)
      (Pin3Redo.hostEvalCompose (Compile.semanticView (I3.publicOf32 payment compiled))
        (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc))
    (alpha : List Q4) (halpha : alpha.length = 10) (running : Q4) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let term := I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base)) sp
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).terminalOk
        (columns, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero)) sem alpha running =
      decide (oracle Native.g.w (extraCoefficients Native.g.order Native.g.first)
        Native.g.shift term (semanticChallenges22 MRepF (restrictSemantic21 sem))
        (MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero)) colsM (alpha.map MRepF) = MRepF running) := by
  intro sp term
  let c := s57ChallengesOf sem
  let eta := q4ToQM31 (sem.later.getD 12 Semantic.zero)
  let pt := q4ListToArray10 alpha
  have hpt_at : ∀ (inst : Inhabited aspis_core.field.QM31) (i : Nat), i < 10 →
      @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst pt.val i =
        q4ToQM31 (alpha.getD i Semantic.zero) := by
    intro inst i hi
    unfold pt q4ListToArray10
    rw [Array.from_val, getElem!_pos _ i (by simp; exact hi), List.getElem_map, List.getElem_range]
  obtain ⟨claims, hcl_ok, cclaims, aclaims⟩ :=
    (Pin3Redo.point_claims_spec platform columns hcols_shape hcols_can).point_claims_ok pt
      (fun i hi => by rw [hpt_at _ i hi]; exact q4ToQM31_canon _)
  have cclaims' : ∀ k < 3, ∀ l < 29, Pin3Fold.CanonQM31 (claims.val[k]!).val[l]! := by
    intro k hk l hl
    have hk' : k < claims.val.length := by rw [claims.property]; exact hk
    have hl' : l < (claims.val[k]!).val.length := by rw [(claims.val[k]!).property]; exact hl
    have houter : claims.val[k]! =
        @getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
          (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
          claims.val k :=
      list_getElem!_irrel_any claims.val k hk' _ _
    have hinner : (claims.val[k]!).val[l]! =
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull
          (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
            (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
            claims.val k).val l := by
      rw [list_getElem!_irrel_any (claims.val[k]!).val l hl' _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull]
      exact congrArg (fun a : Array aspis_core.field.QM31 29#usize =>
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull a.val l) houter
    rw [hinner]
    exact cclaims k hk l hl
  obtain ⟨out, hout_call, cout, aout⟩ :=
    hcomp claims pt cclaims' (fun i hi => by rw [hpt_at _ i hi]; exact q4ToQM31_canon _)
  let rTerm : Result (core.result.Result aspis_core.field.QM31 r1_wire.Error) := do
    let r1 ← host_semantic.point_claims columns pt
    match r1 with
    | core.result.Result.Err e => ok (core.result.Result.Err e)
    | core.result.Result.Ok cl =>
      let r2 ← realComposeInst.call_mut (I3.publicOf32 payment compiled, c, eta, dc) (cl, pt)
      ok r2.1
  have hr_ok : rTerm = ok (core.result.Result.Ok out) := by
    dsimp only [rTerm]
    rw [hcl_ok, bind_ok]
    dsimp only
    rw [hout_call, bind_ok]
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).terminalOk
      (columns, dc, c, eta) sem alpha running = decide (qm31ToQ4 out = running) := by
    change (if h : ∃ q, rTerm = ok (core.result.Result.Ok q) then
      decide (qm31ToQ4 (Classical.choose h) = running) else false) = decide (qm31ToQ4 out = running)
    have hex : ∃ q, rTerm = ok (core.result.Result.Ok q) := ⟨out, hr_ok⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = out := by
      have h1 := Result.ok_injective ((Classical.choose_spec hex).symm.trans hr_ok)
      injection h1
    rw [hch]
  rw [hs57]
  apply decide_eq_decide.mpr
  have hpt_abs : ∀ (inst : Inhabited aspis_core.field.QM31) (i : Nat), i < 10 →
      Pin3Fold.absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst pt.val i) =
        (alpha.map MRepF).getD i 0 := by
    intro inst i hi
    rw [hpt_at inst i hi]
    change absQM31 (q4ToQM31 (alpha.getD i Semantic.zero)) = _
    rw [absQM31_q4ToQM31_eq_mrepF_b2]
    have hi' : i < alpha.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some]
  have hout_eq : absQM31 out = oracle Native.g.w (extraCoefficients Native.g.order Native.g.first)
      Native.g.shift term (semanticChallenges22 MRepF (restrictSemantic21 sem))
      (MRepF ((restrictSemantic21 sem).later.getD 12 Semantic.zero)) colsM (alpha.map MRepF) := by
    have h1 : absQM31 out = Pin3Redo.hostEvalCompose sp c eta dc
        (fun k l => Pin3Fold.absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun i => Pin3Fold.absQM31 pt.val[i.val]!) := aout
    rw [h1]
    have hf_col : ∀ (l : Fin 29) (r : Fin 1024),
        Pin3Fold.absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull
          (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _ columns.val l.val).val r.val) =
        colsM l (TracePhysP.physEquiv r) := by
      intro l r
      have hl_lt : l.val < columns.val.length := by rw [columns.property]; exact l.isLt
      have hr_lt : r.val < (columns.val[l.val]!).val.length := by rw [hcols_shape l.val l.isLt]; exact r.isLt
      have hout : (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _ columns.val l.val) =
          columns.val[l.val]! := list_getElem!_irrel_any columns.val l.val hl_lt _ _
      rw [hout]
      change absQM31 _ = _
      rw [list_getElem!_irrel_any (columns.val[l.val]!).val r.val hr_lt _ _]
      exact hcols_val l r
    have hcl_eq : (fun (k : Fin 3) (l : Fin 29) => Pin3Fold.absQM31 (claims.val[k.val]!).val[l.val]!) =
        (fun (k : Fin 3) (l : Fin 29) =>
          Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31
            (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
              Pin3Fold.instInhabitedQM31_pin3FoldProveFull
              (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _ columns.val l.val).val row))
            (Pin3Fold.stmtPoint (fun i => (alpha.map MRepF).getD i (0 : Pin3Fold.QM31Exact)) k)) := by
      funext k l
      have hk' : k.val < claims.val.length := by rw [claims.property]; exact k.isLt
      have hl' : l.val < (claims.val[k.val]!).val.length := by rw [(claims.val[k.val]!).property]; exact l.isLt
      have houter : claims.val[k.val]! =
          @getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
            (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
            claims.val k.val :=
        list_getElem!_irrel_any claims.val k.val hk' _ _
      have hinner : (claims.val[k.val]!).val[l.val]! =
          @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
            Pin3Fold.instInhabitedQM31_pin3FoldProveFull
            (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
              (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
              claims.val k.val).val l.val := by
        rw [list_getElem!_irrel_any (claims.val[k.val]!).val l.val hl' _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull]
        exact congrArg (fun a : Array aspis_core.field.QM31 29#usize =>
          @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
            Pin3Fold.instInhabitedQM31_pin3FoldProveFull a.val l.val) houter
      have ha1 := aclaims k l.val l.isLt
      have hpt_pin : ∀ i < 10,
          Pin3Fold.absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
            Pin3Fold.instInhabitedQM31_pin3FoldProveFull pt.val i) =
            (alpha.map MRepF).getD i (0 : Pin3Fold.QM31Exact) := fun i hi =>
        hpt_abs Pin3Fold.instInhabitedQM31_pin3FoldProveFull i hi
      rw [hinner]
      exact ha1.trans (mle_stmtPoint_congr_lt10 _ _ _ hpt_pin k)
    have hpt_fin : (fun i : Fin 10 => Pin3Fold.absQM31 pt.val[i.val]!) =
        fun i : Fin 10 => (alpha.map MRepF).getD i.val 0 :=
      funext fun i => hpt_abs _ i.val i.isLt
    exact (congrArg₂ (Pin3Redo.hostEvalCompose sp c eta dc) hcl_eq hpt_fin).trans
      (hostEvalCompose_eq_oracle sp _ colsM dc sem hf_col hdc_val (alpha.map MRepF) (by simp [halpha]))
  rw [← mrepF_symm_absQM31_eq_qm31ToQ4_b2 out cout, hout_eq]
  exact MRepF.symm_apply_eq

#print axioms mle_columns_eq_early_mle
#print axioms hostEvalCompose_eq_oracle
#print axioms s57Arith4_roundValues_eq
#print axioms s57Arith4_terminalOk_eq

end PTOP.R2L.Repair
end
