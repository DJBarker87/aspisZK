import F2MorningNativeWord

/-! Finite prefixes of the native sequential digest loop. Each rejected
word leaves the current limb unchanged, and an entropy error terminates
the whole digest at that point. The source has no fuel cap. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Classical HonestCall ManySpend.FiniteLaw
open M31RetryOutputFiber (Value)
open M31AcceptFiber (Word P31)
open PTOP.T1AssemblyPivot (indicator)

inductive NativeDigestResult (n : Nat) where
  | entropyError
  | exhausted
  | returned (limbs : Fin n → Value)

private def prepend (r : Value) {n : Nat} :
    NativeDigestResult n → NativeDigestResult (n + 1)
  | .entropyError => .entropyError
  | .exhausted => .exhausted
  | .returned xs => .returned (Fin.cons r xs)

private def digestStep {n : Nat} (retry : Law (NativeDigestResult (n + 1)))
    (next : Law (NativeDigestResult n)) : NativeWordResult → Law (NativeDigestResult (n + 1))
  | .entropyError => point .entropyError
  | .reject => retry
  | .accepted r => push next (prepend r)

def nativeDigestPrefix (step : Law NativeWordResult) :
    (fuel limbs : Nat) → Law (NativeDigestResult limbs)
  | 0, 0 => point (.returned fun i => Fin.elim0 i)
  | 0, _ + 1 => point .exhausted
  | _ + 1, 0 => point (.returned fun i => Fin.elim0 i)
  | fuel + 1, n + 1 =>
    bind step (digestStep (nativeDigestPrefix step fuel (n + 1)) (nativeDigestPrefix step fuel n))


theorem nativeDigestPrefix_returned_step (L : Law NativeWordResult)
    (fuel n : Nat) (r : Value) (xs : Fin n → Value) :
    (nativeDigestPrefix L (fuel + 1) (n + 1)).mass
        (fun out => out = .returned (Fin.cons r xs)) =
      L.mass (fun z => z = .reject) *
        (nativeDigestPrefix L fuel (n + 1)).mass (fun out => out = .returned (Fin.cons r xs)) +
      L.mass (fun z => z = .accepted r) *
        (nativeDigestPrefix L fuel n).mass (fun out => out = .returned xs) := by
  let t : NativeDigestResult (n + 1) → ℚ := fun out => indicator (out = .returned (Fin.cons r xs))
  let t' : NativeDigestResult n → ℚ := fun out => indicator (out = .returned xs)
  let retry := nativeDigestPrefix L fuel (n + 1)
  let next := nativeDigestPrefix L fuel n
  let x := expectation retry t
  let y := expectation next t'
  have hPush (z : Value) : expectation (push next (prepend z)) t =
      y * indicator (z = r) := by
    rw [expectation_push]
    by_cases hz : z = r
    · subst z
      simp only [indicator, ite_true, mul_one, y]
      congr 1
      funext out
      cases out <;> simp [t, t', prepend]
    · simp only [indicator, ite_eq_right hz, mul_zero]
      have hzero (out : NativeDigestResult n) : t (prepend z out) = 0 := by
        cases out <;> simp [t, prepend, indicator, hz]
      simp only [hzero, expectation_const]
  have hStep (z : NativeWordResult) :
      expectation (digestStep retry next z) t =
        x * indicator (z = .reject) + y * indicator (z = .accepted r) := by
    cases z with
    | entropyError => simp [digestStep, expectation_point, t, indicator]
    | reject => simp [digestStep, x, indicator]
    | accepted z => simp [digestStep, hPush z, indicator]
  simp only [nativeDigestPrefix, mass_expectation, expectation_bind]
  change expectation L (fun z => expectation (digestStep retry next z) t) = _
  rw [show (fun z => expectation (digestStep retry next z) t) =
    (fun z => x * indicator (z = .reject) + y * indicator (z = .accepted r)) from funext hStep,
    expectation_add, expectation_smul, expectation_smul]
  change x * _ + y * _ = _ * x + _ * y
  ring

/-- Equal single-word residue masses give equal complete-digest point
masses for every observation prefix. Entropy abort and exhaustion remain
separate outcomes, with no success conditioning in this equation. -/
theorem nativeDigestPrefix_returned_mass_equal (L : Law NativeWordResult)
    (hAtoms : ∀ a b : Value, L.mass (fun z => z = .accepted a) = L.mass (fun z => z = .accepted b))
    (fuel n : Nat) (xs ys : Fin n → Value) :
    (nativeDigestPrefix L fuel n).mass (fun out => out = .returned xs) =
      (nativeDigestPrefix L fuel n).mass (fun out => out = .returned ys) := by
  induction fuel generalizing n with
  | zero =>
    cases n with
    | zero =>
      have he : xs = ys := funext fun i => Fin.elim0 i
      rw [he]
    | succ n => simp [nativeDigestPrefix, mass_expectation, expectation_point, indicator]
  | succ fuel ih =>
    cases n with
    | zero =>
      have he : xs = ys := funext fun i => Fin.elim0 i
      rw [he]
    | succ n =>
      conv_lhs =>
        rw [← Fin.cons_self_tail xs, nativeDigestPrefix_returned_step]
      conv_rhs =>
        rw [← Fin.cons_self_tail ys, nativeDigestPrefix_returned_step]
      rw [hAtoms (xs 0) (ys 0), ih (n + 1) (Fin.cons (xs 0) (Fin.tail xs))
        (Fin.cons (ys 0) (Fin.tail ys)), ih n (Fin.tail xs) (Fin.tail ys)]

private theorem returnedMass_partition {n : Nat} (L : Law (NativeDigestResult n)) :
    ∑ xs : Fin n → Value, L.mass (fun out => out = .returned xs) =
      L.mass (fun out => ∃ xs, out = .returned xs) := by
  unfold Law.mass
  induction L.weights with
  | nil => simp
  | cons e rest ih =>
    have h : ∑ xs : Fin n → Value, @ite ℚ (e.1 = .returned xs)
        (Classical.propDecidable _) e.2 0 =
        @ite ℚ (∃ xs, e.1 = .returned xs) (Classical.propDecidable _) e.2 0 := by
      cases he : e.1 with
      | entropyError => simp
      | exhausted => simp
      | returned xs =>
        rw [Finset.sum_eq_single xs]
        · simp
        · intro ys _ hn
          have hne : NativeDigestResult.returned xs ≠ .returned ys := by
            exact fun h => hn (NativeDigestResult.returned.inj h).symm
          simp [hne]
        · simp
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, h]

/-- For independent fresh calls with an equal-residue success-word law,
conditioning only on completion of this bounded observation gives exact
uniformity over all n canonical limbs, including the wallet's n=8. -/
theorem nativeDigestPrefix_conditioned_uniform (fill : Law (Option Word)) (okMass : ℚ)
    (hUniformReturn : ∀ E : Word → Prop,
      fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E)
    (fuel n : Nat) (xs : Fin n → Value)
    (hSuccess : 0 < (nativeDigestPrefix (push fill nativeWordDecode) fuel n).mass
      (fun out => ∃ ys, out = .returned ys)) :
    (nativeDigestPrefix (push fill nativeWordDecode) fuel n).mass (fun out => out = .returned xs) /
      (nativeDigestPrefix (push fill nativeWordDecode) fuel n).mass (fun out => ∃ ys, out = .returned ys) =
      1 / (P31 : ℚ) ^ n := by
  let step := push fill nativeWordDecode
  let law := nativeDigestPrefix step fuel n
  have hAtom (v : Fin n → Value) : law.mass (fun out => out = .returned v) =
      law.mass (fun out => out = .returned xs) :=
    nativeDigestPrefix_returned_mass_equal step (fun a b =>
      (nativeWord_acceptedMass fill okMass hUniformReturn a).trans
        (nativeWord_acceptedMass fill okMass hUniformReturn b).symm) fuel n v xs
  have h := returnedMass_partition law
  simp only [hAtom, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin] at h
  push_cast at h
  change _ / law.mass (fun out => ∃ ys, out = .returned ys) = _
  have hp : (P31 : ℚ) ^ n ≠ 0 := by
    apply pow_ne_zero
    norm_num [P31]
  apply (div_eq_div_iff hSuccess.ne' hp).mpr
  rw [one_mul, ← h]
  exact mul_comm _ _

def nativeDigestStop {n : Nat} (entropyFailed : Bool) : NativeDigestResult n :=
  if entropyFailed then .entropyError else .exhausted

def nativeWordAccepted : NativeWordResult → Bool
  | .accepted _ => true
  | _ => false

/-- The two stop masses retain their separate causes. A word-level error
adds its mass only to the entropy-error outcome, a reject restarts the
current limb, and acceptance advances the limb counter. -/
theorem nativeDigestPrefix_stop_step (L : Law NativeWordResult)
    (fuel n : Nat) (entropyFailed : Bool) :
    (nativeDigestPrefix L (fuel + 1) (n + 1)).mass (fun out => out = nativeDigestStop entropyFailed) =
      indicator (entropyFailed = true) * L.mass (fun z => z = .entropyError) +
      L.mass (fun z => z = .reject) *
        (nativeDigestPrefix L fuel (n + 1)).mass (fun out => out = nativeDigestStop entropyFailed) +
      L.mass (fun z => nativeWordAccepted z = true) *
        (nativeDigestPrefix L fuel n).mass (fun out => out = nativeDigestStop entropyFailed) := by
  let t : NativeDigestResult (n + 1) → ℚ := fun out => indicator (out = nativeDigestStop entropyFailed)
  let t' : NativeDigestResult n → ℚ := fun out => indicator (out = nativeDigestStop entropyFailed)
  let retry := nativeDigestPrefix L fuel (n + 1)
  let next := nativeDigestPrefix L fuel n
  let x := expectation retry t
  let y := expectation next t'
  let f := indicator (entropyFailed = true)
  have hPush (z : Value) : expectation (push next (prepend z)) t = y := by
    rw [expectation_push]
    congr 1
    funext out
    cases entropyFailed <;> cases out <;> simp [t, t', prepend, nativeDigestStop, indicator]
  have hStep (z : NativeWordResult) :
      expectation (digestStep retry next z) t =
        f * indicator (z = .entropyError) + x * indicator (z = .reject) +
          y * indicator (nativeWordAccepted z = true) := by
    cases z with
    | entropyError => cases entropyFailed <;> simp [digestStep, expectation_point, t, f, nativeDigestStop,
        indicator, nativeWordAccepted]
    | reject => simp [digestStep, x, indicator, nativeWordAccepted]
    | accepted z => simp [digestStep, hPush z, indicator, nativeWordAccepted]
  simp only [nativeDigestPrefix, mass_expectation, expectation_bind]
  change expectation L (fun z => expectation (digestStep retry next z) t) = _
  rw [show (fun z => expectation (digestStep retry next z) t) =
    (fun z => f * indicator (z = .entropyError) + x * indicator (z = .reject) +
        y * indicator (nativeWordAccepted z = true)) from funext hStep,
    expectation_add, expectation_add, expectation_smul, expectation_smul, expectation_smul]
  change f * _ + x * _ + y * _ = f * _ + _ * x + _ * y
  ring

theorem nativeEightKey_conditioned_uniform (fill : Law (Option Word)) (okMass : ℚ)
    (hUniformReturn : ∀ E : Word → Prop,
      fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E)
    (fuel : Nat) (xs : Fin 8 → Value)
    (hSuccess : 0 < (nativeDigestPrefix (push fill nativeWordDecode) fuel 8).mass
      (fun out => ∃ ys, out = .returned ys)) :
    (nativeDigestPrefix (push fill nativeWordDecode) fuel 8).mass (fun out => out = .returned xs) /
      (nativeDigestPrefix (push fill nativeWordDecode) fuel 8).mass (fun out => ∃ ys, out = .returned ys) =
      1 / AspisE2E.WitnessHardnessN1.p8 := by
  rw [nativeDigestPrefix_conditioned_uniform fill okMass hUniformReturn fuel 8 xs hSuccess]
  simp only [AspisE2E.WitnessHardnessN1.p8, AspisE2E.MerkleForest.poseidon2DigestCard,
    ← Nat.cast_pow, P31]

#print axioms nativeDigestPrefix_returned_step
#print axioms nativeDigestPrefix_returned_mass_equal
#print axioms nativeDigestPrefix_conditioned_uniform
#print axioms nativeDigestPrefix_stop_step
#print axioms nativeEightKey_conditioned_uniform
end AspisE2E.F2Morning
