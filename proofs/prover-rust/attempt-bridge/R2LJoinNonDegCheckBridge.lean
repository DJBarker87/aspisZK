import ProverAspis.Funs

/-!
# Emitted `NonDegenerateCheck::accepted` Value Characterization (`R2LJoinNonDegCheckBridge`)

Proves that the actual emitted `NonDegenerateCheck::accepted` body
(`crates/aspis-r1-cost-probe/src/prover.rs:776-780`, transcribed verbatim as
`PTOP.R2L.Asm3.nonDegenerateCheckAccepted` in `R2LAsm3Quick.lean:52-69`) evaluates
unconditionally to `ok (decide (ch.kappa.c1 ≠ QM31.ZERO ∧ ch.alpha0.c1 ≠ QM31.ZERO), self)`,
matching `PTOP.R2L.S8.nonDegenerateCheckInst` (`NonDegenerateValues`) on canonical `WideExact`
challenges.

This confirms that the mismatch between `PTOP.R2L.S8.nonDegenerateCheckInst` (in
`R2LS8FinalNonDeg`) and `PTOP.R2L.Asm3.nonDegenerateCheckInst` (in `R2LAsm3QuickFinal`) is
a narrow/synthetic theorem statement in `R2LS8Outcome.lean:73-75`, NOT a code-vs-model difference.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Join

open Aeneas Aeneas.Std Result ProverAspis

/-- Exact body of emitted `NonDegenerateCheck::accepted` (`prover.rs:776-780`),
definitionally identical to `PTOP.R2L.Asm3.nonDegenerateCheckAccepted`. -/
def emittedNonDegenerateCheckAccepted
    (self : Unit)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    Result (Bool × Unit) := do
  let q ← aspis_core.field.wide_exact.WideExact.impl.c1 challenges.kappa
  let b ←
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q
      aspis_core.field.QM31.ZERO
  if b then
    let q1 ← aspis_core.field.wide_exact.WideExact.impl.c1 challenges.alpha0
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q1
        aspis_core.field.QM31.ZERO
    Result.ok (b1, self)
  else
    Result.ok (false, self)

private def qm31BeqNd (a b : aspis_core.field.QM31) : Bool :=
  (a.c0.a == b.c0.a) && (a.c0.b == b.c0.b) && (a.c1.a == b.c1.a) && (a.c1.b == b.c1.b)

private theorem qm31BeqNd_iff (a b : aspis_core.field.QM31) :
    qm31BeqNd a b = true ↔ a = b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  unfold qm31BeqNd
  simp [Bool.and_eq_true]

private theorem qm31_eq_beq_nd (a b : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok (qm31BeqNd a b) := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq qm31BeqNd
  simp only [bind_ok]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;>
    by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;>
    simp [h0, h1, h2, h3]

private theorem qm31_ne_beq_nd (a b : aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
      ok (!(qm31BeqNd a b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let b1 ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok (!b1)) = _
  rw [qm31_eq_beq_nd]
  simp [bind_tc_eq, bind_ok]

/-- Unconditional evaluation of emitted `NonDegenerateCheck::accepted`. -/
theorem emittedNonDegenerateCheckAccepted_eq
    (self : Unit)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    ∃ b, emittedNonDegenerateCheckAccepted self challenges = ok (b, self) ∧
      (b = true ↔ challenges.kappa.c1 ≠ aspis_core.field.QM31.ZERO ∧
                  challenges.alpha0.c1 ≠ aspis_core.field.QM31.ZERO) := by
  unfold emittedNonDegenerateCheckAccepted aspis_core.field.wide_exact.WideExact.impl.c1
  simp only [bind_ok, qm31_ne_beq_nd]
  cases hk : qm31BeqNd challenges.kappa.c1 aspis_core.field.QM31.ZERO with
  | true =>
    refine ⟨false, by simp, ?_⟩
    have hkeq := (qm31BeqNd_iff _ _).mp hk
    simp [hkeq]
  | false =>
    cases ha : qm31BeqNd challenges.alpha0.c1 aspis_core.field.QM31.ZERO with
    | true =>
      refine ⟨false, by simp, ?_⟩
      have haeq := (qm31BeqNd_iff _ _).mp ha
      simp [haeq]
    | false =>
      refine ⟨true, by simp, ?_⟩
      have hkne : challenges.kappa.c1 ≠ aspis_core.field.QM31.ZERO := fun h => by
        rw [(qm31BeqNd_iff _ _).mpr h] at hk; simp at hk
      have hane : challenges.alpha0.c1 ≠ aspis_core.field.QM31.ZERO := fun h => by
        rw [(qm31BeqNd_iff _ _).mpr h] at ha; simp at ha
      simp [hkne, hane]

#print axioms emittedNonDegenerateCheckAccepted_eq

end PTOP.R2L.Join
end
