import R2LAttemptExtraRank
import ClientQM31MulRefine

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def extraChallengePower (a b : QM31Exact) (k : Nat) : QM31Exact :=
  if k = 0 then a^15 else if k = 1 then b^2 else if k = 2 then b^3 else if k = 3 then b^18 else b^19

/-- The exact ordered multiplication prefix returns canonical columns with
powers (a^15,b^2,b^3,b^18,b^19). Only canonical input words are assumed. -/
theorem extra_challenge_columns_field (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) :
    ∃ columns, extraChallengeColumns a b = ok columns ∧
      ∀ k : Nat, k < 5 → CanonQM31 columns[k]! ∧
        absQM31 columns[k]! = extraChallengePower (absQM31 a) (absQM31 b) k := by
  obtain ⟨a2, ha2, ca2, ea2⟩ := qm31_mul_refines a a ca ca
  obtain ⟨a4, ha4, ca4, ea4⟩ := qm31_mul_refines a2 a2 ca2 ca2
  obtain ⟨a8, ha8, ca8, ea8⟩ := qm31_mul_refines a4 a4 ca4 ca4
  obtain ⟨a12, ha12, ca12, ea12⟩ := qm31_mul_refines a8 a4 ca8 ca4
  obtain ⟨a14, ha14, ca14, ea14⟩ := qm31_mul_refines a12 a2 ca12 ca2
  obtain ⟨a15, ha15, ca15, ea15⟩ := qm31_mul_refines a14 a ca14 ca
  obtain ⟨b2, hb2, cb2, eb2⟩ := qm31_mul_refines b b cb cb
  obtain ⟨b3, hb3, cb3, eb3⟩ := qm31_mul_refines b2 b cb2 cb
  obtain ⟨b4, hb4, cb4, eb4⟩ := qm31_mul_refines b2 b2 cb2 cb2
  obtain ⟨b8, hb8, cb8, eb8⟩ := qm31_mul_refines b4 b4 cb4 cb4
  obtain ⟨b16, hb16, cb16, eb16⟩ := qm31_mul_refines b8 b8 cb8 cb8
  obtain ⟨b18, hb18, cb18, eb18⟩ := qm31_mul_refines b16 b2 cb16 cb2
  obtain ⟨b19, hb19, cb19, eb19⟩ := qm31_mul_refines b18 b cb18 cb
  refine ⟨Array.make 5#usize [a15,b2,b3,b18,b19], ?_, ?_⟩
  · simp only [extraChallengeColumns, ha2, ha4, ha8, ha12, ha14, ha15,
      hb2, hb3, hb4, hb8, hb16, hb18, hb19, bind_ok]
  · intro k hk
    interval_cases k
    · change CanonQM31 a15 ∧ absQM31 a15 = (absQM31 a)^15
      refine ⟨ca15, ?_⟩
      rw [ea15, ea14, ea12, ea8, ea4, ea2]
      ring
    · change CanonQM31 b2 ∧ absQM31 b2 = (absQM31 b)^2
      refine ⟨cb2, ?_⟩
      rw [eb2]; ring
    · change CanonQM31 b3 ∧ absQM31 b3 = (absQM31 b)^3
      refine ⟨cb3, ?_⟩
      rw [eb3, eb2]; ring
    · change CanonQM31 b18 ∧ absQM31 b18 = (absQM31 b)^18
      refine ⟨cb18, ?_⟩
      rw [eb18, eb16, eb8, eb4, eb2]; ring
    · change CanonQM31 b19 ∧ absQM31 b19 = (absQM31 b)^19
      refine ⟨cb19, ?_⟩
      rw [eb19, eb18, eb16, eb8, eb4, eb2]; ring

/-- Canonical tower words have canonical base-field components. -/
theorem extra_component_canonical (x : aspis_core.field.QM31) (cx : CanonQM31 x) (r : Nat) :
    CanonM31 (extraComponent x r) := by
  unfold extraComponent
  split
  · exact cx.1.1
  · split
    · exact cx.1.2
    · split
      · exact cx.2.1
      · exact cx.2.2

#print axioms extra_challenge_columns_field
#print axioms extra_component_canonical
end PTOP.R2L
end
