import AspisRR191Fixture

/-! Round 191, item 2: compiled witnesses for the places where the round 166 to
190 statements do NOT generalise unchanged to `N` honest calls, and the
compatibility of the new fixture with round 168's on calls 0 and 1. Each
witness is a small closed statement about the existing definitions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round191
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-! ### Mismatch 1: the call index in the salt (round 156 base, round 157 `salt_call`). -/

/-- Round 156's base marks only call 0: calls 1 and 2 have the SAME salts at
every position. Hence `Round157.salt_call` (hypothesis `a ≤ 1`) cannot be
extended to three calls. -/
theorem salt_call_needs_two_calls (i : Nat) :
    Round157.salt (Round156.base 1) i = Round157.salt (Round156.base 2) i ∧ (1:Nat) ≠ 2 := by
  refine ⟨?_, by decide⟩
  funext j
  simp [Round157.salt, Round156.base]

/-! ### Mismatch 2: the two-coordinate seed tape (round 168 `expand`). -/

/-- Round 168's tape has two coordinates and reads call `a` at `a % 2`: the
third call reuses call 0's secret seed. A secret per-call seed for each of `N`
calls needs a tape with `N` coordinates (`SeedTape` is `Fin 2 → State`). -/
theorem expand_wraps (t : Round168.SeedTape) : Round168.expand t 2 = Round168.expand t 0 := rfl

/-- Consequence for the derivation addresses of round 168's fixture: with the
round 156 base and the wrapped tape, calls 1 and 3 derive the same address at
every position, so `Fixed.derive_injective` (hypothesis `a ≤ 1`) and the
inventory built on it fail for four calls. -/
theorem derive_collision_calls_one_three (t : Round168.SeedTape) (i : Nat) :
    Round168.Fixed.derive (Round168.expand t) 1 i = Round168.Fixed.derive (Round168.expand t) 3 i := by
  have salt : Round157.salt (Round156.base 1) i = Round157.salt (Round156.base 3) i := by
    funext j
    simp [Round157.salt, Round156.base]
  have seed : Round168.expand t 1 = Round168.expand t 3 := rfl
  unfold Round168.Fixed.derive
  rw [salt, seed]

/-! ### Compatibility: the new fixture is round 168's on calls 0 and 1. -/

theorem baseN_instanceId (a : Nat) : (baseN a).instanceId = (Round156.base a).instanceId := rfl

theorem baseN_salt_le_one (a : Nat) (ha : a ≤ 1) :
    Round157.salt (baseN a) = Round157.salt (Round156.base a) := by
  funext i j
  have h : a = 0 ∨ a = 1 := by omega
  rcases h with rfl | rfl <;> simp [Round157.salt, baseN, Round156.base]

theorem deriveN_eq_derive (tape : Nat → State) (a i : Nat) (ha : a ≤ 1) :
    deriveN tape a i = Round168.Fixed.derive tape a i := by
  unfold deriveN Round168.Fixed.derive
  rw [show Round157.salt (baseN a) i = Round157.salt (Round156.base a) i from
    congrFun (baseN_salt_le_one a ha) i]

/-! ### Mismatch 3: the adversary's reads are no longer all after the honest calls
(round 189 `not_outside2`, round 188 `actual_origins`). -/

/-- For a campaign whose first step is an adversary read, the first origin is
`adversary`; in round 188's decomposition the first origin is `sampler` (the
first segment is the 262145 sampler reads of call 0). So the origin pattern
that round 189's emptiness proof rests on does not hold once the adversary may
act before or between honest calls. -/
theorem first_origin_adversary {n : Nat} (tape : Nat → State) (a : Bytes) (f : State → CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genN tape (.ask a f) D)).2.2.1).head? = some VisitTrace.Origin.adversary :=
  genN_ask_first_origin tape a f D H

/-- The read is the first entry of the log, so it precedes every honest
segment; with `a = deriveN tape 0 0` (a tape-aware adversary) it is the address
that call 0's sampler reads first. `Outside2`-type events are therefore not
excluded by position; what excludes them in the real experiment is only that
the adversary does not know the secret seed (a seed-test term), which is the
touch-type term `outsideEpsN`. -/
theorem first_read_is_sampler_address {n : Nat} (tape : Nat → State) (f : State → CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genN tape (.ask (deriveN tape 0 0) f) D)).1).head? = some (deriveN tape 0 0, H (deriveN tape 0 0)) ∧
    (inputsN tape 0).head? = some (deriveN tape 0 0) :=
  ⟨genN_ask_first tape _ f D H, sampler_first_input tape⟩

#print axioms salt_call_needs_two_calls
#print axioms expand_wraps
#print axioms derive_collision_calls_one_three
#print axioms baseN_instanceId
#print axioms baseN_salt_le_one
#print axioms deriveN_eq_derive
#print axioms first_origin_adversary
#print axioms first_read_is_sampler_address
end AspisRR.Round191
end
