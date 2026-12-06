import AspisDepositPlan10

/-! Open source-success frontier for sub-result 1. These targets are not
contracts, hypotheses of the plug, or proved success lemmas. Defined results
retain the actual emitted computations without evaluating any hash or tree. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix11
open Aeneas Aeneas.Std AspisX2

/-- Canonical field words, expressed without executing field arithmetic. -/
def CanonicalWords11 {N : Usize} (xs : Array aspis_core.field.M31 N) : Prop :=
  ∀ x ∈ xs.val, x.val < 2147483647

/-- Missing symbolic lemma for the exact emitted permutation. -/
def PermutationSuccessGoal11 : Prop :=
  ∀ state : Array aspis_core.field.M31 16#usize,
    CanonicalWords11 state →
    ∃ out : Array aspis_core.field.M31 16#usize,
      aspis_statement.poseidon2.permute_optimized_untraced state = .ok out ∧
      CanonicalWords11 out

def ZeroDigest11 : Array aspis_core.field.M31 8#usize :=
  Array.repeat 8#usize (0#u32)

/-- Proposed one-unit note, asset one. The output is a defined result,
not a chosen constant digest and not an assertion that the result is ok. -/
def CommitmentComputation11 : Result (Array aspis_core.field.M31 8#usize) :=
  aspis_statement.pool_v1.format.pool_v1_note_commitment ZeroDigest11 (1#u32) (1#u32) ZeroDigest11

/-- The lane is computed from that same commitment, never independently
fixed to a numeral. This target is still upstream of the lane/page images. -/
def LaneComputation11 := do
  let commitment ← CommitmentComputation11
  aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment

/-- Open commitment target after the required std observations are supplied.
This is not used as a hypothesis of any theorem in this round. -/
def CommitmentSuccessGoal11 : Prop :=
  ∃ commitment : Array aspis_core.field.M31 8#usize,
    CommitmentComputation11 = .ok commitment ∧ CanonicalWords11 commitment

theorem zero_canonical11 : CanonicalWords11 ZeroDigest11 := by
  intro x hx
  have equal : x = 0#u32 := by simpa [ZeroDigest11,Array.repeat] using hx
  subst x
  decide

/-- Sizes come from the constant arrays' types; no rounds are reduced. -/
theorem permutation_round_bounds11 :
    aspis_statement.poseidon2.EXTERNAL_INITIAL.val.length = 4 ∧
    aspis_statement.poseidon2.INTERNAL.val.length = 14 ∧
    aspis_statement.poseidon2.EXTERNAL_FINAL.val.length = 4 := by
  exact ⟨aspis_statement.poseidon2.EXTERNAL_INITIAL.length_eq,
    aspis_statement.poseidon2.INTERNAL.length_eq,
    aspis_statement.poseidon2.EXTERNAL_FINAL.length_eq⟩

#print PermutationSuccessGoal11
#print CommitmentSuccessGoal11
#print axioms zero_canonical11
#print axioms permutation_round_bounds11
#print axioms PermutationSuccessGoal11
#print axioms CommitmentSuccessGoal11
end AspisRefine.BorrowFix11
end
