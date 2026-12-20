import F2MorningNativeDigest
import F2NightHonest

/-! The prospective salt-candidate tape can be fixed before the owner-key
challenge. Selection uses the owner-dependent commitment, in source order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Classical
open AspisE2E.F2CountExt AspisE2E.ExtractorCost AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (noteCommitment ownerKey poseidonPermutation)

inductive SaltSelection where
  | entropyError
  | exhausted
  | selected (salt commitment : Key)

/-- The tape entries are completed digest proposals or an entropy error.
The source starts the commitment only after a complete proposal. -/
def runSaltCandidates (owner : Key) (value asset : M31Exact) :
    List (Option Key) → PermQ M31Exact (SaltSelection × Nat)
  | [] => .ret (.exhausted, 0)
  | none :: _ => .ret (.entropyError, 0)
  | some salt :: tail =>
    (noteCommitmentQ owner value asset salt).bind fun commitment =>
      if commitment 7 = 0 then
        (runSaltCandidates owner value asset tail).map fun result => (result.1, result.2 + 1)
      else .ret (.selected salt commitment, 1)

def firstSaltCandidate (commit : Key → Key) : List (Option Key) → SaltSelection × Nat
  | [] => (.exhausted, 0)
  | none :: _ => (.entropyError, 0)
  | some salt :: tail =>
    let cm := commit salt
    if cm 7 = 0 then
      let result := firstSaltCandidate commit tail
      (result.1, result.2 + 1)
    else (.selected salt cm, 1)

theorem runSaltCandidates_eq (F : PState → PState) (owner : Key) (value asset : M31Exact)
    (proposals : List (Option Key)) :
    run F (runSaltCandidates owner value asset proposals) =
      firstSaltCandidate (fun salt => (noteCommitmentP F owner value asset salt).1) proposals := by
  induction proposals with
  | nil => rfl
  | cons proposal tail ih =>
    cases proposal with
    | none => rfl
    | some salt =>
      have hr := congrArg Prod.fst (eval_noteCommitment F owner value asset salt)
      change run F (noteCommitmentQ owner value asset salt) = _ at hr
      simp only [runSaltCandidates, firstSaltCandidate, run_bind, hr]
      split
      · rw [run_map, ih]
      · rfl

theorem runSaltCandidates_source (key : Key) (value asset : M31Exact) (proposals : List (Option Key)) :
    run poseidonPermutation (runSaltCandidates (ownerKey key) value asset proposals) =
      firstSaltCandidate (noteCommitment (ownerKey key) value asset) proposals := by
  rw [runSaltCandidates_eq]
  congr 1

theorem firstSaltCandidate_count_le (commit : Key → Key) (proposals : List (Option Key)) :
    (firstSaltCandidate commit proposals).2 ≤ proposals.length := by
  induction proposals with
  | nil => rfl
  | cons proposal tail ih =>
    cases proposal
    · simp [firstSaltCandidate]
    · simp only [firstSaltCandidate, List.length_cons]
      split <;> dsimp only <;> omega

theorem runSaltCandidates_exact_width16 (F : PState → PState)
    (owner : Key) (value asset : M31Exact) (proposals : List (Option Key)) :
    (qs F (runSaltCandidates owner value asset proposals)).length =
      3 * (run F (runSaltCandidates owner value asset proposals)).2 := by
  induction proposals with
  | nil => rfl
  | cons proposal tail ih =>
    cases proposal with
    | none => rfl
    | some salt =>
      have hn := congrArg Prod.snd (eval_noteCommitment F owner value asset salt)
      change (qs F (noteCommitmentQ owner value asset salt)).length = _ at hn
      rw [noteCommitmentP_snd] at hn
      simp only [runSaltCandidates, run_bind, qs_bind, List.length_append, hn]
      split
      · rw [run_map, qs_map, ih]
        omega
      · rfl

theorem runSaltCandidates_width16_le (F : PState → PState)
    (owner : Key) (value asset : M31Exact) (proposals : List (Option Key)) :
    (qs F (runSaltCandidates owner value asset proposals)).length ≤ 3 * proposals.length := by
  rw [runSaltCandidates_exact_width16, runSaltCandidates_eq]
  exact Nat.mul_le_mul_left _ (firstSaltCandidate_count_le _ _)

#print axioms runSaltCandidates_source
#print axioms runSaltCandidates_exact_width16
#print axioms runSaltCandidates_width16_le
end AspisE2E.F2Morning
