import V1PublicView

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000

def replaceData {C D : Type} (s : CallInputs21 C D) (data : Nat → AttemptData) :
    CallInputs21 C D := {s with data := data}

/-- Only the data actually installed in attempt k matters. Variant and starting
store in the raw data record are overwritten before any execution. -/
theorem attempt33_replaceData {C D : Type} (s : CallInputs21 C D)
    (data : Nat → AttemptData) (k : Nat) (st : Store)
    (hd : attemptData7 (backbone21 (replaceData s data)).data k st =
      attemptData7 (backbone21 s).data k st) :
    attempt33 (replaceData s data) k st = attempt33 s k st := by
  unfold attempt33
  rw [hd]
  rfl

theorem call33_replaceData {C D : Type} (s : CallInputs21 C D)
    (data : Nat → AttemptData) (n k : Nat) (st : Store)
    (hd : ∀ j, k ≤ j → j < k+n → ∀ t,
      attemptData7 (backbone21 (replaceData s data)).data j t =
        attemptData7 (backbone21 s).data j t) :
    call33 (replaceData s data) n k st = call33 s n k st := by
  induction n generalizing k st with
  | zero => rfl
  | succ n ih =>
    simp only [call33, attempt33_replaceData s data k st (hd k (by omega) (by omega) st)]
    congr 1
    funext r
    cases r.2.outcome <;> try rfl
    rw [ih (k+1) r.2.store (by
      intro j hj hjn t
      exact hd j (by omega) (by omega) t)]

theorem guarded33_replaceData {C D : Type} (s : CallInputs21 C D)
    (data : Nat → AttemptData)
    (hd : ∀ j, j < 8 → ∀ t,
      attemptData7 (backbone21 (replaceData s data)).data j t =
        attemptData7 (backbone21 s).data j t) (st : Store) :
    guarded33 (replaceData s data) st = guarded33 s st := by
  unfold guarded33
  change (if publicPrecheck21 s then _ else _) = _
  split
  · exact call33_replaceData s data 8 0 st (fun j _ hj t => hd j hj t)
  · rfl

/-- This normalization keeps the witness and encoder for now. Their erasure
requires the separately proved installed-encoder/arithmetic invariance. -/
def normalizeData (data : Nat → AttemptData) : Nat → AttemptData := fun k =>
  {data k with variant := 2, store := [], coins := (0, fun _ => (0,0))}

theorem normalized_withCoins_attempt {C D : Type} (s : CallInputs21 C D)
    (pc : PC50) (k : Nat) (hk : k < 8) (st : Store) :
    attemptData7 (backbone21 (withCoins50 (replaceData s (normalizeData s.data)) pc)).data k st =
      attemptData7 (backbone21 (withCoins50 s pc)).data k st := by
  simp only [attemptData7, backbone21, withCoins50, dite_eq_left hk,
    replaceData, normalizeData]

theorem normalized_withCoins_guarded {C D : Type} (s : CallInputs21 C D)
    (pc : PC50) (st : Store) :
    guarded33 (withCoins50 (replaceData s (normalizeData s.data)) pc) st =
      guarded33 (withCoins50 s pc) st := by
  change guarded33 (replaceData (withCoins50 s pc)
    (withCoins50 (replaceData s (normalizeData s.data)) pc).data) st = _
  apply guarded33_replaceData
  intro k hk t
  exact normalized_withCoins_attempt s pc k hk t

/-- Exact source program equality, not merely equality of final observations. -/
theorem normalized_withCoins_source {C D : Type} (s : CallInputs21 C D)
    (pc : PC50) (st : Store) :
    honestCallGuarded21 (withCoins50 (replaceData s (normalizeData s.data)) pc) st =
      honestCallGuarded21 (withCoins50 s pc) st := by
  have h := congrArg erase33 (normalized_withCoins_guarded s pc st)
  simpa only [erase_guarded33, PTOP.ComposeStaged32P.guarded_fallback32] using h

#print axioms attempt33_replaceData
#print axioms call33_replaceData
#print axioms guarded33_replaceData
#print axioms normalized_withCoins_attempt
#print axioms normalized_withCoins_guarded
#print axioms normalized_withCoins_source
end V1Close
