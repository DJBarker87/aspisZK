import V1WitnessSuffix
import V1NormalizeData

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Repaired
open PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] preludeCode treeCode semanticCode

def eraseOpening21Witness (m : OpeningMaterial21) : OpeningMaterial21 :=
  {m with material := {m.material with witness := []}}

/-- This is only byte-witness irrelevance. It does not assert privacy of pre,
which is captured in the installed arithmetic functions. -/
structure ByteWitnessSafe {C D : Type} (s : CallInputs21 C D) : Prop where
  encoder : ∀ k, eraseEncoder (s.data k).encoder (s.data k).witness =
    eraseEncoder (s.data k).encoder []
  columns4 : ∀ m, s.arith4.columns {m with witness := []} = s.arith4.columns m
  columns5 : ∀ m, s.arith5.columns (eraseOpening21Witness m) = s.arith5.columns m
  inactive : ∀ q m, s.arith5.inactive q (eraseOpening21Witness m) = s.arith5.inactive q m
  weights : ∀ m k, s.arith5.weights (eraseOpening21Witness m) k = s.arith5.weights m k

def eraseWitnessCall {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  replaceData s (fun k => eraseDataWitness (s.data k))

theorem afterPrelude33_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (k : Nat) (d : AttemptData)
    (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (pad : PVSim.Semantic.Padding) (r : List (Bytes × State) × PVSim.Prelude.Result) :
    afterPrelude33 k (eraseDataWitness d) s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum
      (backbone21 s).arith4 (backbone21 s).arith5 r =
    afterPrelude33 k d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum
      (backbone21 s).arith4 (backbone21 s).arith5 r := by
  have h4 : ∀ m, (backbone21 s).arith4.columns (eraseMaterialWitness m) =
      (backbone21 s).arith4.columns m := fun m => hs.columns4 (restrictMaterial21 m)
  have h5 : ∀ m, (backbone21 s).arith5.columns (eraseOpeningWitness m) =
      (backbone21 s).arith5.columns m := fun m => hs.columns5 (restrictOpening21 m)
  have hi : ∀ q m, (backbone21 s).arith5.inactive q (eraseOpeningWitness m) =
      (backbone21 s).arith5.inactive q m := fun q m => hs.inactive q (restrictOpening21 m)
  have hw : ∀ m v, (backbone21 s).arith5.weights (eraseOpeningWitness m) v =
      (backbone21 s).arith5.weights m v := fun m v => hs.weights (restrictOpening21 m) v
  have hp : afterPrelude314m (eraseDataWitness d) s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r =
      afterPrelude314m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r := rfl
  simp only [afterPrelude33, hp,
    afterPrefix4_eraseWitness _ h4 d he, afterPrefix6_eraseWitness _ h5 hi hw d he]

def attemptWith33 {C D : Type} (s : CallInputs21 C D) (k : Nat) (d : AttemptData) :
    Code33 AttemptResult21 :=
  bind (record33 (prelude33 k ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)) fun r =>
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  bind (record33 (afterPrelude33 k d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)) fun q =>
  .done (finishAttempt21 s d pad (r.1 ++ q.1) q.2)

theorem attempt33_asWith {C D : Type} (s : CallInputs21 C D) (k : Nat) (st : Store) :
    attempt33 s k st = attemptWith33 s k (attemptData7 (backbone21 s).data k st) := rfl

theorem attemptWith33_replaceData {C D : Type} (s : CallInputs21 C D)
    (data : Nat → AttemptData) (k : Nat) (d : AttemptData) :
    attemptWith33 (replaceData s data) k d = attemptWith33 s k d := rfl

theorem finishAttempt21_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (pad : PVSim.Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) :
    finishAttempt21 s (eraseDataWitness d) pad rs o = finishAttempt21 s d pad rs o := by
  simp only [finishAttempt21, prefixRun7_eraseWitness d he]

theorem attemptWith33_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (k : Nat) (d : AttemptData)
    (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder []) :
    attemptWith33 s k (eraseDataWitness d) = attemptWith33 s k d := by
  have hp : prelude33 k ⟨s.publicInput,d.variant⟩ [] d.coins d.encoder d.available d.store =
      prelude33 k ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store :=
    (prelude33_encoder_congr k d.encoder d.encoder d.witness [] he _ _ _ _).symm
  unfold attemptWith33
  change bind (record33 (prelude33 k ⟨s.publicInput,d.variant⟩ [] d.coins d.encoder d.available d.store)) _ = _
  rw [hp]
  apply congrArg (bind _)
  funext r
  simp only [afterPrelude33_eraseWitness s hs k d he, finishAttempt21_eraseWitness s d he]

theorem attempt33_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (k : Nat) (st : Store) :
    attempt33 (eraseWitnessCall s) k st = attempt33 s k st := by
  rw [attempt33_asWith, attempt33_asWith]
  change attemptWith33 (replaceData s _) k
    (eraseDataWitness (attemptData7 (backbone21 s).data k st)) = _
  rw [attemptWith33_replaceData]
  exact attemptWith33_eraseWitness s hs k _ (hs.encoder k)

theorem call33_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (n k : Nat) (st : Store) :
    call33 (eraseWitnessCall s) n k st = call33 s n k st := by
  induction n generalizing k st with
  | zero => rfl
  | succ n ih =>
    simp only [call33, attempt33_eraseWitness s hs]
    apply congrArg (bind _)
    funext r
    cases r.2.outcome <;> simp only [ih]

theorem guarded33_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (st : Store) :
    guarded33 (eraseWitnessCall s) st = guarded33 s st := by
  unfold guarded33
  change (if publicPrecheck21 s then _ else _) = _
  split
  · exact call33_eraseWitness s hs 8 0 st
  · rfl

theorem source_eraseWitness {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (st : Store) :
    honestCallGuarded21 (eraseWitnessCall s) st = honestCallGuarded21 s st := by
  have h := congrArg erase33 (guarded33_eraseWitness s hs st)
  simpa only [erase_guarded33, PTOP.ComposeStaged32P.guarded_fallback32] using h

theorem byteWitnessSafe_withCoins {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (pc : PC50) : ByteWitnessSafe (withCoins50 s pc) := by
  refine ⟨?_,hs.columns4,hs.columns5,hs.inactive,hs.weights⟩
  intro k
  simp only [withCoins50]
  split <;> exact hs.encoder k

#print axioms afterPrelude33_eraseWitness
#print axioms attemptWith33_eraseWitness
#print axioms attempt33_eraseWitness
#print axioms call33_eraseWitness
#print axioms guarded33_eraseWitness
#print axioms source_eraseWitness
#print axioms byteWitnessSafe_withCoins
end V1Close
