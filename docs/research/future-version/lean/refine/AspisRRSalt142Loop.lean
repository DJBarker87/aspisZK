import AspisRRSalt3Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt142
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundSalt3

/-- A compatibility loop carries private and public observations separately.
It retains the old sampler's ordering; it does not construct the observations. -/
def loopWithInputs {Private PublicInput : Type} (P : PubData)
    (accept : Nat → Nat → Private → PublicInput → List State → Bool)
    (privateInput : Nat → Nat → Private) (publicInput : Nat → Nat → PublicInput)
    (m : Nat) (s : CallSeeds) : Nat → Nat → Program Bytes State Unit
  | k, 0 => bind (readList (attemptInputs P m s k)) fun _ => .done ()
  | k, r + 1 => bind (readList (attemptInputs P m s k)) fun v =>
      if accept m k (privateInput m k) (publicInput m k) v then .done ()
      else loopWithInputs P accept privateInput publicInput m s (k + 1) r

/-- Ignoring the added observations exactly recovers the previous program. -/
theorem loop_instance {Private PublicInput : Type} (P : PubData) (acc : AccFn)
    (privateInput : Nat → Nat → Private) (publicInput : Nat → Nat → PublicInput)
    (m : Nat) (s : CallSeeds) : ∀ r k,
    loopWithInputs P (fun m k _ _ v => acc m k v) privateInput publicInput m s k r =
      loopR P acc m s k r := by
  intro r
  induction r with
  | zero => intro k; rfl
  | succ r ih =>
    intro k
    simp only [loopWithInputs, loopR, ih]
    congr 1
    funext v
    cases acc m k v <;> rfl

#print axioms loop_instance
end AspisRR.RoundSalt142
end
