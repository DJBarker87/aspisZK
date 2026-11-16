import RawTranscriptFrameBytes

/-! L1 as an unconditional address-separation assertion is false. Public bytes
occur in publicInit, then are compressed to State; subsequent challenge reads
use the resulting State and a one-byte tag. No hash injectivity is assumed. -/
set_option autoImplicit false
namespace AspisRR.FreshnessCounterexample
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.RawTranscriptFrameBytes

/-- The first row's squeeze address, using exactly publicInit, rowZero and
squeeze from the landed framing/readers. -/
def firstChallenge (H : Bytes → State) (pub : Bytes) (root : State) : Bytes :=
  squeeze (bytes (H (rowZero (H (publicInit pub root)))))

theorem challenge_length (H : Bytes → State) (pub : Bytes) (root : State) :
    (firstChallenge H pub root).length = 33 := by
  simp [firstChallenge, squeeze, bytes_length]

/-- In particular a 1520/1524-byte corrected public serialization cannot be a
literal prefix of a 33-byte squeeze address. -/
theorem no_public_prefix (H : Bytes → State) (pub : Bytes) (root : State)
    (hlen : 33 < pub.length) : ¬ pub.IsPrefix (firstChallenge H pub root) := by
  intro hp
  have h := hp.length_le
  rw [challenge_length] at h
  omega

/-- A legitimate complete random-oracle table can be constant. Different
public inputs then give the same challenge address. This is a possible table,
not a claim that its probability is large. -/
theorem constant_table_alias (s root root' : State) (pub pub' : Bytes) :
    firstChallenge (fun _ => s) pub root =
      firstChallenge (fun _ => s) pub' root' := rfl

/-- Distinct byte strings are sufficient to refute the syntactic-prefix claim;
constant_table_alias also holds for any two distinct valid public statements. -/
theorem distinct_public_alias (s root : State) :
    ([] : Bytes) ≠ [0] ∧
    firstChallenge (fun _ => s) [] root =
      firstChallenge (fun _ => s) [0] root := by
  exact ⟨by simp, rfl⟩

/-- More basically, a parameterized S can read a chosen address while proving
any other statement. Public absorption places no restriction on its code. -/
theorem arbitrary_simulator_read (s root : State) (pub : Bytes) :
    let a := firstChallenge (fun _ => s) pub root
    a ∈ [a] := by simp

#print axioms challenge_length
#print axioms no_public_prefix
#print axioms constant_table_alias
#print axioms distinct_public_alias
#print axioms arbitrary_simulator_read
end AspisRR.FreshnessCounterexample
