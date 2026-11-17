import AspisRRHybrids

/-! Fixed challenge grammar and two guards. This is a model-level repair of
S3 only. Whole-call source conformance and the other fixed Props are separate
obligations; this file does not claim their discharge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling

/-- Pinned client ea976ef67b6, crates/aspis-r1-cost-probe/src/r1_wire.rs:
335-337 and transcript.rs:24-25,41-60. Every raw squeeze input is the
32-byte state followed by 01. This includes cached and repeated squeezes. -/
def challengeAddress (a : Bytes) : Prop :=
  ∃ s : State, a = bytes s ++ [1]

/-- No free challenge predicate. Retain the original causal uniform-ROM
realization clause and expose support safety explicitly, so downstream users
need no unproved conversion from event equality to positive-support facts.
The second conjunct is a conformance requirement, not its discharge. -/
def S3Fixed (S : Simulator) : Prop :=
  S3 S challengeAddress ∧
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.programmed, ¬ challengeAddress av.1

/-- A pure abort with no reads/programming, retaining the prior table. -/
def abortRecord (h : History) : CallRecord := ⟨none, h.table, [], [], false⟩

def abortSimulator : Simulator := fun _ h => [(abortRecord h, 1)]

/-- A concrete bad simulator: it writes one challenge address deliberately.
No oracle read or other metadata is used to conceal that write. -/
def challengeProgrammer (s v : State) : Simulator := fun _ h =>
  let a := bytes s ++ [1]
  [(⟨none, (fun b => if b = a then (h.table a).or (some v) else h.table b),
      [(a, v)], [(a, v)], decide (h.table a ≠ none)⟩, 1)]

theorem challenge_programmer_fails (s v : State) (x : Public) (h : History) :
    ¬ S3Fixed (challengeProgrammer s v) := by
  intro hs
  have safety := hs.2 x h _ (List.mem_singleton_self _) (by norm_num)
    (bytes s ++ [1], v) (List.mem_singleton_self _)
  exact safety ⟨s, rfl⟩

theorem abort_satisfies_S3Fixed : S3Fixed abortSimulator := by
  constructor
  · refine ⟨1, by omega, fun _ _ h => .done (abortRecord h), ?_, ?_⟩
    · intro x h E
      simp [abortSimulator, probability, lazyMean, mean, eval]
    · intro t x h H
      simp [eval, abortRecord]
  · intro x h ow hm hp av ha
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at ha

theorem S3Fixed_no_challenge_programming (S : Simulator) (hs : S3Fixed S)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (av : Bytes × State) (programmed : av ∈ ow.1.programmed) :
    ¬ challengeAddress av.1 := hs.2 x h ow supported positive av programmed

#print axioms challenge_programmer_fails
#print axioms abort_satisfies_S3Fixed
#print axioms S3Fixed_no_challenge_programming
end AspisRR.Fixed
end
