import AspisRRObligationRemainingFixed
import AspisRRKSDomainOverlap

/-! Model diagnostic for the round-20 separation step. A fixed source DATA
observer can contain a transcript operand without including it in draws.
This is not an instance of the Rust client or a KS-failure counterexample. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed.OperandGap
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open FS AspisR1
open AspisRR.ReadScope AspisRR.ScopePrefetch AspisRR.KSDomain

/-- No reconstruction from the call log; immutable source data. The missing
invariant is precisely the relation between frames and draw provenance. -/
def source (base : SourceCall) (s : State) : SourceObserver :=
  fun _ _ _ => { base with
    draws := ⟨[], [], ⟨[], []⟩⟩
    frames := [.challenge s]
    sourceSites := ∅
    paths := fun _ => none }

def record (s answer : State) : CallRecord :=
  ⟨none, fun _ => none, [(challengeInput s,answer)], [], false⟩

def drawn (base : SourceCall) (s : State) : DrawsObserver :=
  fun x h r => (source base s x h r).draws

theorem fixed_scope (base : SourceCall) (s answer : State) :
    ScopeAdmissible (source base s) (sourceFootprint (source base s)) ∧
    S6PrimeFixed (singletonSimulator (record s answer))
      (sourceFootprint (source base s)) := by
  refine ⟨rfl, ?_⟩
  intro x h ow member positive av read
  have eq := List.mem_singleton.mp member
  subst ow
  have eq := List.mem_singleton.mp read
  subst av
  apply List.mem_append_right
  exact List.mem_singleton.mpr rfl

theorem fixed_draws (base : SourceCall) (s answer : State)
    (guesses : History → Finset Bytes) :
    DrawsAdmissible (source base s) (drawn base s) ∧
    DrawsFresh (singletonSimulator (record s answer)) (drawn base s) guesses
      (fun _ => 0) ∧
    DrawsCausal (source base s) (drawn base s) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x h
    constructor
    · exact le_refl _
    · simp [probability, singletonSimulator, DrawHit, drawn, source]
  · intro x h r h' r' coins answers metadata
    rfl

/-- Guarded path attachment is also satisfied: the site inventory is empty.
It does not assert that every transcript operand is a source site. -/
theorem fixed_empty_paths (base : SourceCall) (s answer : State) :
    SourcePathsAdmissible (source base s) (fun _ _ _ _ => none) ∧
    SourcePathsFixed (singletonSimulator (record s answer)) (drawn base s)
      (fun _ _ _ _ => none) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro x h r i
    simp [source]
  · intro x h ow member positive H consistent i av root suffixes read annotation
    cases annotation

/-- Literal overlap has unit mass under this unit call law, despite zero
DrawHit mass for EVERY pre-call guess set. This is not a collision bound. -/
theorem input_overlap_mass_one (s answer : State) (x : Public) (h : History) :
    probability (singletonSimulator (record s answer) x h)
      (fun r => ∃ av ∈ r.log, av.1.take 32 = bytes s) = 1 := by
  have hit : ∃ av ∈ (record s answer).log, av.1.take 32 = bytes s := by
    refine ⟨(challengeInput s,answer), List.mem_singleton_self _, ?_⟩
    simp [challengeInput, bytes_length]
  simp [singletonSimulator, probability, hit]

/-- Corrected L1's explicit alias event holds deterministically here. Thus
zero DrawHit charge cannot pay for this alias event under the fixed Props. -/
theorem footprint_alias (base : SourceCall) (s : State) (x : Public)
    (h : History) (r : CallRecord) :
    BadState (sourceFootprint (source base s) x h r) (bytes s) := by
  refine ⟨challengeInput s, ?_, Or.inl rfl⟩
  apply List.mem_append_right
  exact List.mem_singleton.mpr rfl

/-- The operand can be the state of a recorded transcript in a consistent
complete log OUTSIDE the existing collision event. No hash axiom is assumed.
The final origin is earlier, so corrected L1's chronology is respected. -/
theorem operand_overlap_outside_collision (iv : State) (pub : Bytes) (root : State) :
    ∃ H : Bytes → State,
      let s := H (AspisR1.RawTranscriptFrameBytes.rowZero
        (H (AspisR1.RawTranscriptFrameBytes.publicInit pub root)))
      (record s (H (challengeInput s))).log = (eval H (prefetch pub root)).1.drop 2 ∧
      ¬ BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
        (eval H (prefetch pub root)) := by
  obtain ⟨H, overlap, outside⟩ := overlap_outside_collision iv pub root
  refine ⟨H, ?_, outside⟩
  rw [prefetch_trace]
  rfl

#print axioms footprint_alias
#print axioms fixed_scope
#print axioms fixed_draws
#print axioms fixed_empty_paths
#print axioms input_overlap_mass_one
#print axioms operand_overlap_outside_collision
end AspisRR.Fixed.OperandGap
end
