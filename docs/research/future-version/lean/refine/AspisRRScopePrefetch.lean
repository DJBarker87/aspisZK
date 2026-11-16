import AspisRRReadScope
import RawTranscriptFrameBytes

/-! Fresh-read permission alone does not prohibit target-transcript prefetch.
This is an oracle-program counterexample, not a source simulator instance. -/
set_option autoImplicit false
namespace AspisRR.ScopePrefetch
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
open AspisR1.RawTranscriptFrameBytes

/-- Causal, ordinary reads only: initialize the selected public statement,
absorb row zero, and read its first challenge. The serving statement is not an
argument; code serving a different statement can execute these fresh reads. -/
def prefetch (pub : Bytes) (root : State) : Program Bytes State State :=
  .ask (publicInit pub root) fun u =>
    .ask (rowZero u) fun v =>
      .ask (squeeze (bytes v)) fun w => .done w

theorem prefetch_trace (H : Bytes → State) (pub : Bytes) (root : State) :
    let u := H (publicInit pub root)
    let v := H (rowZero u)
    let w := H (squeeze (bytes v))
    eval H (prefetch pub root) =
      ([(publicInit pub root,u), (rowZero u,v), (squeeze (bytes v),w)],w) := rfl

/-- The fresh branch of S6 permits EVERY address on the first empty-table
call, including the selected target's transcript. No own-transcript address
is used to justify these reads. -/
theorem empty_scope (log programmed : List (Bytes × State)) :
    ∀ av ∈ log ++ programmed,
      av.1 ∈ ([] : List Bytes) ∨ (fun _ : Bytes => (none : Option State)) av.1 = none := by
  intro av hav
  exact Or.inr rfl

/-- For every oracle, the target challenge is already in the prefetch trace.
Thus a later target replay is not fresh. This is not a rare output collision:
the later evaluation uses the SAME initialization and absorption inputs. -/
theorem target_not_fresh (H : Bytes → State) (pub : Bytes) (root : State) :
    ¬ Fresh ((eval H (prefetch pub root)).1.map Prod.fst)
      (bytes (H (rowZero (H (publicInit pub root))))) := by
  intro hf
  apply hf.1
  simp only [prefetch, eval, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr True.intro)

def s0 : State := fun _ => 0
def s1 : State := fun _ => 1
def s2 : State := fun _ => 2

def collisionFreeExample (pub : Bytes) (root : State) (a : Bytes) : State :=
  if a = publicInit pub root then s0 else if a = rowZero s0 then s1 else s2

theorem example_distinct_addresses (pub : Bytes) (root : State) :
    publicInit pub root ≠ rowZero s0 ∧
    publicInit pub root ≠ squeeze (bytes s1) ∧
    rowZero s0 ≠ squeeze (bytes s1) := by
  have ha : (publicInit pub root).length = 75 + pub.length := by
    simp [publicInit, semanticDomain, lengthBytes, bytes_length]
    omega
  have hb : (rowZero s0).length = 39 := by simp [rowZero, bytes_length]
  have hc : (squeeze (bytes s1)).length = 33 := by simp [squeeze, bytes_length]
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have he' := congrArg List.length he <;> omega

theorem example_distinct_outputs : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have he' := congrFun he 0 <;>
    norm_num [s0, s1, s2] at he'

/-- Three distinct inputs, three distinct answers, yet prefetch destroys target
freshness. Charging same-input replay as an alias would charge this whole
execution; a distinct-input birthday bound would not bound that event. -/
theorem collision_free_prefetch (pub : Bytes) (root : State) :
    eval (collisionFreeExample pub root) (prefetch pub root) =
      ([(publicInit pub root,s0), (rowZero s0,s1), (squeeze (bytes s1),s2)],s2) := by
  rcases example_distinct_addresses pub root with ⟨hab,hac,hbc⟩
  simp [prefetch, eval, collisionFreeExample, hab.symm, hac.symm, hbc.symm]

#print axioms prefetch_trace
#print axioms empty_scope
#print axioms target_not_fresh
#print axioms example_distinct_addresses
#print axioms example_distinct_outputs
#print axioms collision_free_prefetch
end AspisRR.ScopePrefetch
