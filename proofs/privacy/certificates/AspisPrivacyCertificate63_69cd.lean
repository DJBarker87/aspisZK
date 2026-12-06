import AspisPrivacyCertificate63_69cc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic27P PTOP.ComposeReadback50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A root prefix preserves aligned encoded payload width. ADDED width fact
is a scalar property only. -/
theorem state_prefix_aligned69 {n : Nat} (root : State) (p : {b : Bytes // b.length = n})
    (width_added : n % 4 = 0) : (bytes root ++ p.val).length % 4 = 0 := by
  rw [List.length_append,bytes_length,p.property]
  omega

/-- Every native opening payload at a publishing stage is aligned.
ADDED facts are the reached stage and its variant, not desired comparison. -/
theorem stage_opening_aligned69 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : Publication) (stage_added : Stage27 H s d pub) (variant_added : d.variant = 2) :
    (∀ z ∈ stage_added.op.first, z.payload.length % 4 = 0) ∧
    (∀ z ∈ stage_added.op.second.toList, z.payload.length % 4 = 0) ∧
    (∀ z ∈ stage_added.op.queries.toList, z.payload.length % 4 = 0) := by
  obtain ⟨ctx,seed,w,word,_,_,_,first_added,second_added,query_added,_⟩ :=
    stage_ops50 H s d pub stage_added variant_added
  constructor
  · intro z member_added
    rw [first_added] at member_added
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member_added
    rcases member_added with rfl | rfl | rfl <;>
      exact fixed_payload_aligned69 _ (by decide)
  constructor
  · intro z member_added
    rw [second_added] at member_added
    have equal_added := List.mem_singleton.mp member_added
    subst z
    exact state_prefix_aligned69 _ _ (by decide)
  · intro z member_added
    rw [query_added] at member_added
    have equal_added := List.mem_singleton.mp member_added
    subst z
    exact fixed_payload_aligned69 _ (by decide)

#print axioms state_prefix_aligned69
#print axioms stage_opening_aligned69
end PTOP.AspisPrivacyCertificate62
