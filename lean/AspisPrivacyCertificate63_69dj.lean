import AspisPrivacyCertificate63_69dn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The original rejection sampler programs are structurally paired for
arbitrary seeds and every fuel, including exhaustion. No successful-value,
all-safe, fixed-count, answer-equality or cache premise is retained. -/
theorem sample_program_pair69 (source source' : Bool) (seed seed' : State) :
    ∀ (fuel : Nat) (s : Cursor), ProgramPair69 (fun l r => sampleView69 l = sampleView69 r)
      (sampleCode source seed fuel s) (sampleCode source' seed' fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s; exact .done _ _ rfl
  | succ fuel ih =>
    intro s
    simp only [sampleCode]
    apply programPair_bind69 _ _ _ _ _ _ (next_program_pair69 source source' seed seed' s)
    rintro ⟨value,cursor,trace⟩ ⟨value',cursor',trace'⟩ view_added
    simp only [nextView69,Prod.mk.injEq] at view_added
    rcases view_added with ⟨rfl,rfl,count_added⟩
    dsimp only
    split
    · exact .done _ _ (sample_immediate_view69 _ _ trace trace' count_added)
    · apply programPair_bind69 _ _ _ _ _ _ (ih _)
      intro a b same_added
      exact .done _ _ (sample_prefix_view69 trace trace' a b count_added same_added)

#print axioms sample_program_pair69
end PTOP.AspisPrivacyCertificate62
