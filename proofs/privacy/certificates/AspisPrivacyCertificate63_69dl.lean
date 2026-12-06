import AspisPrivacyCertificate63_69dj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Prepending one decoded candidate and prefix trace preserves the stream
view. ADDED facts are local count and view equalities. -/
theorem stream_prefix_view69 (value : Nat) (left right : Trace) (a b : StreamResult)
    (count_added : left.length = right.length) (view_added : streamView69 a = streamView69 b) :
    streamView69 ⟨a.value.map (value :: ·),a.cursor,left ++ a.trace⟩ =
      streamView69 ⟨b.value.map (value :: ·),b.cursor,right ++ b.trace⟩ := by
  simp only [streamView69,Prod.mk.injEq] at view_added ⊢
  exact ⟨congrArg (Option.map (value :: ·)) view_added.1,view_added.2.1,
    by simp only [List.length_append,count_added,view_added.2.2]⟩

/-- The COMPLETE original streams are structurally paired for arbitrary
seeds and lengths. Every rejected candidate and exhaustion branch remains;
no all-safe, successful-value, fixed-read-count or answer premise. -/
theorem stream_program_pair69 (source source' : Bool) (seed seed' : State) :
    ∀ (n : Nat) (s : Cursor), ProgramPair69 (fun l r => streamView69 l = streamView69 r)
      (streamCode source seed n s) (streamCode source' seed' n s) := by
  intro n
  induction n with
  | zero => intro s; exact .done _ _ rfl
  | succ n ih =>
    intro s
    simp only [streamCode]
    apply programPair_bind69 _ _ _ _ _ _ (sample_program_pair69 source source' seed seed' 16 s)
    rintro ⟨value,cursor,trace⟩ ⟨value',cursor',trace'⟩ view_added
    simp only [sampleView69,Prod.mk.injEq] at view_added
    rcases view_added with ⟨rfl,rfl,count_added⟩
    dsimp only
    split
    · exact .done _ _ (by simp only [streamView69,count_added])
    · apply programPair_bind69 _ _ _ _ _ _ (ih _)
      intro a b same_added
      exact .done _ _ (stream_prefix_view69 _ trace trace' a b count_added same_added)

#print axioms stream_prefix_view69
#print axioms stream_program_pair69
end PTOP.AspisPrivacyCertificate62
