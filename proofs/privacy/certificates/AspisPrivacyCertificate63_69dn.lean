import AspisPrivacyCertificate63_69dg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Prefix read counts compose independently of addresses. ADDED inputs
are local count and sampler-view equalities. -/
theorem sample_prefix_view69 (left right : Trace) (a b : Sample)
    (count_added : left.length = right.length) (view_added : sampleView69 a = sampleView69 b) :
    sampleView69 ⟨a.value,a.cursor,left ++ a.trace⟩ = sampleView69 ⟨b.value,b.cursor,right ++ b.trace⟩ := by
  simp only [sampleView69,Prod.mk.injEq] at view_added ⊢
  exact ⟨view_added.1,view_added.2.1,by simp only [List.length_append,count_added,view_added.2.2]⟩

/-- Equal trace lengths identify an immediate sampler view. ADDED count
is a local list fact, with arbitrary value and cursor. -/
theorem sample_immediate_view69 (value : Option Nat) (cursor : Cursor) (left right : Trace)
    (count_added : left.length = right.length) :
    sampleView69 ⟨value,cursor,left⟩ = sampleView69 ⟨value,cursor,right⟩ := by
  simp only [sampleView69,count_added]

#print axioms sample_prefix_view69
#print axioms sample_immediate_view69
end PTOP.AspisPrivacyCertificate62
