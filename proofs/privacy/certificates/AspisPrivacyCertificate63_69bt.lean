import AspisPrivacyCertificate63_69bs

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static kind separation from a root-seed frame. ADDED facts are public
validity, a literal Shape35 certificate and a distinct kind. -/
theorem mask_ne_shape69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (kind : Kind35) (a : Bytes)
    (shape_added : Shape35 x.pubBytes.length kind a) (different_added : kind ≠ .maskSeed) :
    (maskFrame c root).address ≠ a := by
  exact different_kinds35 _ (public_guard35 x guard_added).1 .maskSeed kind _ _
    (extra_shape35 x guard_added (maskFrame c root) trivial) shape_added
    (Ne.symm different_added)

/-- All three raw semantic-row addresses avoid mask seeds; no payload
width, publication or oracle-answer equality is assumed. -/
theorem mask_ne_semantic_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (z : Row4) :
    ∀ e ∈ z.reads x, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [Row4.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl | rfl
  · exact Ne.symm (mask_ne_marker69 c root _ 0 (by decide) (semantic_marker35 _ _ _ _).1)
  · exact Ne.symm (mask_ne_shape69 x guard_added c root .squeeze _ (squeeze_shape35 _ _) (by decide))
  · exact Ne.symm (mask_ne_shape69 x guard_added c root .advance _ (advance_shape35 _ _) (by decide))

/-- All three opening-row addresses avoid mask seeds, for arbitrary payloads. -/
theorem mask_ne_opening_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (c : Context) (root : State) (z : Block5) :
    ∀ e ∈ z.reads, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [Block5.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl | rfl
  · exact Ne.symm (mask_ne_marker69 c root _ 0 (by decide) (source_opening_marker35 _ _ _))
  · exact Ne.symm (mask_ne_marker69 c root _ 1 (by decide) (by simp [OpeningFrame5.address,after_state35]))
  · exact Ne.symm (mask_ne_marker69 c root _ 2 (by decide) (by simp [OpeningFrame5.address,after_state35]))

#print axioms mask_ne_shape69
#print axioms mask_ne_semantic_reads69
#print axioms mask_ne_opening_reads69
end PTOP.AspisPrivacyCertificate62
