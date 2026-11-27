import AspisPrivacyCertificate63_68ch

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] sourceHash35 material33

/-- Actual first-prelude labels agree at the two switched root points, for
both publication settings. The sampler/count and salt-table comparison is
supplied internally; no path or answer equality is an ADDED premise. -/
theorem publication_prelude_labels68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let sl := withCoins50 t (publicationCoins68 false)
    let sr := withCoins50 t (publicationCoins68 true)
    (eval (nativeLabelHash36s (switchedHash68 t [] false)) (labelledPrelude36s sl 0 [])).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s (switchedHash68 t [] true)) (labelledPrelude36s sr 0 [])).1.map (fun e => e.1.1) := by
  let t := publicationFixture68 s0 enabled
  let sl := withCoins50 t (publicationCoins68 false)
  let sr := withCoins50 t (publicationCoins68 true)
  let hl := switchedHash68 t [] false
  let hr := switchedHash68 t [] true
  let dl := attemptData7 (backbone21 sl).data 0 []
  let dr := attemptData7 (backbone21 sr).data 0 []
  have entropy_left_added : getSecrets dl.coins dl.available = .ok ⟨indexState66 1,word36s 3,word36s 4⟩ :=
    publication_entropy68 (s0.data 0).available available_added false
  have entropy_right_added : getSecrets dr.coins dr.available = .ok ⟨indexState66 1,word36s 9,word36s 4⟩ :=
    publication_entropy68 (s0.data 0).available available_added true
  change (eval (nativeLabelHash36s hl)
    (prelude33 0 ⟨sl.publicInput,dl.variant⟩ dl.witness dl.coins dl.encoder dl.available dl.store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s hr)
    (prelude33 0 ⟨sr.publicInput,dr.variant⟩ dr.witness dr.coins dr.encoder dr.available dr.store)).1.map (fun e => e.1.1)
  rw [labelled_prelude_reads36s,labelled_prelude_reads36s,entropy_left_added,entropy_right_added]
  simp only [reserve,List.not_mem_nil,false_and,exists_false,not_false_eq_true,ite_false,
    List.map_append,List.map_cons,List.map_nil]
  congr 1
  exact safe_material_labels68 hl hr 0 dl.encoder dr.encoder dl.witness dr.witness _ _ _ _ _ _
    (switchedHash_safe68 t [] false) (switchedHash_safe68 t [] true)

#print axioms publication_prelude_labels68
end PTOP.AspisPrivacyCertificate62
