import AspisPrivacyCertificate63_69gf
import AspisPrivacyCertificate63_69gi
import AspisPrivacyCertificate63_69gj
import AspisPrivacyCertificate63_69gm
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Actual native block/ordinal readers agree at every decoding site.
All read attachments, physical offsets, label controls and freshness suppliers
are internal. ADDED site tests are static tests on the requested label only. -/
theorem native_decoded_reader69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Nat) (block : Block33) (ordinal : Nat)
    (decoded_added : siteWhole69 (site33 block ordinal) = none)
    (nonstatement_added : site33 block ordinal ≠ .statement) :
    nativeReader62 (nativeHistory68 s0 store x u) k block ordinal =
      nativeReader62 (nativeHistory68 s0 store x v) k block ordinal := by
  have labels_added := native_history_labels69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added
  rw [native_reader_readLabel69 (nativeHistory68 s0 store x u) k block ordinal,
    native_reader_readLabel69 (nativeHistory68 s0 store x v) k block ordinal]
  apply readLabel_indexed_pair69 (nativeReader62 [] k block ordinal) (k,block,ordinal) _ _ _ _ _ _ labels_added
  intro i a b left_read_added right_read_added key_added
  have at_added := congrArg (fun es : List Occurrence33 => es[i]?) labels_added
  simp only [List.getElem?_map,left_read_added,right_read_added,Option.map_some] at at_added
  have label_added := Option.some.inj at_added
  have range_added : i < 28423216 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp left_read_added).1 (native_history_length69 s0 store x u)
  apply native_decoded_overlap69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added overlap_added ⟨i,range_added⟩ a b left_read_added right_read_added label_added
  · rw [key_added]
    exact decoded_added
  · rw [key_added]
    exact nonstatement_added
#print axioms native_decoded_reader69
end PTOP.AspisPrivacyCertificate62
