import AspisPrivacyCertificate63_69br

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static bytes of a mask seed; no oracle run is evaluated. -/
theorem mask_markers69 (c : Context) (root : State) :
    (maskFrame c root).address[0]? = some 97 ∧ (maskFrame c root).address[32]? = some 101 := by
  simp [maskFrame,ExtraFrame.address,ascii1_35]

/-- Any distinct fixed byte excludes the root-seed address. The ADDED
fact is a local byte test, independent of payload lengths and answers. -/
theorem mask_ne_marker69 (c : Context) (root : State) (a : Bytes) (marker : Fin 256)
    (different_added : marker ≠ 101) (marker_added : a[32]? = some marker) :
    (maskFrame c root).address ≠ a := by
  intro equal_added
  have h := (mask_markers69 c root).2
  rw [equal_added,marker_added] at h
  exact different_added (Option.some.inj h)

/-- Raw Merkle constructors have a different leading byte, without any
payload-width premise. -/
theorem mask_ne_leaf69 (c : Context) (root : State) (tag : Fin 256) (payload : Bytes) (salt : State) :
    (maskFrame c root).address ≠ saltedLeafAddress tag payload salt := by
  intro equal_added
  have h := (mask_markers69 c root).1
  rw [equal_added] at h
  simp [saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput] at h

theorem mask_ne_parent69 (c : Context) (root left right : State) :
    (maskFrame c root).address ≠ nodeAddress left right := by
  intro equal_added
  have h := (mask_markers69 c root).1
  rw [equal_added] at h
  simp [nodeAddress] at h

#print axioms mask_markers69
#print axioms mask_ne_marker69
#print axioms mask_ne_leaf69
#print axioms mask_ne_parent69
end PTOP.AspisPrivacyCertificate62
