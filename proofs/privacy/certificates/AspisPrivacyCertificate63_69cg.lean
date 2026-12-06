import AspisPrivacyCertificate63_69ca

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Precommits and raw Merkle frames have different leading bytes, for
arbitrary leaf payloads and without any oracle or Good premise. -/
theorem precommit_ne_leaf69 (x : AspisRR.Public) (variant : Fin 256) (digest nonce : State)
    (tag : Fin 256) (payload : Bytes) (salt : State) :
    (ExtraFrame.precommit x.pubBytes variant digest nonce).address ≠ saltedLeafAddress tag payload salt := by
  intro equal_added
  have first_added := congrArg (fun a : Bytes => a[0]?) equal_added
  simp [ExtraFrame.address,ascii0_35,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput] at first_added

theorem precommit_ne_parent69 (x : AspisRR.Public) (variant : Fin 256) (digest nonce left right : State) :
    (ExtraFrame.precommit x.pubBytes variant digest nonce).address ≠ nodeAddress left right := by
  intro equal_added
  have first_added := congrArg (fun a : Bytes => a[0]?) equal_added
  simp [ExtraFrame.address,ascii0_35,nodeAddress] at first_added

/-- Every reconstructed parent address excludes precommit reads, for any
path length and any answers. -/
theorem precommit_ne_parent_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (variant : Fin 256) (digest nonce : State) (siblings : List State) :
    ∀ level pos current e, e ∈ parentReadsX x tr block base level pos current siblings →
      e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  induction siblings with
  | nil => simp [parentReadsX]
  | cons sibling rest ih =>
    intro level pos current e member_added
    simp only [parentReadsX,List.mem_cons] at member_added
    rcases member_added with rfl | member_added
    · split <;> exact Ne.symm (precommit_ne_parent69 _ _ _ _ _ _)
    · exact ih _ _ _ e member_added

theorem precommit_ne_path_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (variant : Fin 256) (digest nonce : State) (p : TreeOpening8) :
    ∀ e ∈ pathReadsX x tr block base p, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [pathReadsX,List.mem_cons] at member_added
  rcases member_added with rfl | member_added
  · exact Ne.symm (precommit_ne_leaf69 _ _ _ _ _ _ _)
  · exact precommit_ne_parent_reads69 x tr block base variant digest nonce p.siblings _ _ _ e member_added

theorem precommit_ne_forest_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (variant : Fin 256) (digest nonce : State) (p : Publication) :
    ∀ e ∈ forestReadsX x tr p, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [forestReadsX,List.mem_flatMap,queryPathsX,List.mem_append] at member_added
  obtain ⟨q,_,(member_added | member_added) | member_added⟩ := member_added
  · exact precommit_ne_path_reads69 x tr _ _ variant digest nonce _ e member_added
  · exact precommit_ne_path_reads69 x tr _ _ variant digest nonce _ e member_added
  · exact precommit_ne_path_reads69 x tr _ _ variant digest nonce _ e member_added

#print axioms precommit_ne_leaf69
#print axioms precommit_ne_parent69
#print axioms precommit_ne_parent_reads69
#print axioms precommit_ne_path_reads69
#print axioms precommit_ne_forest_reads69
end PTOP.AspisPrivacyCertificate62
