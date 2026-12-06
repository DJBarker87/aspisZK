import AspisRR157Selected

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Actual honest leaves have different salts at different save coordinates. -/
theorem distinct_saved_salts (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t u : Tree) (l m : Leaf)
    (sl : Round67.HonestSave (run H (campaign D)).2.2.2 t l)
    (sm : Round67.HonestSave (run H (campaign D)).2.2.2 u m)
    (different : Round67.coordinate t l ≠ Round67.coordinate u m) : l.salt ≠ m.salt := by
  intro same
  obtain ⟨a,ha,ht,hid,hs,hpos⟩ := actual_saved_meta D H t l sl
  obtain ⟨b,hb,hu,hjd,hts,hqos⟩ := actual_saved_meta D H u m sm
  rw [hs,hts] at same
  have calls := salt_call a b l.position m.position ha hb same
  have positions := salt_position (base a) (base b) l.position m.position
    (by omega) (by omega) same
  apply different
  simp only [Round67.coordinate,ht,hu,hid,hjd,calls,positions]

/-- A selected saving owner and zero duplicate mass coexist with a rejecting
submission. Selection alone does not make the charged acceptance events positive. -/
theorem indexed_selected_rejecting_satisfier (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    Round154.DuplicateTarget (campaign D) 0 ∧
    (∀ H, ¬ Round67.DuplicateHonestLeaf (run H (campaign D))) ∧
    (∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some f ∧
      f.origin = .verifier ∧ f.address = queryAddress H ∧
      Round110.selector (Round105.prefixOfCut f) = some s ∧
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
      (∀ v, (f.address,v) ∉ f.beforeLog)) ∧
    Round154.mass (campaign D) (Round154.reused (campaign D) coins) = 0 ∧
    Round154.mass (campaign D) (Round117.acceptedResidual D iv
      (2*Round89.cellCount 18+1264) (campaign D) coins) = 0 :=
  ⟨duplicate_target D,no_duplicate D,selected_cut D iv,reused_residual_masses D iv coins⟩

#print axioms distinct_saved_salts
#print axioms indexed_selected_rejecting_satisfier
end AspisRR.Round157
end
