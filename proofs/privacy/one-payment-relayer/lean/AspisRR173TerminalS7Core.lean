import AspisRR173Inventory

/-! Terminal-arm routing on an abstract observation and saved-leaf inventory. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173TerminalS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem eligible_window {ι : Type} (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (leaf : ι → Leaf) (eligible : ι → Prop)
    (cover : ∀ t l, Round67.HonestSave z.2.2.2 t l → ∃ i, l = leaf i)
    (unknown_eligible : ∀ i,
      ¬ Round59.KnownLabel z.2.2.2 (leaf i).instanceId (leaf i).label → eligible i)
    (arm : Round164.TerminalArm D z) :
    ∃ i input answer, eligible i ∧ (input,answer) ∈ (Round64.terminal D z).1 ∧
      Round56.SuppliedLabel input (leaf i).label := by
  obtain ⟨parsed,q,kind,k,v,id,t,candidate,_,preimage⟩ := arm
  obtain ⟨event,l,input,answer,read,hi,logged,window,unseen⟩ :=
    Round132.preimage_terminal_window D z parsed q kind k v id t candidate preimage
  have saved : Round67.HonestSave z.2.2.2 t l := by
    refine ⟨v,List.mem_of_getElem? candidate.2.2.2.1,?_⟩
    obtain ⟨fallback,pole,commit,origin,hit,_⟩ := read
    exact ⟨fallback,pole,commit,origin,List.mem_of_getElem? hit⟩
  obtain ⟨i,eq⟩ := cover t l saved
  subst l
  refine ⟨i,input,answer,unknown_eligible i ?_,logged,window⟩
  intro known
  apply unseen
  apply (Round132.mem_shownFor _ _ _).mpr
  rw [← hi]
  exact known

#print axioms eligible_window
end AspisRR.Round173TerminalS7Core
end
