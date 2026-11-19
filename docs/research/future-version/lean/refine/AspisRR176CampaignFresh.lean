import AspisRR176TreeLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round168.Fixed.sample Round168.Fixed.callCode Round168.Fixed.campaign

theorem campaign_tree_included (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog
      (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val) H 18 0) :
    entry ∈ (run H (Round168.Fixed.campaign tape f D)).1 := by
  rw [(Round168.Fixed.actual tape f D H).1]
  have inCall : entry ∈ Round168.Fixed.jointLog tape (Round156.base a.val) 18 H Round155.fixedPublic :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
  · rw [eq,← (Round168.Fixed.tracked_source tape H).1] at inCall
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ inCall)))
  · rw [eq,← (Round168.Fixed.tracked_source tape H).2.1] at inCall
    exact List.mem_append_left _ (List.mem_append_right _ inCall)

/-- Local hash injectivity is derived from the original END Collision
exclusion and the original issued-read budget, rather than assumed. -/
theorem campaign_hash_injective (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    ∀ x ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst,
      ∀ y ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst,
      H x = H y → x = y := by
  intro x hx y hy same
  by_contra ne
  exact clean (Round170.hashed_input_collision_included _ iv Round168.Fixed.Q H
    (Round168.Fixed.budget tape f D H) ⟨x,y,hx,hy,ne,same⟩)

/-- On the original campaign's clean subdistribution, each height-18 tree
has distinct input addresses. All salt and oracle facts are discharged;
there is no submitted-byte or query predicate among the premises. -/
theorem campaign_tree_inputs_nodup (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D)))
    (a : Fin 2) :
    ((Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base a.val))
      (Round156.base a.val) H 18 0).map Prod.fst).Nodup := by
  let σ := Round168.Fixed.saltAt tape H (Round156.base a.val)
  let b := Round156.base a.val
  apply HashTree.indexed_inputs_nodup σ b H 18 0
  · intro j hj k hk same
    have jb := (HashTree.perfect_leaf_bounds 18 0 j hj).2
    have kb := (HashTree.perfect_leaf_bounds 18 0 k hk).2
    have jlt : j < Round168.Fixed.L := by simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using jb
    have klt : k < Round168.Fixed.L := by simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using kb
    let p : Fin Round168.Fixed.L := ⟨j,jlt⟩
    let q : Fin Round168.Fixed.L := ⟨k,klt⟩
    have addr : Round163Core.indexedAddress σ b j = Round163Core.indexedAddress σ b k := by
      rw [indexed_address_frame,indexed_address_frame,same]
    have labels : (Round173.leafAt tape H a p).label = (Round173.leafAt tape H a q).label := by
      change H (Round163Core.indexedAddress σ b j) = H (Round163Core.indexedAddress σ b k)
      exact congrArg H addr
    have inject := Round173.campaign_labels_injective tape f D iv H (by
      simpa only [Round173.queryCap_eq] using clean)
    have pair := inject (a₁ := (a,p)) (a₂ := (a,q)) labels
    exact congrArg (fun ap : Fin 2 × Fin Round168.Fixed.L => ap.2.val) pair
  · intro x hx y hy same
    obtain ⟨ex,memx,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ey,memy,rfl⟩ := List.mem_map.mp hy
    exact campaign_hash_injective tape f D iv H clean ex.1
      (List.mem_map.mpr ⟨ex,campaign_tree_included tape f D H a ex memx,rfl⟩) ey.1
      (List.mem_map.mpr ⟨ey,campaign_tree_included tape f D H a ey memy,rfl⟩) same

#print axioms campaign_tree_included
#print axioms campaign_hash_injective
#print axioms campaign_tree_inputs_nodup
end AspisRR.Round176
end
