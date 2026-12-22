import ClientDifference
noncomputable section
namespace V2.ClientProof.Construction.Value
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem writeHeader (t : CTrace) (x y z f : U32) (g : Good t) (amt : Amounts x y z f) :
    ∃ u, write_value_aux_24 t (Array.make 3#usize [x,y,z]) = .ok u ∧
      Good u ∧ layout x y z 30 u.state := by
  obtain ⟨cx,cy,cz,le⟩ := amountsSmall amt
  let xs := Array.make 3#usize [x,y,z]
  have clean : Clean xs.val := by simp [Clean,xs,Array.make,Array.from_val,cx,cy,cz]
  obtain ⟨u,hu,gu⟩ := values t xs g clean
  have hx : Array.index_usize xs 0#usize = .ok x := by rfl
  have hy : Array.index_usize xs 1#usize = .ok y := by rfl
  have hz : Array.index_usize xs 2#usize = .ok z := by rfl
  have d : (delta x y).val < P24 := by
    rw [delta,U32.wrapping_sub,difference x y le]; omega
  let b := Usize.wrapping_add 1008#usize 6#usize
  let c := Usize.wrapping_add 1008#usize 7#usize
  have eb : b.val = 1014 := by unfold b; rw [plus (by decide)]; rfl
  have ec : c.val = 1015 := by unfold c; rw [plus (by decide)]; rfl
  obtain ⟨_,_,p0,q0,g0,s0⟩ := save u.state 0#usize b x gu.1 (by decide) (by omega) cx
  obtain ⟨_,_,p1,q1,g1,s1⟩ := save _ 1#usize b y g0 (by decide) (by omega) cy
  obtain ⟨_,_,p2,q2,g2,s2⟩ := save _ 2#usize b _ g1 (by decide) (by omega) d
  obtain ⟨_,_,p3,q3,g3,s3⟩ := save _ 0#usize c _ g2 (by decide) (by omega) d
  obtain ⟨_,_,p4,q4,g4,s4⟩ := save _ 1#usize c z g3 (by decide) (by omega) cz
  simp only [eb,ec,UScalar.ofNatCore_val_eq] at s0 s1 s2 s3 s4
  obtain ⟨v,hv,gv,lay⟩ := writeDifference _ x y z g4 (by
    unfold header
    rw [s4.2 0 1014 (by decide),s4.2 1 1014 (by decide),s4.2 2 1014 (by decide),
      s4.2 0 1015 (by decide),s3.2 0 1014 (by decide),s3.2 1 1014 (by decide),
      s3.2 2 1014 (by decide),s2.2 0 1014 (by decide),s2.2 1 1014 (by decide),s1.2 0 1014 (by decide)]
    exact ⟨s0.1,s1.1,s2.1,s3.1,s4.1⟩) b c eb ec
  unfold b c delta at *
  change ∃ u, write_value_aux_24 t xs = .ok u ∧ _
  simp only [write_value_aux_24,hu,hx,hy,hz,lift,bind_ok,valueBase,uncurry,
    p0,q0,p1,q1,p2,q2,p3,q3,p4,q4,hv]
  exact ⟨_,rfl,⟨gv,gu.2⟩,lay⟩

theorem transport {a u : Grid} {x y z : U32}
    (same : ∀ i j, 1014 ≤ j → j ≤ 1015 → read u i j = read a i j)
    (h : layout x y z 30 a) : layout x y z 30 u := by
  constructor
  · unfold header
    simp only [same _ 1014 (by decide) (by decide),same _ 1015 (by decide) (by decide)]
    exact h.1
  intro j hj
  rw [same _ _ (by unfold row; split <;> decide) (by unfold row; split <;> decide)]
  exact h.2 j hj

theorem stamp (w : CTrace) (x : Input) (g : Good w) (bit : x.pair_leaf.second_occupied.val < P24)
    (y z : U32) (h : layout x.value y z 30 w.state) :
    ∃ u, write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      Good u ∧ layout x.value y z 30 u.state := by
  obtain ⟨_,_,hv,mv,fit,r⟩ := save w.state 0#usize 1017#usize _ g.1 (by decide) (by decide) bit
  have ok : (core.convert.num.FromU32Bool.from x.selected_second).val < P24 := by
    cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨_,_,hw,mw,fit',s⟩ := save _ 1#usize 1017#usize _ fit (by decide) (by decide) ok
  simp only [write_input_occupancy_24,hv,mv,bind_ok,uncurry,occupancyRow,lift,hw,mw]
  refine ⟨_,rfl,⟨fit',g.2⟩,transport ?_ h⟩
  intro i j _ hj
  have ne : (1017#usize).val ≠ j := by change 1017 ≠ j; omega
  exact (s.2 i j (.inr ne)).trans (r.2 i j (.inr ne))

#print axioms writeHeader
#print axioms stamp
end V2.ClientProof.Construction.Value
