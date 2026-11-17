import AspisSemBWeightedAdd
import AspisSemBPublicModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete native public digest against its three-channel expression.
All arithmetic domains are explicit; no native success is assumed. -/
theorem semB_public_native (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (p : SemanticPublic) (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (co : ∀ j, CanonQM31 (arrayAt o.z j))
    (ca : ∀ j, CanonM31 (arrayAt p.anchor j)) (cn : ∀ j, CanonM31 (arrayAt p.nullifier j))
    (cr : ∀ r, p.recipient=some r → ∀ j, CanonM31 (arrayAt r j))
    (cc : ∀ j, CanonM31 (arrayAt p.change j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.live_snapshot.frontier k) j))
    (ct : ∀ j, CanonM31 (arrayAt p.transition.candidate_afterstate.next_root j))
    (cu : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.candidate_afterstate.next_frontier k) j)) :
    ∃ out, public_digest_packed p o s=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=semBPublicValue p o s j) := by
  let zero := Array.repeat 2#usize aspis_core.field.QM31.ZERO
  have cz : ∀ j, CanonQM31 (arrayAt zero j) := by
    intro j
    simpa only [zero,semB_repeat_at] using qm31_zero_canon
  have ez : ∀ j, absQM31 (arrayAt zero j)=0 := by
    intro j
    simp only [zero,semB_repeat_at,absQM31_zero]
  obtain ⟨anchor,hanchor,canchor,eanchor⟩ := SemBFact_left_digest_packed_selector_tensor
    (arrayAt s.high ⟨56,by scalar_tac⟩) o.z p.anchor (ch _) co ca
  change ∀ j, absQM31 (arrayAt anchor j)=semBLeftValue o.z p.anchor
    (arrayAt s.high ⟨56,by scalar_tac⟩) j at eanchor
  obtain ⟨nullifier,hnullifier,cnullifier,enullifier⟩ := SemBFact_left_digest_packed_selector_tensor
    (arrayAt s.high ⟨26,by scalar_tac⟩) o.z p.nullifier (ch _) co cn
  change ∀ j, absQM31 (arrayAt nullifier j)=semBLeftValue o.z p.nullifier
    (arrayAt s.high ⟨26,by scalar_tac⟩) j at enullifier
  obtain ⟨change,hchange,cchange,echange⟩ := SemBFact_left_digest_packed_selector_tensor
    (arrayAt s.high ⟨32,by scalar_tac⟩) o.z p.change (ch _) co cc
  change ∀ j, absQM31 (arrayAt change j)=semBLeftValue o.z p.change
    (arrayAt s.high ⟨32,by scalar_tac⟩) j at echange
  obtain ⟨root,hroot,croot,eroot⟩ := SemBFact_left_digest_packed_selector_tensor
    (arrayAt s.high ⟨53,by scalar_tac⟩) o.z p.transition.candidate_afterstate.next_root (ch _) co ct
  change ∀ j, absQM31 (arrayAt root j)=semBLeftValue o.z p.transition.candidate_afterstate.next_root
    (arrayAt s.high ⟨53,by scalar_tac⟩) j at eroot
  obtain ⟨recipient,hrecipient,crecipient,erecipient⟩ := SemBFact_optional_recipient_packed_selector_tensor
    p.recipient o.z (arrayAt s.high ⟨29,by scalar_tac⟩) (ch _) co cr
  have erec : ∀ j : Fin 2, absQM31 (arrayAt recipient j)=
      match p.recipient with
      | none => 0
      | some r => semBLeftValue o.z r (arrayAt s.high ⟨29,by scalar_tac⟩) j := by
    intro j
    rw [erecipient]
    split <;> simp_all only [semBDigestCell,semBLeftValue]
  obtain ⟨xy,hxy,cxy,exy⟩ := SemBFact_append_levels_packed_selector_tensor contract
    p.transition.live_snapshot.next_pair_index p.transition.live_snapshot.frontier o.z s.high co ch cf
  rcases xy with ⟨x,y⟩
  obtain ⟨carry,hcarry,bcarry,ecarry⟩ := SemBFact_bounded_append_carry p.transition.live_snapshot.next_pair_index
  let ci := core.cmp.impls.OrdUsize.min carry 19#usize
  have hci : core.cmp.min core.cmp.OrdUsize carry 19#usize=.ok ci := by rfl
  have eci : ci.val=min carry.val 19 := by
    simpa only [ci,show (19#usize).val=19 from by scalar_tac] using core.cmp.impls.OrdUsize.min_val carry 19#usize
  have bci : ci.val≤19 := by rw [eci]; exact Nat.min_le_right _ _
  have hoff : (Usize.wrapping_add 33#usize ci).val=33+ci.val :=
    (semB_public_offsets 0#usize ci (by scalar_tac) bci).2.2
  let carryHigh := arrayAt s.high ⟨33+ci.val,by scalar_tac⟩
  let carryFrontier := arrayAt p.transition.candidate_afterstate.next_frontier ⟨ci.val,by scalar_tac⟩
  obtain ⟨c,hc,ccarry,ec⟩ := SemBFact_optional_carry_packed_selector_tensor carry o.z carryHigh carryFrontier
    (ch _) co (cu _)
  obtain ⟨a1,ha1,ca1,ea1⟩ := semB_add2 zero anchor (cz) (canchor)
  obtain ⟨a2,ha2,ca2,ea2⟩ := semB_add2 a1 nullifier (ca1) (cnullifier)
  obtain ⟨a3,ha3,ca3,ea3⟩ := semB_add2 a2 recipient (ca2) (crecipient)
  obtain ⟨a4,ha4,ca4,ea4⟩ := semB_add2 a3 change (ca3) (cchange)
  obtain ⟨x1,hx1,cx1,ex1⟩ := semB_add2 zero x (cz) (cxy false)
  obtain ⟨y1,hy1,cy1,ey1⟩ := semB_add2 zero y (cz) (cxy true)
  obtain ⟨a5,ha5,ca5,ea5⟩ := semB_add2 a4 root (ca4) (croot)
  obtain ⟨a6,ha6,ca6,ea6⟩ := semB_add2 a5 c (ca5) (ccarry)
  obtain ⟨out1,hout1,cout1,eout1⟩ := semB_weighted_add2 zero x1
    (arrayAt s.low ⟨0,by scalar_tac⟩) (cl _) cz cx1
  obtain ⟨out2,hout2,cout2,eout2⟩ := semB_weighted_add2 out1 a6
    (arrayAt s.low ⟨11,by scalar_tac⟩) (cl _) cout1 ca6
  obtain ⟨out,hout,cout,eout⟩ := semB_weighted_add2 out2 y1
    (arrayAt s.low ⟨12,by scalar_tac⟩) (cl _) cout2 cy1
  dsimp only [zero] at ha1 hx1 hy1 hout1
  dsimp only [carryHigh,carryFrontier] at hc
  refine ⟨out,?_,cout,?_⟩
  · rw [semB_public_factor]
    unfold semBPublicSource
    simp only [array_index_at s.high 56#usize (by scalar_tac),
      array_index_at s.high 26#usize (by scalar_tac),
      array_index_at s.high 29#usize (by scalar_tac),
      array_index_at s.high 32#usize (by scalar_tac),
      array_index_at s.high 53#usize (by scalar_tac),
      array_index_at s.low 0#usize (by scalar_tac),
      array_index_at s.low 11#usize (by scalar_tac),
      array_index_at s.low 12#usize (by scalar_tac),
      array_index_at s.high (Usize.wrapping_add 33#usize ci) (by rw [hoff]; scalar_tac),
      array_index_at p.transition.candidate_afterstate.next_frontier ci (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,
      show (11#usize).val=11 from by scalar_tac,
      show (12#usize).val=12 from by scalar_tac,
      show (26#usize).val=26 from by scalar_tac,
      show (29#usize).val=29 from by scalar_tac,
      show (32#usize).val=32 from by scalar_tac,
      show (53#usize).val=53 from by scalar_tac,
      show (56#usize).val=56 from by scalar_tac,
      hoff,
      hanchor,
      hnullifier,
      hrecipient,
      hchange,
      hroot,
      hxy,
      hcarry,
      hci,
      hc,
      ha1,
      ha2,
      ha3,
      ha4,
      hx1,
      hy1,
      ha5,
      ha6,
      hout1,
      hout2,
      hout,
      uncurry,
      bind_tc_eq,
      bind_ok]
  · intro j
    rw [eout,eout2,eout1,ex1,ey1,ea6,ea5,ea4,ea3,ea2,ea1]
    have ex : absQM31 (arrayAt x j)=semBAppendSum p.transition.live_snapshot.next_pair_index
        p.transition.live_snapshot.frontier o.z s.high 0 false j := exy false j
    have ey : absQM31 (arrayAt y j)=semBAppendSum p.transition.live_snapshot.next_pair_index
        p.transition.live_snapshot.frontier o.z s.high 0 true j := exy true j
    rw [ez,ex,ey,eanchor,enullifier,erec,echange,eroot,ec]
    unfold semBPublicValue
    simp only [semBDigestCell,semBLeftValue,
      show (56:Fin 64)=⟨56,by omega⟩ from rfl,
      show (26:Fin 64)=⟨26,by omega⟩ from rfl,
      show (29:Fin 64)=⟨29,by omega⟩ from rfl,
      show (32:Fin 64)=⟨32,by omega⟩ from rfl,
      show (53:Fin 64)=⟨53,by omega⟩ from rfl]
    rw [ecarry]
    by_cases hcarrylt : R0P.digestCarry p.transition.live_snapshot.next_pair_index.val<20
    · have ee : ci.val=R0P.digestCarry p.transition.live_snapshot.next_pair_index.val := by
        rw [eci,ecarry,Nat.min_eq_left (by omega)]
      simp only [if_pos hcarrylt,dif_pos hcarrylt]
      dsimp only [carryHigh,carryFrontier]
      simp only [ee]
      split <;> rename_i hrec <;> simp only [hrec] <;> ring
    · simp only [if_neg hcarrylt,dif_neg hcarrylt]
      split <;> rename_i hrec <;> simp only [hrec] <;> ring

#check semB_public_native
#print axioms semB_public_native
end AspisRefine.Semantic
