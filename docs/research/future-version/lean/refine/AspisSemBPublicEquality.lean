import AspisSemBPublicModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

attribute [local irreducible] R0P.digestCarry R0P.digestTrailingOnes semBAppendSum
  semBAppendTerm R0P.poseidonPackingFormula

theorem semB_g2_div (h : Fin 64) (l : Fin 16) : (R0P.g2Row h l).val/16=h.val := by
  change (16*h.val+l.val)/16=h.val
  omega

theorem semB_g2_mod (h : Fin 64) (l : Fin 16) : (R0P.g2Row h l).val%16=l.val := by
  change (16*h.val+l.val)%16=l.val
  omega

/-- Native channel expression equals the unchanged ordered public digest model. -/
theorem semB_public_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) (j : Fin 2) :
    semBPublicValue p o s j=semanticDigestGroup p o s j := by
  let term := fun key : R0P.DigestKey =>
    R0P.copySelectorRow (absSelectors s) (R0P.digestRow (semanticPublic p) key) *
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => (semanticOpenings o).z
          ⟨(R0P.digestStart (semanticPublic p) key).val+(4*j.val+k.val),
            by have := (R0P.digestStart (semanticPublic p) key).isLt; have := j.isLt; have := k.isLt; omega⟩-
          R0P.digestTarget (semanticPublic p) key ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩)
  have hd : semanticDigestGroup p o s j=((R0P.digestKeys (semanticPublic p)).map term).sum :=
    semB_public_digest_pack_sum (semanticPublic p) (semanticOpenings o) (absSelectors s) j
  have hf : ((List.ofFn R0P.DigestKey.frontier).map term).sum=
      absQM31 (arrayAt s.low ⟨0,by scalar_tac⟩)*
        semBAppendSum p.transition.live_snapshot.next_pair_index p.transition.live_snapshot.frontier o.z s.high 0 false j+
      absQM31 (arrayAt s.low ⟨12,by scalar_tac⟩)*
        semBAppendSum p.transition.live_snapshot.next_pair_index p.transition.live_snapshot.frontier o.z s.high 0 true j := by
    simp only [semBAppendSum,List.drop_zero]
    rw [List.ofFn_eq_map,List.map_map]
    change ((List.finRange 20).map (fun level => term (.frontier level))).sum=_
    have ht : ∀ level, term (.frontier level)=
        absQM31 (arrayAt s.low ⟨0,by scalar_tac⟩)*semBAppendTerm p.transition.live_snapshot.next_pair_index level
          (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
          (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) false j+
        absQM31 (arrayAt s.low ⟨12,by scalar_tac⟩)*semBAppendTerm p.transition.live_snapshot.next_pair_index level
          (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
          (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) true j :=
      semB_frontier_term p o s j
    simp_rw [ht]
    rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]
  rw [hd]
  simp only [R0P.digestKeys,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,hf]
  unfold semBPublicValue
  dsimp only [term]
  simp only [R0P.digestRow,R0P.digestStart,R0P.digestTarget,semB_row_g2,
    semanticPublic,semanticOpenings,semanticDigest,semB_base_cast]
  by_cases hc : R0P.digestCarry p.transition.live_snapshot.next_pair_index.val<20
  all_goals cases hr : p.recipient
  all_goals simp only [hr,Option.map_none,Option.map_some,Option.getD_some,
    hc,ite_true,ite_false,_root_.dite_true,_root_.dite_false,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    R0P.digestRow,R0P.digestStart,R0P.digestTarget,semB_row_g2,
    semanticPublic,semanticOpenings,semanticDigest,semB_base_cast,
    R0P.copySelectorRow,absSelectors,semBLeftValue,
    show (0:Fin 9).val=0 from rfl,
    Fin.val_ofNat,Fin.val_natCast,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
  all_goals try simp only [
    show (56:Fin 64)=⟨56,by omega⟩ from rfl,
    show (26:Fin 64)=⟨26,by omega⟩ from rfl,
    show (29:Fin 64)=⟨29,by omega⟩ from rfl,
    show (32:Fin 64)=⟨32,by omega⟩ from rfl,
    show (53:Fin 64)=⟨53,by omega⟩ from rfl,
    show (0:Fin 16)=⟨0,by omega⟩ from rfl,
    show (11:Fin 16)=⟨11,by omega⟩ from rfl,
    show (12:Fin 16)=⟨12,by omega⟩ from rfl]
  all_goals try simp only [semB_g2_div,semB_g2_mod,
    show ((56*16+11 : Fin 1024).val)=907 from rfl,
    show ((26*16+11 : Fin 1024).val)=427 from rfl,
    show ((29*16+11 : Fin 1024).val)=475 from rfl,
    show ((32*16+11 : Fin 1024).val)=523 from rfl,
    show ((53*16+11 : Fin 1024).val)=859 from rfl,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals ring
  all_goals rfl

#check semB_g2_div
#check semB_g2_mod
#print axioms semB_g2_div
#print axioms semB_g2_mod
#check semB_public_model
#print axioms semB_public_model
end AspisRefine.Semantic
