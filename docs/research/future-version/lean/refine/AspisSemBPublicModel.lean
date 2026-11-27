import AspisSemBDigestModel
import AspisSemBAppend
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def semBLeftValue (opened : Array aspis_core.field.QM31 16#usize)
    (expected : Array aspis_core.field.M31 8#usize) (high : aspis_core.field.QM31)
    (j : Fin 2) : QM31Exact :=
  absQM31 high * R0P.poseidonPackingFormula
    (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => absQM31 (arrayAt opened ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩)-
      ((arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact))

def semBPublicValue (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) (j : Fin 2) : QM31Exact :=
  let hi := fun k : Fin 64 => arrayAt s.high k
  let left := fun (e : Array aspis_core.field.M31 8#usize) (k : Fin 64) => semBLeftValue o.z e (hi k) j
  let a := ((((left p.anchor 56+left p.nullifier 26)+
    (match p.recipient with | none => 0 | some r => left r 29))+left p.change 32)+
    left p.transition.candidate_afterstate.next_root 53)+
    (if hc : R0P.digestCarry p.transition.live_snapshot.next_pair_index.val<20 then
      left (arrayAt p.transition.candidate_afterstate.next_frontier ⟨R0P.digestCarry p.transition.live_snapshot.next_pair_index.val,by scalar_tac⟩)
        ⟨33+R0P.digestCarry p.transition.live_snapshot.next_pair_index.val,by omega⟩ else 0)
  (absQM31 (arrayAt s.low ⟨0,by scalar_tac⟩)*
    semBAppendSum p.transition.live_snapshot.next_pair_index p.transition.live_snapshot.frontier o.z s.high 0 false j+
    absQM31 (arrayAt s.low ⟨11,by scalar_tac⟩)*a)+
    absQM31 (arrayAt s.low ⟨12,by scalar_tac⟩)*
    semBAppendSum p.transition.live_snapshot.next_pair_index p.transition.live_snapshot.frontier o.z s.high 0 true j

theorem semB_base_cast (x : aspis_core.field.M31) : semanticBase x=(x.val : QM31Exact) := rfl

/-- Coordinate selector identity for every high/low pair. -/
theorem semB_row_g2 (s : Selectors) (h : Fin 64) (l : Fin 16) :
    R0P.copySelectorRow (absSelectors s) (R0P.g2Row h l)=
      absQM31 (arrayAt s.high h)*absQM31 (arrayAt s.low l) := by
  unfold R0P.copySelectorRow absSelectors R0P.g2Row
  have hd : (16*h.val+l.val)/16=h.val := by omega
  have hm : (16*h.val+l.val)%16=l.val := by omega
  simp only [hd,hm]

/-- One existing model frontier call, split into the two native low channels. -/
theorem semB_frontier_term (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (j : Fin 2) (level : Fin 20) :
    R0P.copySelectorRow (absSelectors s) (R0P.digestRow (semanticPublic p) (.frontier level)) *
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k : Fin 4 =>
        (semanticOpenings o).z ⟨(R0P.digestStart (semanticPublic p) (.frontier level)).val+(4*j.val+k.val),
          by have := (R0P.digestStart (semanticPublic p) (.frontier level)).isLt; have := j.isLt; have := k.isLt; omega⟩-
        R0P.digestTarget (semanticPublic p) (.frontier level)
          ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩) =
    absQM31 (arrayAt s.low ⟨0,by scalar_tac⟩) * semBAppendTerm p.transition.live_snapshot.next_pair_index level
      (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
      (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) false j+
    absQM31 (arrayAt s.low ⟨12,by scalar_tac⟩) * semBAppendTerm p.transition.live_snapshot.next_pair_index level
      (arrayAt p.transition.live_snapshot.frontier ⟨level.val,by have := level.isLt; scalar_tac⟩) o.z
      (arrayAt s.high ⟨34+level.val,by have := level.isLt; scalar_tac⟩) true j := by
  by_cases hb : (p.transition.live_snapshot.next_pair_index.val >>> level.val) &&& 1=0
  all_goals simp only [R0P.digestRow,R0P.digestStart,R0P.digestTarget,R0P.digestBitZero,
    semanticPublic,semBAppendTerm,hb,ite_true,ite_false,semB_row_g2,semanticOpenings,
    semanticDigest,semB_base_cast,Bool.false_eq_true]
  all_goals simp only [ite_false,ite_true,mul_zero,add_zero,zero_add]
  all_goals try simp only [show (0:Fin 9).val=0 from rfl,show (8:Fin 9).val=8 from rfl,Fin.val_ofNat,Fin.val_natCast,Nat.reduceMod,Nat.zero_add]
  all_goals simp only [
    show (0 : Fin 16)=⟨0,by scalar_tac⟩ from by apply Fin.ext; rfl,
    show (12 : Fin 16)=⟨12,by scalar_tac⟩ from by apply Fin.ext; rfl]
  all_goals ring
  all_goals rfl

#check semB_base_cast
#print axioms semB_base_cast
#check semB_row_g2
#check semB_frontier_term
#print axioms semB_row_g2
#print axioms semB_frontier_term
end AspisRefine.Semantic
