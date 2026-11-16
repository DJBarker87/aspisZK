import AspisSemBMaskRegistry
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBMaskPositions : Fin 7 → List (Fin 16) :=
  ![[11,12],[0,11,12],[0,12],[11],[0,11],[1,2,5,6,9,10,13,14],[0,2,4,6,7,9,10]]

theorem semB_mask_bits (g : Fin 7) :
    ((List.finRange 16).filter (fun i => (semBMaskNat g).testBit i.val))=semBMaskPositions g ∧
    (semBMaskPositions g).length≤8 := by
  fin_cases g <;> constructor <;> decide +kernel

def semBMaskLowValue (low : Fin 16 → QM31Exact) (g : Fin 7) : QM31Exact :=
  (semBMaskPositions g).foldl (fun sum j => sum+low j) 0

theorem semB_mask_low_model (low : Fin 16 → QM31Exact) (g : Fin 7) :
    R0P.copySelectorMaskSum16 low (semBMaskNat g)=semBMaskLowValue low g := by
  have hb := semB_mask_bits g
  have hn : ¬(((List.ofFn (fun i : Fin 16 => i)).filter
      (fun i => (semBMaskNat g).testBit i.val)).length>8) := by
    change ¬((List.finRange 16).filter _).length>8
    rw [hb.1]
    omega
  simp only [R0P.copySelectorMaskSum16,if_neg hn]
  change ((List.finRange 16).filter _).foldl _ 0=_
  rw [hb.1]
  rfl

/-- Literal low-channel dispatch from the emitted mask basis. -/
def semBMaskLowSource (self : Selectors) (g : Fin 7) : Result aspis_core.field.QM31 :=
  match g.val with
  | 0 =>
    do
    let q ← Array.index_usize self.low 11#usize
    let q1 ← Array.index_usize self.low 12#usize
    aspis_core.field.QM31.add q q1
  | 1 =>
    do
    let q ← Array.index_usize self.low 0#usize
    let q1 ← Array.index_usize self.low 11#usize
    let q2 ← aspis_core.field.QM31.add q q1
    let q3 ← Array.index_usize self.low 12#usize
    aspis_core.field.QM31.add q2 q3
  | 2 =>
    do
    let q ← Array.index_usize self.low 0#usize
    let q1 ← Array.index_usize self.low 12#usize
    aspis_core.field.QM31.add q q1
  | 3 => Array.index_usize self.low 11#usize
  | 4 =>
    do
    let q ← Array.index_usize self.low 0#usize
    let q1 ← Array.index_usize self.low 11#usize
    aspis_core.field.QM31.add q q1
  | 5 =>
    do
    let q ← Array.index_usize self.low 1#usize
    let q1 ← Array.index_usize self.low 2#usize
    let q2 ← aspis_core.field.QM31.add q q1
    let q3 ← Array.index_usize self.low 5#usize
    let q4 ← aspis_core.field.QM31.add q2 q3
    let q5 ← Array.index_usize self.low 6#usize
    let q6 ← aspis_core.field.QM31.add q4 q5
    let q7 ← Array.index_usize self.low 9#usize
    let q8 ← aspis_core.field.QM31.add q6 q7
    let q9 ← Array.index_usize self.low 10#usize
    let q10 ← aspis_core.field.QM31.add q8 q9
    let q11 ← Array.index_usize self.low 13#usize
    let q12 ← aspis_core.field.QM31.add q10 q11
    let q13 ← Array.index_usize self.low 14#usize
    aspis_core.field.QM31.add q12 q13
  | 6 =>
    do
    let q ← Array.index_usize self.low 0#usize
    let q1 ← Array.index_usize self.low 2#usize
    let q2 ← aspis_core.field.QM31.add q q1
    let q3 ← Array.index_usize self.low 4#usize
    let q4 ← aspis_core.field.QM31.add q2 q3
    let q5 ← Array.index_usize self.low 6#usize
    let q6 ← aspis_core.field.QM31.add q4 q5
    let q7 ← Array.index_usize self.low 7#usize
    let q8 ← aspis_core.field.QM31.add q6 q7
    let q9 ← Array.index_usize self.low 9#usize
    let q10 ← aspis_core.field.QM31.add q8 q9
    let q11 ← Array.index_usize self.low 10#usize
    aspis_core.field.QM31.add q10 q11
  | _ => .fail .panic

theorem semB_mask_low (self : Selectors) (g : Fin 7)
    (cl : ∀ j, CanonQM31 (arrayAt self.low j)) :
    ∃ out, semBMaskLowSource self g=.ok out ∧ CanonQM31 out ∧
      absQM31 out=semBMaskLowValue (absSelectors self).low g := by
  fin_cases g
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨11,by scalar_tac⟩) (arrayAt self.low ⟨12,by scalar_tac⟩) (cl _) (cl _)
    refine ⟨v0,?_,cv0,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 11#usize (by scalar_tac),
        array_index_at self.low 12#usize (by scalar_tac),
        show (11#usize).val=11 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,
        hv0,bind_ok]
    · simp only [ev0,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨0,by scalar_tac⟩) (arrayAt self.low ⟨11,by scalar_tac⟩) (cl _) (cl _)
    obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_add_refines v0 (arrayAt self.low ⟨12,by scalar_tac⟩) cv0 (cl _)
    refine ⟨v1,?_,cv1,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 0#usize (by scalar_tac),
        array_index_at self.low 11#usize (by scalar_tac),
        array_index_at self.low 12#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (11#usize).val=11 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,
        hv0,hv1,bind_ok]
    · simp only [ev0,ev1,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨0,by scalar_tac⟩) (arrayAt self.low ⟨12,by scalar_tac⟩) (cl _) (cl _)
    refine ⟨v0,?_,cv0,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 0#usize (by scalar_tac),
        array_index_at self.low 12#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,
        hv0,bind_ok]
    · simp only [ev0,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · refine ⟨arrayAt self.low ⟨11,by scalar_tac⟩,?_,cl _,?_⟩
    · simp only [semBMaskLowSource,array_index_at self.low 11#usize (by scalar_tac),
        show (11#usize).val=11 from by scalar_tac]
    · simp only [semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨0,by scalar_tac⟩) (arrayAt self.low ⟨11,by scalar_tac⟩) (cl _) (cl _)
    refine ⟨v0,?_,cv0,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 0#usize (by scalar_tac),
        array_index_at self.low 11#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (11#usize).val=11 from by scalar_tac,
        hv0,bind_ok]
    · simp only [ev0,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨1,by scalar_tac⟩) (arrayAt self.low ⟨2,by scalar_tac⟩) (cl _) (cl _)
    obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_add_refines v0 (arrayAt self.low ⟨5,by scalar_tac⟩) cv0 (cl _)
    obtain ⟨v2,hv2,cv2,ev2⟩ := qm31_add_refines v1 (arrayAt self.low ⟨6,by scalar_tac⟩) cv1 (cl _)
    obtain ⟨v3,hv3,cv3,ev3⟩ := qm31_add_refines v2 (arrayAt self.low ⟨9,by scalar_tac⟩) cv2 (cl _)
    obtain ⟨v4,hv4,cv4,ev4⟩ := qm31_add_refines v3 (arrayAt self.low ⟨10,by scalar_tac⟩) cv3 (cl _)
    obtain ⟨v5,hv5,cv5,ev5⟩ := qm31_add_refines v4 (arrayAt self.low ⟨13,by scalar_tac⟩) cv4 (cl _)
    obtain ⟨v6,hv6,cv6,ev6⟩ := qm31_add_refines v5 (arrayAt self.low ⟨14,by scalar_tac⟩) cv5 (cl _)
    refine ⟨v6,?_,cv6,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 1#usize (by scalar_tac),
        array_index_at self.low 2#usize (by scalar_tac),
        array_index_at self.low 5#usize (by scalar_tac),
        array_index_at self.low 6#usize (by scalar_tac),
        array_index_at self.low 9#usize (by scalar_tac),
        array_index_at self.low 10#usize (by scalar_tac),
        array_index_at self.low 13#usize (by scalar_tac),
        array_index_at self.low 14#usize (by scalar_tac),
        show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (5#usize).val=5 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,show (13#usize).val=13 from by scalar_tac,show (14#usize).val=14 from by scalar_tac,
        hv0,hv1,hv2,hv3,hv4,hv5,hv6,bind_ok]
    · simp only [ev0,ev1,ev2,ev3,ev4,ev5,ev6,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]
  · obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines (arrayAt self.low ⟨0,by scalar_tac⟩) (arrayAt self.low ⟨2,by scalar_tac⟩) (cl _) (cl _)
    obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_add_refines v0 (arrayAt self.low ⟨4,by scalar_tac⟩) cv0 (cl _)
    obtain ⟨v2,hv2,cv2,ev2⟩ := qm31_add_refines v1 (arrayAt self.low ⟨6,by scalar_tac⟩) cv1 (cl _)
    obtain ⟨v3,hv3,cv3,ev3⟩ := qm31_add_refines v2 (arrayAt self.low ⟨7,by scalar_tac⟩) cv2 (cl _)
    obtain ⟨v4,hv4,cv4,ev4⟩ := qm31_add_refines v3 (arrayAt self.low ⟨9,by scalar_tac⟩) cv3 (cl _)
    obtain ⟨v5,hv5,cv5,ev5⟩ := qm31_add_refines v4 (arrayAt self.low ⟨10,by scalar_tac⟩) cv4 (cl _)
    refine ⟨v5,?_,cv5,?_⟩
    · simp only [semBMaskLowSource,
        array_index_at self.low 0#usize (by scalar_tac),
        array_index_at self.low 2#usize (by scalar_tac),
        array_index_at self.low 4#usize (by scalar_tac),
        array_index_at self.low 6#usize (by scalar_tac),
        array_index_at self.low 7#usize (by scalar_tac),
        array_index_at self.low 9#usize (by scalar_tac),
        array_index_at self.low 10#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (4#usize).val=4 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (7#usize).val=7 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,
        hv0,hv1,hv2,hv3,hv4,hv5,bind_ok]
    · simp only [ev0,ev1,ev2,ev3,ev4,ev5,semBMaskLowValue,semBMaskPositions,List.foldl_cons,List.foldl_nil,zero_add,absSelectors, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, List.foldl, zero_add, arrayAt, Fin.ofNat]

#check semB_mask_bits
#check semB_mask_low_model
#check semB_mask_low
#print axioms semB_mask_bits
#print axioms semB_mask_low_model
#print axioms semB_mask_low
end AspisRefine.Semantic
