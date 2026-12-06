import AspisSemanticPackedWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Literal digest read/add/write segment of semantic_packed. -/
def digestInsertSource (packed : Array aspis_core.field.QM31 24#usize)
    (digests : Array aspis_core.field.QM31 2#usize) :
    Result (Array aspis_core.field.QM31 24#usize) := do
  let i ← 84#usize / 4#usize
  let q ← Array.index_usize packed i
  let q1 ← Array.index_usize digests 0#usize
  let q2 ← aspis_core.field.QM31.add q q1
  let packed1 ← Array.update packed i q2
  let i1 := Usize.wrapping_add i 1#usize
  let q3 ← Array.index_usize packed1 i1
  let q4 ← Array.index_usize digests 1#usize
  let q5 ← aspis_core.field.QM31.add q3 q4
  Array.update packed1 i1 q5

/-- One bounded packed destination, with exact canonical value and other cells unchanged. -/
theorem packed_add_cell (packed : Array aspis_core.field.QM31 24#usize)
    (g : Usize) (hg : g.val<24) (x : aspis_core.field.QM31)
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) (cx : CanonQM31 x) :
    ∃ out, (do
      let old ← Array.index_usize packed g
      let sum ← aspis_core.field.QM31.add old x
      Array.update packed g sum) = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt packed j)+
        if j.val=g.val then absQM31 x else 0) := by
  let k : Fin (24#usize).val := ⟨g.val,by scalar_tac⟩
  obtain ⟨sum,hs,cs,es⟩ := qm31_add_refines (arrayAt packed k) x (cp _) cx
  obtain ⟨out,ho,eo⟩ := state_array_update packed g sum (by scalar_tac)
  dsimp only [k] at hs
  refine ⟨out,?_,?_,?_⟩
  · simp only [array_index_at packed g (by scalar_tac),hs,ho,bind_tc_eq,bind_ok]
  · intro j; rw [eo]; split_ifs; exact cs; exact cp j
  · intro j; rw [eo]; by_cases h : j.val=g.val
    · simp only [if_pos h,es]; rw [show k=j from Fin.ext h.symm]
    · simp only [if_neg h,add_zero]

/-- The two digest words are added only to packed cells 21 and 22. -/
theorem digest_insert_refines (packed : Array aspis_core.field.QM31 24#usize)
    (digests : Array aspis_core.field.QM31 2#usize)
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) (cd : ∀ j, CanonQM31 (arrayAt digests j)) :
    ∃ out, digestInsertSource packed digests = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=(absQM31 (arrayAt packed j)+
        if j.val=21 then absQM31 (arrayAt digests ⟨0,by scalar_tac⟩) else 0)+
        if j.val=22 then absQM31 (arrayAt digests ⟨1,by scalar_tac⟩) else 0) := by
  have hd : (84#usize / 4#usize : Result Usize) = .ok (21#usize) := by
    obtain ⟨d,hd,ed⟩ := UScalar.div_spec 84#usize (y:=4#usize) (by decide)
    have e : d=21#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simpa only [e] using hd
  have hn : Usize.wrapping_add 21#usize 1#usize=22#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have hw : 22 < UScalar.size UScalarTy.Usize := by
      rw [UScalar.size_def]; change 22 < 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    simp only [show (21#usize).val=21 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      show (22#usize).val=22 from by scalar_tac,Nat.reduceAdd,Nat.mod_eq_of_lt hw]
  obtain ⟨a,ha,ca,ea⟩ := packed_add_cell packed 21#usize (by scalar_tac)
    (arrayAt digests ⟨0,by scalar_tac⟩) cp (cd _)
  obtain ⟨out,ho,co,eo⟩ := packed_add_cell a 22#usize (by scalar_tac)
    (arrayAt digests ⟨1,by scalar_tac⟩) ca (cd _)
  refine ⟨out,?_,co,?_⟩
  · simp only [digestInsertSource,hd,bind_tc_eq,bind_ok,hn,
      array_index_at digests 0#usize (by scalar_tac),
      array_index_at digests 1#usize (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac]
    have combined : (do
        let a ← (do
          let old ← Array.index_usize packed (21#usize)
          let sum ← aspis_core.field.QM31.add old (arrayAt digests ⟨0,by scalar_tac⟩)
          Array.update packed (21#usize) sum)
        let old ← Array.index_usize a (22#usize)
        let sum ← aspis_core.field.QM31.add old (arrayAt digests ⟨1,by scalar_tac⟩)
        Array.update a (22#usize) sum) = .ok out := by
      rw [ha]
      simpa only [bind_tc_eq,bind_ok] using ho
    simpa only [bind_tc_eq,Aeneas.Std.bind_assoc] using combined
  · intro j; rw [eo,ea]
    simp only [show (21#usize).val=21 from by scalar_tac,show (22#usize).val=22 from by scalar_tac]

#print axioms packed_add_cell
#print axioms digest_insert_refines
end AspisRefine.Semantic
