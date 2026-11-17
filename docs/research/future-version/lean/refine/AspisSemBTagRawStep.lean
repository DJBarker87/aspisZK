import AspisSemBTagRawBounds
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBQMWord (x : aspis_core.field.QM31) : Fin 4 → aspis_core.field.M31 :=
  ![x.c0.a,x.c0.b,x.c1.a,x.c1.b]

theorem semB_qm_word_canon (x : aspis_core.field.QM31) (cx : CanonQM31 x) (j : Fin 4) :
    CanonM31 (semBQMWord x j) := by
  fin_cases j <;> first | exact cx.1.1 | exact cx.1.2 | exact cx.2.1 | exact cx.2.2

/-- One complete actual raw-dot body; all eight U64 wrapping sites are exact. -/
theorem semB_tag_raw_step (selectors : Selectors) (stop index : Usize)
    (raw : Array U64 4#usize) (n : Nat) (hn : n<4)
    (hi : index.val<stop.val) (he : stop.val≤272)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (hr : ∀ j, (arrayAt raw j).val≤n*2147483646^2) :
    let k : Fin (272#usize).val := ⟨index.val,by scalar_tac⟩
    let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 k)
    let value := arrayAt selectors.high ⟨high.val,by
      have h := (semB_tag_word_bounds ⟨index.val,by omega⟩).1
      rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac⟩
    let tag := arrayAt COPY_TAG_TERMS.2 k
    ∃ out, copy_tag_coordinate_dot_loop0_loop0.body selectors stop index raw=
      .ok (.cont (Usize.wrapping_add index 1#usize,out)) ∧
      (∀ j, (arrayAt out j).val=(arrayAt raw j).val+(semBQMWord value j).val*tag.val) ∧
      (∀ j, (arrayAt out j).val≤(n+1)*2147483646^2) := by
  dsimp only
  let k : Fin (272#usize).val := ⟨index.val,by scalar_tac⟩
  let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 k)
  have bh : high.val<64 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    exact (semB_tag_word_bounds ⟨index.val,by omega⟩).1
  let value := arrayAt selectors.high ⟨high.val,by scalar_tac⟩
  let tag := arrayAt COPY_TAG_TERMS.2 k
  have ct : CanonM31 tag := (semB_tag_word_bounds ⟨index.val,by omega⟩).2
  have cv : CanonQM31 value := cs _
  let product0 := U64.wrapping_mul (core.convert.num.FromU64U32.from value.c0.a) (core.convert.num.FromU64U32.from tag)
  let sum0 := U64.wrapping_add (arrayAt raw ⟨0,by scalar_tac⟩) product0
  have e0 := semB_tag_raw_no_wrap (arrayAt raw ⟨0,by scalar_tac⟩) value.c0.a tag n hn (hr _) (semB_qm_word_canon value cv 0) ct
  let product1 := U64.wrapping_mul (core.convert.num.FromU64U32.from value.c0.b) (core.convert.num.FromU64U32.from tag)
  let sum1 := U64.wrapping_add (arrayAt raw ⟨1,by scalar_tac⟩) product1
  have e1 := semB_tag_raw_no_wrap (arrayAt raw ⟨1,by scalar_tac⟩) value.c0.b tag n hn (hr _) (semB_qm_word_canon value cv 1) ct
  let product2 := U64.wrapping_mul (core.convert.num.FromU64U32.from value.c1.a) (core.convert.num.FromU64U32.from tag)
  let sum2 := U64.wrapping_add (arrayAt raw ⟨2,by scalar_tac⟩) product2
  have e2 := semB_tag_raw_no_wrap (arrayAt raw ⟨2,by scalar_tac⟩) value.c1.a tag n hn (hr _) (semB_qm_word_canon value cv 2) ct
  let product3 := U64.wrapping_mul (core.convert.num.FromU64U32.from value.c1.b) (core.convert.num.FromU64U32.from tag)
  let sum3 := U64.wrapping_add (arrayAt raw ⟨3,by scalar_tac⟩) product3
  have e3 := semB_tag_raw_no_wrap (arrayAt raw ⟨3,by scalar_tac⟩) value.c1.b tag n hn (hr _) (semB_qm_word_canon value cv 3) ct
  obtain ⟨a0,ha0,ea0⟩ := state_array_update raw 0#usize sum0 (by scalar_tac)
  obtain ⟨a1,ha1,ea1⟩ := state_array_update a0 1#usize sum1 (by scalar_tac)
  obtain ⟨a2,ha2,ea2⟩ := state_array_update a1 2#usize sum2 (by scalar_tac)
  obtain ⟨a3,ha3,ea3⟩ := state_array_update a2 3#usize sum3 (by scalar_tac)
  dsimp only [sum0,product0,value] at ha0
  dsimp only [sum1,product1,value] at ha1
  dsimp only [sum2,product2,value] at ha2
  dsimp only [sum3,product3,value] at ha3
  have er (j : Fin (4#usize).val) : arrayAt a3 j=
      if j.val=3 then sum3 else if j.val=2 then sum2 else if j.val=1 then sum1 else if j.val=0 then sum0 else arrayAt raw j := by
    rw [ea3,ea2,ea1,ea0]
    rfl
  refine ⟨a3,?_,?_,?_⟩
  · simp! only [copy_tag_coordinate_dot_loop0_loop0.body,Prod.casesOn,bind_tc_eq,
      show index<stop from hi,ite_true,array_index_at COPY_TAG_TERMS.1 index (by scalar_tac),
      array_index_at COPY_TAG_TERMS.2 index (by scalar_tac),
      lift,bind_ok]
    change (do
      let value ← Array.index_usize selectors.high high
      let old0 ← Array.index_usize raw 0#usize
      let a0 ← Array.update raw 0#usize (U64.wrapping_add old0 (U64.wrapping_mul (core.convert.num.FromU64U32.from value.c0.a) (core.convert.num.FromU64U32.from tag)))
      let old1 ← Array.index_usize a0 1#usize
      let a1 ← Array.update a0 1#usize (U64.wrapping_add old1 (U64.wrapping_mul (core.convert.num.FromU64U32.from value.c0.b) (core.convert.num.FromU64U32.from tag)))
      let old2 ← Array.index_usize a1 2#usize
      let a2 ← Array.update a1 2#usize (U64.wrapping_add old2 (U64.wrapping_mul (core.convert.num.FromU64U32.from value.c1.a) (core.convert.num.FromU64U32.from tag)))
      let old3 ← Array.index_usize a2 3#usize
      let a3 ← Array.update a2 3#usize (U64.wrapping_add old3 (U64.wrapping_mul (core.convert.num.FromU64U32.from value.c1.b) (core.convert.num.FromU64U32.from tag)))
      .ok (ControlFlow.cont (Usize.wrapping_add index 1#usize,a3) : ControlFlow (Usize × Array U64 4#usize) (Selectors × Usize × Array U64 4#usize)))=
        .ok (ControlFlow.cont (Usize.wrapping_add index 1#usize,a3))
    simp only [array_index_at selectors.high high (by scalar_tac),bind_tc_eq,bind_ok,
      array_index_at raw 0#usize (by scalar_tac),ha0,
      array_index_at a0 1#usize (by scalar_tac),ea0,
      array_index_at a1 2#usize (by scalar_tac),ea1,
      array_index_at a2 3#usize (by scalar_tac),ea2,
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
      Fin.val_mk,show ¬(1=0) from by decide,show ¬(2=0) from by decide,show ¬(2=1) from by decide,
      show ¬(3=0) from by decide,show ¬(3=1) from by decide,show ¬(3=2) from by decide,ite_false,ha1,ha2,ha3]
  · intro j
    have b : j.val<4 := by have := j.isLt; scalar_tac
    generalize ej : j.val=t at b
    interval_cases t
    · have je : j=⟨0,by scalar_tac⟩ := Fin.ext ej
      subst j
      rw [er]
      simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
        Fin.val_mk,ite_true,ite_false,show ¬(0=3) from by decide,show ¬(0=2) from by decide,show ¬(0=1) from by decide,show ¬(1=3) from by decide,show ¬(1=2) from by decide,show ¬(2=3) from by decide,semBQMWord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons]
      change sum0.val=(arrayAt raw ⟨0,by scalar_tac⟩).val+value.c0.a.val*tag.val
      exact e0.2.1
    · have je : j=⟨1,by scalar_tac⟩ := Fin.ext ej
      subst j
      rw [er]
      simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
        Fin.val_mk,ite_true,ite_false,show ¬(0=3) from by decide,show ¬(0=2) from by decide,show ¬(0=1) from by decide,show ¬(1=3) from by decide,show ¬(1=2) from by decide,show ¬(2=3) from by decide,semBQMWord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons]
      change sum1.val=(arrayAt raw ⟨1,by scalar_tac⟩).val+value.c0.b.val*tag.val
      exact e1.2.1
    · have je : j=⟨2,by scalar_tac⟩ := Fin.ext ej
      subst j
      rw [er]
      simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
        Fin.val_mk,ite_true,ite_false,show ¬(0=3) from by decide,show ¬(0=2) from by decide,show ¬(0=1) from by decide,show ¬(1=3) from by decide,show ¬(1=2) from by decide,show ¬(2=3) from by decide,semBQMWord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons]
      change sum2.val=(arrayAt raw ⟨2,by scalar_tac⟩).val+value.c1.a.val*tag.val
      exact e2.2.1
    · have je : j=⟨3,by scalar_tac⟩ := Fin.ext ej
      subst j
      rw [er]
      simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,
        Fin.val_mk,ite_true,ite_false,show ¬(0=3) from by decide,show ¬(0=2) from by decide,show ¬(0=1) from by decide,show ¬(1=3) from by decide,show ¬(1=2) from by decide,show ¬(2=3) from by decide,semBQMWord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons]
      change sum3.val=(arrayAt raw ⟨3,by scalar_tac⟩).val+value.c1.b.val*tag.val
      exact e3.2.1
  · intro j
    rw [er]
    have b : j.val<4 := by have := j.isLt; scalar_tac
    generalize ej : j.val=t at b
    interval_cases t
    · simp only [ej,show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,ite_true,ite_false]
      exact e0.2.2
    · simp only [ej,show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,ite_true,ite_false]
      exact e1.2.2
    · simp only [ej,show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,ite_true,ite_false]
      exact e2.2.2
    · simp only [ej,show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
        show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,ite_true,ite_false]
      exact e3.2.2

#check semB_qm_word_canon
#print axioms semB_qm_word_canon
#check semB_tag_raw_step
#print axioms semB_tag_raw_step
end AspisRefine.Semantic
