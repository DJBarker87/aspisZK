import Five

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

theorem read_at (x : Quintic) (i : Usize) (h : i.val < 5) :
    Array.index_usize x i = Result.ok (limb x i.val) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.index_usize, limb, List.getElem?_eq_getElem hi]

theorem write_at (x : Quintic) (i : Usize) (a : U32) (h : i.val < 5) :
    Array.update x i a = Result.ok (Aeneas.Std.Array.set x i a) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi]

theorem write_all (a b c d e : U32) :
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 5#usize 0#u32) 0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e) =
      five a b c d e := by
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq, five, Array.make_val]
  rfl

theorem add_step (x y z : Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val+1) :
    Quintic.add_loop x y z i = Quintic.add_loop x y
      (Aeneas.Std.Array.set z i (plus (limb x i.val) (limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold Quintic.add_loop
  rw [loop]
  simp only [Quintic.add_loop.body, lt, ↓reduceIte, read_at _ _ h, bind_ok,
    bind_lift, eq, plus]
  split <;> simp only [bind_ok, write_at _ _ _ h]

theorem add_done (x y z : Quintic) : Quintic.add_loop x y z 5#usize = Result.ok z := by
  unfold Quintic.add_loop
  rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [Quintic.add_loop.body, h, ↓reduceIte, bind_ok]

theorem add_five (x y : Quintic) :
    Quintic.add x y = Result.ok (five
      (plus (limb x 0) (limb y 0))
      (plus (limb x 1) (limb y 1))
      (plus (limb x 2) (limb y 2))
      (plus (limb x 3) (limb y 3))
      (plus (limb x 4) (limb y 4))) := by
  unfold Quintic.add
  dsimp only
  simp only [add_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      add_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      add_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      add_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      add_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
  rw [add_done, bind_ok, write_all]
  simp only [UScalar.ofNatCore_val_eq]

theorem f_add (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.add x y = Result.ok z ∧ CanonF z ∧ absF z = absF x + absF y := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4⟩ := hy
  obtain ⟨c0,e0⟩ := plus_ok _ _ x0 y0
  obtain ⟨c1,e1⟩ := plus_ok _ _ x1 y1
  obtain ⟨c2,e2⟩ := plus_ok _ _ x2 y2
  obtain ⟨c3,e3⟩ := plus_ok _ _ x3 y3
  obtain ⟨c4,e4⟩ := plus_ok _ _ x4 y4
  refine ⟨_, add_five x y, ⟨c0,c1,c2,c3,c4⟩, ?_⟩
  change eval5 (absM31 (plus (limb x 0) (limb y 0)))
    (absM31 (plus (limb x 1) (limb y 1)))
    (absM31 (plus (limb x 2) (limb y 2)))
    (absM31 (plus (limb x 3) (limb y 3)))
    (absM31 (plus (limb x 4) (limb y 4))) = _
  rw [e0,e1,e2,e3,e4,eval5_add]
  rfl

theorem g_add (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.add x y = Result.ok z ∧ CanonG z ∧ absG z = absG x + absG y := by
  obtain ⟨a,ea,ca,ra⟩ := f_add _ _ hx.1 hy.1
  obtain ⟨b,eb,cb,rb⟩ := f_add _ _ hx.2 hy.2
  refine ⟨⟨a,b⟩, by simp only [Decic.add,ea,eb,bind_ok], ⟨ca,cb⟩, ?_⟩
  simp only [absG,ra,rb,map_add]
  ring

theorem sub_step (x y z : Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val+1) :
    Quintic.sub_loop x y z i = Quintic.sub_loop x y
      (Aeneas.Std.Array.set z i (minus (limb x i.val) (limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold Quintic.sub_loop
  rw [loop]
  simp only [Quintic.sub_loop.body, lt, ↓reduceIte, read_at _ _ h, bind_ok,
    bind_lift, eq, minus]
  split <;> simp only [bind_ok, write_at _ _ _ h]

theorem sub_done (x y z : Quintic) : Quintic.sub_loop x y z 5#usize = Result.ok z := by
  unfold Quintic.sub_loop
  rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [Quintic.sub_loop.body, h, ↓reduceIte, bind_ok]

theorem sub_five (x y : Quintic) :
    Quintic.sub x y = Result.ok (five
      (minus (limb x 0) (limb y 0))
      (minus (limb x 1) (limb y 1))
      (minus (limb x 2) (limb y 2))
      (minus (limb x 3) (limb y 3))
      (minus (limb x 4) (limb y 4))) := by
  unfold Quintic.sub
  dsimp only
  simp only [sub_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      sub_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      sub_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      sub_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      sub_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
  rw [sub_done, bind_ok, write_all]
  simp only [UScalar.ofNatCore_val_eq]

theorem f_sub (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.sub x y = Result.ok z ∧ CanonF z ∧ absF z = absF x - absF y := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4⟩ := hy
  obtain ⟨c0,e0⟩ := minus_ok _ _ x0 y0
  obtain ⟨c1,e1⟩ := minus_ok _ _ x1 y1
  obtain ⟨c2,e2⟩ := minus_ok _ _ x2 y2
  obtain ⟨c3,e3⟩ := minus_ok _ _ x3 y3
  obtain ⟨c4,e4⟩ := minus_ok _ _ x4 y4
  refine ⟨_, sub_five x y, ⟨c0,c1,c2,c3,c4⟩, ?_⟩
  change eval5 (absM31 (minus (limb x 0) (limb y 0)))
    (absM31 (minus (limb x 1) (limb y 1)))
    (absM31 (minus (limb x 2) (limb y 2)))
    (absM31 (minus (limb x 3) (limb y 3)))
    (absM31 (minus (limb x 4) (limb y 4))) = _
  rw [e0,e1,e2,e3,e4,eval5_sub]
  rfl

theorem g_sub (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.sub x y = Result.ok z ∧ CanonG z ∧ absG z = absG x - absG y := by
  obtain ⟨a,ea,ca,ra⟩ := f_sub _ _ hx.1 hy.1
  obtain ⟨b,eb,cb,rb⟩ := f_sub _ _ hx.2 hy.2
  refine ⟨⟨a,b⟩, by simp only [Decic.sub,ea,eb,bind_ok], ⟨ca,cb⟩, ?_⟩
  simp only [absG,ra,rb,map_sub]
  ring

#print axioms read_at
#print axioms write_at
#print axioms write_all
#print axioms add_step
#print axioms add_done
#print axioms add_five
#print axioms f_add
#print axioms g_add
#print axioms sub_step
#print axioms sub_done
#print axioms sub_five
#print axioms f_sub
#print axioms g_sub
end
end V2.Refine
