"""Strengthen the PIN-5 loop invariants with the stored AIR transitions."""
from pathlib import Path
out = Path("proof6/src")
base = Path("proof/src")
old = (base/"QuadLoops.lean").read_text()
head = (out/"RowHistory.lean").read_text().split("def value")[0]
head = head.replace("import AirStep", "import RowHistory")
text = head + """
variable {start : State24} {rate : Rate}

""" + old[old.index("theorem four"):old.index("  intro n\n  unfold finish")]
text = text.replace("theorem four","theorem quadStore").replace(
    "(ca : Each aux) :", "(ca : Each aux) (hist : History start rate (2+q.val) rows aux (state24OfArray s)) :").replace(
    "∀ n, finish (4*q.val+4) n u = finish (4*q.val) (n+4) s",
    "History start rate (2+q.val+1) r a (state24OfArray u)")
text += """  obtain ⟨l1,_,p1⟩ := recorded lt (by decide) m1 v1 w1 d1
  obtain ⟨l2,k2,p2⟩ := recorded lt (by decide) m2 v2 w2 d2
  obtain ⟨l3,k3,p3⟩ := recorded lt (by decide) m3 v3 w3 d3
  have pos : (Usize.wrapping_add 3#usize q).val = 2+q.val+1 := by
    rw [plus (by change 3+q.val ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega
  apply advance hist hr pos (by omega)
  · intro r' hr'
    unfold extras
    split
    · rfl
    rw [p3 _ (by omega),p2 _ (by omega),p1 _ (by omega)]
  rw [extras,ite_eq_right (by omega),show 2+q.val-2 = q.val by omega]
  rw [hi] at e1
  rw [h1] at e2
  rw [h2] at e3
  rw [h3] at e4
  exact innerFour _ (by omega) (by omega) (4*q.val) (by omega) _ _ _ e1 e2 e3 e4
    ((k3 0 (by decide)).trans ((k2 0 (by decide)).trans l1)) ((k3 1 (by decide)).trans l2) l3

theorem quadLoop (s : State) (rows : States) (aux : Aux)
    (cs : StateCanonical s) (cr : Each rows) (ca : Each aux)
    (hist : History start rate 2 rows aux (state24OfArray s)) :
    ∃ z, permute24_with_quad_trace_loop0 s rows aux 0#usize = .ok z ∧
      StateCanonical z.1 ∧ Each z.2.1 ∧ Each z.2.2 ∧
      History start rate 6 z.2.1 z.2.2 (state24OfArray z.1) := by
  let inv := fun n (p : State × States × Aux × Usize) =>
    p.2.2.2.val+n = 4 ∧ StateCanonical p.1 ∧ Each p.2.1 ∧ Each p.2.2.1 ∧
    History start rate (2+p.2.2.2.val) p.2.1 p.2.2.1 (state24OfArray p.1)
  unfold permute24_with_quad_trace_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 4 _ ⟨rfl,cs,cr,ca,hist⟩
  · rintro n ⟨t,r,a,q⟩ ⟨e,ct,h,g,eq⟩
    dsimp only at e eq
    have lt : q.val < 4 := by omega
    obtain ⟨u,r',a',run,cu,h',g',ok⟩ := quadStore t r a q lt ct h g eq
    have next := number q 4#usize lt
    refine ⟨(u,r',a',inc q),run,by dsimp only; omega,cu,h',g',?_⟩
    dsimp only
    rw [next]
    exact ok
  rintro ⟨t,r,a,q⟩ ⟨e,ct,h,g,eq⟩
  dsimp only at e eq
  have stop : ¬q < 4#usize := Nat.not_lt.mpr (by change 4 ≤ q.val; omega)
  rw [show q.val = 4 by omega] at eq
  exact ⟨(t,r,a),by simp only [permute24_with_quad_trace_loop0.body,stop,ite_false],ct,h,g,eq⟩

theorem pairLoop (s : State) (rows : States) (aux : Aux) (cs : StateCanonical s) (cr : Each rows)
    (hist : History start rate 6 rows aux (state24OfArray s)) :
    ∃ z, permute24_with_quad_trace_loop1 s rows 0#usize = .ok z ∧
      StateCanonical z.1 ∧ Each z.2 ∧ History start rate 9 z.2 aux (state24OfArray z.1) := by
  let inv := fun n (p : State × States × Usize) =>
    p.2.2.val+n = 3 ∧ StateCanonical p.1 ∧ Each p.2.1 ∧
    History start rate (6+p.2.2.val) p.2.1 aux (state24OfArray p.1)
"""
text += old[old.index("  unfold permute24_with_quad_trace_loop1\n"):old.index("    rw [next,← eq")].replace(
    "⟨rfl,cs,cr,rfl⟩","⟨rfl,cs,cr,hist⟩")
text += """    rw [next,← Nat.add_assoc]
    apply advance eq hr _ (by omega) (fun _ _ => rfl)
    · apply innerPair _ (by omega) (by omega)
      rw [e2,e1,hi,hj,show 6+q.val-6 = q.val by omega]
    rw [plus (by change 7+q.val ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega
  rintro ⟨t,r,q⟩ ⟨e,ct,h,eq⟩
  dsimp only at e eq
  have stop : ¬q < 3#usize := Nat.not_lt.mpr (by change 3 ≤ q.val; omega)
  rw [show q.val = 3 by omega] at eq
  exact ⟨(t,r),by simp only [permute24_with_quad_trace_loop1.body,stop,ite_false],ct,h,eq⟩

#print axioms quadLoop
#print axioms pairLoop
end V2.ClientProof.Round
"""
(out/"InnerStores.lean").write_text(text)

block = (base/"WriteBlock.lean").read_text()
text = head.replace("import RowHistory","import InnerStores") + """
theorem storedRounds (s : State) (r : States) (a : Aux) (hr : Each r) (ha : Each a)
    (rate : Rate) (es : state24OfArray s = absorb (value r 0) rate.val 0 14) :
    ∃ u v w, permute24_with_quad_trace s r a = .ok (u,v,w) ∧ StateCanonical u ∧
      Each v ∧ Each w ∧ History (value r 0) rate 11 v w (state24OfArray u) := by
"""
text += block[block.index("  obtain ⟨t0"):block.index("  obtain ⟨⟨u,v,w⟩")]
text += """  have zero : History (value r 0) rate 0 r a (value r 0) := ⟨rfl,rfl,by intro _ h; omega⟩
  have first := advance zero w1 rfl (by decide) (fun _ _ => rfl)
    (initial (by rw [e2,e1,e0,es]; rfl))
  have start := advance first w2 rfl (by decide) (fun _ _ => rfl)
    (second (by rw [e4,e3]; rfl))
  obtain ⟨⟨u,v,w⟩,hu,cu,cv,cw,eu⟩ := quadLoop t4 r2 a c4 f2 ha start
  obtain ⟨⟨t5,r3⟩,ht5,c5,f3,e5⟩ := pairLoop u v w cu cv eu
"""
text += block[block.index("  obtain ⟨_,t6"):block.index("  dsimp only at e5")]
text += """  have pen := advance e5 w4 rfl (by decide) (fun _ _ => rfl)
    (finalPair _ (by decide) (by rw [e7,e6]; rfl))
  exact advance pen w5 rfl (by decide) (fun _ _ => rfl)
    (finalPair _ (by decide) (by rw [e9,e8]; rfl))

#print axioms storedRounds
end V2.ClientProof.Round
"""
(out/"RoundStores.lean").write_text(text.replace(",linear,ht0",",V2.ClientProof.linear,ht0"))
