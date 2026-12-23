import BlockAir
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option pp.maxSteps 140

theorem pathLanesSlot (a : Construction.Value.Grid) (x y z : Words) (b : Usize) (d : U32)
    (g : Fits a) (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val) (hb : b.val < 1023)
    (hd : peek a 0 b.val = some d) :
    ∃ u, write_path_aux_24_loop ⟨0#usize,10#usize⟩ a x y z b = .ok u ∧ Fits u ∧
      peek u 0 b.val = some d ∧
      (∀ j < 10, peek u (1+j) b.val = x.val[j]?) ∧
      (∀ j < 10, peek u j (b.val+1) = y.val[j]?) ∧
      (∀ j < 10, peek u (10+j) (b.val+1) = z.val[j]?) ∧
      (∀ c r, r < b.val ∨ b.val+1 < r → peek u c r = peek a c r) := by
  let inv := fun n (v : Construction.Value.Grid) => Fits v ∧ peek v 0 b.val = some d ∧
    (∀ j < n, peek v (1+j) b.val = x.val[j]?) ∧
    (∀ j < n, peek v j (b.val+1) = y.val[j]?) ∧
    (∀ j < n, peek v (10+j) (b.val+1) = z.val[j]?) ∧
    (∀ c r, r < b.val ∨ b.val+1 < r → peek v c r = peek a c r)
  unfold write_path_aux_24_loop
  refine Decoding.count 10#usize inv id _ a
    ⟨g,hd,fun _ h => by omega,fun _ h => by omega,fun _ h => by omega,fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i hi v ⟨gv,bitAt,rx,ry,rz,away⟩
    change i.val < 10 at hi
    obtain ⟨r,hr,cr⟩ := pick x i hi
    obtain ⟨s,hs,cs⟩ := pick y i hi
    obtain ⟨t,ht,ct⟩ := pick z i hi
    have row : (Usize.wrapping_add b 1#usize).val = b.val+1 :=
      plus (by change b.val+1 ≤ 1024; omega)
    have c1 : (Usize.wrapping_add 1#usize i).val = 1+i.val :=
      plus (by change 1+i.val ≤ 1024; omega)
    have c2 : (Usize.wrapping_add 10#usize i).val = 10+i.val :=
      plus (by change 10+i.val ≤ 1024; omega)
    obtain ⟨_,_,p,q,g1,h1⟩ := Construction.Value.save v (Usize.wrapping_add 1#usize i) b r gv
      (by omega) (by omega) (hx _ cr)
    obtain ⟨_,_,p',q',g2,h2⟩ := Construction.Value.save _ i (Usize.wrapping_add b 1#usize) s g1
      (by omega) (by omega) (hy _ cs)
    obtain ⟨_,_,p'',q'',g3,h3⟩ := Construction.Value.save _ (Usize.wrapping_add 10#usize i)
      (Usize.wrapping_add b 1#usize) t g2 (by omega) (by omega) (hz _ ct)
    rw [c1] at h1
    rw [row] at h2
    rw [c2,row] at h3
    refine ⟨_,?_,g3,?_,?_,?_,?_,?_⟩
    · simp only [write_path_aux_24_loop.body,more i 10#usize hi,uncurry,bind_ok,lift,hr,hs,ht,
        p,q,p',q',p'',q'']
    · exact (h3.2 _ _ (.inr (by omega))).trans ((h2.2 _ _ (.inr (by omega))).trans ((h1.2 _ _ (.inl (by omega))).trans bitAt))
    · intro j hj
      by_cases e : j = i.val
      · subst j
        exact (h3.2 _ _ (.inr (by omega))).trans ((h2.2 _ _ (.inr (by omega))).trans (h1.1.trans (found hr).symm))
      · exact (h3.2 _ _ (.inr (by omega))).trans ((h2.2 _ _ (.inr (by omega))).trans ((h1.2 _ _ (.inl (by omega))).trans (rx j (by omega))))
    · intro j hj
      by_cases e : j = i.val
      · subst j
        exact (h3.2 _ _ (.inl (by omega))).trans (h2.1.trans (found hs).symm)
      · exact (h3.2 _ _ (.inl (by omega))).trans ((h2.2 _ _ (.inl (by omega))).trans ((h1.2 _ _ (.inr (by omega))).trans (ry j (by omega))))
    · intro j hj
      by_cases e : j = i.val
      · subst j
        exact h3.1.trans (found ht).symm
      · exact (h3.2 _ _ (.inl (by omega))).trans ((h2.2 _ _ (.inl (by omega))).trans ((h1.2 _ _ (.inr (by omega))).trans (rz j (by omega))))
    · intro c r hr'
      exact (h3.2 _ _ (.inr (by omega))).trans ((h2.2 _ _ (.inr (by omega))).trans ((h1.2 _ _ (.inr (by omega))).trans (away c r hr')))
  · intro v
    simp only [write_path_aux_24_loop.body,ended,uncurry,bind_ok,id]

theorem pathAuxSlot (t : CTrace) (i : Usize) (d : U32) (x y z : Words)
    (g : Good t) (hi : i.val < 24) (hb : d.val < P24)
    (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val) :
    ∃ u, write_path_aux_24 t i d x y z = .ok u ∧ Good u ∧
      PathRow u i.val d x y z ∧ PreservedLow t u ∧ PathPreserved t u (· = i.val) := by
  obtain ⟨b,eb,n⟩ := pathRow i hi
  obtain ⟨_,_,p,q,h,w⟩ := Construction.Value.save t.state 0#usize b d g.1 (by decide) (by omega) hb
  obtain ⟨a,ea,f,r0,rx,ry,rz,frame⟩ := pathLanesSlot _ x y z b d h hx hy hz (by omega) w.1
  have away (c r : Nat) (off : r < b.val ∨ b.val+1 < r) : peek a c r = peek t.state c r :=
    (frame c r off).trans (w.2 _ _ (.inr (by omega)))
  simp only [write_path_aux_24,eb,bind_ok,p,q,uncurry,ea]
  refine ⟨_,rfl,⟨f,g.2⟩,?_,?_,?_⟩
  · rw [n] at r0 rx ry rz
    rw [show 913+4*i.val+1 = 914+4*i.val by omega] at ry rz
    exact ⟨r0,rx,ry,rz⟩
  · intro c j hj
    exact ⟨away c j (by omega),rfl⟩
  · intro j hj ne c _
    exact ⟨away c (913+4*j) (by omega),away c (914+4*j) (by omega)⟩

theorem valueBitsBelow (t : CTrace) (x : U32) (b : Usize) (i : Nat) (ht : Good t)
    (hi : i < 3) (hb : b.val = Construction.Auxiliary.base i) :
    ∃ u, write_value_aux_24_loop0_loop0 ⟨0#usize,30#usize⟩ t x b = .ok u ∧ Good u ∧
      u.aux = t.aux ∧ ∀ c r, r < 1008 → peek u.state c r = peek t.state c r := by
  unfold write_value_aux_24_loop0_loop0
  refine Decoding.count 30#usize (fun _ u => Good u ∧ u.aux = t.aux ∧
    ∀ c r, r < 1008 → peek u.state c r = peek t.state c r) id _ t ⟨ht,rfl,fun _ _ _ => rfl⟩ ?_ ?_
  · rintro j hj v ⟨g,haux,frame⟩
    change j.val < 30 at hj
    obtain ⟨r,hr,er⟩ := fromSpec (UScalar.rem_spec j (y := 10#usize) (by decide))
    rw [UScalar.ofNatCore_val_eq] at er
    let row := if j < 10#usize then b else if j < 20#usize then
      Usize.wrapping_add b 1#usize else b ^^^ 12#usize
    have val : row.val = Construction.Auxiliary.atRow i j.val := by
      simp only [row,Construction.Auxiliary.atRow,UScalar.lt_equiv,UScalar.ofNatCore_val_eq]
      split
      · exact hb
      split
      · rw [plus (by change b.val+1 ≤ 1024; unfold Construction.Auxiliary.base at hb; omega),hb]; rfl
      simp [hb,Construction.Auxiliary.flip i hi]
    obtain ⟨a,_,p,q,f,w⟩ := Construction.Value.save v.state r row _ g.1 (by omega)
      (by rw [val]; unfold Construction.Auxiliary.atRow Construction.Auxiliary.base; split_ifs <;> omega)
      (lowBit (U32.wrapping_shr x (UScalar.cast .U32 j)))
    rw [val] at w
    refine ⟨{v with state := v.state.set r (a.set row (U32.wrapping_shr x (UScalar.cast .U32 j) &&& 1#u32))},
      ?_,⟨f,g.2⟩,haux,?_⟩
    · simp only [write_value_aux_24_loop0_loop0.body,more j 30#usize hj,uncurry,bind_ok,lift]
      by_cases l : j < 10#usize
      · simp only [row,l,ite_true] at p q ⊢; simp only [bind_ok,uncurry,hr,p,q]
      by_cases m : j < 20#usize <;>
        simp only [row,l,m,ite_true,ite_false] at p q ⊢ <;>
        simp only [bind_ok,uncurry,hr,p,q]
    · intro c rw' hrw
      exact (w.2 c rw' (.inr (by unfold Construction.Auxiliary.atRow Construction.Auxiliary.base; split_ifs <;> omega))).trans
        (frame c rw' hrw)
  · intro v
    simp only [write_value_aux_24_loop0_loop0.body,ended,uncurry,bind_ok,id]

theorem valuesBelow (t : CTrace) (xs : Values) (ht : Good t) (h : Clean xs.val) :
    ∃ u, write_value_aux_24_loop0 ⟨0#usize,3#usize⟩ t xs = .ok u ∧ Good u ∧
      u.aux = t.aux ∧ ∀ c r, r < 1008 → peek u.state c r = peek t.state c r := by
  unfold write_value_aux_24_loop0
  refine Decoding.count 3#usize (fun _ u => Good u ∧ u.aux = t.aux ∧
    ∀ c r, r < 1008 → peek u.state c r = peek t.state c r) id _ t ⟨ht,rfl,fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i hi v ⟨gv,haux,frame⟩
    change i.val < 3 at hi
    obtain ⟨x,hx,m⟩ := pick xs i hi
    let b := Usize.wrapping_add 1008#usize (Usize.wrapping_mul 2#usize i)
    have hb : b.val = Construction.Auxiliary.base i.val := by
      have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
      have e : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
        rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
      unfold b
      rw [plus (by rw [e,UScalar.ofNatCore_val_eq]; omega),e]; rfl
    obtain ⟨u,hu,gu,haux',f'⟩ := valueBitsBelow v x b i.val gv hi hb
    obtain ⟨a,_,p,q,g,w⟩ := Construction.Value.save u.state 10#usize b x gu.1 (by decide)
      (by rw [hb]; unfold Construction.Auxiliary.base; omega) (h x m)
    refine ⟨{u with state := u.state.set 10#usize (a.set b x)},?_,⟨g,gu.2⟩,haux'.trans haux,?_⟩
    · unfold b at hu q ⊢
      simp only [write_value_aux_24_loop0.body,more i 3#usize hi,uncurry,bind_ok,lift,hx,valueBase,hu,p,q]
    · intro c r hr
      exact (w.2 c r (.inr (by rw [hb]; unfold Construction.Auxiliary.base; omega))).trans
        ((f' c r hr).trans (frame c r hr))
  · intro v
    simp only [write_value_aux_24_loop0.body,ended,uncurry,bind_ok,id]

theorem diffBitsBelow (a : Construction.Value.Grid) (x : U32) (b c : Usize) (g : Fits a)
    (hb : b.val = 1014) (hc : c.val = 1015) :
    ∃ u, write_value_aux_24_loop1 ⟨0#usize,30#usize⟩ a x b c = .ok u ∧ Fits u ∧
      ∀ col r, r < 1008 → peek u col r = peek a col r := by
  unfold write_value_aux_24_loop1
  refine Decoding.count 30#usize (fun _ v => Fits v ∧ ∀ col r, r < 1008 → peek v col r = peek a col r)
    id _ a ⟨g,fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i hi v ⟨hv,frame⟩
    have bit := lowBit (U32.wrapping_shr x (UScalar.cast .U32 i))
    change i.val < 30 at hi
    by_cases l : i < 16#usize
    · change i.val < 16 at l
      obtain ⟨_,_,p,q,g',w⟩ := Construction.Value.save v (Usize.wrapping_add 3#usize i) b _ hv
        (by rw [plus (by change 3+i.val ≤ 1024; omega)]; change 3+i.val < 24; omega) (by omega) bit
      refine ⟨_,?_,g',fun col r hr => (w.2 col r (.inr (by omega))).trans (frame col r hr)⟩
      simp only [write_value_aux_24_loop1.body,more i 30#usize hi,uncurry,bind_ok,lift,ite_eq_left (show i < 16#usize from l),p,q]
    · change ¬i.val < 16 at l
      have eq : (Usize.wrapping_sub i 16#usize).val = i.val - 16 := difference i 16#usize (by change 16 ≤ i.val; omega)
      obtain ⟨_,_,p,q,g',w⟩ := Construction.Value.save v (Usize.wrapping_add 2#usize (Usize.wrapping_sub i 16#usize)) c _ hv
        (by rw [plus (by rw [eq,UScalar.ofNatCore_val_eq]; omega),eq]; change 2+(i.val-16) < 24; omega) (by omega) bit
      refine ⟨_,?_,g',fun col r hr => (w.2 col r (.inr (by omega))).trans (frame col r hr)⟩
      simp only [write_value_aux_24_loop1.body,more i 30#usize hi,uncurry,bind_ok,lift,ite_eq_right (show ¬i < 16#usize from l),p,q]
  · intro v
    simp only [write_value_aux_24_loop1.body,ended,uncurry,bind_ok,id]

theorem valueAuxBelow (t : CTrace) (xs : Values) (ht : Good t) (h : Clean xs.val)
    (ordered : ∀ x y, Array.index_usize xs 0#usize = .ok x →
      Array.index_usize xs 1#usize = .ok y → y.val ≤ x.val) :
    ∃ u, write_value_aux_24 t xs = .ok u ∧ Good u ∧
      PreservedLow t u ∧ PathPreserved t u (fun _ => False) := by
  obtain ⟨u,hu,gu,haux,f0⟩ := valuesBelow t xs ht h
  obtain ⟨x,hx,mx⟩ := pick xs 0#usize (by decide)
  obtain ⟨y,hy,my⟩ := pick xs 1#usize (by decide)
  obtain ⟨z,hz,mz⟩ := pick xs 2#usize (by decide)
  have d : (U32.wrapping_sub x y).val < P24 := by
    have n := h x mx
    rw [U32.wrapping_sub,difference x y (ordered x y hx hy)]
    omega
  let rb := Usize.wrapping_add 1008#usize 6#usize
  let rc := Usize.wrapping_add 1008#usize 7#usize
  have hb : rb.val = 1014 := by unfold rb; rw [plus (by decide)]; rfl
  have hc : rc.val = 1015 := by unfold rc; rw [plus (by decide)]; rfl
  obtain ⟨_,_,p0,q0,g0,w0⟩ := Construction.Value.save u.state 0#usize rb x gu.1 (by decide) (by omega) (h x mx)
  obtain ⟨_,_,p1,q1,g1,w1⟩ := Construction.Value.save _ 1#usize rb y g0 (by decide) (by omega) (h y my)
  obtain ⟨_,_,p2,q2,g2,w2⟩ := Construction.Value.save _ 2#usize rb (U32.wrapping_sub x y) g1 (by decide) (by omega) d
  obtain ⟨_,_,p3,q3,g3,w3⟩ := Construction.Value.save _ 0#usize rc (U32.wrapping_sub x y) g2 (by decide) (by omega) d
  obtain ⟨_,_,p4,q4,g4,w4⟩ := Construction.Value.save _ 1#usize rc z g3 (by decide) (by omega) (h z mz)
  obtain ⟨v,hv,gv,f1⟩ := diffBitsBelow _ (U32.wrapping_sub x y) rb rc g4 hb hc
  have below (col r : Nat) (hr : r < 1008) : peek v col r = peek t.state col r :=
    (f1 col r hr).trans ((w4.2 col r (.inr (by omega))).trans ((w3.2 col r (.inr (by omega))).trans
      ((w2.2 col r (.inr (by omega))).trans ((w1.2 col r (.inr (by omega))).trans
        ((w0.2 col r (.inr (by omega))).trans (f0 col r hr))))))
  dsimp only [rb,rc] at q0 p1 q1 p2 q2 p3 q3 p4 q4 hv
  simp only [write_value_aux_24,hu,hx,hy,hz,lift,bind_ok,valueBase,uncurry,
    p0,q0,p1,q1,p2,q2,p3,q3,p4,q4,hv]
  exact ⟨_,rfl,⟨gv,gu.2⟩,
    fun col r hr => ⟨below col r (by omega),by simp only [haux]⟩,
    fun i hi _ col _ => ⟨below col (913+4*i) (by omega),below col (914+4*i) (by omega)⟩⟩

theorem occupancyBelow (t : CTrace) (occ : U32) (sel : Bool) (g : Good t) (bit : occ.val < P24) :
    ∃ u, write_input_occupancy_24 t occ sel = .ok u ∧ Good u ∧
      PreservedLow t u ∧ PathPreserved t u (fun _ => False) := by
  have sz : t.state.val.length = 24 := t.state.property
  have i0 : 0 < t.state.val.length := by omega
  have i1 : 1 < t.state.val.length := by omega
  have lu := (g.1 _ (List.getElem_mem i0)).1
  have lv := (g.1 _ (List.getElem_mem i1)).1
  obtain ⟨u,hu,gu⟩ := occupied t occ sel g bit
  obtain ⟨t',ht',haux,u',v',es,eu,ev⟩ := V2.ClientProof.occupancy t occ sel _ _
    (List.getElem?_eq_getElem i0) (List.getElem?_eq_getElem i1) lu lv
  cases Result.ok_injective (ht'.symm.trans hu)
  have keep (col r : Nat) (hr : r ≠ 1017) : peek u.state col r = peek t.state col r := by
    unfold peek
    rw [es]
    by_cases c1 : col = 1
    · subst c1
      rw [List.getElem?_set_self (by rw [List.length_set]; exact i1),Option.bind_some,ev,
        List.getElem?_set_ne (Ne.symm hr),List.getElem?_eq_getElem i1,Option.bind_some]
    · rw [List.getElem?_set_ne (Ne.symm c1)]
      by_cases c0 : col = 0
      · subst c0
        rw [List.getElem?_set_self i0,Option.bind_some,eu,
          List.getElem?_set_ne (Ne.symm hr),List.getElem?_eq_getElem i0,Option.bind_some]
      · rw [List.getElem?_set_ne (Ne.symm c0)]
  exact ⟨u,ht',gu,
    fun col r hr => ⟨keep col r (by omega),by rw [haux]⟩,
    fun i hi _ col _ => ⟨keep col (913+4*i) (by omega),keep col (914+4*i) (by omega)⟩⟩

#print axioms pathAuxSlot
#print axioms valueAuxBelow
#print axioms occupancyBelow
end V2.ClientProof.Round
