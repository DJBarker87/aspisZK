import WriteRows
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Perm (StateCanonical)
open V2.ClientProof.Interval (inc number more ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
theorem fromSpec {α : Type} {x : Result α} {P : α → Prop} (h : WP.spec x P) :
    ∃ v, x = .ok v ∧ P v := by
  cases x with
  | div => simp at h
  | vis => simp at h
  | ret v => exact ⟨v,rfl,(WP.spec_ok _).mp h⟩

abbrev Range := core.ops.range.Range Usize

theorem rangeSpec {S : Type} (top : Usize) (good : S → Prop)
    (body : Range × S → Result (ControlFlow (Range × S) S)) (s : S) (hs : good s)
    (step : ∀ i : Usize, i.val < top.val → ∀ v, good v →
      ∃ u, body (⟨i,top⟩,v) = .ok (.cont (⟨inc i,top⟩,u)) ∧ good u)
    (last : ∀ v, body (⟨top,top⟩,v) = .ok (.done v)) :
    ∃ v, loop body (⟨0#usize,top⟩,s) = .ok v ∧ good v := by
  let inv := fun n (x : Range × S) =>
    x.1.«end» = top ∧ x.1.start.val+n = top.val ∧ good x.2
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ top.val _ ⟨rfl,Nat.zero_add _,hs⟩
  · rintro n ⟨⟨i,b⟩,v⟩ ⟨e,h,g⟩
    dsimp only at e h g
    subst b
    have lt : i.val < top.val := by omega
    obtain ⟨u,k,f⟩ := step i lt v g
    exact ⟨_,k,rfl,by dsimp only; rw [number i top lt]; omega,f⟩
  rintro ⟨⟨i,b⟩,v⟩ ⟨e,h,g⟩
  dsimp only at e h g
  subst b
  have j : i = top := UScalar.eq_of_val_eq (by omega)
  subst i
  exact ⟨v,last v,g⟩

theorem localRow (r : Usize) (lt : r.val < 4) :
    ∃ x, Array.index_usize path_base_row_24.LOCALS r = .ok x ∧ x.val = 1+4*r.val := by
  interval_cases e : r.val <;>
    simp [Array.index_usize,path_base_row_24.LOCALS,Array.make,Array.from_val,e]

theorem pathRow (i : Usize) (hi : i.val < 24) :
    ∃ row, path_base_row_24 i = .ok row ∧ row.val = 913 + 4*i.val := by
  obtain ⟨q,hq,eq⟩ := UScalar.div_spec i (y := 4#usize) (by decide)
  obtain ⟨r,hr,er⟩ := fromSpec (UScalar.rem_spec i (y := 4#usize) (by decide))
  obtain ⟨x,hx,ex⟩ := fromSpec (UScalar.mul_spec (x := 57#usize) (y := 16#usize) (by scalar_tac))
  simp only [UScalar.ofNatCore_val_eq] at eq er ex
  obtain ⟨y,hy,ey⟩ := localRow r (by omega)
  simp only [path_base_row_24,PATH_AUX_ROW_START_24,hq,hr,hx,hy,lift,bind_ok]
  have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
  have mul : (Usize.wrapping_mul q 16#usize).val = q.val*16 := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have add := plus (a := x) (b := Usize.wrapping_mul q 16#usize) (by omega)
  refine ⟨_,rfl,?_⟩
  rw [plus (by omega),add,mul]
  omega

theorem pathLanes (a : Table 24#usize) (x y z : Words) (b : Usize)
    (g : Fits a) (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val) (hb : b.val < 1023) :
    ∃ u, write_path_aux_24_loop ⟨0#usize,10#usize⟩ a x y z b = .ok u ∧ Fits u := by
  unfold write_path_aux_24_loop
  refine rangeSpec _ Fits _ a g ?_ ?_
  · intro i hi v hv
    change i.val < 10 at hi
    obtain ⟨r,hr,cr⟩ := pick x i hi
    obtain ⟨s,hs,cs⟩ := pick y i hi
    obtain ⟨t,ht,ct⟩ := pick z i hi
    have row : (Usize.wrapping_add b 1#usize).val < 1024 := by
      rw [plus (by change b.val + 1 ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega
    obtain ⟨_,_,p,q,g1,_⟩ := put v (Usize.wrapping_add 1#usize i) b r hv
      (by rw [plus (by change 1+i.val ≤ 1024; omega)]; change 1+i.val < 24; omega)
      (by omega) (hx _ cr)
    obtain ⟨_,_,p',q',g2,_⟩ := put _ i _ s g1 (by change i.val < 24; omega) row (hy _ cs)
    obtain ⟨_,_,p'',q'',g3,_⟩ := put _ (Usize.wrapping_add 10#usize i) _ t g2
      (by rw [plus (by change 10+i.val ≤ 1024; omega)]; change 10+i.val < 24; omega) row (hz _ ct)
    refine ⟨_,?_,g3⟩
    simp only [write_path_aux_24_loop.body,more i 10#usize hi,uncurry,bind_ok,lift,hr,hs,ht,
      p,q,p',q',p'',q'']
  intro v
  simp only [write_path_aux_24_loop.body,ended,uncurry,bind_ok]

theorem pathAux (t : CTrace) (i : Usize) (bit : U32) (x y z : Words)
    (g : Good t) (hi : i.val < 24) (hb : bit.val < P24)
    (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val) :
    ∃ u, write_path_aux_24 t i bit x y z = .ok u ∧ Good u := by
  obtain ⟨b,eb,n⟩ := pathRow i hi
  obtain ⟨_,_,p,q,h,_⟩ := put t.state 0#usize b bit g.1 (by decide) (by omega) hb
  obtain ⟨a,ea,f⟩ := pathLanes _ x y z b h hx hy hz (by omega)
  simp only [write_path_aux_24,eb,bind_ok,p,q,uncurry,ea]
  exact ⟨_,rfl,f,g.2⟩

#print axioms pathAux
end V2.ClientProof.Matrix
