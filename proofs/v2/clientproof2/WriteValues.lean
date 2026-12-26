import WritePath
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Perm (StateCanonical)
open V2.ClientProof.Interval (inc number more ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem lowBit (x : U32) : (x &&& 1#u32).val < P24 := by simp [P24]; omega

theorem difference {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    (x.wrapping_sub y).val = x.val - y.val := by
  have sz := x.hSize
  rw [UScalar.wrapping_sub_val_eq,show x.val + (UScalar.size ty - y.val) =
    (x.val - y.val) + UScalar.size ty by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem valueBits (t : CTrace) (x : U32) (b : Usize) (ht : Good t) (hb : b.val < 1023) :
    ∃ u, write_value_aux_24_loop0_loop0 ⟨0#usize,30#usize⟩ t x b = .ok u ∧ Good u := by
  unfold write_value_aux_24_loop0_loop0
  refine rangeSpec _ Good _ t ht ?_ ?_
  · intro i hi v hv
    obtain ⟨r,hr,er⟩ := fromSpec (UScalar.rem_spec i (y := 10#usize) (by decide))
    rw [UScalar.ofNatCore_val_eq] at er
    let row := if i < 10#usize then b else if i < 20#usize then
      Usize.wrapping_add b 1#usize else b ^^^ 12#usize
    have room : row.val < 1024 := by
      unfold row
      split
      · omega
      split
      · rw [plus (by change b.val+1 ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega
      simp
      exact Nat.xor_lt_two_pow (n := 10) (by change b.val < 1024; omega) (by decide)
    obtain ⟨_,_,p,q,g,_⟩ := put v.state r row _ hv.1 (by change r.val < 24; omega)
      room (lowBit (U32.wrapping_shr x (UScalar.cast .U32 i)))
    simp only [write_value_aux_24_loop0_loop0.body,more _ _ hi,uncurry,bind_ok,lift]
    by_cases l : i < 10#usize
    · simp only [row,l,ite_true] at p q g
      simp only [l,ite_true,bind_ok,uncurry,hr,p,q]
      exact ⟨_,rfl,g,hv.2⟩
    by_cases m : i < 20#usize <;>
      simp only [row,l,m,ite_true,ite_false] at p q g <;>
      simp only [l,m,ite_true,ite_false,bind_ok,uncurry,hr,p,q] <;>
      exact ⟨_,rfl,g,hv.2⟩
  intro v
  simp only [write_value_aux_24_loop0_loop0.body,ended,uncurry,bind_ok]

abbrev Values := Array U32 3#usize

theorem valueBase : VALUE_AUX_ROW_START_24 = .ok 1008#usize := by
  obtain ⟨x,hx,n⟩ := fromSpec (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by scalar_tac))
  rw [VALUE_AUX_ROW_START_24,hx]
  exact congrArg Result.ok (UScalar.val_eq_imp x _ (by rw [n]; rfl))

theorem values (t : CTrace) (xs : Values) (ht : Good t) (h : Clean xs.val) :
    ∃ u, write_value_aux_24_loop0 ⟨0#usize,3#usize⟩ t xs = .ok u ∧ Good u := by
  unfold write_value_aux_24_loop0
  refine rangeSpec _ Good _ t ht ?_ ?_
  · intro i hi v hv
    obtain ⟨x,hx,m⟩ := pick xs i hi
    change i.val < 3 at hi
    let b := Usize.wrapping_add 1008#usize (Usize.wrapping_mul 2#usize i)
    have hb : b.val < 1023 := by
      have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
      have e : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
        rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
      unfold b
      rw [plus (by rw [e,UScalar.ofNatCore_val_eq]; omega),e,UScalar.ofNatCore_val_eq]; omega
    obtain ⟨u,hu,gu⟩ := valueBits v x b hv hb
    obtain ⟨_,_,p,q,g,_⟩ := put u.state 10#usize b _ gu.1 (by decide) (by omega) (h x m)
    unfold b at hu q
    simp only [write_value_aux_24_loop0.body,more i 3#usize hi,uncurry,bind_ok,lift,hx,valueBase,hu,p,q]
    exact ⟨_,rfl,g,gu.2⟩
  intro v
  simp only [write_value_aux_24_loop0.body,ended,uncurry,bind_ok]

theorem differenceBits (a : Table 24#usize) (x : U32) (b c : Usize) (g : Fits a)
    (hb : b.val < 1024) (hc : c.val < 1024) :
    ∃ u, write_value_aux_24_loop1 ⟨0#usize,30#usize⟩ a x b c = .ok u ∧ Fits u := by
  unfold write_value_aux_24_loop1
  refine rangeSpec _ Fits _ a g ?_ ?_
  · intro i hi v hv
    have bit := lowBit (U32.wrapping_shr x (UScalar.cast .U32 i))
    simp only [write_value_aux_24_loop1.body,more _ _ hi,uncurry,bind_ok,lift]
    change i.val < 30 at hi
    by_cases l : i < 16#usize
    · rw [ite_eq_left l]
      change i.val < 16 at l
      obtain ⟨_,_,p,q,g',_⟩ := put v (Usize.wrapping_add 3#usize i) b _ hv
        (by rw [plus (by change 3+i.val ≤ 1024; omega)]; change 3+i.val < 24; omega) hb bit
      simp only [bind_ok,uncurry,p,q]
      exact ⟨_,rfl,g'⟩
    rw [ite_eq_right l]
    change ¬i.val < 16 at l
    have eq : (Usize.wrapping_sub i 16#usize).val = i.val - 16 :=
      difference i 16#usize (Nat.le_of_not_gt l)
    obtain ⟨_,_,p,q,g',_⟩ := put v (Usize.wrapping_add 2#usize (Usize.wrapping_sub i 16#usize)) c _ hv
      (by rw [plus (by rw [eq,UScalar.ofNatCore_val_eq]; omega),eq]; change 2+(i.val-16) < 24; omega)
      hc bit
    simp only [bind_ok,uncurry,p,q]
    exact ⟨_,rfl,g'⟩
  intro v
  simp only [write_value_aux_24_loop1.body,ended,uncurry,bind_ok]

theorem valueAux (t : CTrace) (xs : Values) (ht : Good t) (h : Clean xs.val)
    (ordered : ∀ x y, Array.index_usize xs 0#usize = .ok x →
      Array.index_usize xs 1#usize = .ok y → y.val ≤ x.val) :
    ∃ u, write_value_aux_24 t xs = .ok u ∧ Good u := by
  obtain ⟨u,hu,gu⟩ := values t xs ht h
  obtain ⟨x,hx,mx⟩ := pick xs 0#usize (by decide)
  obtain ⟨y,hy,my⟩ := pick xs 1#usize (by decide)
  obtain ⟨z,hz,mz⟩ := pick xs 2#usize (by decide)
  have d : (U32.wrapping_sub x y).val < P24 := by
    have n := h x mx
    rw [U32.wrapping_sub,difference x y (ordered x y hx hy)]
    omega
  have b : (Usize.wrapping_add 1008#usize 6#usize).val < 1024 := by
    rw [plus (by decide)]; decide
  have c : (Usize.wrapping_add 1008#usize 7#usize).val < 1024 := by
    rw [plus (by decide)]; decide
  obtain ⟨_,_,p0,q0,g0,_⟩ := put u.state 0#usize _ _ gu.1 (by decide) b (h x mx)
  obtain ⟨_,_,p1,q1,g1,_⟩ := put _ 1#usize _ _ g0 (by decide) b (h y my)
  obtain ⟨_,_,p2,q2,g2,_⟩ := put _ 2#usize _ _ g1 (by decide) b d
  obtain ⟨_,_,p3,q3,g3,_⟩ := put _ 0#usize _ _ g2 (by decide) c d
  obtain ⟨_,_,p4,q4,g4,_⟩ := put _ 1#usize _ _ g3 (by decide) c (h z mz)
  obtain ⟨v,hv,gv⟩ := differenceBits _ (U32.wrapping_sub x y) _ _ g4 b c
  simp only [write_value_aux_24,hu,hx,hy,hz,lift,bind_ok,valueBase,uncurry,
    p0,q0,p1,q1,p2,q2,p3,q3,p4,q4,hv]
  exact ⟨_,rfl,gv,gu.2⟩

#print axioms valueAux
end V2.ClientProof.Matrix
