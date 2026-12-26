import QuadRound
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open Perm (StateCanonical state24OfArray State24 applyInternalRounds24)
open V2.ClientProof.Interval (inc number)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def finish (i n : Nat) (s : State) := applyInternalRounds24 i n (state24OfArray s)

theorem four (s : State) (rows : States) (aux : Aux) (q : Usize) (lt : q.val < 4)
    (cs : StateCanonical s) (cr : Each rows) (ca : Each aux) :
    ∃ u r a, permute24_with_quad_trace_loop0.body s rows aux q = .ok (.cont (u,r,a,inc q)) ∧
      StateCanonical u ∧ Each r ∧ Each a ∧
      ∀ n, finish (4*q.val+4) n u = finish (4*q.val) (n+4) s := by
  let i := Usize.wrapping_mul 4#usize q
  have hi : i.val = 4*q.val := by
    have big : 64 < UScalar.size .Usize := UScalar.hSize 64#usize
    rw [show i = Usize.wrapping_mul _ _ from rfl,Usize.wrapping_mul_val_eq,
      UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have off (j : Usize) (hj : j.val < 4) : (Usize.wrapping_add i j).val = 4*q.val+j.val := by
    rw [plus (by omega),hi]
  have h1 := off 1#usize (by decide)
  have h2 := off 2#usize (by decide)
  have h3 := off 3#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h3
  obtain ⟨_,s1,rc1,t1,c1,e1⟩ := internal s i (by omega) cs
  obtain ⟨_,s2,rc2,t2,c2,e2⟩ := internal s1 (Usize.wrapping_add i 1#usize) (by omega) c1
  obtain ⟨_,s3,rc3,t3,c3,e3⟩ := internal s2 (Usize.wrapping_add i 2#usize) (by omega) c2
  obtain ⟨_,s4,rc4,t4,c4,e4⟩ := internal s3 (Usize.wrapping_add i 3#usize) (by omega) c3
  obtain ⟨_,_,_,a1,m1,v1,w1,d1,b1⟩ := storeAux aux q 0#usize s1 lt (by decide) ca c1
  obtain ⟨_,_,_,a2,m2,v2,w2,d2,b2⟩ := storeAux a1 q 1#usize s2 lt (by decide) b1 c2
  obtain ⟨_,_,_,a3,m3,v3,w3,d3,b3⟩ := storeAux a2 q 2#usize s3 lt (by decide) b2 c3
  obtain ⟨r,hr,er⟩ := storeRow rows (Usize.wrapping_add 3#usize q) s4
    (by rw [plus (by change 3+q.val ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega) cr c4
  refine ⟨s4,r,a3,?_,c4,er,b3,?_⟩
  · unfold i at rc1 rc2 rc3 rc4
    simp only [permute24_with_quad_trace_loop0.body,show q < 4#usize from lt,ite_true,
      lift,bind_ok,uncurry,rc1,rc2,rc3,rc4,t1,t2,t3,t4,m1,m2,m3,v1,v2,v3,w1,w2,w3,d1,d2,d3,hr,inc]
  intro n
  unfold finish
  rw [e4,e3,e2,e1,hi,h1,h2,h3]
  rfl

theorem quads (s : State) (rows : States) (aux : Aux)
    (cs : StateCanonical s) (cr : Each rows) (ca : Each aux) :
    ∃ z, permute24_with_quad_trace_loop0 s rows aux 0#usize = .ok z ∧
      StateCanonical z.1 ∧ Each z.2.1 ∧ Each z.2.2 ∧ finish 16 6 z.1 = finish 0 22 s := by
  let inv := fun n (p : State × States × Aux × Usize) =>
    p.2.2.2.val+n = 4 ∧ StateCanonical p.1 ∧ Each p.2.1 ∧ Each p.2.2.1 ∧
    finish (4*p.2.2.2.val) (4*n+6) p.1 = finish 0 22 s
  unfold permute24_with_quad_trace_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 4 _ ⟨rfl,cs,cr,ca,rfl⟩
  · rintro n ⟨t,r,a,q⟩ ⟨e,ct,h,g,eq⟩
    dsimp only at e eq
    have lt : q.val < 4 := by omega
    obtain ⟨u,r',a',run,cu,h',g',endEq⟩ := four t r a q lt ct h g
    have next := number q 4#usize lt
    refine ⟨(u,r',a',inc q),run,by dsimp only; omega,cu,h',g',?_⟩
    dsimp only
    rw [next,Nat.mul_succ,endEq,show 4*n+6+4 = 4*(n+1)+6 by omega,eq]
  rintro ⟨t,r,a,q⟩ ⟨e,ct,h,g,eq⟩
  dsimp only at e eq
  have stop : ¬q < 4#usize := Nat.not_lt.mpr (by change 4 ≤ q.val; omega)
  rw [show q.val = 4 by omega] at eq
  exact ⟨(t,r,a),by simp only [permute24_with_quad_trace_loop0.body,stop,ite_false],ct,h,g,eq⟩

theorem doubles (s : State) (rows : States) (cs : StateCanonical s) (cr : Each rows) :
    ∃ z, permute24_with_quad_trace_loop1 s rows 0#usize = .ok z ∧
      StateCanonical z.1 ∧ Each z.2 ∧ state24OfArray z.1 = finish 16 6 s := by
  let inv := fun n (p : State × States × Usize) =>
    p.2.2.val+n = 3 ∧ StateCanonical p.1 ∧ Each p.2.1 ∧
    finish (16+2*p.2.2.val) (2*n) p.1 = finish 16 6 s
  unfold permute24_with_quad_trace_loop1
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 3 _ ⟨rfl,cs,cr,rfl⟩
  · rintro n ⟨t,r,q⟩ ⟨e,ct,h,eq⟩
    dsimp only at e eq
    have lt : q.val < 3 := by omega
    let i := Usize.wrapping_add 16#usize (Usize.wrapping_mul 2#usize q)
    have hi : i.val = 16+2*q.val := by
      have big : 64 < UScalar.size .Usize := UScalar.hSize 64#usize
      unfold i
      rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
        UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (show 2*q.val < UScalar.size .Usize by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hj : (Usize.wrapping_add i 1#usize).val = 16+2*q.val+1 := by
      rw [plus (by change i.val+1 ≤ 1024; omega),hi]; rfl
    obtain ⟨_,s1,rc1,t1,c1,e1⟩ := internal t i (by omega) ct
    obtain ⟨_,s2,rc2,t2,c2,e2⟩ := internal s1 (Usize.wrapping_add i 1#usize) (by omega) c1
    obtain ⟨r',hr,er⟩ := storeRow r (Usize.wrapping_add 7#usize q) s2
      (by rw [plus (by change 7+q.val ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega) h c2
    have next := number q 3#usize lt
    refine ⟨(s2,r',inc q),?_,by dsimp only; omega,c2,er,?_⟩
    · unfold i at rc1 rc2
      simp only [permute24_with_quad_trace_loop1.body,show q < 3#usize from lt,ite_true,
        lift,bind_ok,rc1,rc2,t1,t2,hr,inc]
    dsimp only
    rw [next,← eq,show 2*(n+1) = 2*n+2 by omega,show 16+2*(q.val+1) = 16+2*q.val+2 by omega]
    unfold finish
    rw [e2,e1,hi,hj]
    rfl
  rintro ⟨t,r,q⟩ ⟨e,ct,h,eq⟩
  dsimp only at e eq
  have stop : ¬q < 3#usize := Nat.not_lt.mpr (by change 3 ≤ q.val; omega)
  exact ⟨(t,r),by simp only [permute24_with_quad_trace_loop1.body,stop,ite_false],ct,h,eq⟩

#print axioms quads
#print axioms doubles
end V2.ClientProof.Matrix
