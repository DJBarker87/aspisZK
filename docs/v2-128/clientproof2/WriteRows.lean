import ClientMatrix
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Perm (StateCanonical)
open V2.ClientProof.Interval (inc number)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev States := Array State 12#usize
abbrev Aux := Array (Array U32 3#usize) 4#usize
abbrev Rate := Array U32 14#usize

theorem plus {a b : Usize} (h : a.val + b.val ≤ 1024) :
    (Usize.wrapping_add a b).val = a.val+b.val := by
  have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]

theorem row (base : Usize) (rows : States) (r : Usize) (t : CTrace)
    (room : base.val + 13 ≤ 1024) (ok : ∀ a ∈ rows.val, Clean a.val)
    (hr : r.val < 12) (ht : Good t) :
    ∃ u, write_permutation_24_loop1_loop0 t base rows r 0#usize = .ok u ∧ Good u := by
  let inv := fun n (p : CTrace × Usize) => Good p.1 ∧ p.2.val+n = 24
  obtain ⟨a,ha,am⟩ := pick rows r hr
  unfold write_permutation_24_loop1_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 24 _ ⟨ht,rfl⟩
  · rintro n ⟨s,i⟩ ⟨hs,e⟩
    dsimp only at e hs
    have hi : i.val < 24 := by omega
    obtain ⟨x,hx,xm⟩ := pick a i hi
    obtain ⟨v,_,hv,mv,h,_⟩ := put s.state i (Usize.wrapping_add base r) x hs.1 hi
      (by rw [plus (by omega)]; omega) (ok a am x xm)
    have next := number i 24#usize hi
    refine ⟨({s with state := s.state.set i (v.set (Usize.wrapping_add base r) x)},inc i),?_,⟨h,hs.2⟩,?_⟩
    · simp only [write_permutation_24_loop1_loop0.body,show i < 24#usize from hi,
        ite_true,ha,hx,hv,mv,uncurry,bind_ok,lift,inc]
    dsimp only; omega
  rintro ⟨s,i⟩ ⟨hs,e⟩
  dsimp only at e
  have stop : ¬i < 24#usize := Nat.not_lt.mpr (by change 24 ≤ i.val; omega)
  exact ⟨s,by simp only [write_permutation_24_loop1_loop0.body,stop,ite_false],hs⟩

theorem allRows (base : Usize) (rows : States) (t : CTrace)
    (room : base.val + 13 ≤ 1024) (ok : ∀ a ∈ rows.val, Clean a.val)
    (ht : Good t) :
    ∃ u, write_permutation_24_loop1 t base rows 0#usize = .ok u ∧ Good u := by
  let inv := fun n (p : CTrace × Usize) => Good p.1 ∧ p.2.val+n = 12
  unfold write_permutation_24_loop1
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 12 _ ⟨ht,rfl⟩
  · rintro n ⟨s,i⟩ ⟨hs,e⟩
    dsimp only at e hs
    have hi : i.val < 12 := by omega
    obtain ⟨u,hu,h⟩ := row base rows i s room ok hi hs
    have next := number i 12#usize hi
    refine ⟨(u,inc i),?_,h,?_⟩
    · simp only [write_permutation_24_loop1.body,show i < 12#usize from hi,
        ite_true,hu,bind_ok,lift,inc]
    dsimp only; omega
  rintro ⟨s,i⟩ ⟨hs,e⟩
  dsimp only at e
  have stop : ¬i < 12#usize := Nat.not_lt.mpr (by change 12 ≤ i.val; omega)
  exact ⟨s,by simp only [write_permutation_24_loop1.body,stop,ite_false],hs⟩

theorem auxRows (base : Usize) (rows : Aux) (t : CTrace)
    (room : base.val + 13 ≤ 1024) (ok : ∀ a ∈ rows.val, Clean a.val)
    (ht : Good t) :
    ∃ u, write_permutation_24_loop2 t base rows 0#usize = .ok u ∧ Good u := by
  let inv := fun n (p : CTrace × Usize) => Good p.1 ∧ p.2.val+n = 4
  unfold write_permutation_24_loop2
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 4 _ ⟨ht,rfl⟩
  · rintro n ⟨s,q⟩ ⟨hs,e⟩
    dsimp only at e hs
    have hi : q.val < 4 := by omega
    obtain ⟨a,ha,am⟩ := pick rows q hi
    let j := Usize.wrapping_add (Usize.wrapping_add base 2#usize) q
    have lt : j.val < 1024 := by
      have eq : (Usize.wrapping_add base 2#usize).val = base.val+2 :=
        plus (by change base.val+2 ≤ 1024; omega)
      rw [show j = Usize.wrapping_add _ _ from rfl,plus (by omega)]; omega
    obtain ⟨x,hx,xm⟩ := pick a 0#usize (by decide)
    obtain ⟨y,hy,ym⟩ := pick a 1#usize (by decide)
    obtain ⟨z,hz,zm⟩ := pick a 2#usize (by decide)
    obtain ⟨v,_,hv,mv,h,_⟩ := put s.aux 0#usize j x hs.2 (by decide) lt (ok a am x xm)
    obtain ⟨w,_,hw,mw,h',_⟩ := put _ 1#usize j y h (by decide) lt (ok a am y ym)
    obtain ⟨u,_,hu,mu,h'',_⟩ := put _ 2#usize j z h' (by decide) lt (ok a am z zm)
    have next := number q 4#usize hi
    refine ⟨({s with aux := ((s.aux.set 0#usize (v.set j x)).set 1#usize (w.set j y)).set 2#usize (u.set j z)},inc q),?_,⟨hs.1,h''⟩,?_⟩
    · unfold j at mv hw mw hu mu
      simp only [write_permutation_24_loop2.body,show q < 4#usize from hi,
        ite_true,ha,hx,hy,hz,hv,mv,hw,mw,hu,mu,j,uncurry,bind_ok,lift,inc]
    dsimp only; omega
  rintro ⟨s,i⟩ ⟨hs,e⟩
  dsimp only at e
  have stop : ¬i < 4#usize := Nat.not_lt.mpr (by change 4 ≤ i.val; omega)
  exact ⟨s,by simp only [write_permutation_24_loop2.body,stop,ite_false],hs⟩

#print axioms allRows
#print axioms auxRows
end V2.ClientProof.Matrix
