import AspisPairingChecksRefine
import AspisDotSequenceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

/-- S1 :5649/:5747: the guard implies exact increment on any platform
wide enough to represent the source constant 4096. No PlatformWord64 needed. -/
theorem pairing_count_increment (n : Usize) (hn : n.val < 4096) :
    (Usize.wrapping_add n 1#usize).val = n.val+1 := by
  have ht := (4096#usize).hBounds
  have hb : n.val+1 < 2^UScalarTy.Usize.numBits := by
    change 4096 < 2^UScalarTy.Usize.numBits at ht
    omega
  rw [Usize.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt hb

/-- The public checked wrapper delegates exactly one private push below capacity. -/
theorem pairing_kdot_push_eq (s : canonical.Dot) (n : Usize)
    (hn : n.val < 4096) (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    KbyKDot.push ⟨s,n⟩ x y = (do
      let d ← canonical.Dot.push s (qLimbs x) (qLimbs y)
      Result.ok (core.result.Result.Ok (), (⟨d,Usize.wrapping_add n 1#usize⟩ : KbyKDot))) := by
  simp [KbyKDot.push,MAX_TERMS,UScalar.le_equiv,Nat.not_le.mpr hn,
    pairing_checked_q, hx,hy, core.result.Result.Insts.CoreOpsTry.branch,
    bind_lift]

def kDotRun (s : KbyKDot) : List KPair → Result KbyKDot
  | [] => Result.ok s
  | (x,y)::xs => do
    let (r,s') ← KbyKDot.push s x y
    match r with
    | core.result.Result.Err _ => Result.fail .panic
    | core.result.Result.Ok _ => kDotRun s' xs

/-- Bounded public sequence: the count and all four lazy sums are proved,
including every checked push's Ok branch. -/
theorem pairing_kdot_run_refines (xs : List KPair)
    (hxs : ∀ p ∈ xs, CanonQM31 p.1 ∧ CanonQM31 p.2)
    (a b c d : U64) (n : Usize) (hn : n.val+xs.length ≤ 4096)
    (ha : a.val ≤ n.val*17179869184) (hb : b.val ≤ n.val*17179869184)
    (hc : c.val ≤ n.val*17179869184) (hd : d.val ≤ n.val*17179869184) :
    ∃ a' b' c' d' : U64, ∃ m : Usize,
      kDotRun ⟨dotState a b c d,n⟩ xs = Result.ok ⟨dotState a' b' c' d',m⟩ ∧
      m.val = n.val+xs.length ∧
      a'.val ≤ m.val*17179869184 ∧ b'.val ≤ m.val*17179869184 ∧
      c'.val ≤ m.val*17179869184 ∧ d'.val ≤ m.val*17179869184 ∧
      absRaw a' b' c' d' = absRaw a b c d + pairingModelSum xs := by
  induction xs generalizing a b c d n with
  | nil => exact ⟨a,b,c,d,n,rfl,rfl,ha,hb,hc,hd,by simp [pairingModelSum]⟩
  | cons p xs ih =>
    have hn0 : n.val < 4096 := by simp only [List.length_cons] at hn; omega
    obtain ⟨cx,cy⟩ := hxs p (by simp)
    obtain ⟨a1,b1,c1,d1,hs,ha1,hb1,hc1,hd1,es⟩ :=
      pairing_dot_push_refines a b c d n.val hn0 ha hb hc hd p.1 p.2 cx cy
    have hm := pairing_count_increment n hn0
    obtain ⟨a2,b2,c2,d2,m,ht,em,ha2,hb2,hc2,hd2,et⟩ :=
      ih (fun q hq => hxs q (by simp [hq])) a1 b1 c1 d1
        (Usize.wrapping_add n 1#usize) (by rw [hm]; simp only [List.length_cons] at hn; omega)
        (by rwa [hm]) (by rwa [hm]) (by rwa [hm]) (by rwa [hm])
    refine ⟨a2,b2,c2,d2,m,?_,?_,ha2,hb2,hc2,hd2,?_⟩
    · cases p
      simp [kDotRun,pairing_kdot_push_eq _ _ hn0 _ _ cx cy, hs,ht]
    · rw [em,hm]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · rw [et,es]; simp [pairingModelSum,add_assoc]

theorem pairing_kdot_value_eq_finish (s : KbyKDot) :
    KbyKDot.value s = KbyKDot.finish s := by
  simp only [KbyKDot.value,KbyKDot.finish,pairing_dot_value_eq_finish]

/-- Complete checked K×K sequence observation in model QM31. -/
theorem pairing_kdot_sequence_refines (xs : List KPair)
    (hxs : ∀ p ∈ xs, CanonQM31 p.1 ∧ CanonQM31 p.2) (hn : xs.length ≤ 4096) :
    ∃ s z, (do let s0 ← KbyKDot.new; kDotRun s0 xs) = Result.ok s ∧
      KbyKDot.finish s = Result.ok z ∧ KbyKDot.value s = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = pairingModelSum xs := by
  obtain ⟨a,b,c,d,m,hs,_,_,_,_,_,es⟩ := pairing_kdot_run_refines xs hxs
    0#u64 0#u64 0#u64 0#u64 0#usize (by simpa using hn)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,hz,cz,ez⟩ := pairing_dot_finish_refines a b c d
  have hf : KbyKDot.finish ⟨dotState a b c d,m⟩ = Result.ok z := by
    simp only [KbyKDot.finish,hz,bind_ok,pairing_qm31_of]
  refine ⟨⟨dotState a b c d,m⟩,z,?_,hf,?_,cz,?_⟩
  · have hzero : KbyKDot.new = Result.ok (⟨dotState 0#u64 0#u64 0#u64 0#u64,0#usize⟩ : KbyKDot) := by
      simp only [KbyKDot.new,canonical.Dot.new,bind_ok]
      rfl
    simp only [hzero,bind_ok,hs]
  · rw [pairing_kdot_value_eq_finish,hf]
  · rw [ez,es]
    have hz0 : absRaw 0#u64 0#u64 0#u64 0#u64 = 0 := by rfl
    rw [hz0,zero_add]

#print axioms pairing_count_increment
#print axioms pairing_kdot_push_eq
#print axioms pairing_kdot_run_refines
#print axioms pairing_kdot_value_eq_finish
#print axioms pairing_kdot_sequence_refines
end AspisRefine
