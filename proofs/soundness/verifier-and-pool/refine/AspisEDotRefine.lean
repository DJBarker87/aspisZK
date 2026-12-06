import AspisEDotBoundaryRefine
import AspisKDotRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open scoped BigOperators

abbrev EPair := aspis_core.field.wide_exact.WideExact × aspis_core.field.QM31

def rawChannelBound (a b c d : U64) (n : Nat) : Prop :=
  a.val ≤ n*17179869184 ∧ b.val ≤ n*17179869184 ∧
  c.val ≤ n*17179869184 ∧ d.val ≤ n*17179869184

def eDotRun (s : EbyKDot) : List EPair → Result EbyKDot
  | [] => Result.ok s
  | (x,y)::xs => do
    let (r,s') ← EbyKDot.push s x y
    match r with
    | core.result.Result.Err _ => Result.fail .panic
    | core.result.Result.Ok _ => eDotRun s' xs

noncomputable def ePairingModelSum (xs : List EPair) : AspisWideTower.WideExact :=
  (xs.map (fun p => absE p.1 * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 p.2))).sum

/-- Both channels and the term counter are proved together for the checked E×K path. -/
theorem pairing_edot_run_refines (xs : List EPair)
    (hxs : ∀ p ∈ xs, CanonE p.1 ∧ CanonQM31 p.2)
    (a b c d e f g h : U64) (n : Usize) (hn : n.val+xs.length ≤ 4096)
    (hab : rawChannelBound a b c d n.val) (hef : rawChannelBound e f g h n.val) :
    ∃ a' b' c' d' e' f' g' h' : U64, ∃ m : Usize,
      eDotRun ⟨dotState a b c d,dotState e f g h,n⟩ xs =
        Result.ok ⟨dotState a' b' c' d',dotState e' f' g' h',m⟩ ∧
      m.val = n.val+xs.length ∧
      rawChannelBound a' b' c' d' m.val ∧ rawChannelBound e' f' g' h' m.val ∧
      (⟨absRaw a' b' c' d',absRaw e' f' g' h'⟩ : AspisWideTower.WideExact) =
        ⟨absRaw a b c d,absRaw e f g h⟩ + ePairingModelSum xs := by
  induction xs generalizing a b c d e f g h n with
  | nil => exact ⟨a,b,c,d,e,f,g,h,n,rfl,rfl,hab,hef,by simp [ePairingModelSum]⟩
  | cons p xs ih =>
    have hn0 : n.val < 4096 := by simp only [List.length_cons] at hn; omega
    obtain ⟨cx,cy⟩ := hxs p (by simp)
    obtain ⟨a1,b1,c1,d1,hs,ha1,hb1,hc1,hd1,es⟩ :=
      pairing_dot_push_refines a b c d n.val hn0 hab.1 hab.2.1 hab.2.2.1 hab.2.2.2 p.1.c0 p.2 cx.1 cy
    obtain ⟨e1,f1,g1,h1,hu,he1,hf1,hg1,hh1,eu⟩ :=
      pairing_dot_push_refines e f g h n.val hn0 hef.1 hef.2.1 hef.2.2.1 hef.2.2.2 p.1.c1 p.2 cx.2 cy
    have hm := pairing_count_increment n hn0
    have hba : rawChannelBound a1 b1 c1 d1 (Usize.wrapping_add n 1#usize).val := by
      rw [hm]; exact ⟨ha1,hb1,hc1,hd1⟩
    have hbe : rawChannelBound e1 f1 g1 h1 (Usize.wrapping_add n 1#usize).val := by
      rw [hm]; exact ⟨he1,hf1,hg1,hh1⟩
    obtain ⟨a2,b2,c2,d2,e2,f2,g2,h2,m,ht,em,hab2,hef2,et⟩ :=
      ih (fun q hq => hxs q (by simp [hq])) a1 b1 c1 d1 e1 f1 g1 h1
        (Usize.wrapping_add n 1#usize) (by rw [hm]; simp only [List.length_cons] at hn; omega) hba hbe
    refine ⟨a2,b2,c2,d2,e2,f2,g2,h2,m,?_,?_,hab2,hef2,?_⟩
    · cases p
      simp [eDotRun,pairing_edot_push_eq _ _ _ hn0 _ _ cy, hs,hu,ht]
    · rw [em,hm]; simp [Nat.add_assoc,Nat.add_comm]
    · have estep : (⟨absRaw a1 b1 c1 d1,absRaw e1 f1 g1 h1⟩ : AspisWideTower.WideExact) =
          ⟨absRaw a b c d,absRaw e f g h⟩ +
            absE p.1 * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 p.2) := by
        rw [es,eu]
        ext <;> simp [absE]
      rw [et,estep]
      simp [ePairingModelSum,add_assoc]

/-- Canonical inputs and the public capacity guard suffice for successful
checked pushes and both observations of the wide-field model sum. -/
theorem pairing_edot_sequence_refines (xs : List EPair)
    (hxs : ∀ p ∈ xs, CanonE p.1 ∧ CanonQM31 p.2) (hn : xs.length ≤ 4096) :
    ∃ s z, (do let s0 ← EbyKDot.new; eDotRun s0 xs) = Result.ok s ∧
      EbyKDot.finish s = Result.ok z ∧ EbyKDot.value s = Result.ok z ∧
      CanonE z ∧ absE z = ePairingModelSum xs := by
  obtain ⟨a,b,c,d,e,f,g,h,m,hs,_,_,_,es⟩ := pairing_edot_run_refines xs hxs
    0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#usize
    (by simpa using hn) (by simp [rawChannelBound]) (by simp [rawChannelBound])
  obtain ⟨z,hz,cz,ez⟩ := pairing_edot_finish_refines a b c d e f g h m
  refine ⟨⟨dotState a b c d,dotState e f g h,m⟩,z,?_,hz,?_,cz,?_⟩
  · have hzero : EbyKDot.new = Result.ok
        (⟨dotState 0#u64 0#u64 0#u64 0#u64,dotState 0#u64 0#u64 0#u64 0#u64,0#usize⟩ : EbyKDot) := by
      simp only [EbyKDot.new,canonical.Dot.new,bind_ok]
      rfl
    simp only [hzero,bind_ok,hs]
  · rw [pairing_edot_value_eq_finish,hz]
  · rw [ez,es]
    have hz0 : (⟨absRaw 0#u64 0#u64 0#u64 0#u64,
        absRaw 0#u64 0#u64 0#u64 0#u64⟩ : AspisWideTower.WideExact) = 0 := by rfl
    rw [hz0,zero_add]

/-- The wide sequence uses the existing semantic dot with the base scalar
embedded by the model's algebra map into the wide field. -/
theorem e_pairing_model_sum_eq_dot {n : Nat}
    (x : Fin n → aspis_core.field.wide_exact.WideExact) (y : Fin n → aspis_core.field.QM31) :
    ePairingModelSum (List.ofFn (fun i => (x i,y i))) =
      AspisR1.RoundPairing.dot (fun i => absE (x i))
        (fun i => algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (y i))) := by
  simp [ePairingModelSum,List.map_ofFn,List.sum_ofFn,AspisR1.RoundPairing.dot]

#print axioms pairing_edot_run_refines
#print axioms pairing_edot_sequence_refines
#print axioms e_pairing_model_sum_eq_dot
end AspisRefine
