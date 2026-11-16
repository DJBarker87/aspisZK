import AspisCanonicalDotRefine
import R1RoundPairing

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open scoped BigOperators

abbrev KPair := aspis_core.field.QM31 × aspis_core.field.QM31

def canonicalDotRun (s : canonical.Dot) : List KPair → Result canonical.Dot
  | [] => Result.ok s
  | (x,y)::xs => do
    let s' ← canonical.Dot.push s (qLimbs x) (qLimbs y)
    canonicalDotRun s' xs

noncomputable def pairingModelSum (xs : List KPair) : QM31Exact :=
  (xs.map (fun p => absQM31 p.1 * absQM31 p.2)).sum

/-- Composition starts from concrete numeric sums, and proves the semantic
invariant in the conclusion. No model-equality invariant is assumed. -/
theorem canonical_dot_run_refines (xs : List KPair)
    (hxs : ∀ p ∈ xs, CanonQM31 p.1 ∧ CanonQM31 p.2)
    (a b c d : U64) (n : Nat) (hn : n + xs.length ≤ 4096)
    (ha : a.val ≤ n*17179869184) (hb : b.val ≤ n*17179869184)
    (hc : c.val ≤ n*17179869184) (hd : d.val ≤ n*17179869184) :
    ∃ a' b' c' d' : U64,
      canonicalDotRun (dotState a b c d) xs = Result.ok (dotState a' b' c' d') ∧
      a'.val ≤ (n+xs.length)*17179869184 ∧ b'.val ≤ (n+xs.length)*17179869184 ∧
      c'.val ≤ (n+xs.length)*17179869184 ∧ d'.val ≤ (n+xs.length)*17179869184 ∧
      absRaw a' b' c' d' = absRaw a b c d + pairingModelSum xs := by
  induction xs generalizing a b c d n with
  | nil =>
    exact ⟨a,b,c,d,rfl,ha,hb,hc,hd,by simp [pairingModelSum]⟩
  | cons p xs ih =>
    obtain ⟨cx,cy⟩ := hxs p (by simp)
    obtain ⟨a1,b1,c1,d1,hs,ha1,hb1,hc1,hd1,es⟩ :=
      pairing_dot_push_refines a b c d n (by simp only [List.length_cons] at hn; omega)
        ha hb hc hd p.1 p.2 cx cy
    obtain ⟨a2,b2,c2,d2,ht,ha2,hb2,hc2,hd2,et⟩ :=
      ih (fun q hq => hxs q (by simp [hq])) a1 b1 c1 d1 (n+1)
        (by simp only [List.length_cons] at hn; omega) ha1 hb1 hc1 hd1
    refine ⟨a2,b2,c2,d2,?_,?_,?_,?_,?_,?_⟩
    · cases p
      simp only [canonicalDotRun, hs, bind_ok,ht]
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha2
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb2
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc2
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hd2
    · rw [et,es]
      simp [pairingModelSum,add_assoc]

/-- Starting at the emitted zero constructor, every canonical sequence of
at most 4096 pairs succeeds, and both observations return the canonical sum. -/
theorem canonical_dot_sequence_refines (xs : List KPair)
    (hxs : ∀ p ∈ xs, CanonQM31 p.1 ∧ CanonQM31 p.2) (hn : xs.length ≤ 4096) :
    ∃ s z, (do let s0 ← canonical.Dot.new; canonicalDotRun s0 xs) = Result.ok s ∧
      canonical.Dot.finish s = Result.ok (qLimbs z) ∧
      canonical.Dot.value s = Result.ok (qLimbs z) ∧
      CanonQM31 z ∧ absQM31 z = pairingModelSum xs := by
  obtain ⟨a,b,c,d,hs,_,_,_,_,es⟩ := canonical_dot_run_refines xs hxs
    0#u64 0#u64 0#u64 0#u64 0 (by omega) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,hz,cz,ez⟩ := pairing_dot_finish_refines a b c d
  refine ⟨dotState a b c d,z,?_,hz,?_,cz,?_⟩
  · have hzero : canonical.Dot.new = Result.ok (dotState 0#u64 0#u64 0#u64 0#u64) := by
      rfl
    simp only [hzero,bind_ok,hs]
  · rw [pairing_dot_value_eq_finish,hz]
  · rw [ez,es]
    have hz0 : absRaw 0#u64 0#u64 0#u64 0#u64 = 0 := by rfl
    rw [hz0,zero_add]

/-- The semantic dot used by the existing radix-four verifier model,
R1RoundPairing.lean:28, is exactly the sum computed above. -/
theorem pairing_model_sum_eq_dot {n : Nat} (x y : Fin n → aspis_core.field.QM31) :
    pairingModelSum (List.ofFn (fun i => (x i,y i))) =
      AspisR1.RoundPairing.dot (fun i => absQM31 (x i)) (fun i => absQM31 (y i)) := by
  simp [pairingModelSum, List.map_ofFn, List.sum_ofFn, AspisR1.RoundPairing.dot]

#print axioms canonical_dot_run_refines
#print axioms canonical_dot_sequence_refines
#print axioms pairing_model_sum_eq_dot
end AspisRefine
