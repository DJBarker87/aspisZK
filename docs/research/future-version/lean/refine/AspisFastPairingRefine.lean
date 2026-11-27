import AspisAccumulatorErrors
import AspisEDotRefine
import AspisFastMulBoundFinding

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

/-- Decode the four emitted limbs, preserving their order and values. -/
def pairingQField (q : canonical.Q) : aspis_core.field.QM31 :=
  ⟨⟨q.val[0]!,q.val[1]!⟩,⟨q.val[2]!,q.val[3]!⟩⟩

/-- The field-coordinate presentation covers every emitted Q, with no
canonicality or hidden semantic-equality hypothesis. -/
theorem pairing_qfield_limbs (q : canonical.Q) : qLimbs (pairingQField q) = q := by
  have hh : q.val.length = 4 := q.property
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp hh
  have hq : q = Array.make 4#usize [a,b,c,d] := by
    apply Aeneas.Std.Array.ext
    simpa using he
  rw [hq]
  simp [pairingQField,qLimbs]

/-- Refinement on the exact emitted Q domain: the raw output is deliberately
not canonical; each of its residues is the model product coordinate. -/
theorem pairing_raw_canonical_q (x y : canonical.Q)
    (hx : CanonQM31 (pairingQField x)) (hy : CanonQM31 (pairingQField y)) :
    ∃ a b c d : U64, canonical.Q.raw x y = Result.ok (Array.make 4#usize [a,b,c,d]) ∧
      absRaw a b c d = absQM31 (pairingQField x) * absQM31 (pairingQField y) := by
  obtain ⟨a,b,c,d,hr,er⟩ := pairing_raw_refines (pairingQField x) (pairingQField y) hx hy
  rw [pairing_qfield_limbs,pairing_qfield_limbs] at hr
  exact ⟨a,b,c,d,hr,er⟩

theorem pairing_dot_finish_total (s : canonical.Dot) :
    ∃ z, canonical.Dot.finish s = Result.ok (qLimbs z) ∧
      canonical.Dot.value s = Result.ok (qLimbs z) ∧ CanonQM31 z := by
  obtain ⟨a,b,c,d,rfl⟩ := pairing_dot_state_cases s
  obtain ⟨z,hz,cz,_⟩ := pairing_dot_finish_refines a b c d
  exact ⟨z,hz,by rw [pairing_dot_value_eq_finish,hz],cz⟩

/-- The strict S1 :5483 bound on every successful bounded lazy addition. -/
theorem pairing_accumulate_lt_two46 (s r : U64) (n : Nat)
    (hn : n < 4096) (hs : s.val ≤ n*17179869184) :
    (U64.wrapping_add s (foldRaw r)).val < 70368744177664 := by
  have hv := (pairing_accumulate_no_wrap s r n hn hs).1
  have hf := (pairing_fold_bound r).2
  have hsn : s.val ≤ 4095*17179869184 :=
    hs.trans (Nat.mul_le_mul_right _ (by omega))
  rw [hv]
  omega

/-- On the whole emitted state space, finish is total and canonical. The
sequence theorem supplies the model dot equality for reachable bounded states. -/
theorem pairing_kdot_finish_total (s : KbyKDot) :
    ∃ z, KbyKDot.finish s = Result.ok z ∧ KbyKDot.value s = Result.ok z ∧ CanonQM31 z := by
  obtain ⟨a,b,c,d,he⟩ := pairing_dot_state_cases s.dot
  obtain ⟨z,hz,cz,_⟩ := pairing_dot_finish_refines a b c d
  have hf : KbyKDot.finish s = Result.ok z := by
    simp only [KbyKDot.finish,he,hz,bind_ok,pairing_qm31_of]
  exact ⟨z,hf,by rw [pairing_kdot_value_eq_finish,hf],cz⟩

theorem pairing_edot_finish_total (s : EbyKDot) :
    ∃ z, EbyKDot.finish s = Result.ok z ∧ EbyKDot.value s = Result.ok z ∧ CanonE z := by
  obtain ⟨a,b,c,d,h0⟩ := pairing_dot_state_cases s.c0
  obtain ⟨e,f,g,h,h1⟩ := pairing_dot_state_cases s.c1
  obtain ⟨z,hz,cz,_⟩ := pairing_edot_finish_refines a b c d e f g h s.count
  have hs : s = ⟨dotState a b c d,dotState e f g h,s.count⟩ := by
    cases s
    simp_all
  exact ⟨z,by rw [hs]; exact hz,by rw [pairing_edot_value_eq_finish,hs]; exact hz,cz⟩

/-- Canonical private dot, directly stated with the existing model's dot. -/
theorem canonical_dot_fin_refines {n : Nat} (x y : Fin n → aspis_core.field.QM31)
    (hx : ∀ i, CanonQM31 (x i)) (hy : ∀ i, CanonQM31 (y i)) (hn : n ≤ 4096) :
    ∃ s z, (do let s0 ← canonical.Dot.new
               canonicalDotRun s0 (List.ofFn (fun i => (x i,y i)))) = Result.ok s ∧
      canonical.Dot.finish s = Result.ok (qLimbs z) ∧
      canonical.Dot.value s = Result.ok (qLimbs z) ∧ CanonQM31 z ∧
      absQM31 z = AspisR1.RoundPairing.dot (fun i => absQM31 (x i)) (fun i => absQM31 (y i)) := by
  have hc : ∀ p ∈ List.ofFn (fun i => (x i,y i)), CanonQM31 p.1 ∧ CanonQM31 p.2 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hx i,hy i⟩
  obtain ⟨s,z,hs,hf,hv,cz,ez⟩ := canonical_dot_sequence_refines _ hc (by simpa using hn)
  exact ⟨s,z,hs,hf,hv,cz,ez.trans (pairing_model_sum_eq_dot x y)⟩

/-- Public K×K accumulator directly refines the existing semantic dot. -/
theorem pairing_kdot_fin_refines {n : Nat} (x y : Fin n → aspis_core.field.QM31)
    (hx : ∀ i, CanonQM31 (x i)) (hy : ∀ i, CanonQM31 (y i)) (hn : n ≤ 4096) :
    ∃ s z, (do let s0 ← KbyKDot.new
               kDotRun s0 (List.ofFn (fun i => (x i,y i)))) = Result.ok s ∧
      KbyKDot.finish s = Result.ok z ∧ KbyKDot.value s = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = AspisR1.RoundPairing.dot (fun i => absQM31 (x i)) (fun i => absQM31 (y i)) := by
  have hc : ∀ p ∈ List.ofFn (fun i => (x i,y i)), CanonQM31 p.1 ∧ CanonQM31 p.2 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hx i,hy i⟩
  obtain ⟨s,z,hs,hf,hv,cz,ez⟩ := pairing_kdot_sequence_refines _ hc (by simpa using hn)
  exact ⟨s,z,hs,hf,hv,cz,ez.trans (pairing_model_sum_eq_dot x y)⟩

/-- Public E×K accumulator refines the semantic dot with base-field scalars
embedded into the unchanged wide model field. -/
theorem pairing_edot_fin_refines {n : Nat}
    (x : Fin n → aspis_core.field.wide_exact.WideExact) (y : Fin n → aspis_core.field.QM31)
    (hx : ∀ i, CanonE (x i)) (hy : ∀ i, CanonQM31 (y i)) (hn : n ≤ 4096) :
    ∃ s z, (do let s0 ← EbyKDot.new
               eDotRun s0 (List.ofFn (fun i => (x i,y i)))) = Result.ok s ∧
      EbyKDot.finish s = Result.ok z ∧ EbyKDot.value s = Result.ok z ∧ CanonE z ∧
      absE z = AspisR1.RoundPairing.dot (fun i => absE (x i))
        (fun i => algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (y i))) := by
  have hc : ∀ p ∈ List.ofFn (fun i => (x i,y i)), CanonE p.1 ∧ CanonQM31 p.2 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hx i,hy i⟩
  obtain ⟨s,z,hs,hf,hv,cz,ez⟩ := pairing_edot_sequence_refines _ hc (by simpa using hn)
  exact ⟨s,z,hs,hf,hv,cz,ez.trans (e_pairing_model_sum_eq_dot x y)⟩

#print axioms pairing_qfield_limbs
#print axioms pairing_raw_canonical_q
#print axioms pairing_dot_finish_total
#print axioms pairing_accumulate_lt_two46
#print axioms pairing_kdot_finish_total
#print axioms pairing_edot_finish_total
#print axioms canonical_dot_fin_refines
#print axioms pairing_kdot_fin_refines
#print axioms pairing_edot_fin_refines
end AspisRefine
