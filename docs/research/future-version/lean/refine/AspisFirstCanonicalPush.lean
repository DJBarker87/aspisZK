import AspisFirstDotLoop
import AspisCanonicalQRawRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Only the per-limb bound used by the source arithmetic; no semantic fact. -/
def FirstDotBound (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) (n : Nat) : Prop :=
  ∀ k : Fin 4, (d.sums.val[k.val]'(by simp)).val ≤ n*10737418238

def firstQArray (x : aspis_core.field.QM31) : aspis_r1_cost_probe.fast_pairing.canonical.Q :=
  Array.make 4#usize [x.c0.a,x.c0.b,x.c1.a,x.c1.b]

/-- The actual canonical product push. Its arithmetic bound is the internal
MAX_TERMS invariant; the four-entry loop invariant is discharged. -/
theorem first_canonical_push (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot)
    (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y)
    (n : Nat) (hn : n < 4096) (hb : FirstDotBound d n) :
    ∃ out,
      aspis_r1_cost_probe.fast_pairing.canonical.Dot.push d (firstQArray x) (firstQArray y) = Result.ok out ∧
      FirstDotBound out (n+1) ∧ firstDotValue out = firstDotValue d+absQM31 x*absQM31 y := by
  obtain ⟨a,b,c,e,hraw,hprod⟩ := canonical_q_raw_refines x y hx hy
  let raw := Array.make 4#usize [a,b,c,e]
  obtain ⟨out,ho,hout⟩ := first_dot_raw_bounded d raw n hn hb
  refine ⟨out,?_,?_,?_⟩
  · simpa only [aspis_r1_cost_probe.fast_pairing.canonical.Dot.push,firstQArray,hraw,bind_ok,raw] using ho
  · intro k
    exact (hout k).2.1
  · rw [← hprod]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
    · simpa [firstDotValue,raw] using (hout ⟨0,by decide⟩).2.2
    · simpa [firstDotValue,raw] using (hout ⟨1,by decide⟩).2.2
    · simpa [firstDotValue,raw] using (hout ⟨2,by decide⟩).2.2
    · simpa [firstDotValue,raw] using (hout ⟨3,by decide⟩).2.2

/-- Zero constructor and its arithmetic invariant, without caller assumptions. -/
theorem first_canonical_new :
    ∃ d, aspis_r1_cost_probe.fast_pairing.canonical.Dot.new = Result.ok d ∧
      FirstDotBound d 0 ∧ firstDotValue d = 0 := by
  let d : aspis_r1_cost_probe.fast_pairing.canonical.Dot := ⟨Array.repeat 4#usize 0#u64⟩
  refine ⟨d,?_,?_,?_⟩
  · unfold aspis_r1_cost_probe.fast_pairing.canonical.Dot.new
    rfl
  · intro k
    fin_cases k <;> simp [d]
  · apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [d,firstDotValue]

/-- The public checked conversion accepts every canonical QM31 and returns
its actual four limbs. No allocator or sampler fact is used. -/
theorem first_checked_q (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    aspis_r1_cost_probe.fast_pairing.checked_q x = Result.ok (.Ok (firstQArray x)) := by
  have h0 := hx.1.1
  have h1 := hx.1.2
  have h2 := hx.2.1
  have h3 := hx.2.2
  unfold CanonM31 P at h0 h1 h2 h3
  simp (disch := omega) [aspis_r1_cost_probe.fast_pairing.checked_q,
    aspis_r1_cost_probe.fast_pairing.limbs_of,aspis_r1_cost_probe.fast_pairing.canonical.Q.from_limbs,
    aspis_r1_cost_probe.fast_pairing.canonical.P,Array.index_usize,UScalar.lt_equiv,firstQArray,h0,h1,h2,h3]

theorem first_q_source_array (x : aspis_core.field.QM31) :
    firstQSource (firstQArray x) = x := by
  cases x with
  | mk a b => cases a; cases b; rfl

#print axioms first_canonical_push
#print axioms first_canonical_new
#print axioms first_checked_q
#print axioms first_q_source_array
end AspisRefine
