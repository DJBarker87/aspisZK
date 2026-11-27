import AspisFirstK4Step

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstKUpdated (orig out : aspis_r1_cost_probe.fast_pairing.KbyKDot)
    (c s : aspis_core.field.QM31) : Prop :=
  out.count.val = orig.count.val+1 ∧ FirstKBound out ∧
    firstKValue out = firstKValue orig+absQM31 c*absQM31 s

def FirstK4Prefix
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (c s : Array aspis_core.field.QM31 4#usize) (i : Nat) : Prop :=
  ∀ k : Fin 4, if k.val < i then
    FirstKUpdated (orig.val[k.val]'(by simp)) (dots.val[k.val]'(by simp))
      (c.val[k.val]'(by simp)) (s.val[k.val]'(by simp))
    else dots.val[k.val]'(by simp) = orig.val[k.val]'(by simp)

/-- Internal four-entry loop proof; all prefix facts are discharged by
first_k4_refines at the actual constructor call. -/
theorem first_k4_loop
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (c s : Array aspis_core.field.QM31 4#usize) (i : Usize) (hi : i.val ≤ 4)
    (hc : ∀ k : Fin 4, CanonQM31 (c.val[k.val]'(by simp)))
    (hs : ∀ k : Fin 4, CanonQM31 (s.val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (orig.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstKBound (orig.val[k.val]'(by simp)))
    (pre : FirstK4Prefix orig dots c s i.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop ⟨i,4#usize⟩ dots c s =
      Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, FirstKUpdated (orig.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        (c.val[k.val]'(by simp)) (s.val[k.val]'(by simp)) := by
  generalize he : 4-i.val = n
  induction n generalizing dots i with
  | zero =>
    have ei : i.val = 4 := by omega
    refine ⟨dots,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body,
        usize_range_next_ge i 4#usize (by change 4 ≤ i.val; omega),bind_ok]
    · intro k
      simpa only [ei,show k.val < 4 from k.isLt,ite_true] using pre k
  | succ n ih =>
    have hil : i.val < 4 := by omega
    have same : dots.val[i.val]'(by simp; omega) = orig.val[i.val]'(by simp; omega) := by
      simpa only [Nat.lt_irrefl,ite_false] using pre ⟨i.val,hil⟩
    obtain ⟨next,d,en,hstep,hcount,hbound,hvalue⟩ := first_k4_step dots c s i 4#usize hil (by decide)
      (hc ⟨i.val,hil⟩) (hs ⟨i.val,hil⟩) (by rw [same]; exact hn ⟨i.val,hil⟩)
      (by rw [same]; exact hb ⟨i.val,hil⟩)
    have hd : FirstKUpdated (orig.val[i.val]'(by simp; omega)) d
        (c.val[i.val]'(by simp; omega)) (s.val[i.val]'(by simp; omega)) := by
      simpa only [FirstKUpdated,same] using And.intro hcount (And.intro hbound hvalue)
    have pre1 : FirstK4Prefix orig (Aeneas.Std.Array.set dots i d) c s next.val := by
      intro k
      by_cases heq : i.val = k.val
      · have hkn : k.val < next.val := by omega
        simp only [hkn,ite_true,Aeneas.Std.Array.set_val_eq,List.getElem_set,heq,ite_true]
        simpa only [heq] using hd
      · have get : (Aeneas.Std.Array.set dots i d).val[k.val]'(by simp) = dots.val[k.val]'(by simp) := by
          simp only [Aeneas.Std.Array.set_val_eq,List.getElem_set_ne heq]
        by_cases hki : k.val < i.val
        · have hkn : k.val < next.val := by omega
          simpa only [hki,hkn,ite_true,get] using pre k
        · have hkn : ¬k.val < next.val := by omega
          simpa only [hki,hkn,ite_false,get] using pre k
    obtain ⟨out,ho,hout⟩ := ih (Aeneas.Std.Array.set dots i d) next (by omega) pre1 (by omega)
    refine ⟨out,?_,hout⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete actual four-dot push, with count/bound/value conclusions.
No prefix invariant, source-result equality, or semantic output is assumed. -/
theorem first_k4_refines
    (dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (c s : Array aspis_core.field.QM31 4#usize)
    (hc : ∀ k : Fin 4, CanonQM31 (c.val[k.val]'(by simp)))
    (hs : ∀ k : Fin 4, CanonQM31 (s.val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstKBound (dots.val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4 dots c s = Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, FirstKUpdated (dots.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        (c.val[k.val]'(by simp)) (s.val[k.val]'(by simp)) := by
  exact first_k4_loop dots dots c s 0#usize (by decide) hc hs hn hb (by
    intro k
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,ite_false])

#print axioms first_k4_loop
#print axioms first_k4_refines
end AspisRefine
