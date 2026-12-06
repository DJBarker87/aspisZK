import AspisFirstE4Step

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstEUpdated (orig out : aspis_r1_cost_probe.fast_pairing.EbyKDot)
    (power : aspis_core.field.wide_exact.WideExact) (s : aspis_core.field.QM31) : Prop :=
  out.count.val = orig.count.val+1 ∧ FirstEBound out ∧
    firstEValue out = firstEValue orig+absE power*algebraMap QM31Exact AspisWideTower.WideExact (absQM31 s)

def FirstE4Prefix
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (power : aspis_core.field.wide_exact.WideExact) (s : Array aspis_core.field.QM31 4#usize) (i : Nat) : Prop :=
  ∀ k : Fin 4, if k.val < i then
    FirstEUpdated (orig.val[k.val]'(by simp)) (dots.val[k.val]'(by simp))
      power (s.val[k.val]'(by simp))
    else dots.val[k.val]'(by simp) = orig.val[k.val]'(by simp)

/-- Internal four-entry loop proof; all prefix facts are discharged by
first_e4_refines at the actual constructor call. -/
theorem first_e4_loop
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (power : aspis_core.field.wide_exact.WideExact) (s : Array aspis_core.field.QM31 4#usize) (i : Usize) (hi : i.val ≤ 4)
    (hp : CanonE power)
    (hs : ∀ k : Fin 4, CanonQM31 (s.val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (orig.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstEBound (orig.val[k.val]'(by simp)))
    (pre : FirstE4Prefix orig dots power s i.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop ⟨i,4#usize⟩ dots power s =
      Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, FirstEUpdated (orig.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        power (s.val[k.val]'(by simp)) := by
  generalize he : 4-i.val = n
  induction n generalizing dots i with
  | zero =>
    have ei : i.val = 4 := by omega
    refine ⟨dots,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop.body,
        usize_range_next_ge i 4#usize (by change 4 ≤ i.val; omega),bind_ok]
    · intro k
      simpa only [ei,show k.val < 4 from k.isLt,ite_true] using pre k
  | succ n ih =>
    have hil : i.val < 4 := by omega
    have same : dots.val[i.val]'(by simp; omega) = orig.val[i.val]'(by simp; omega) := by
      simpa only [Nat.lt_irrefl,ite_false] using pre ⟨i.val,hil⟩
    obtain ⟨next,d,en,hstep,hcount,hbound,hvalue⟩ := first_e4_step dots power s i 4#usize hil (by decide)
      hp (hs ⟨i.val,hil⟩) (by rw [same]; exact hn ⟨i.val,hil⟩)
      (by rw [same]; exact hb ⟨i.val,hil⟩)
    have hd : FirstEUpdated (orig.val[i.val]'(by simp; omega)) d
        power (s.val[i.val]'(by simp; omega)) := by
      simpa only [FirstEUpdated,same] using And.intro hcount (And.intro hbound hvalue)
    have pre1 : FirstE4Prefix orig (Aeneas.Std.Array.set dots i d) power s next.val := by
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
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete actual four-dot push, with count/bound/value conclusions.
No prefix invariant, source-result equality, or semantic output is assumed. -/
theorem first_e4_refines
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (power : aspis_core.field.wide_exact.WideExact) (s : Array aspis_core.field.QM31 4#usize)
    (hp : CanonE power)
    (hs : ∀ k : Fin 4, CanonQM31 (s.val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstEBound (dots.val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4 dots power s = Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, FirstEUpdated (dots.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        power (s.val[k.val]'(by simp)) := by
  exact first_e4_loop dots dots power s 0#usize (by decide) hp hs hn hb (by
    intro k
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,ite_false])

#print axioms first_e4_loop
#print axioms first_e4_refines
end AspisRefine
