import AspisFirstKDot

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- One actual push_k4 loop step. All arithmetic domains are the scalar
push's operand/count invariants, and every array access is checked here. -/
theorem first_k4_step
    (dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (c s : Array aspis_core.field.QM31 4#usize) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 4)
    (hc : CanonQM31 (c.val[i.val]'(by simp; omega)))
    (hs : CanonQM31 (s.val[i.val]'(by simp; omega)))
    (hn : (dots.val[i.val]'(by simp; omega)).count.val < 4096)
    (hb : FirstKBound (dots.val[i.val]'(by simp; omega))) :
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body c s ⟨i,e⟩ dots =
        Result.ok (.cont (⟨next,e⟩,Aeneas.Std.Array.set dots i out)) ∧
      out.count.val = (dots.val[i.val]'(by simp; omega)).count.val+1 ∧ FirstKBound out ∧
      firstKValue out = firstKValue (dots.val[i.val]'(by simp; omega))+
        absQM31 (c.val[i.val]'(by simp; omega))*absQM31 (s.val[i.val]'(by simp; omega)) := by
  obtain ⟨out,ho,hcount,hbound,hvalue⟩ := first_k_push
    (dots.val[i.val]'(by simp; omega)) (c.val[i.val]'(by simp; omega))
    (s.val[i.val]'(by simp; omega)) hc hs hn hb
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  have ld : dots.val.length = 4 := by simp
  have lc : c.val.length = 4 := by simp
  have ls : s.val.length = 4 := by simp
  refine ⟨next,out,en,?_,hcount,hbound,hvalue⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body
  simp! only [ht,bind_ok]
  simp (disch := omega) [Array.index_mut_usize,Array.index_usize,ho,
    core.result.Result.Insts.CoreOpsTry.branch]

#print axioms first_k4_step
end AspisRefine
