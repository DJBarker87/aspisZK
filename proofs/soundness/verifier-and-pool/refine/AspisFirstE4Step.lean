import AspisFirstEDot

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_e4_step
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (power : aspis_core.field.wide_exact.WideExact) (s : Array aspis_core.field.QM31 4#usize)
    (i e : Usize) (hi : i.val < e.val) (he : e.val ≤ 4)
    (hp : CanonE power) (hs : CanonQM31 (s.val[i.val]'(by simp; omega)))
    (hn : (dots.val[i.val]'(by simp; omega)).count.val < 4096)
    (hb : FirstEBound (dots.val[i.val]'(by simp; omega))) :
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop.body power s ⟨i,e⟩ dots =
        Result.ok (.cont (⟨next,e⟩,Aeneas.Std.Array.set dots i out)) ∧
      out.count.val = (dots.val[i.val]'(by simp; omega)).count.val+1 ∧ FirstEBound out ∧
      firstEValue out = firstEValue (dots.val[i.val]'(by simp; omega))+
        absE power*algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (s.val[i.val]'(by simp; omega))) := by
  obtain ⟨out,ho,hcount,hbound,hvalue⟩ := first_e_push
    (dots.val[i.val]'(by simp; omega)) power (s.val[i.val]'(by simp; omega)) hp hs hn hb
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  have ld : dots.val.length = 4 := by simp
  have ls : s.val.length = 4 := by simp
  refine ⟨next,out,en,?_,hcount,hbound,hvalue⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.push_e4_loop.body
  simp! only [ht,bind_ok]
  simp (disch := omega) [Array.index_mut_usize,Array.index_usize,ho,
    core.result.Result.Insts.CoreOpsTry.branch]

#print axioms first_e4_step
end AspisRefine
