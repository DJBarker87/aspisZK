import I3SuccessorStep
import Mathlib.Algebra.BigOperators.Intervals
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def sourceTail (z : Array aspis_core.field.QM31 10#usize) (k : Nat) : QM31Exact :=
  ∏ i ∈ Finset.Ico k 10, absQM31 z[i]!

theorem sourceTail_step (z : Array aspis_core.field.QM31 10#usize)
    (k : Nat) (hk : k<10) : sourceTail z k=absQM31 z[k]!*sourceTail z (k+1) := by
  unfold sourceTail
  exact Finset.prod_eq_prod_Ico_succ_bot hk _

theorem successor_body_cont (z b : Array aspis_core.field.QM31 10#usize)
    (carry : aspis_core.field.QM31) (k : Usize) (cf) (hk : k>0#usize)
    (success : aspis_core.state_only_prefix.state_only_statement_points_loop.body z b carry k=ok cf) :
    ∃ s, cf=.cont s := by
  unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body at success
  rw [ite_eq_left hk] at success
  simp only [lift,bind_ok] at success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  exact ⟨_,(Result.ok_injective success).symm⟩

theorem successor_loop_readback (platform : I1.PlatformWord64)
    (z out : Array aspis_core.field.QM31 10#usize)
    (hz : ∀ x ∈ z.val, CanonQM31 x)
    (success : aspis_core.state_only_prefix.state_only_statement_points_loop z z
      aspis_core.field.QM31.ONE 10#usize=ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ ∀ i : Fin 10,
      absQM31 out[i.val]! =absQM31 z[i.val]!+sourceTail z (i.val+1)-
        2*(absQM31 z[i.val]!*sourceTail z (i.val+1)) := by
  apply I1.loop_return_invariant
    (fun p => aspis_core.state_only_prefix.state_only_statement_points_loop.body z p.1 p.2.1 p.2.2)
    (fun p => p.2.2.val≤10 ∧ (∀ x ∈ p.1.val, CanonQM31 x) ∧ CanonQM31 p.2.1 ∧
      absQM31 p.2.1=sourceTail z p.2.2.val ∧ ∀ i : Fin 10, p.2.2.val≤ i.val →
        absQM31 p.1[i.val]! =absQM31 z[i.val]!+sourceTail z (i.val+1)-
          2*(absQM31 z[i.val]!*sourceTail z (i.val+1)))
    (fun out => (∀ x ∈ out.val, CanonQM31 x) ∧ ∀ i : Fin 10,
      absQM31 out[i.val]! =absQM31 z[i.val]!+sourceTail z (i.val+1)-
        2*(absQM31 z[i.val]!*sourceTail z (i.val+1))) ?_
    (z,aspis_core.field.QM31.ONE,10#usize)
    (by dsimp only; refine ⟨by simp,hz,qm31_one_canon,?_,?_⟩
        · simp only [show (10#usize).val=10 from rfl,sourceTail,Finset.Ico_self,Finset.prod_empty,absQM31_one]
        · intro i hi; change 10≤ i.val at hi; omega)
    out success
  rintro ⟨b,carry,k⟩ ⟨hk,hb,hc,hcarry,hvals⟩ cf hh
  dsimp only at hk hb hc hcarry hvals
  by_cases hgt : k>0#usize
  · have hpos : 0<k.val := hgt
    obtain ⟨⟨b',carry',next⟩,rfl⟩ := successor_body_cont z b carry k cf hgt hh
    dsimp only
    obtain ⟨hv,hb',hc',hprod,hwrite,hframe⟩ := successor_step platform z b b' carry carry' k next
      ⟨hpos,hk⟩ hz hb hc hh
    have hn : next.val+1=k.val := by omega
    refine ⟨by omega,hb',hc',?_,?_⟩
    · rw [hprod,hcarry,sourceTail_step z next.val (by omega),hn]
    · intro i hi
      by_cases he : next.val=i.val
      · rw [←he,hwrite,hcarry,hn]
      · rw [hframe i.val he]
        exact hvals i (by omega)
  · unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body at hh
    rw [ite_eq_right hgt] at hh
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val>0 := hgt
    have he : k.val=0 := by omega
    exact ⟨hb,fun i => hvals i (by omega)⟩

#print axioms sourceTail_step
#print axioms successor_body_cont
#print axioms successor_loop_readback
end I3
