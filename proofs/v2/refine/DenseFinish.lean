import HostTranscript
import PoseidonArithmetic
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem bind_result {α β : Type} {p : Result α} {f : α → Result β} {b : β}
    (e : Aeneas.Std.bind p f = Result.ok b) : ∃ a, p = Result.ok a ∧ f a = Result.ok b := by
  rcases outcome p with rfl | ⟨err,rfl⟩ | ⟨a,rfl⟩
  · simp at e
  · simp at e
  exact ⟨a,rfl,by simpa only [bind_ok] using e⟩

theorem dense_finish (d : DenseDot) :
    ∃ z, DenseDot.finish d = Result.ok z ∧ CanonF z ∧
      absF z = eval5 (limb d.sums 0).val (limb d.sums 1).val (limb d.sums 2).val
        (limb d.sums 3).val (limb d.sums 4).val := by
  obtain ⟨a,ea,ca,va⟩ := reduce_twice (limb d.sums 0)
  obtain ⟨b,eb,cb,vb⟩ := reduce_twice (limb d.sums 1)
  obtain ⟨c,ec,cc,vc⟩ := reduce_twice (limb d.sums 2)
  obtain ⟨u,eu,cu,vu⟩ := reduce_twice (limb d.sums 3)
  obtain ⟨v,ev,cv,vv⟩ := reduce_twice (limb d.sums 4)
  refine ⟨five a b c u v,?_,⟨ca,cb,cc,cu,cv⟩,?_⟩
  · simp only [DenseDot.finish,idx0,idx1,idx2,idx3,idx4,bind_ok,ea,eb,ec,eu,ev,five]
  rw [abs_five,va,vb,vc,vu,vv]

theorem dense_canonical {d : DenseDot} {q : Quintic}
    (e : DenseDot.finish d = Result.ok q) : CanonF q := by
  obtain ⟨v,ev,c,_⟩ := dense_finish d
  rw [e,Result.ok.injEq] at ev
  exact ev.symm ▸ c

#print axioms bind_result
#print axioms dense_finish
#print axioms dense_canonical
end
end V2.Refine
