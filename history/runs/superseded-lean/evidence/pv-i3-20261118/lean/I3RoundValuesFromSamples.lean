import I3RoundPointUpdate
import I3SampleSumReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem round_values_from_samples {F : Type} (platform : I1.PlatformWord64)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (round : U32) (hr : round.val < 10) (base : Nat → QM31Exact) (p : Polynomial QM31Exact)
    (Good : F → Prop)
    (sampleLaw : ∀ (sample : Usize) (point : Array aspis_core.field.QM31 10#usize) (oracle : F)
      (value : aspis_core.field.QM31) (point1 : Array aspis_core.field.QM31 10#usize) (oracle1 : F), sample.val < 28 → Good oracle →
      (∀ q ∈ point.val, CanonQM31 q) →
      (∀ i, i ≤ round.val → (selectorLine base round.val i).eval (sample.val : QM31Exact)=absQM31 point[i]!) →
      host_sumcheck.sample_sum inst point round oracle=ok (.Ok value,point1,oracle1) →
      Good oracle1 ∧ (∀ q ∈ point1.val, CanonQM31 q) ∧
        (∀ i, i < round.val → absQM31 point1[i]! =base i) ∧
        CanonQM31 value ∧ absQM31 value=p.eval (sample.val : QM31Exact))
    (point pointOut : Array aspis_core.field.QM31 10#usize) (oracle oracleOut : F)
    (values : Array aspis_core.field.QM31 28#usize)
    (cg : Good oracle) (cp : ∀ q ∈ point.val, CanonQM31 q)
    (ep : ∀ i, i < round.val → absQM31 point[i]! =base i)
    (success : host_sumcheck.round_values inst point round oracle=ok (.Ok values,pointOut,oracleOut)) :
    Good oracleOut ∧ (∀ q ∈ pointOut.val, CanonQM31 q) ∧
      (∀ i, i < round.val → absQM31 pointOut[i]! =base i) ∧
      (∀ q ∈ values.val, CanonQM31 q) ∧ ∀ j : Fin 28, absQM31 values[j.val]! =p.eval (j.val : QM31Exact) := by
  apply I1.loop_return_invariant
    (fun state => host_sumcheck.round_values_loop.body inst round state.1 state.2.1 state.2.2.1 state.2.2.2)
    (fun state => state.2.2.2.val ≤ 28 ∧ Good state.2.1 ∧ (∀ q ∈ state.1.val, CanonQM31 q) ∧
      (∀ i, i < round.val → absQM31 state.1[i]! =base i) ∧ (∀ q ∈ state.2.2.1.val, CanonQM31 q) ∧
      ∀ j, j < state.2.2.2.val → absQM31 state.2.2.1[j]! =p.eval (j : QM31Exact))
    (fun result => match result.1 with
      | .Err _ => True
      | .Ok a => Good result.2.2 ∧ (∀ q ∈ result.2.1.val, CanonQM31 q) ∧
          (∀ i, i < round.val → absQM31 result.2.1[i]! =base i) ∧
          (∀ q ∈ a.val, CanonQM31 q) ∧ ∀ j : Fin 28, absQM31 a[j.val]! =p.eval (j.val : QM31Exact))
    ?_ (point,oracle,Array.repeat 28#usize aspis_core.field.QM31.ZERO,0#usize)
    ⟨by change 0 ≤ 28; decide,cg,cp,ep,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,
      by intro j hj; change j < 0 at hj; omega⟩ (.Ok values,pointOut,oracleOut) success
  rintro ⟨current,currentOracle,buffer,k⟩ ⟨hk,hg,cc,ec,cb,eb⟩ flow hh
  dsimp only at hk hg cc ec cb eb
  unfold host_sumcheck.round_values_loop.body at hh
  by_cases hlt : k < 28#usize
  · have hkv : k.val < 28 := hlt
    simp only [hlt,ite_true,lift,bind_ok] at hh
    obtain ⟨c,hc,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨point1,hpoint,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨⟨r,point2,oracle2⟩,hsample,hh⟩ := I1.bind_returns _ _ _ hh
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,bind_tc_eq,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hh
      cases Result.ok_injective hh
      trivial
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,bind_tc_eq,bind_ok] at hh
      obtain ⟨next,hnext,hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      obtain ⟨cq,eq⟩ := round_sample_node k hkv c q hc hq
      obtain ⟨cp1,ep1⟩ := round_point_update platform round hr current point1 cc base ec q cq _ eq hpoint
      obtain ⟨hg2,cp2,ep2,cv,ev⟩ := sampleLaw k point1 currentOracle v point2 oracle2 hkv hg cp1 ep1 hsample
      have knext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
        simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by change k.val+1 < 65536; omega)
      refine ⟨by rw [knext]; omega,hg2,cp2,ep2,array_update_predicate CanonQM31 buffer next k v cb cv hnext,?_⟩
      intro j hj
      by_cases he : j=k.val
      · rw [he,I2.update_read_written buffer next k v (by simpa only [Array.length,Array.property,show (28#usize).val=28 from rfl] using hkv) hnext]
        exact ev
      · rw [I2.update_read_frame buffer next k v j (Ne.symm he) hnext]
        exact eb j (by rw [knext] at hj; omega)
  · have hnot : ¬k.val < 28 := hlt
    have he : k.val=28 := by omega
    simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    exact ⟨hg,cc,ec,cb,fun j => eb j.val (by rw [he]; exact j.isLt)⟩

#print axioms round_values_from_samples
end I3
