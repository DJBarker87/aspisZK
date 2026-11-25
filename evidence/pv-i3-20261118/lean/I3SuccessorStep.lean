import I3NativeMLE
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem successor_step (platform : I1.PlatformWord64)
    (z old out : Array aspis_core.field.QM31 10#usize)
    (carry carry' : aspis_core.field.QM31) (k next : Usize)
    (hk : 0<k.val ∧ k.val≤10) (hz : ∀ x ∈ z.val, CanonQM31 x)
    (ho : ∀ x ∈ old.val, CanonQM31 x) (hc : CanonQM31 carry)
    (success : aspis_core.state_only_prefix.state_only_statement_points_loop.body z old carry k =
      ok (.cont (out,carry',next))) :
    next.val=k.val-1 ∧ (∀ x ∈ out.val, CanonQM31 x) ∧ CanonQM31 carry' ∧
    absQM31 carry'=absQM31 z[next.val]!*absQM31 carry ∧
    absQM31 out[next.val]! =absQM31 z[next.val]!+absQM31 carry-
      2*(absQM31 z[next.val]!*absQM31 carry) ∧
    (∀ j, next.val≠j → out[j]! =old[j]!) := by
  unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body at success
  have hgt : k>0#usize := hk.1
  simp only [hgt,↓reduceIte,lift,bind_ok] at success
  obtain ⟨bit,hbit,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨prod,hprod,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sum,hsum,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨double,hdouble,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨value,hvalue,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a,hu,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have hv : (Usize.wrapping_sub k 1#usize).val=k.val-1 := by
    simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_sub_small platform k 1#usize (by simp; omega)
  have cb := I1.array_index_preserves CanonQM31 z hz _ bit hbit
  obtain ⟨p,hp,cp,ep⟩ := qm31_mul_refines bit carry cb hc
  have heprod : p=carry' := Result.ok_injective (hp.symm.trans hprod)
  subst p
  obtain ⟨s,hs,cs,es⟩ := qm31_add_refines bit carry cb hc
  have hes : s=sum := Result.ok_injective (hs.symm.trans hsum)
  subst s
  obtain ⟨d,hd,cd,ed⟩ := qm31_add_refines carry' carry' cp cp
  have hed : d=double := Result.ok_injective (hd.symm.trans hdouble)
  subst d
  obtain ⟨v,hv',cv,ev⟩ := qm31_sub_refines sum double cs cd
  have hev : v=value := Result.ok_injective (hv'.symm.trans hvalue)
  subst v
  refine ⟨hv,array_update_predicate CanonQM31 old out _ value ho cv hu,cp,?_,?_,?_⟩
  · rw [ep,I2.index_read z _ bit hbit]
  · rw [I2.update_read_written old out _ value
      (by simpa only [Array.length,Array.property,show (10#usize).val=10 from rfl] using
        (show (Usize.wrapping_sub k 1#usize).val<10 by rw [hv]; omega)) hu]
    rw [ev,es,ed,ep,I2.index_read z _ bit hbit]
    ring
  · intro j hj
    exact I2.update_read_frame old out _ value j hj hu

#print axioms successor_step
end I3
