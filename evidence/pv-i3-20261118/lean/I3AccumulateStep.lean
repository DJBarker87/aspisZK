import I3Scalar
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
instance qm31InhabitedI3 : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_update_predicate {α : Type} {n : Usize} (P : α → Prop)
    (b out : Array α n) (i : Usize) (z : α)
    (hb : ∀ x ∈ b.val, P x) (hz : P z) (h : Array.update b i z = ok out) :
    ∀ x ∈ out.val, P x := by
  rw [I2.update_return_eq_set b out i z h]
  simpa only [Array.set_val_eq] using I1.list_set_preserves P b.val hb i.val z hz

theorem accumulate_step (platform : I1.PlatformWord64)
    (basis : Array aspis_core.field.M31 28#usize) (scale : aspis_core.field.QM31)
    (old out : Array aspis_core.field.QM31 28#usize) (k next : Usize)
    (hk : k.val<28) (hb : ∀ x ∈ basis.val, CanonM31 x)
    (hs : CanonQM31 scale) (ho : ∀ x ∈ old.val, CanonQM31 x)
    (success : host_sumcheck.accumulate_scaled_loop.body basis scale old k = ok (.cont (out,next))) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ next.val=k.val+1 ∧
    absQM31 out[k.val]! = absQM31 old[k.val]! + absQM31 scale*baseToQ (absM31 basis[k.val]!) ∧
    (∀ j, k.val≠j → out[j]! = old[j]!) := by
  unfold host_sumcheck.accumulate_scaled_loop.body at success
  have hlt : k<28#usize := hk
  simp only [hlt,↓reduceIte] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨qm,hqm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨z,hz,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a,hu,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  cases Result.ok_injective success
  have cq := I1.array_index_preserves CanonQM31 old ho _ q hq
  have cm := I1.array_index_preserves CanonM31 basis hb _ m hm
  obtain ⟨qm',hqm',cqm,eqm⟩ := qm31_scalar scale m hs cm
  have heqm : qm'=qm := Result.ok_injective (hqm'.symm.trans hqm)
  subst qm'
  obtain ⟨z',hz',cz,ez⟩ := qm31_add_refines q qm cq cqm
  have hez : z'=z := Result.ok_injective (hz'.symm.trans hz)
  subst z'
  refine ⟨array_update_predicate CanonQM31 old out k z ho cz hu,?_,?_,?_⟩
  · simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_add_small platform k 1#usize (by simp; omega)
  · rw [I2.update_read_written old out k z
      (by simpa only [Array.length,Array.property,show (28#usize).val=28 from rfl] using hk) hu]
    rw [ez,eqm,I2.index_read old k q hq,I2.index_read basis k m hm]
  · intro j hj
    exact I2.update_read_frame old out k z j hj hu

#print axioms array_update_predicate
#print axioms accumulate_step
end I3
