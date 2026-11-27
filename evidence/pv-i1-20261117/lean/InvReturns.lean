import DigestReturns
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem inv_loop_return (b e acc out : U64) (hc : acc.val < 2147483647)
    (h : inv_r_loop b e acc = ok out) : out.val < 2147483647 := by
  apply loop_return_invariant
    (fun p => inv_r_loop.body p.1 p.2.1 p.2.2)
    (fun p => p.2.2.val < 2147483647) (fun out => out.val < 2147483647)
    ?_ (b, e, acc) hc out h
  rintro ⟨b, e, acc⟩ hc r hr
  unfold inv_r_loop.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨acc', ha, hr⟩ := bind_returns _ _ _ hr
    have ca : acc'.val < 2147483647 := by
      split at ha
      · exact rem_p_bound _ _ _ (by simp [aspis_core.field.P, UScalar.cast_val_eq]) ha
      · have he := Result.ok_injective ha
        rwa [← he]
    obtain ⟨b', _, hr⟩ := bind_returns _ _ _ hr
    have he := Result.ok_injective hr
    subst r
    exact ca
  · have he := Result.ok_injective hr
    subst r
    exact hc

theorem inv_return (x out : U32) (h : inv_r x = ok out) : CanonM out := by
  unfold inv_r at h
  simp only [lift, bind_ok] at h
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨acc, ha, h⟩ := bind_returns _ _ _ h
  have ca := inv_loop_return _ _ _ _ (by simp) ha
  have hc := narrow_canonical acc ca
  have he := Result.ok_injective h
  rwa [he] at hc

#print axioms inv_loop_return
#print axioms inv_return
end I1
