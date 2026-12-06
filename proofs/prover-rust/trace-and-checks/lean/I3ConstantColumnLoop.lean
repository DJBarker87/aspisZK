import I3ConstantColumnStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem constant_columns_readback (platform : I1.PlatformWord64)
    (weights : Array aspis_core.field.QM31 3#usize) (u v w : Array U32 16#usize)
    (out : Array aspis_core.field.QM31 16#usize)
    (hweights : ∀ q ∈ weights.val, CanonQM31 q)
    (hu : ∀ q ∈ u.val, CanonM31 q) (hv : ∀ q ∈ v.val, CanonM31 q) (hw : ∀ q ∈ w.val, CanonM31 q)
    (success : aspis_statement.state_only_poseidon.interpolate_three_constant_columns weights u v w=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16, absQM31 out[j.val]! = constantColumnValue weights u v w j.val := by
  unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns
    aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body weights u v w s.1 s.2)
    (fun s => s.2.val≤16 ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧
      ∀ j : Fin 16, j.val<s.2.val → absQM31 s.1[j.val]! = constantColumnValue weights u v w j.val)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! = constantColumnValue weights u v w j.val) ?_
    (Array.repeat 16#usize aspis_core.field.QM31.ZERO,0#usize) ?_ out success
  · rintro ⟨b,i⟩ ⟨hi,cb,eb⟩ cf hh
    dsimp only at hi cb eb
    by_cases hlt : i.val<16
    · cases cf with
      | done value =>
        unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body at hh
        have cond : i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by change i.val<_ ; simpa [aspis_statement.poseidon2.POSEIDON2_WIDTH] using hlt
        simp only [cond,↓reduceIte] at hh
        repeat obtain ⟨_,_,hh⟩ := I1.bind_returns _ _ _ hh
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨b1,next⟩
        obtain ⟨hn,cb1,eb1⟩ := constant_column_step platform weights u v w b b1 i next hlt hweights hu hv hw cb hh
        dsimp only
        refine ⟨by omega,cb1,?_⟩
        intro j hj
        rw [eb1 j]
        by_cases he : j.val=i.val
        · simpa only [he,↓reduceIte]
        · rw [ite_eq_right he,eb j (by omega)]
    · unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body at hh
      have cond : ¬i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by change ¬i.val<_ ; simpa [aspis_statement.poseidon2.POSEIDON2_WIDTH] using hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      exact ⟨cb,by intro j; exact eb j (by omega)⟩
  · refine ⟨by simp,?_,?_⟩
    · intro q hq
      have he : q=aspis_core.field.QM31.ZERO := (List.mem_replicate.mp (show q ∈ List.replicate (16#usize).val aspis_core.field.QM31.ZERO from hq)).2
      rw [he]
      exact qm31_zero_canon
    · intro j hj
      have : ¬j.val<0 := by omega
      exact False.elim (this hj)

#print axioms constant_columns_readback
end I3
