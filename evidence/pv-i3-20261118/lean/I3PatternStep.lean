import I3PatternPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pattern_value_step (platform : I1.PlatformWord64)
    (openings powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (value out : aspis_core.field.QM31) (i next : Usize) (hi : i.val<16)
    (co : ∀ q ∈ openings.val, CanonQM31 q) (cp : ∀ q ∈ powers.val, CanonQM31 q)
    (cf : ∀ q ∈ pattern.offsets.val, CanonM31 q) (cv : CanonQM31 value)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (ep : ∀ j, (p j).eval x=absQM31 openings[j]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body openings powers pattern i value=
      ok (.cont (next,out))) :
    next.val=i.val+1 ∧ CanonQM31 out ∧
      absQM31 out=absQM31 value+(patternCellPolynomial p powers pattern i.val).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body at success
  have cond : i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by
    change i.val<(aspis_statement.poseidon2.POSEIDON2_WIDTH).val
    simpa only [aspis_statement.poseidon2.POSEIDON2_WIDTH,show (16#usize).val=16 from rfl] using hi
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨kind,hkind,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨value1,hvalue1,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have ekind := I2.index_read pattern.kinds i kind hkind
  have hn : (Usize.wrapping_add i 1#usize).val=i.val+1 := by
    simpa using I2.wrap_add_small platform i 1#usize (by simp; omega)
  split at hvalue1
  · rename_i hk
    obtain ⟨col,hcol,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨q,hq,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨offset,hoffset,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨lifted,hlifted,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨source,hsource,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨power,hpower,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    obtain ⟨term,hterm,hvalue1⟩ := I1.bind_returns _ _ _ hvalue1
    have cq := I1.array_index_preserves CanonQM31 openings co _ q hq
    have coffset := I1.array_index_preserves CanonM31 pattern.offsets cf i offset hoffset
    have elifted : lifted=nativeLiftM31 offset := Result.ok_injective (hlifted.symm.trans (copy_lift_m31 offset))
    have clifted : CanonQM31 lifted := by rw [elifted]; exact nativeLiftM31_canonical offset coffset
    obtain ⟨csource,esource⟩ := returned_total (qm31_add_refines q lifted cq clifted) hsource
    have cpower := I1.array_index_preserves CanonQM31 powers cp i power hpower
    obtain ⟨cterm,eterm⟩ := returned_total (qm31_mul_refines power source cpower csource) hterm
    obtain ⟨cout,eout⟩ := returned_total (qm31_add_refines value term cv cterm) hvalue1
    refine ⟨hn,cout,?_⟩
    rw [eout,eterm,esource,elifted,nativeLiftM31_decode]
    rw [I2.index_read pattern.columns i col hcol] at hq
    rw [I2.index_read openings _ q hq,I2.index_read pattern.offsets i offset hoffset,I2.index_read powers i power hpower]
    unfold patternCellPolynomial
    have cond : pattern.kinds[i.val]! =1#u8 := ekind.symm.trans hk
    simp only [cond,↓reduceIte,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,ep]
  · rename_i hk
    cases Result.ok_injective hvalue1
    refine ⟨hn,cv,?_⟩
    unfold patternCellPolynomial
    have cond : pattern.kinds[i.val]! ≠1#u8 := by intro he; exact hk (ekind.trans he)
    simp only [cond,↓reduceIte,Polynomial.eval_zero,add_zero]

#print axioms pattern_value_step
end I3
