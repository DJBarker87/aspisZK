import HelperPublic38h
import ColumnShape36j
import CompilerRowTermExec31
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- THE COPY HELPER TABLE on every randomness that reaches the padding step: if the helper builder closure returned `Ok hv`
for canonical `lambda`, `chi` on a spend input (`SpendInputPair28`, which `CompileReturn32` gives), then `hv` has length
1024, canonical entries, and absolute-value sum zero (the copy-LogUp balance of the compiled input; `chi` is the challenge,
and the pole case, where a denominator vanishes, is the separate refusal that makes the builder return `Err`). -/
theorem helper_builder_facts38 (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (contents : StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (pub : r0.Public) (compiled : I1.Compilation) (hspend : SpendInputPair28 pub compiled)
    (lam chi : aspis_core.field.QM31) (hlam : CanonQM31 lam) (hchi : CanonQM31 chi)
    (hv : alloc.vec.Vec aspis_core.field.QM31)
    (hcall : (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg ci).call_once
      (compiled, pub) (lam, chi) = ok (core.result.Result.Ok hv)) :
    hv.val.length = 1024 ∧ (∀ r, r < 1024 → CanonQM31 hv.val[r]!) ∧ ∑ r ∈ Finset.range 1024, absQM31 hv.val[r]! = 0 := by
  have hbind := spendbound_callerbound28 pub compiled hspend
  obtain ⟨pv, hpv, hhelp⟩ := material_helper_closure27 dg ci compiled pub lam chi hv hcall
  have hpvtr := transition_eq31 pub compiled hspend pv hpv
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  have hvals : ∀ rows : alloc.vec.Vec CLRow,
      pool_v1_pair_forest_copy_rows_v1 compiled.trace pv.live_snapshot.next_pair_index lam
        = ok (.Ok rows) → ∀ r ∈ rows.val, RowValuesCanon r := by
    intro rows h
    obtain ⟨R', _, _, hv', _⟩ := copy_rows_vals25 platform 0 compiled.trace pv.live_snapshot.next_pair_index
      lam hcan.1 hcan.2.1 hlam rows h
    exact hv'
  have hcanv := copy_helper_canon26 platform compiled.trace pv.live_snapshot.next_pair_index lam chi hchi hv hhelp hvals
  obtain ⟨rows, R, hrows', hR, hRlen, hlen', hall⟩ :=
    copy_helper_v1_rows platform compiled.trace pv.live_snapshot.next_pair_index lam chi hchi hv hhelp hvals
  have hpaired : RegistryPaired compiled := by
    have hI2 := I2.i2_target_on_registry_success12 std contents mapRow R hR platform
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact hI2.1 p w ctx s compiled he
    · exact hI2.2 p w ctx s compiled he
  have hsum := helper_sum_zero25_of_paired platform compiled hcan hpaired lam chi hlam hchi hv
    (by rw [← hpvtr]; exact hhelp)
  exact ⟨hlen', hcanv, hsum.2⟩

#print axioms helper_builder_facts38
end I3
