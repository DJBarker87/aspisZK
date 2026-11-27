import CompilerRowEntry34i
import I3SelectorIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- A returned `Ok ()` of the emitted `public_bytes::fields` loop (the `value >= P` refusal does not fire) means every
element of the input slice is a canonical M31 value.  Source: pair_forest_semantic_terminal.rs `fields`. -/
theorem fields_loop_canon36 (s : Slice aspis_core.field.M31) (out : alloc.vec.Vec U8)
    (res : core.result.Result Unit aspis_core.state_only_prefix.r0.Error) (out' : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes.fields_loop { slice := s, i := 0 } out = ok (res, out'))
    (hres : res = core.result.Result.Ok ()) : ∀ q ∈ s.val, CanonM31 q := by
  have key := I1.loop_return_invariant
    (fun st => r0.Public.public_bytes.fields_loop.body st.1 st.2)
    (fun st => st.1.slice = s ∧ st.1.i ≤ s.val.length ∧ ∀ j, j < st.1.i → ∀ hj : j < s.val.length, CanonM31 s.val[j])
    (fun r => r.1 = core.result.Result.Ok () → ∀ q ∈ s.val, CanonM31 q)
    ?_ ({ slice := s, i := 0 }, out)
    ⟨rfl, by change 0 ≤ s.val.length; omega, by intro j hj; change j < 0 at hj; omega⟩
  · unfold r0.Public.public_bytes.fields_loop at h
    exact key (res, out') h hres
  rintro ⟨it, o⟩ ⟨es, hi, hc⟩ flow hh
  dsimp only at es hi hc
  rcases it with ⟨s', k⟩
  dsimp only at es hi hc
  subst es
  unfold r0.Public.public_bytes.fields_loop.body at hh
  by_cases hk : k < s'.val.length
  · simp only [slice_iterator_step s' k hk, bind_ok] at hh
    change (if s'.val[k] ≥ aspis_core.field.P then
        ok (ControlFlow.done (core.result.Result.Err aspis_core.state_only_prefix.r0.Error.Public, o))
      else (do
        let a ← lift (core.num.U32.to_le_bytes s'.val[k])
        let s ← lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o s
        ok (ControlFlow.cont (({ slice := s', i := k + 1 } : core.slice.iter.Iter aspis_core.field.M31), out1)))) = ok flow at hh
    split at hh
    · rename_i hge
      have e := Result.ok_injective hh
      subst e
      intro hq; cases hq
    · rename_i hge
      obtain ⟨a, _, hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨sl, _, hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨o1, _, hh⟩ := I1.bind_returns _ _ _ hh
      have e := Result.ok_injective hh
      subst e
      refine ⟨rfl, by change k + 1 ≤ s'.val.length; omega, ?_⟩
      intro j hj hjl
      have hj' : j < k + 1 := hj
      by_cases hjk : j = k
      · subst hjk
        have : ¬ s'.val[j] ≥ aspis_core.field.P := hge
        unfold CanonM31
        simp only [ge_iff_le, UScalar.le_equiv, not_le] at this
        simpa [aspis_core.field.P, P] using this
      · exact hc j (by omega) hjl
  · have hd : s'.val.length ≤ k := by omega
    simp only [slice_iterator_done s' k hd, bind_ok] at hh
    have e := Result.ok_injective hh
    subst e
    intro _ q hq
    obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hq
    exact hc j (by change j < k; omega) hjl

#print axioms fields_loop_canon36
end I3
