import SourceValueV1

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Actual reverse Horner loop to its power-basis polynomial. This consumes
only the two retained arithmetic premises, and does not cover raw QM31.pow. -/
theorem extra_horner_evaluation {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (side : Slice K) (x : K) (hx : ValueCanonical x)
    (hside : ∀ i, i < side.length → ValueCanonical side.val[i]!)
    (hsize : side.length ≤ 1024)
    (hZero : D aspis_core.field.QM31.ZERO = 0) :
    ∃ out, host_semantic.extra_side_loop x side aspis_core.field.QM31.ZERO (Slice.len side) = ok out ∧
      ValueCanonical out ∧ D out = ∑ i ∈ Finset.range side.length, D side.val[i]! * D x ^ i := by
  let partialSum : Nat → Q := fun k => ∑ i ∈ Finset.range k, D side.val[i]! * D x ^ i
  let Inv : K × Usize → Prop := fun s => ValueCanonical s.1 ∧ s.2.val ≤ side.length ∧
    D s.1 * D x ^ s.2.val + partialSum s.2.val = partialSum side.length
  let Post : K → Prop := fun out => ValueCanonical out ∧ D out = partialSum side.length
  have step : ∀ s, Inv s → ∃ cf, host_semantic.extra_side_loop.body x side s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ t.2.val < s.2.val
      | .done out => Post out := by
    rintro ⟨v,k⟩ ⟨hv,hk,hvalue⟩
    dsimp only at hk hvalue
    by_cases hit : 0 < k.val
    · have hgt : k > 0#usize := by scalar_tac
      let idx := Usize.wrapping_sub k 1#usize
      have hidx : idx.val = k.val-1 := by
        simpa only [idx,show (1#usize).val = 1 by scalar_tac] using
          usize_sub_value word64 k 1#usize (by scalar_tac)
      have hi : idx.val < side.length := by omega
      obtain ⟨prod,hprod,hvp,hdp⟩ := mulRef v x hv hx
      obtain ⟨out,hout,hvo,hdo⟩ := addRef prod side.val[idx.val]! hvp (hside idx.val hi)
      have hindex := slice_index_bang side idx hi
      dsimp only [idx] at hindex hout
      refine ⟨.cont (out,idx),?_,?_,by dsimp only; omega⟩
      · simp only [host_semantic.extra_side_loop.body,hgt,ite_true,lift,bind_ok,hprod,hindex,hout]
        rfl
      · refine ⟨hvo,by change idx.val ≤ side.length; omega,?_⟩
        change D out * D x ^ idx.val + partialSum idx.val = partialSum side.length
        rw [hdo,hdp]
        have hsucc : idx.val+1 = k.val := by omega
        calc
          (D v*D x+D side.val[idx.val]!) * D x^idx.val + partialSum idx.val =
              D v*D x^(idx.val+1)+(partialSum idx.val+D side.val[idx.val]!*D x^idx.val) := by
            rw [add_mul,pow_succ]
            ac_rfl
          _ = D v*D x^k.val+partialSum k.val := by
            rw [← hsucc]
            simp only [partialSum,Finset.sum_range_succ]
          _ = partialSum side.length := hvalue
    · have hnot : ¬ k > 0#usize := by scalar_tac
      have hk0 : k.val = 0 := by omega
      refine ⟨.done v,?_,hv,?_⟩
      · simp only [host_semantic.extra_side_loop.body,hnot,ite_false]
      · simpa [hk0,partialSum] using hvalue
  obtain ⟨out,he,hout⟩ := loop_total
    (fun s : K × Usize => host_semantic.extra_side_loop.body x side s.1 s.2)
    Inv (fun s => s.2.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) (aspis_core.field.QM31.ZERO,Slice.len side) (by
        refine ⟨value_zero_canonical,by simp,?_⟩
        simp [hZero])
  exact ⟨out,he,hout⟩

#print axioms extra_horner_evaluation
end PVSim.SourceGuard
