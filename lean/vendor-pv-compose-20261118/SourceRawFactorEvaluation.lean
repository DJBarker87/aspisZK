import SourceMultilinearFold
import SourcePortScalars

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The digit actually selected by the emitted factor loop. -/
theorem raw_factor_digit (word64 : PlatformWord64) (j : Usize) (shift : U32)
    (hs : shift.val < 64) :
    ((Usize.wrapping_shr j shift) &&& 3#usize).val = j.val / 2^shift.val % 4 := by
  have hand : ∀ a b : Usize, (a &&& b).val = a.val &&& b.val :=
    fun a b => BitVec.toNat_and _ _
  unfold Usize.wrapping_shr
  rw [hand,PVSourcePort.wrapping_shr_nat]
  have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
  rw [hbits,Nat.mod_eq_of_lt hs]
  change (j.val / 2^shift.val) &&& 3 = _
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

/-- Source raw-factor product, symbolic in all rows and all factors. -/
theorem raw_factor_product_evaluation {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (valid : K → Prop) (D : K → Q)
    (mulRef : QM31MulRefinement valid D)
    (factors : Array (Array K 4#usize) 5#usize) (j : Usize)
    (hone : valid aspis_core.field.QM31.ONE)
    (decodeOne : D aspis_core.field.QM31.ONE = 1)
    (hf : ∀ d b, d < 5 → b < 4 → valid factors.val[d]!.val[b]!) :
    ∃ out, weights.raw_factor_product factors j = ok out ∧ valid out ∧
      D out = ∏ d ∈ Finset.range 5, D factors.val[d]!.val[j.val/4^d%4]! := by
  let term : Nat → Q := fun d => D factors.val[d]!.val[j.val/4^d%4]!
  let Inv : K × Usize × U32 → Prop := fun s => valid s.1 ∧ s.2.1.val ≤ 5 ∧
    s.2.2.val = 2*s.2.1.val ∧ D s.1 = ∏ d ∈ Finset.range s.2.1.val, term d
  let Post : K → Prop := fun out => valid out ∧ D out = ∏ d ∈ Finset.range 5, term d
  have step : ∀ s, Inv s → ∃ cf,
      weights.raw_factor_product_loop.body factors j s.1 s.2.1 s.2.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 5-t.2.1.val < 5-s.2.1.val
      | .done out => Post out := by
    rintro ⟨v,d,shift⟩ ⟨hv,hd,hs,hprod⟩
    dsimp only at hd hs hprod
    by_cases hit : d.val < 5
    · have hlt : d < 5#usize := by scalar_tac
      let digit := (Usize.wrapping_shr j shift) &&& 3#usize
      have hdigit : digit.val = j.val/4^d.val%4 := by
        rw [raw_factor_digit word64 j shift (by omega),hs,Nat.pow_mul]
      have hb : digit.val < 4 := by rw [hdigit]; exact Nat.mod_lt _ (by omega)
      have hfl : d.val < factors.length := by simpa using hit
      have hrow : (factors.val[d.val]!).length = 4 := by
        exact Array.length_eq _
      have hidx : Array.index_usize factors d = ok factors.val[d.val]! := by
        simpa only [getElem!_pos factors.val d.val hfl] using array_index factors d hfl
      have hidx2 : Array.index_usize factors.val[d.val]! digit =
          ok factors.val[d.val]!.val[digit.val]! := by
        have hh : digit.val < (factors.val[d.val]!).length := by omega
        simpa only [getElem!_pos (factors.val[d.val]!).val digit.val hh] using
          array_index factors.val[d.val]! digit hh
      obtain ⟨v',he,hv',hD⟩ := mulRef v _ hv (hf d.val digit.val hit hb)
      have hdnext : (Usize.wrapping_add d 1#usize).val = d.val+1 := by
        simpa using add_val word64 d 1#usize (by scalar_tac)
      have hsnext : (U32.wrapping_add shift 2#u32).val = shift.val+2 := by
        rw [U32.wrapping_add_val_eq]
        have h2 : (2#u32).val = 2 := by scalar_tac
        rw [h2,UScalar.size_def,UScalarTy.U32_numBits_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨.cont (v',Usize.wrapping_add d 1#usize,U32.wrapping_add shift 2#u32),?_,?_,?_⟩
      · simp only [weights.raw_factor_product_loop.body,hlt,ite_true,lift,bind_ok,
          hidx,hidx2,he,digit]
      · refine ⟨hv',?_,?_,?_⟩
        · change (Usize.wrapping_add d 1#usize).val ≤ 5
          omega
        · change (U32.wrapping_add shift 2#u32).val =
            2*(Usize.wrapping_add d 1#usize).val
          omega
        · change D v' = ∏ i ∈ Finset.range (Usize.wrapping_add d 1#usize).val, term i
          rw [hdnext,Finset.prod_range_succ,hD,hprod]
          rw [show factors.val[d.val]!.val[digit.val]! =
            factors.val[d.val]!.val[j.val/4^d.val%4]! by rw [hdigit]]
      · change 5-(Usize.wrapping_add d 1#usize).val < 5-d.val
        omega
    · have hnot : ¬ d < 5#usize := by scalar_tac
      have hdeq : d.val = 5 := by omega
      refine ⟨.done v,?_,hv,?_⟩
      · simp only [weights.raw_factor_product_loop.body,hnot,ite_false]
      · simpa only [hdeq] using hprod
  obtain ⟨out,he,hvalid,hresult⟩ := loop_total
    (fun s : K × Usize × U32 => weights.raw_factor_product_loop.body factors j s.1 s.2.1 s.2.2)
    Inv (fun s => 5-s.2.1.val) Post (by
      intro s h
      obtain ⟨cf,hc,hp⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hp
      | done a => exact hp)
    (aspis_core.field.QM31.ONE,0#usize,0#u32) (by
      refine ⟨hone,by scalar_tac,by scalar_tac,?_⟩
      simpa using decodeOne)
  exact ⟨out,he,hvalid,hresult⟩

#print axioms raw_factor_digit
#print axioms raw_factor_product_evaluation
end PVSim.SourceGuard
