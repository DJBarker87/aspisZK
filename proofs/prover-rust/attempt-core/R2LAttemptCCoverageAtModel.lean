import R2LAttemptCCoverageAt
import R2LAttemptCEarlyMle
import SourceSparseStep

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The coverage loop's decreasing shift is the same MSB-first bit used by
sparse evaluation. This is symbolic in the physical row. -/
theorem coverage_at_bit (platform : PlatformWord64) (row i : Usize) (shift : U32)
    (hi : i.val < 10) (hs : shift.val = 10-i.val) :
    (Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize).val =
      row.val / 2^(9-i.val) % 2 := by
  let k := U32.ofNatCore i.val (by scalar_tac)
  have hk : k.val=i.val := rfl
  have same : U32.wrapping_sub shift 1#u32 =
      U32.wrapping_sub (U32.wrapping_sub 10#u32 1#u32) k := by
    apply UScalar.eq_of_val_eq
    rw [PVSourcePort.M31.wrap_sub_val shift 1#u32 (by change 1≤shift.val; omega)]
    rw [PVSourcePort.M31.wrap_sub_val (U32.wrapping_sub 10#u32 1#u32) k (by
      change i.val≤9;omega)]
    change shift.val-1=9-i.val
    omega
  rw [same]
  simpa only [hk,show (10#u32).val=10 from rfl,show 10-1=9 from rfl] using sparse_prefix_bit platform row 10#u32 k (by decide) (by change i.val<10;exact hi)

/-- The single actual multiply returns canonically and contributes precisely
one native binary factor. No assumption about its return is retained. -/
theorem coverage_at_value (platform : PlatformWord64) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (row i : Usize) (shift : U32) (v : K)
    (cv : ValueCanonical v) (hi : i.val<10) (hs : shift.val=10-i.val) :
    ∃ out, coverageAtValue alpha row v i shift=ok out ∧ ValueCanonical out ∧
      absQM31 out=absQM31 v * nativeBinaryFactor absQM31 alpha i.val (row.val/2^(9-i.val)%2) := by
  let bit := Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize
  have hb : bit.val=row.val/2^(9-i.val)%2 := coverage_at_bit platform row i shift hi hs
  have hz : bit=0#usize ↔ row.val/2^(9-i.val)%2=0 := by
    constructor
    · intro h;rw [←hb,h];rfl
    · intro h;apply UScalar.eq_of_val_eq;rw [hb,h];rfl
  by_cases zero : bit=0#usize
  · obtain ⟨hc,cc⟩ := native_complement_canonical platform alpha.val[i.val]! (ca _ hi)
    obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines v (nativeComplement alpha.val[i.val]!) cv cc
    refine ⟨out,?_,co,?_⟩
    · unfold coverageAtValue
      simp only [Array.getElem!_Nat_eq]
      change (do
        let factor ← if bit=0#usize then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE alpha.val[i.val]! else ok alpha.val[i.val]!
        aspis_core.field.QM31.mul v factor)=ok out
      rw [if_pos zero,hc,bind_ok,ho]
    · simpa only [nativeBinaryFactor,if_pos (hz.mp zero)] using eo
  · obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines v alpha.val[i.val]! cv (ca _ hi)
    refine ⟨out,?_,co,?_⟩
    · unfold coverageAtValue
      simp only [Array.getElem!_Nat_eq]
      change (do
        let factor ← if bit=0#usize then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE alpha.val[i.val]! else ok alpha.val[i.val]!
        aspis_core.field.QM31.mul v factor)=ok out
      rw [if_neg zero,bind_ok,ho]
    · simpa only [nativeBinaryFactor,if_neg (fun h => zero (hz.mpr h))] using eo

/-- Complete returningness and scalar formula of the emitted coverage MLE.
The physical row is arbitrary; the loop never indexes by it. -/
theorem coverage_at_binary (platform : PlatformWord64) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (row : Usize) :
    ∃ out, prover.guard3.coverage_at alpha row=ok out ∧ ValueCanonical out ∧
      absQM31 out=binaryEvaluationWeight 10 (nativeBinaryFactor absQM31 alpha) row.val := by
  let term := fun i => nativeBinaryFactor absQM31 alpha i (row.val/2^(9-i)%2)
  let Inv : K × Usize × U32 → Prop := fun s => ValueCanonical s.1 ∧ s.2.1.val≤10 ∧
    s.2.2.val=10-s.2.1.val ∧ absQM31 s.1=∏ i ∈ Finset.range s.2.1.val, term i
  let Post := fun out => ValueCanonical out ∧ absQM31 out=∏ i ∈ Finset.range 10, term i
  have step : ∀ s, Inv s → ∃ cf,
      prover.guard3.coverage_at_loop.body alpha row s.1 s.2.1 s.2.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 10-t.2.1.val<10-s.2.1.val
      | .done out => Post out := by
    rintro ⟨v,i,shift⟩ ⟨cv,hi,hs,hprod⟩
    dsimp only at hi hs hprod
    by_cases hit : i.val<10
    · obtain ⟨out,ho,co,eo⟩ := coverage_at_value platform alpha ca row i shift v cv hit hs
      have hn := indexed_usize_progress platform 10 (by decide) i hit
      have hshift : (U32.wrapping_sub shift 1#u32).val=shift.val-1 :=
        PVSourcePort.M31.wrap_sub_val shift 1#u32 (by change 1≤shift.val;omega)
      refine ⟨.cont (out,Usize.wrapping_add i 1#usize,U32.wrapping_sub shift 1#u32),?_,?_,?_⟩
      · simp only [guard3_coverage_at_body_spec,show i<10#usize from hit,ite_true,ho,bind_ok]
      · refine ⟨co,?_,?_,?_⟩
        · change (Usize.wrapping_add i 1#usize).val≤10;omega
        · change (U32.wrapping_sub shift 1#u32).val=10-(Usize.wrapping_add i 1#usize).val;omega
        · change absQM31 out=∏ j ∈ Finset.range (Usize.wrapping_add i 1#usize).val, term j
          rw [hn,Finset.prod_range_succ,eo,hprod]
      · change 10-(Usize.wrapping_add i 1#usize).val<10-i.val;omega
    · refine ⟨.done v,?_,cv,?_⟩
      · simp only [guard3_coverage_at_body_spec,show ¬i<10#usize from hit,ite_false]
      · have he : i.val=10 := by omega
        simpa only [he] using hprod
  obtain ⟨out,ho,co,eo⟩ := loop_total
    (fun s : K × Usize × U32 => prover.guard3.coverage_at_loop.body alpha row s.1 s.2.1 s.2.2)
    Inv (fun s => 10-s.2.1.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv)
    (aspis_core.field.QM31.ONE,0#usize,10#u32) (by
      refine ⟨value_one_canonical,by decide,rfl,?_⟩
      simp [absQM31_one])
  exact ⟨out,ho,co,eo⟩

/-- Model attachment of coverage_at on every physical row. -/
theorem coverage_at_mle (platform : PlatformWord64) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (row : Usize) (hr : row.val<1024) :
    ∃ out, prover.guard3.coverage_at alpha row=ok out ∧ ValueCanonical out ∧
      iota (absQM31 out)=PTOP.EarlyRows.mleL (decodedPoint alpha)
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1) := by
  obtain ⟨out,ho,co,eo⟩ := coverage_at_binary platform alpha ca row
  exact ⟨out,ho,co,by rw [eo];exact native_binary_mle platform alpha ca ⟨row.val,hr⟩⟩

#print axioms coverage_at_bit
#print axioms coverage_at_value
#print axioms coverage_at_binary
#print axioms coverage_at_mle
end PTOP.R2L.C
end
