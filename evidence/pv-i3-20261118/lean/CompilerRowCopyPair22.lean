import CompilerRowCopyHelperLoop22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Side sum of a two-slot endpoint pair: the model helper terms of its two slots. -/
def pairT (chi : QM31Exact) (v : Array aspis_core.field.QM31 2#usize) (w : Array aspis_core.field.M31 2#usize) :
    QM31Exact :=
  copyHelperTerm chi (absQM31 v[0]!) (baseToQ (absM31 w[0]!))+copyHelperTerm chi (absQM31 v[1]!) (baseToQ (absM31 w[1]!))

theorem arr2_length {α : Type} (a : Array α 2#usize) : a.length=2 := by
  have h := a.property
  simpa [Array.length] using h

theorem copyHelperTerm_zero_weight {F : Type*} [Field F] (chi v : F) : copyHelperTerm chi v 0=0 := by
  simp [copyHelperTerm]

theorem baseToQ_zero_of (m : aspis_core.field.M31) (h : absM31 m=0) : baseToQ (absM31 m)=0 := by
  rw [h]; exact map_zero _

theorem pairT_update (chi : QM31Exact) (v v' : Array aspis_core.field.QM31 2#usize)
    (w w' : Array aspis_core.field.M31 2#usize) (found : Usize) (q : aspis_core.field.QM31)
    (weight : aspis_core.field.M31) (hf : found.val<2) (hz : absM31 w[found.val]! = 0)
    (hv : Array.update v found q=ok v') (hw : Array.update w found weight=ok w') :
    pairT chi v' w'=pairT chi v w+copyHelperTerm chi (absQM31 q) (baseToQ (absM31 weight)) := by
  have lv := arr2_length v
  have lw := arr2_length w
  have hz' := baseToQ_zero_of w[found.val]! hz
  unfold pairT
  have hfc : found.val=0 ∨ found.val=1 := by omega
  rcases hfc with h0 | h1
  · have a0 := I2.update_read_written v v' found q (by omega) hv
    have b0 := I2.update_read_written w w' found weight (by omega) hw
    have a1 := I2.update_read_frame v v' found q 1 (by omega) hv
    have b1 := I2.update_read_frame w w' found weight 1 (by omega) hw
    rw [h0] at a0 b0 hz'
    rw [a0,b0,a1,b1,hz',copyHelperTerm_zero_weight]
    ring
  · have a0 := I2.update_read_frame v v' found q 0 (by omega) hv
    have b0 := I2.update_read_frame w w' found weight 0 (by omega) hw
    have a1 := I2.update_read_written v v' found q (by omega) hv
    have b1 := I2.update_read_written w w' found weight (by omega) hw
    rw [h1] at a1 b1 hz'
    rw [a0,b0,a1,b1,hz',copyHelperTerm_zero_weight]
    ring

theorem m31_abs_zero_iff22 (m : aspis_core.field.M31) (hm : CanonM31 m) : absM31 m=0 ↔ m=0#u32 := by
  constructor
  · intro he
    have heq : m=aspis_core.field.M31.ZERO :=
      absM31_injective_on m aspis_core.field.M31.ZERO hm m31_zero_canon
        (by simpa only [absM31_zero] using he)
    simpa only [aspis_core.field.M31.ZERO] using heq
  · intro he
    subst m
    simp [absM31]

theorem m31_eq_zero_decide (m : aspis_core.field.M31) (hm : CanonM31 m) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq m aspis_core.field.M31.ZERO=ok (decide (absM31 m=0)) := by
  have hz := m31_abs_zero_iff22 m hm
  have h0 : absM31 (0#u32)=0 := by simp [absM31]
  by_cases h : m=0#u32
  · have h' : absM31 m=0 := hz.mpr h
    simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,aspis_core.field.M31.ZERO,h,h',h0]
  · have h' : ¬absM31 m=0 := fun e => h (hz.mp e)
    simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,aspis_core.field.M31.ZERO,h,h']

/-- The emitted first-zero-weight search on canonical weights. -/
theorem first_zero_weight_spec (weights : Array aspis_core.field.M31 2#usize)
    (hw : ∀ y ∈ weights.val, CanonM31 y) (o : Option Usize)
    (success : aspis_statement.pool_v1.pair_forest_trace.first_zero_weight weights=ok o) (found : Usize)
    (hfound : o=some found) : found.val<2 ∧ absM31 weights[found.val]! = 0 := by
  unfold aspis_statement.pool_v1.pair_forest_trace.first_zero_weight at success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  have em := I2.index_read weights 0#usize m hm
  have cm := I1.array_index_preserves CanonM31 weights hw 0#usize m hm
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  have hbb : b=decide (absM31 m=0) := Result.ok_injective (hb.symm.trans (m31_eq_zero_decide m cm))
  subst hbb
  by_cases h0 : absM31 m=0
  · simp only [h0,decide_true,↓reduceIte] at success
    have := Result.ok_injective success
    rw [hfound] at this
    have hfe : found=0#usize := (Option.some.inj this).symm
    subst hfe
    refine ⟨by decide,?_⟩
    rw [em] at h0
    exact h0
  · simp only [h0,decide_false,Bool.false_eq_true,↓reduceIte] at success
    obtain ⟨m1,hm1,success⟩ := I1.bind_returns _ _ _ success
    have em1 := I2.index_read weights 1#usize m1 hm1
    have cm1 := I1.array_index_preserves CanonM31 weights hw 1#usize m1 hm1
    obtain ⟨b1,hb1,success⟩ := I1.bind_returns _ _ _ success
    have hbb1 : b1=decide (absM31 m1=0) := Result.ok_injective (hb1.symm.trans (m31_eq_zero_decide m1 cm1))
    subst hbb1
    by_cases h1 : absM31 m1=0
    · simp only [h1,decide_true,↓reduceIte] at success
      have := Result.ok_injective success
      rw [hfound] at this
      have hfe : found=1#usize := (Option.some.inj this).symm
      subst hfe
      refine ⟨by decide,?_⟩
      rw [em1] at h1
      exact h1
    · simp only [h1,decide_false,Bool.false_eq_true,↓reduceIte] at success
      have := Result.ok_injective success
      rw [hfound] at this
      simp at this

#print axioms pairT_update
#print axioms first_zero_weight_spec
end I3
