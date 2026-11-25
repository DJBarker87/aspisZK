import I3ConstantLimb
import I3PoseidonFullPowerLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def constantColumnValue (weights : Array aspis_core.field.QM31 3#usize)
    (u v w : Array U32 16#usize) (i : Nat) : QM31Exact :=
  absQM31 weights[0]!*baseToQ (absM31 u[i]!)+absQM31 weights[1]!*baseToQ (absM31 v[i]!)+
    absQM31 weights[2]!*baseToQ (absM31 w[i]!)

theorem constant_column_step (platform : I1.PlatformWord64)
    (weights : Array aspis_core.field.QM31 3#usize) (u v w : Array U32 16#usize)
    (before after : Array aspis_core.field.QM31 16#usize) (i next : Usize)
    (hi : i.val<16) (hweights : ∀ q ∈ weights.val, CanonQM31 q)
    (hu : ∀ q ∈ u.val, CanonM31 q) (hv : ∀ q ∈ v.val, CanonM31 q) (hw : ∀ q ∈ w.val, CanonM31 q)
    (hb : ∀ q ∈ before.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body weights u v w before i=
      ok (.cont (after,next))) :
    next.val=i.val+1 ∧ (∀ q ∈ after.val, CanonQM31 q) ∧
    ∀ j : Fin 16, absQM31 after[j.val]! = if j.val=i.val then constantColumnValue weights u v w i.val
      else absQM31 before[j.val]! := by
  unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body at success
  have hcond : i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by
    change i.val<(aspis_statement.poseidon2.POSEIDON2_WIDTH).val
    simpa only [aspis_statement.poseidon2.POSEIDON2_WIDTH,show (16#usize).val=16 from rfl] using hi
  simp only [hcond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨q0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c,hc,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m0,hm0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m1,hm1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cm0,hcm0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m2,hm2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m3,hm3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cm1,hcm1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨updated,hupdate,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have cq0 := I1.array_index_preserves CanonQM31 weights hweights _ q0 h0
  have cq1 := I1.array_index_preserves CanonQM31 weights hweights _ q1 h1
  have cq2 := I1.array_index_preserves CanonQM31 weights hweights _ q2 h2
  have ca := I1.array_index_preserves CanonM31 u hu i a ha
  have cb := I1.array_index_preserves CanonM31 v hv i b hb0
  have cc := I1.array_index_preserves CanonM31 w hw i c hc
  obtain ⟨c0,e0⟩ := returned_total (constant_limb_refines _ _ _ a b c cq0.1.1 cq1.1.1 cq2.1.1 ca cb cc) hm0
  obtain ⟨c1,e1⟩ := returned_total (constant_limb_refines _ _ _ a b c cq0.1.2 cq1.1.2 cq2.1.2 ca cb cc) hm1
  obtain ⟨c2,e2⟩ := returned_total (constant_limb_refines _ _ _ a b c cq0.2.1 cq1.2.1 cq2.2.1 ca cb cc) hm2
  obtain ⟨c3,e3⟩ := returned_total (constant_limb_refines _ _ _ a b c cq0.2.2 cq1.2.2 cq2.2.2 ca cb cc) hm3
  simp only [aspis_core.field.CM31.new] at hcm0 hcm1
  cases Result.ok_injective hcm0
  cases Result.ok_injective hcm1
  let value : aspis_core.field.QM31 := ⟨⟨m0,m1⟩,⟨m2,m3⟩⟩
  have cvalue : CanonQM31 value := ⟨⟨c0,c1⟩,⟨c2,c3⟩⟩
  have evalue : absQM31 value=constantColumnValue weights u v w i.val := by
    unfold constantColumnValue
    have eq0 : q0=weights[0]! := by simpa using I2.index_read weights _ q0 h0
    have eq1 : q1=weights[1]! := by simpa using I2.index_read weights _ q1 h1
    have eq2 : q2=weights[2]! := by simpa using I2.index_read weights _ q2 h2
    rw [←eq0,←eq1,←eq2,
      ←I2.index_read u i a ha,←I2.index_read v i b hb0,←I2.index_read w i c hc]
    ext <;> simp [value,absQM31,absCM31,baseToQ,e0,e1,e2,e3]
  refine ⟨?_,array_update_predicate CanonQM31 before after i value hb cvalue hupdate,?_⟩
  · simpa using I2.wrap_add_small platform i 1#usize (by simp; omega)
  · intro j
    rw [array_update_decode_i3 before after i value hi hupdate j.val,evalue]

#print axioms constant_column_step
end I3
