import I3BaseLimbUpdate
import I3ArrayMutReadback
import I3PoseidonPower
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem base_power_cell
    (before after : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (lane : Usize) (q old reread powered : aspis_core.field.QM31) (c m : aspis_core.field.M31)
    (back : aspis_core.field.QM31 → Array aspis_core.field.QM31 16#usize)
    (hl : lane.val<16) (cb : ∀ y ∈ before.val, CanonQM31 y) (cc : ∀ y ∈ constants.val, CanonM31 y)
    (read : Array.index_usize before lane=ok q) (readc : Array.index_usize constants lane=ok c)
    (add : aspis_core.field.M31.add q.c0.a c=ok m)
    (hmut : Array.index_mut_usize before lane=ok (old,back))
    (readnew : Array.index_usize (back (replaceBaseLimb old m)) lane=ok reread)
    (power : aspis_statement.state_only_poseidon.pow5 reread=ok powered)
    (write : Array.update (back (replaceBaseLimb old m)) lane powered=ok after) :
    (∀ y ∈ after.val, CanonQM31 y) ∧ ∀ j : Fin 16, absQM31 after[j.val]! =if j.val=lane.val then
      (absQM31 before[lane.val]!+baseToQ (absM31 constants[lane.val]!))^5 else absQM31 before[j.val]! := by
  have hlen : lane.val<before.length := by simpa only [Array.length,Array.property,show (16#usize).val=16 from rfl] using hl
  obtain ⟨eold,hwrite⟩ := array_mut_back_update before lane old (replaceBaseLimb old m) back hlen hmut
  have eq : old=q := eold.trans (I2.index_read before lane q read).symm
  have cq := I1.array_index_preserves CanonQM31 before cb lane q read
  have cc' := I1.array_index_preserves CanonM31 constants cc lane c readc
  obtain ⟨cm,em⟩ := returned_total (m31_add_refines q.c0.a c cq.1.1 cc') add
  have cold : CanonQM31 old := by rw [eq]; exact cq
  have cnew := replaceBaseLimb_canonical old m cold cm
  have changed := array_update_predicate CanonQM31 before (back (replaceBaseLimb old m)) lane (replaceBaseLimb old m) cb cnew hwrite
  have ereread : reread=replaceBaseLimb old m :=
    (I2.index_read _ lane reread readnew).trans (I2.update_read_written before _ lane (replaceBaseLimb old m) hlen hwrite)
  have creread : CanonQM31 reread := by rw [ereread]; exact cnew
  obtain ⟨cp,ep⟩ := returned_total (poseidon_pow5_refines reread creread) power
  have edecode : absQM31 (replaceBaseLimb old m)=absQM31 before[lane.val]!+baseToQ (absM31 constants[lane.val]!) := by
    rw [eq,replaceBaseLimb_decode q c m em,I2.index_read before lane q read,I2.index_read constants lane c readc]
  refine ⟨array_update_predicate CanonQM31 _ after lane powered changed cp write,?_⟩
  intro j
  rw [array_update_decode_i3 _ after lane powered hl write j.val]
  by_cases hj : j.val=lane.val
  · rw [ite_eq_left hj,ep,ereread,edecode,ite_eq_left hj]
  · rw [ite_eq_right hj,array_update_decode_i3 before _ lane (replaceBaseLimb old m) hl hwrite j.val,ite_eq_right hj,ite_eq_right hj]

#print axioms base_power_cell
end I3
