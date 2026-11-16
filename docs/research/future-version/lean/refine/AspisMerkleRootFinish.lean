import AspisMerkleAllLevels

/-! Exact final root comparison after the emitted traversal. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

def rootFinish (root : DigestBytes) (idx : Indices) (val : Digests)
    (n used : Usize) : Result (aspis_r1_cost_probe.multiproof.Counted × Indices × Digests) := do
  if n = 1#usize then
    let i ← Array.index_usize idx 0#usize
    if i = 0#u32 then
      let v ← Array.index_usize val 0#usize
      let equal ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 v root
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done equal used,idx,val)
    else .ok (aspis_r1_cost_probe.multiproof.Counted.Done false used,idx,val)
  else .ok (aspis_r1_cost_probe.multiproof.Counted.Done false used,idx,val)

def rootMatches (root : State) : Live → Bool
  | [(i,d)] => decide (i = 0 ∧ d = root)
  | _ => false

theorem byte_array_eq_exact (a b : DigestBytes) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (stateOf a = stateOf b)) := by
  obtain ⟨equal,sourceEq,post⟩ := result_of_total _ _ (byte_array_eq a b)
  rw [sourceEq]
  have iffEq : a = b ↔ stateOf a = stateOf b :=
    ⟨fun eq => congrArg stateOf eq, fun eq => stateOf_injective eq⟩
  have equalEq : equal = decide (stateOf a = stateOf b) := by
    cases equal <;> simp_all [iffEq]
  rw [equalEq]

theorem rootFinish_model (root : DigestBytes) (idx : Indices) (val : Digests)
    (n used : Usize) (bound : n.val ≤ 22) :
    rootFinish root idx val n used =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done
        (rootMatches (stateOf root) (livePrefix idx val n.val)) used,idx,val) := by
  unfold rootFinish
  by_cases one : n = 1#usize
  · have nv : n.val = 1 := by rw [one]; rfl
    have represented : livePrefix idx val n.val = [(idx.val[0]!.val,stateOf val.val[0]!)] := by
      rw [nv, livePrefix_succ idx val 0 (by decide)]
      simp [livePrefix]
    rw [nv] at represented
    simp only [one, ↓reduceIte]
    rw [fixed_read idx 0#usize (by simp)]
    simp only [show (0#usize).val = 0 by rfl, bind_ok]
    by_cases zero : idx.val[0]! = 0#u32
    · have zi : idx.val[0]!.val = 0 := congrArg UScalar.val zero
      simp only [zero, ↓reduceIte]
      rw [fixed_read val 0#usize (by simp)]
      simp only [show (0#usize).val = 0 by rfl, bind_ok, byte_array_eq_exact]
      simp [bind_ok, represented, rootMatches, zi]
      all_goals simp_all [getElem!_pos, idx.property]
    · have zi : idx.val[0]!.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
      simp only [zero, ↓reduceIte]
      simp only [show (1#usize).val = 1 by rfl]
      rw [represented]
      simp [rootMatches, zi]
      all_goals simp_all [getElem!_pos, idx.property]
  · have nv : n.val ≠ 1 := fun h => one (UScalar.eq_of_val_eq (by simpa using h))
    simp only [one, ↓reduceIte]
    have len := livePrefix_length idx val n.val bound
    cases live : livePrefix idx val n.val with
    | nil => simp [live, rootMatches]
    | cons head tail =>
      cases tail with
      | nil => simp [live] at len; omega
      | cons head' tail => simp [live, rootMatches]

#print axioms byte_array_eq_exact
#print axioms rootFinish_model
end AspisRefine.Merkle
end
