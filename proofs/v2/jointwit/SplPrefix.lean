import funds11.NonVacuity

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Funds2.RuntimeRows24 Funds2.MarkerUniqueness24 Funds5 Funds5P Funds10
open Funds11 Funds11.NonVacuity Compose.Step3 Compose.Step3.Capture
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Read the lengths from the array types, including the staged proof. -/
theorem snapshot_length (i : Slot) : (contents i).val.length ≠ 48 := by
  unfold contents
  split <;> rw [Array.val_to_slice, Array.property] <;> decide

/-- The capture extends the 19 input accounts by empty data everywhere else. -/
theorem no_marker (s : PoolPubkeyBytesRow) (p k : PK) :
    ¬ MarkerOccupied24 p (initial s) k := by
  rintro ⟨_, len, _⟩
  by_cases h : ∃ i, keyAt s i = k
  · obtain ⟨i, rfl⟩ := h
    rw [lookup] at len
    exact snapshot_length i len
  · simp only [initial, Function.extend, dite_eq_right h] at len
    exact (by decide : (0 : Nat) ≠ 48) len

/-- Any history ending at the literal capture has an empty spend log. -/
theorem snapshot_spends {p sys cb rb cl start es} {spec : VaultCustodySpec p}
    (s : PoolPubkeyBytesRow) (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valid : spec.valid) (inv : spec.invariant start)
    (hist : PhysicalHistoryW24 p sys spec cb cl start (initial s) es) :
    logOf es = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨k, _, occ⟩ := (physical_custody_w24 sdk valid inv hist).occupied q hq
  exact no_marker s p k occ

/-- The transfer in the prefix would leave an occupied marker through the
second checkpoint and the external credit. -/
theorem no_step12 {cb rb cl} (s : PoolPubkeyBytesRow) {inc : PK}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl) :
    IsEmpty (Step12Prefix (cb := cb) (cl := cl) s inc) := by
  refine ⟨fun pre => ?_⟩
  have transfer := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 pre.stepTransfer)
  have checkpoint := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 pre.stepCk1)
  have spent := (transfer.2.2 pre.qTransfer (List.mem_singleton_self _)).2.2
  obtain ⟨k, _, own, len, nz⟩ := spent.mono checkpoint.2.1
  obtain ⟨owner, same, _⟩ := pre.stepNonPoolAtom k own
  apply no_marker s (pk s program) k
  exact ⟨owner, by rw [same]; exact len, by rw [same]; exact nz⟩

#print axioms snapshot_length
#print axioms no_marker
#print axioms snapshot_spends
#print axioms no_step12
end V2.JointWitness
