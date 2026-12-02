import AspisHonestMembershipTrace
import AspisHonestAssetTrace
import R1InputPair

/-! The chosen spend's membership chain is now part of one trace with the
five previously constructed families. Anchor binding is proved at its actual
address. The input pair is the canonical first-slot spend with an empty second slot.
Full public-digest and copy-family closure are not asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestLinkedTrace
open R0P
abbrev K := HonestSpend.M31

def trace (d : HonestSpend.Data) : Trace K :=
  HonestMembershipTrace.trace (HonestSpend.statement d)
    (HonestValueTrace.putValues (HonestAssetTrace.seed d))
    (HonestSpend.inputCommitment d) HonestSpend.path

theorem late_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace d c b = HonestValueTrace.putValues (HonestAssetTrace.seed d) c b := by
  rw [trace, HonestMembershipTrace.preserves_late _ _ _ _ _ _ (by omega),
    HonestPathTrace.preserves_values _ _ _ _ _ hb]

theorem value_holds (d : HonestSpend.Data) : Holds valueFamily (HonestSpend.statement d) (trace d) := by
  have hv := (value_holds_rows_iff (HonestSpend.statement d)
    (HonestValueTrace.putValues (HonestAssetTrace.seed d))).mp
    (HonestValueTrace.value_holds _ _ rfl)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (trace d) b =
        rowOpenings (HonestValueTrace.putValues (HonestAssetTrace.seed d)) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (trace d) 1014 =
        rowOpenings (HonestValueTrace.putValues (HonestAssetTrace.seed d)) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_read d 0 1014 (by decide), late_read d 1 1014 (by decide),
      late_read d 2 1014 (by decide)] using hv.2.2.1
  · simpa only [late_read d 0 1015 (by decide), late_read d 1 1015 (by decide)] using hv.2.2.2

theorem asset_cells (d : HonestSpend.Data) : trace d 1 44 = d.asset ∧ trace d 1 508 = d.asset := by
  have hv : (HonestSpend.statement d).variant = .withdrawal := rfl
  simp [trace, HonestMembershipTrace.trace, HonestNodeTrace.trace, HonestNodeTrace.seed,
    HonestScheduleTrace.trace, HonestPoseidonTrace.fill, HonestScheduleTrace.seed,
    HonestPathTrace.fill, HonestValueTrace.putValues, ScheduleNode, ScheduleAbsorbs,
    HonestAssetTrace.seed, hv]

theorem asset_holds (d : HonestSpend.Data) : Holds assetFamily (HonestSpend.statement d) (trace d) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cells d).1, (asset_cells d).2, ?_, ?_⟩
  · intro h
    change Variant.withdrawal = Variant.privateTransfer at h
    cases h
  · intro _ amount hr
    change some 1 = some amount at hr
    have he : amount = 1 := (Option.some.inj hr).symm
    subst amount
    rw [late_read _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]

/-- The old five-family conjunction now uses the actual membership digests. -/
theorem five_families (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d) :=
  ⟨value_holds d, HonestMembershipTrace.path_holds _ _ _ _,
    HonestScheduleTrace.schedule_holds _ _, HonestScheduleTrace.poseidon_holds _ _, asset_holds d⟩

theorem anchor_binding (d : HonestSpend.Data) (i : Fin 8) :
    trace d (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i :=
  HonestMembershipTrace.chosen_anchor d _ i

/-- Occupancy addresses describe second slots; both are empty in this withdrawal. -/
theorem empty_cell (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : b = 1017 ∨ b = 1018) : trace d c b = 0 := by
  rcases hb with rfl | rfl
  all_goals rw [late_read _ _ _ (by decide)]
  all_goals simp [HonestValueTrace.putValues, HonestAssetTrace.seed]

theorem occupancy_holds (d : HonestSpend.Data) :
    Holds occupancyFamily (HonestSpend.statement d) (trace d) := by
  rw [occupancy_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp [empty_cell d _ b hb]
  · simp [empty_cell d _ 1017 (Or.inl rfl)]
  · exact empty_cell d 0 1018 (Or.inr rfl)

theorem input_first (d : HonestSpend.Data) :
    AspisR1.AppendNode.left (trace d) 4 = HonestSpend.inputCommitment d := by
  have hl : HonestMembershipTrace.left (HonestSpend.inputCommitment d) HonestSpend.path 4 =
      HonestSpend.inputCommitment d := by
    simp [HonestMembershipTrace.left, HonestMembershipTrace.level,
      HonestMembershipTrace.current, HonestSpend.path, merkleRootAux]
  funext i
  have ha := congrFun (HonestNodeTrace.absorption_read (HonestSpend.statement d)
    (HonestPathTrace.fill (HonestValueTrace.putValues (HonestAssetTrace.seed d))
      (HonestMembershipTrace.current (HonestSpend.inputCommitment d) HonestSpend.path) HonestSpend.path)
    (HonestMembershipTrace.left (HonestSpend.inputCommitment d) HonestSpend.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitment d) HonestSpend.path)
    4 (by change (4 ≤ 4 ∧ 4 < 25) ∨ (33 ≤ 4 ∧ 4 < 57); omega)) ⟨i.val, by omega⟩
  rw [dite_eq_left i.isLt, hl] at ha
  exact ha

/-- Chosen commitment in the first slot, with the exact empty second slot.
There is no nonzero-commitment-limb requirement for this selected slot. -/
theorem chosen_pair (d : HonestSpend.Data) :
    AspisR1.InputPair.leaf (trace d) =
      AspisPool.V7PairLeafOccupancy.singleOutputPair (HonestSpend.inputCommitment d) := by
  have hs : (fun i : Fin 8 => trace d ⟨2+i.val, by omega⟩ 1017) = fun _ => 0 :=
    funext (fun i => empty_cell d _ 1017 (Or.inl rfl))
  unfold AspisR1.InputPair.leaf
  rw [input_first, hs, empty_cell d 0 1017 (Or.inl rfl), empty_cell d 1 1017 (Or.inl rfl)]
  rfl

theorem six_families (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d) ∧
    Holds occupancyFamily (HonestSpend.statement d) (trace d) := by
  obtain ⟨hv, hp, hs, hpo, ha⟩ := five_families d
  exact ⟨hv, hp, hs, hpo, ha, occupancy_holds d⟩

#print axioms late_read
#print axioms value_holds
#print axioms asset_cells
#print axioms asset_holds
#print axioms five_families
#print axioms anchor_binding
#print axioms empty_cell
#print axioms occupancy_holds
#print axioms input_first
#print axioms chosen_pair
#print axioms six_families
end AspisRefine.HonestLinkedTrace
