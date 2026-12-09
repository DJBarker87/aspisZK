import AspisHonestSpendG
import AspisHonestLinkedTrace
import AspisHonestValueTraceFeeW16

/-! W1 step 2: the linked trace of a general withdrawal (`HonestSpend.DataG`): the witness's own
membership path, and row 1017 written as `pair_trace.rs` `write_occupancy` writes the input pair
witness with `Some(selected_second)`:
column 0 the second slot's occupancy bit, column 1 its occupancy inverse, columns 2..9 the second
commitment, column 10 the selected side (1 when the second slot is spent). Every other cell is the
fee-F value region (`putValuesOf`), unchanged.

Proved: the value, path, schedule, Poseidon, asset and occupancy families, the anchor cell, and
that the trace's input pair (`InputPair.leaf`) is the witness's pair. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestLinkedTrace
open R0P HonestSpend AspisPool.V7PairLeafOccupancy

section general
variable (g : DataG)

/-- Row 1017 as `write_occupancy` fills it for the input pair. -/
def putPairG (A : Trace K) : Trace K := fun c b =>
  if b.val = 1017 then
    if c.val = 0 then g.pair.secondOccupied
    else if c.val = 1 then g.pair.secondOccupancyInverse
    else if h : 2 ≤ c.val ∧ c.val < 10 then g.pair.secondCommitment ⟨c.val - 2, by omega⟩
    else if c.val = 10 then (if (g.path 0).1 then 1 else 0)
    else A c b
  else A c b

def innerG : Trace K :=
  putPairG g (HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d))

def traceG : Trace K :=
  HonestMembershipTrace.trace (statementG g) (innerG g) (inputCommitmentF g.d g.f g.v) g.path

theorem late_readG (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    traceG g c b = innerG g c b := by
  rw [traceG, HonestMembershipTrace.preserves_late _ _ _ _ _ _ (by omega),
    HonestPathTrace.preserves_values _ _ _ _ _ hb]

theorem late_readV (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) (hne : b.val ≠ 1017) :
    traceG g c b =
      HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d) c b := by
  rw [late_readG g c b hb, innerG, putPairG, if_neg hne]

theorem value_holdsG : Holds valueFamily (statementG g) (traceG g) := by
  have hv := (value_holds_rows_iff (statementG g)
    (HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d))).mp
    (HonestValueTrace.value_holds_of _ _ _ _ _ g.v.input_lt g.v.cons)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (traceG g) b = rowOpenings
        (HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d)) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_readV <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (traceG g) 1014 = rowOpenings
        (HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d)) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_readV <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_readV g 0 1014 (by decide) (by decide), late_readV g 1 1014 (by decide) (by decide),
      late_readV g 2 1014 (by decide) (by decide)] using hv.2.2.1
  · simpa only [late_readV g 0 1015 (by decide) (by decide), late_readV g 1 1015 (by decide) (by decide)]
      using hv.2.2.2

theorem asset_cellsG : traceG g 1 44 = g.d.asset ∧ traceG g 1 508 = g.d.asset := by
  have hv : (statementG g).variant = .withdrawal := rfl
  simp [traceG, innerG, putPairG, HonestMembershipTrace.trace, HonestNodeTrace.trace,
    HonestNodeTrace.seed, HonestScheduleTrace.trace, HonestPoseidonTrace.fill,
    HonestScheduleTrace.seed, HonestPathTrace.fill, HonestValueTrace.putValuesOf, ScheduleNode,
    ScheduleAbsorbs, HonestAssetTrace.seed, hv]

theorem asset_holdsG : Holds assetFamily (statementG g) (traceG g) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cellsG g).1, (asset_cellsG g).2, ?_, ?_⟩
  · intro h
    change Variant.withdrawal = Variant.privateTransfer at h
    cases h
  · intro _ amount hr
    change some (g.v.output : K) = some amount at hr
    rw [late_readV g 10 1010 (by decide) (by decide),
      HonestValueTrace.cell_base10 _ _ _ _ 10 1010 (by decide) rfl, ← Option.some.inj hr]
    simp [HonestValueTrace.valAt]

theorem five_familiesG :
    Holds valueFamily (statementG g) (traceG g) ∧
    Holds pathFamily (statementG g) (traceG g) ∧
    Holds scheduleFamily (statementG g) (traceG g) ∧
    Holds poseidonScalarFamily (statementG g) (traceG g) ∧
    Holds assetFamily (statementG g) (traceG g) :=
  ⟨value_holdsG g, HonestMembershipTrace.path_holds _ _ _ _,
    HonestScheduleTrace.schedule_holds _ _, HonestScheduleTrace.poseidon_holds _ _,
    asset_holdsG g⟩

theorem anchor_bindingG (i : Fin 8) :
    traceG g (i.castAdd 21) 907 = (statementG g).anchor i :=
  HonestMembershipTrace.anchor_output _ _ _ _ i

/-- Row 1017 cells, as written by `write_occupancy`. -/
theorem pair_cellG (c : Fin 29) :
    traceG g c 1017 =
      if c.val = 0 then g.pair.secondOccupied
      else if c.val = 1 then g.pair.secondOccupancyInverse
      else if h : 2 ≤ c.val ∧ c.val < 10 then g.pair.secondCommitment ⟨c.val - 2, by omega⟩
      else if c.val = 10 then (if (g.path 0).1 then 1 else 0)
      else HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
        (HonestAssetTrace.seed g.d) c 1017 := by
  rw [late_readG g c 1017 (by decide), innerG, putPairG,
    if_pos (show (1017 : Fin 1024).val = 1017 from rfl)]

theorem occ_cellG : traceG g 0 1017 = g.pair.secondOccupied := by
  rw [pair_cellG]; rfl

theorem inv_cellG : traceG g 1 1017 = g.pair.secondOccupancyInverse := by
  rw [pair_cellG]; rfl

theorem commitment_cellG (lane : Fin 8) :
    traceG g ⟨2+lane.val, by omega⟩ 1017 = g.pair.secondCommitment lane := by
  rw [pair_cellG]
  have h0 : ¬ (2+lane.val = 0) := by omega
  have h1 : ¬ (2+lane.val = 1) := by omega
  simp only [Fin.val_mk, h0, h1, if_false, dite_eq_left (show 2 ≤ 2+lane.val ∧ 2+lane.val < 10 by omega)]
  congr 1
  apply Fin.ext
  simp

theorem side_cellG : traceG g 10 1017 = if (g.path 0).1 then 1 else 0 := by
  rw [pair_cellG]; rfl

/-- Row 1018 is empty in the columns occupancy reads (0..9). -/
theorem output_emptyG (c : Fin 29) (hc : c.val < 10) : traceG g c 1018 = 0 := by
  have hn : ¬ (10 ≤ c.val) := by omega
  have h11 : c.val < 11 := by omega
  rw [late_readV g c 1018 (by decide) (by decide)]
  simp [HonestValueTrace.putValuesOf, HonestAssetTrace.seed, hn, h11]

theorem occupancy_holdsG : Holds occupancyFamily (statementG g) (traceG g) := by
  obtain ⟨v1, v2, v3, v4⟩ := g.valid
  rw [occupancy_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases hb with rfl | rfl
    · have h9 : traceG g 9 1017 = g.pair.secondSentinel := commitment_cellG g 7
      rw [occ_cellG, inv_cellG, h9]
      refine ⟨v1, sub_eq_zero.mpr v2, v3, fun lane => ?_⟩
      rw [commitment_cellG]
      exact v4 lane
    · have z : ∀ c : Fin 29, c.val < 10 → traceG g c 1018 = 0 := output_emptyG g
      rw [z 0 (by decide), z 1 (by decide), z 9 (by decide)]
      refine ⟨by ring, by ring, by ring, fun lane => ?_⟩
      rw [z ⟨2+lane.val, by omega⟩ (by show 2 + lane.val < 10; have := lane.isLt; omega)]
      ring
  · rw [side_cellG, occ_cellG]
    have hs := g.spendable
    cases hb : (g.path 0).1
    · simp
    · rw [hb, second_slot_spendable_iff] at hs
      rw [hs]
      simp
  · exact output_emptyG g 0 (by decide)

/-- The membership level-0 left input is the pair's first commitment, in both slot choices. -/
theorem left_level0G :
    HonestMembershipTrace.left (inputCommitmentF g.d g.f g.v) g.path 4 = g.pair.firstCommitment := by
  have hs := g.sibling
  have hc := g.selected
  have hl : HonestMembershipTrace.level 4 = 0 := by decide
  simp only [HonestMembershipTrace.left, hl, HonestMembershipTrace.current]
  change (if (g.path 0).1 then (g.path 0).2 else inputCommitmentF g.d g.f g.v) = _
  unfold PairLeaf.selectedCommitment at hc
  cases hb : (g.path 0).1
  · rw [hb] at hc
    simpa using hc.symm
  · rw [hb] at hs
    simpa using hs

theorem input_firstG :
    AspisR1.AppendNode.left (traceG g) 4 = g.pair.firstCommitment := by
  funext i
  have ha := congrFun (HonestNodeTrace.absorption_read (statementG g)
    (HonestPathTrace.fill (innerG g)
      (HonestMembershipTrace.current (inputCommitmentF g.d g.f g.v) g.path) g.path)
    (HonestMembershipTrace.left (inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (inputCommitmentF g.d g.f g.v) g.path)
    4 (by change (4 ≤ 4 ∧ 4 < 25) ∨ (33 ≤ 4 ∧ 4 < 57); omega)) ⟨i.val, by omega⟩
  rw [dite_eq_left i.isLt, left_level0G] at ha
  exact ha

/-- The trace's input pair is the witness's pair leaf (either slot, occupied or empty). -/
theorem chosen_pairG : AspisR1.InputPair.leaf (traceG g) = g.pair := by
  have hs : (fun i : Fin 8 => traceG g ⟨2+i.val, by omega⟩ 1017) = g.pair.secondCommitment :=
    funext (commitment_cellG g)
  unfold AspisR1.InputPair.leaf
  rw [input_firstG, hs, occ_cellG, inv_cellG]

theorem six_familiesG :
    Holds valueFamily (statementG g) (traceG g) ∧
    Holds pathFamily (statementG g) (traceG g) ∧
    Holds scheduleFamily (statementG g) (traceG g) ∧
    Holds poseidonScalarFamily (statementG g) (traceG g) ∧
    Holds assetFamily (statementG g) (traceG g) ∧
    Holds occupancyFamily (statementG g) (traceG g) := by
  obtain ⟨hv, hp, hs, hpo, ha⟩ := five_familiesG g
  exact ⟨hv, hp, hs, hpo, ha, occupancy_holdsG g⟩

end general

#print axioms late_readV
#print axioms value_holdsG
#print axioms asset_holdsG
#print axioms five_familiesG
#print axioms anchor_bindingG
#print axioms occupancy_holdsG
#print axioms left_level0G
#print axioms input_firstG
#print axioms chosen_pairG
#print axioms six_familiesG
end AspisRefine.HonestLinkedTrace
