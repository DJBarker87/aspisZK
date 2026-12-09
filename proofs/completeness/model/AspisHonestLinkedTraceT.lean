import AspisHonestSpendT
import AspisHonestLinkedTraceG

/-! W1 for private transfers, step 2: the linked trace of a general transfer (`DataT`).

Row 1017 is the input pair as in `traceG` (`putPairG`, `write_occupancy` with the selected side).
Row 1018, columns 0..9, is the output pair's occupancy record as the compiler writes it for a
transfer (`pair_forest_copy_builder.rs` `out_rec`, `p.transfer` branch): occupied 1, inverse
`inv_r(change[7])`, second commitment = the change commitment; column 10 is not written
(`has_selected: false`). The output pair is `two_outputs(recipient, change)`
(`pair_forest_trace.rs:331-333`). Columns 10..15 of row 1018 keep the fee partial bits
(`putValuesOf`, `fee_conservation.rs` `partial_bit_cell`).

The model writes the inverse as `(change 7)⁻¹`; `inv_r(0) = 0^(p-2) = 0` agrees with the field
inverse at 0, so the cell is the compiler's for every change. The occupancy equation
`change[7] * inverse = occupied = 1` then needs `change 7 ≠ 0`: that is the wallet clause
(`spend.rs:39`, `pair_tree_profile.rs:220-222`), the premise `hc` of `occupancy_holdsT`.

`DataT.toG` forgets that the data is a transfer; it is used only to reuse `putPairG` and the
pair lemmas, which do not read the variant. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestLinkedTrace
open R0P HonestSpend AspisPool.V7PairLeafOccupancy

/-- The same fields, read as withdrawal data (only for the variant-free pair lemmas). -/
def _root_.AspisRefine.HonestSpend.DataT.toG (g : DataT) : DataG :=
  { d := g.d, f := g.f, v := g.v, path := g.path, pair := g.pair, index := g.index,
    frontier := g.frontier, nextOther := g.nextOther, delivery := g.delivery,
    anchorSeq := g.anchorSeq, recipientOwner := g.recipientOwner,
    recipientSalt := g.recipientSalt, valid := g.valid, spendable := g.spendable,
    selected := g.selected, sibling := g.sibling }

section transfer
variable (g : DataT)

/-- Row 1018, columns 0..9, as `out_rec` fills it for a transfer. -/
def putOutT (A : Trace K) : Trace K := fun c b =>
  if b.val = 1018 then
    if c.val = 0 then 1
    else if c.val = 1 then (changeF g.d g.f g.v 7)⁻¹
    else if h : 2 ≤ c.val ∧ c.val < 10 then changeF g.d g.f g.v ⟨c.val - 2, by omega⟩
    else A c b
  else A c b

def innerT : Trace K := putOutT g (innerG g.toG)

def traceT : Trace K :=
  HonestMembershipTrace.trace (statementT g) (innerT g) (inputCommitmentF g.d g.f g.v) g.path

def valuesT : Trace K :=
  HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change (HonestAssetTrace.seed g.d)

theorem late_readT (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    traceT g c b = innerT g c b := by
  rw [traceT, HonestMembershipTrace.preserves_late _ _ _ _ _ _ (by omega),
    HonestPathTrace.preserves_values _ _ _ _ _ hb]

theorem late_readVT (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) (h17 : b.val ≠ 1017)
    (h18 : b.val ≠ 1018) : traceT g c b = valuesT g c b := by
  rw [late_readT g c b hb, innerT, putOutT, if_neg h18, innerG, putPairG, if_neg h17]
  rfl

/-- Row 1018 columns 10..15 (the partial bits) are the value region's. -/
theorem out_highT (c : Fin 29) (hc : 10 ≤ c.val) : traceT g c 1018 = valuesT g c 1018 := by
  have h0 : c.val ≠ 0 := by omega
  have h1 : c.val ≠ 1 := by omega
  have h2 : ¬ (2 ≤ c.val ∧ c.val < 10) := by omega
  rw [late_readT g c 1018 (by decide), innerT, putOutT,
    if_pos (show (1018 : Fin 1024).val = 1018 from rfl), if_neg h0, if_neg h1, dif_neg h2,
    innerG, putPairG, if_neg (show (1018 : Fin 1024).val ≠ 1017 by decide)]
  rfl

theorem out_occT : traceT g 0 1018 = 1 := by
  rw [late_readT g 0 1018 (by decide)]; rfl

theorem out_invT : traceT g 1 1018 = (changeF g.d g.f g.v 7)⁻¹ := by
  rw [late_readT g 1 1018 (by decide)]; rfl

theorem out_commitmentT (lane : Fin 8) :
    traceT g ⟨2+lane.val, by omega⟩ 1018 = changeF g.d g.f g.v lane := by
  rw [late_readT g _ 1018 (by decide), innerT, putOutT,
    if_pos (show (1018 : Fin 1024).val = 1018 from rfl)]
  have h0 : ¬ (2+lane.val = 0) := by omega
  have h1 : ¬ (2+lane.val = 1) := by omega
  simp only [Fin.val_mk, h0, h1, if_false,
    dite_eq_left (show 2 ≤ 2+lane.val ∧ 2+lane.val < 10 by omega)]
  congr 1
  apply Fin.ext
  simp

theorem in_cellT (c : Fin 29) : traceT g c 1017 = traceG g.toG c 1017 := by
  rw [late_readT g c 1017 (by decide), late_readG g.toG c 1017 (by decide), innerT, putOutT,
    if_neg (show (1017 : Fin 1024).val ≠ 1018 by decide)]

/-! ### Value family: row 1018 is read only through the partial bits (columns 10..15). -/

theorem feeBit_congr (A B : Trace K) (hz : ∀ c, A c 1014 = B c 1014)
    (hs : ∀ c, A c 1015 = B c 1015) (hx : ∀ c : Fin 29, 10 ≤ c.val → A c 1018 = B c 1018)
    (b : Nat) : feeBit (rowOpenings A 1014) b = feeBit (rowOpenings B 1014) b := by
  have h1 : succRow (1014 : Fin 1024) = 1015 := by decide
  have h2 : xor12Row (1014 : Fin 1024) = 1018 := by decide
  unfold feeBit rowOpenings
  simp only [h1, h2]
  split_ifs
  all_goals first
    | rfl
    | exact hz _
    | exact hs _
    | (apply hx; simp only [Fin.val_castLE]; omega)

theorem feePartialRange_congr (A B : Trace K) (hz : ∀ c, A c 1014 = B c 1014)
    (hs : ∀ c, A c 1015 = B c 1015) (hx : ∀ c : Fin 29, 10 ≤ c.val → A c 1018 = B c 1018) :
    feePartialRange (rowOpenings A 1014) = feePartialRange (rowOpenings B 1014) := by
  have hb := feeBit_congr A B hz hs hx
  have h2 : (rowOpenings A 1014).z 2 = (rowOpenings B 1014).z 2 := hz _
  unfold feePartialRange
  simp only [hb, h2]

theorem value_holdsT : Holds valueFamily (statementT g) (traceT g) := by
  have hv := (value_holds_rows_iff (statementT g) (valuesT g)).mp
    (HonestValueTrace.value_holds_of _ _ _ _ _ g.v.input_lt g.v.cons)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (traceT g) b = rowOpenings (valuesT g) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_readVT <;> decide
    rw [he]
    exact hv.1 b hb
  · rw [feePartialRange_congr (traceT g) (valuesT g)
      (fun c => late_readVT g c 1014 (by decide) (by decide) (by decide))
      (fun c => late_readVT g c 1015 (by decide) (by decide) (by decide))
      (fun c hc => out_highT g c hc)]
    exact hv.2.1
  · simpa only [late_readVT g 0 1014 (by decide) (by decide) (by decide),
      late_readVT g 1 1014 (by decide) (by decide) (by decide),
      late_readVT g 2 1014 (by decide) (by decide) (by decide)] using hv.2.2.1
  · simpa only [late_readVT g 0 1015 (by decide) (by decide) (by decide),
      late_readVT g 1 1015 (by decide) (by decide) (by decide)] using hv.2.2.2

/-! ### Occupancy: the input pair (row 1017) and the output pair (row 1018, expected 1). -/

theorem occupancy_holdsT (hc : changeF g.d g.f g.v 7 ≠ 0) :
    Holds occupancyFamily (statementT g) (traceT g) := by
  obtain ⟨v1, v2, v3, v4⟩ := g.valid
  rw [occupancy_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases hb with rfl | rfl
    · have h0 : traceT g 0 1017 = g.pair.secondOccupied := (in_cellT g 0).trans (occ_cellG g.toG)
      have h1 : traceT g 1 1017 = g.pair.secondOccupancyInverse :=
        (in_cellT g 1).trans (inv_cellG g.toG)
      have h9 : traceT g 9 1017 = g.pair.secondSentinel :=
        (in_cellT g 9).trans (commitment_cellG g.toG 7)
      rw [h0, h1, h9]
      refine ⟨v1, sub_eq_zero.mpr v2, v3, fun lane => ?_⟩
      rw [in_cellT g, commitment_cellG g.toG]
      exact v4 lane
    · have h9 : traceT g 9 1018 = changeF g.d g.f g.v 7 := out_commitmentT g 7
      rw [out_occT, out_invT, h9]
      refine ⟨by ring, ?_, by ring, fun lane => ?_⟩
      · rw [mul_inv_cancel₀ hc]; ring
      · rw [out_commitmentT]; ring
  · rw [in_cellT g 10, in_cellT g 0, side_cellG, occ_cellG]
    have hs := g.toG.spendable
    cases hb : (g.toG.path 0).1
    · simp
    · rw [hb, second_slot_spendable_iff] at hs
      rw [hs]
      simp
  · exact out_occT g

/-- The level-0 left input is the pair's first commitment, in both slot choices. -/
theorem input_firstT :
    AspisR1.AppendNode.left (traceT g) 4 = g.pair.firstCommitment := by
  funext i
  have ha := congrFun (HonestNodeTrace.absorption_read (statementT g)
    (HonestPathTrace.fill (innerT g)
      (HonestMembershipTrace.current (inputCommitmentF g.d g.f g.v) g.path) g.path)
    (HonestMembershipTrace.left (inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (inputCommitmentF g.d g.f g.v) g.path)
    4 (by change (4 ≤ 4 ∧ 4 < 25) ∨ (33 ≤ 4 ∧ 4 < 57); omega)) ⟨i.val, by omega⟩
  have hl : HonestMembershipTrace.left (inputCommitmentF g.d g.f g.v) g.path 4 =
      g.pair.firstCommitment := left_level0G g.toG
  rw [dite_eq_left i.isLt, hl] at ha
  exact ha

/-- The trace's input pair is the witness's pair leaf (either slot, occupied or empty). -/
theorem chosen_pairT : AspisR1.InputPair.leaf (traceT g) = g.pair := by
  have hs : (fun i : Fin 8 => traceT g ⟨2+i.val, by omega⟩ 1017) = g.pair.secondCommitment :=
    funext fun i => (in_cellT g _).trans (commitment_cellG g.toG i)
  unfold AspisR1.InputPair.leaf
  rw [input_firstT, hs, (in_cellT g 0).trans (occ_cellG g.toG),
    (in_cellT g 1).trans (inv_cellG g.toG)]
  rfl

theorem anchor_bindingT (i : Fin 8) :
    traceT g (i.castAdd 21) 907 = (statementT g).anchor i :=
  HonestMembershipTrace.anchor_output _ _ _ _ i

/-- Value, path, schedule (transfer variant), Poseidon and occupancy on the linked trace. The
asset family's transfer cell (row 460, the recipient chain's absorbed asset) is placed with the
recipient blocks 27..29 in the next module. -/
theorem five_familiesT (hc : changeF g.d g.f g.v 7 ≠ 0) :
    Holds valueFamily (statementT g) (traceT g) ∧
    Holds pathFamily (statementT g) (traceT g) ∧
    Holds scheduleFamily (statementT g) (traceT g) ∧
    Holds poseidonScalarFamily (statementT g) (traceT g) ∧
    Holds occupancyFamily (statementT g) (traceT g) :=
  ⟨value_holdsT g, HonestMembershipTrace.path_holds _ _ _ _,
    HonestScheduleTrace.schedule_holds _ _, HonestScheduleTrace.poseidon_holds _ _,
    occupancy_holdsT g hc⟩

end transfer

#print axioms late_readVT
#print axioms out_highT
#print axioms out_commitmentT
#print axioms feePartialRange_congr
#print axioms value_holdsT
#print axioms occupancy_holdsT
#print axioms input_firstT
#print axioms chosen_pairT
#print axioms anchor_bindingT
#print axioms five_familiesT
end AspisRefine.HonestLinkedTrace
