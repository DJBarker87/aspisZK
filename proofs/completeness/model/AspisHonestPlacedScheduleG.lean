import AspisHonestPlacedFamiliesG

/-! W1 step 7: the placed blocks of a general withdrawal (`HonestSpend.DataG`) keep the
destination's schedule. Append blocks 33..53 are read through `append_readG`, i.e. the node
trace with the general inputs `HonestAppendTrace.leftG g` / `rightG g` (either index bit), not
the index-0 `HonestAppendTrace.right`; membership and remaining blocks through the general
linked trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedSchedule
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section general
variable (g : HonestSpend.DataG)

theorem fallback_readG (b : Fin 57)
    (h0 : b.val ≠ 0) (hi : ¬ (1 ≤ b.val ∧ b.val < 4))
    (hn : ¬ (25 ≤ b.val ∧ b.val < 27)) (hc : ¬ (30 ≤ b.val ∧ b.val < 33))
    (ha : ¬ (33 ≤ b.val ∧ b.val < 54)) (r : Fin 16) :
    poseidonState (traceG g) b r = poseidonState (HonestLinkedTrace.traceG g) b r := by
  rw [traceG, HonestBlockPlacement.state_read]
  simp only [sourcesG, ite_eq_right h0, dite_eq_right hi, dite_eq_right hn, dite_eq_right hc, ite_eq_right ha]
  rfl

theorem full_initialG (b : Fin 57)
    (hb : ScheduleFull (HonestSpend.statementG g).variant b.val) (c : Fin 16) :
    poseidonState (traceG g) b 0 c = scheduleTarget (HonestSpend.statementG g).variant b.val c := by
  change ScheduleFull Variant.withdrawal b.val at hb
  rcases hb with hb | hb | hb | hb | hb | ⟨_, hb | hb⟩
  · have he : b = 0 := Fin.ext hb
    subst b
    rw [owner_readG g 0, HonestHashChain.initial_read]
    simp [HonestHashChain.states, spongeInit, scheduleTarget]
  · have he : b = 1 := Fin.ext hb
    subst b
    have h := congrFun (input_readG g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 25 := Fin.ext hb
    subst b
    have h := congrFun (nullifier_readG g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 30 := Fin.ext hb
    subst b
    have h := congrFun (change_readG g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 27 := Fin.ext hb
    subst b
    rw [fallback_readG g 27 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_familiesG g).2.2.1 |>.1
      (poseidonBlockRow 27 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 27; decide) c
  · have he : b = 28 := Fin.ext hb
    subst b
    rw [fallback_readG g 28 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_familiesG g).2.2.1 |>.1
      (poseidonBlockRow 28 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 28; decide) c
  · have he : b = 29 := Fin.ext hb
    subst b
    rw [fallback_readG g 29 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_familiesG g).2.2.1 |>.1
      (poseidonBlockRow 29 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 29; decide) c

/-- Node capacity halves start at zero; the append nodes are read with `leftG g` / `rightG g`. -/
theorem node_initialG (b : Fin 57)
    (hb : ScheduleNode b.val) (c : Fin 8) : poseidonState (traceG g) b 0 (c.castAdd 8) = 0 := by
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_readG g b ha 0]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds (HonestSpend.statementG g)
      (HonestNodeTrace.seed (HonestLinkedTrace.traceG g) (HonestAppendTrace.leftG g)
        (HonestAppendTrace.rightG g))) |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c
  · have hm : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val := by
      unfold ScheduleNode at hb; omega
    rw [membership_readG g b hm 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_familiesG g).2.2.1 |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c

theorem absorptionG (b : Fin 57) (c : Fin 16)
    (hc : ScheduleAbsorbs (HonestSpend.statementG g).variant b.val c.val) :
    poseidonState (traceG g) b 12 c = 0 := by
  change ScheduleAbsorbs Variant.withdrawal b.val c.val at hc
  by_cases h0 : b.val = 0
  · have he : b = 0 := Fin.ext h0
    subst b
    rw [owner_readG g 12, HonestHashChain.absorption_read]
    have hn : ¬ c.val < 8 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    exact dite_eq_right hn
  by_cases hi : 1 ≤ b.val ∧ b.val < 4
  · let n : Fin 3 := ⟨b.val-1, by omega⟩
    have he : b = ⟨1+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, input_readG g n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hn : n.val = 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> dsimp [n] <;> omega
      have hc2 : ¬ c.val < 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
      simp [HonestHashChain.noteChunks, hn, hc2]
    · exact dite_eq_right h
  by_cases hn : 25 ≤ b.val ∧ b.val < 27
  · let n : Fin 2 := ⟨b.val-25, by omega⟩
    have he : b = ⟨25+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, nullifier_readG g n 12, HonestHashChain.absorption_read]
    have h : ¬ c.val < 8 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    exact dite_eq_right h
  by_cases hh : 30 ≤ b.val ∧ b.val < 33
  · let n : Fin 3 := ⟨b.val-30, by omega⟩
    have he : b = ⟨30+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, change_readG g n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hnn : n.val = 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> dsimp [n] <;> omega
      have hc2 : ¬ c.val < 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
      simp [HonestHashChain.noteChunks, hnn, hc2]
    · exact dite_eq_right h
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_readG g b ha 12]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds (HonestSpend.statementG g)
      (HonestNodeTrace.seed (HonestLinkedTrace.traceG g) (HonestAppendTrace.leftG g)
        (HonestAppendTrace.rightG g))) |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.withdrawal ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)
  · rw [fallback_readG g b h0 hi hn hh ha 12]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_familiesG g).2.2.1 |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.withdrawal ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)

theorem schedule_holdsG : Holds scheduleFamily (HonestSpend.statementG g) (traceG g) := by
  rw [schedule_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hf c
    have ht : b.val/16 < 57 := by unfold ScheduleFull at hf; rcases hf with h|h|h|h|h|⟨_,h|h⟩ <;> omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    have hd : (poseidonBlockRow block 0).val/16 = block.val := by dsimp [poseidonBlockRow]; omega
    rw [hd]
    exact full_initialG g block hf c
  · intro b hb hn c
    have ht : b.val/16 < 57 := by unfold ScheduleNode at hn; omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact node_initialG g block hn c
  · intro b hb c hc
    have ht : b.val/16 < 57 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 12 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact absorptionG g block c hc

end general

#print axioms fallback_readG
#print axioms full_initialG
#print axioms node_initialG
#print axioms absorptionG
#print axioms schedule_holdsG
end AspisRefine.HonestPlacedSchedule
