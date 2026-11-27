import AspisHonestPlacedFamilies

/-! The placed blocks preserve the destination's actual schedule. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedSchedule
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem fallback_read (d : HonestSpend.Data) (b : Fin 57)
    (h0 : b.val ≠ 0) (hi : ¬ (1 ≤ b.val ∧ b.val < 4))
    (hn : ¬ (25 ≤ b.val ∧ b.val < 27)) (hc : ¬ (30 ≤ b.val ∧ b.val < 33))
    (ha : ¬ (33 ≤ b.val ∧ b.val < 54)) (r : Fin 16) :
    poseidonState (trace d) b r = poseidonState (HonestLinkedTrace.trace d) b r := by
  rw [trace, HonestBlockPlacement.state_read]
  simp only [sources, ite_eq_right h0, dite_eq_right hi, dite_eq_right hn, dite_eq_right hc, ite_eq_right ha]
  rfl

theorem full_initial (d : HonestSpend.Data) (b : Fin 57)
    (hb : ScheduleFull (HonestSpend.statement d).variant b.val) (c : Fin 16) :
    poseidonState (trace d) b 0 c = scheduleTarget (HonestSpend.statement d).variant b.val c := by
  change ScheduleFull Variant.withdrawal b.val at hb
  rcases hb with hb | hb | hb | hb | hb | ⟨_, hb | hb⟩
  · have he : b = 0 := Fin.ext hb
    subst b
    rw [owner_read d 0, HonestHashChain.initial_read]
    simp [HonestHashChain.states, spongeInit, scheduleTarget]
  · have he : b = 1 := Fin.ext hb
    subst b
    have h := congrFun (input_read d 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 25 := Fin.ext hb
    subst b
    have h := congrFun (nullifier_read d 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 30 := Fin.ext hb
    subst b
    have h := congrFun (change_read d 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 27 := Fin.ext hb
    subst b
    rw [fallback_read d 27 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_families d).2.2.1 |>.1
      (poseidonBlockRow 27 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 27; decide) c
  · have he : b = 28 := Fin.ext hb
    subst b
    rw [fallback_read d 28 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_families d).2.2.1 |>.1
      (poseidonBlockRow 28 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 28; decide) c
  · have he : b = 29 := Fin.ext hb
    subst b
    rw [fallback_read d 29 (by decide) (by decide) (by decide) (by decide) (by decide) 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_families d).2.2.1 |>.1
      (poseidonBlockRow 29 0) (by decide) (by
        change ScheduleFull Variant.withdrawal 29; decide) c

theorem node_initial (d : HonestSpend.Data) (b : Fin 57)
    (hb : ScheduleNode b.val) (c : Fin 8) : poseidonState (trace d) b 0 (c.castAdd 8) = 0 := by
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_read d b ha 0]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds _ _) |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c
  · have hm : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val := by
      unfold ScheduleNode at hb; omega
    rw [membership_read d b hm 0]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_families d).2.2.1 |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c

theorem absorption (d : HonestSpend.Data) (b : Fin 57) (c : Fin 16)
    (hc : ScheduleAbsorbs (HonestSpend.statement d).variant b.val c.val) :
    poseidonState (trace d) b 12 c = 0 := by
  change ScheduleAbsorbs Variant.withdrawal b.val c.val at hc
  by_cases h0 : b.val = 0
  · have he : b = 0 := Fin.ext h0
    subst b
    rw [owner_read d 12, HonestHashChain.absorption_read]
    have hn : ¬ c.val < 8 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    exact dite_eq_right hn
  by_cases hi : 1 ≤ b.val ∧ b.val < 4
  · let n : Fin 3 := ⟨b.val-1, by omega⟩
    have he : b = ⟨1+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, input_read d n 12, HonestHashChain.absorption_read]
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
    rw [he, nullifier_read d n 12, HonestHashChain.absorption_read]
    have h : ¬ c.val < 8 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    exact dite_eq_right h
  by_cases hh : 30 ≤ b.val ∧ b.val < 33
  · let n : Fin 3 := ⟨b.val-30, by omega⟩
    have he : b = ⟨30+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, change_read d n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hnn : n.val = 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> dsimp [n] <;> omega
      have hc2 : ¬ c.val < 2 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
      simp [HonestHashChain.noteChunks, hnn, hc2]
    · exact dite_eq_right h
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_read d b ha 12]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds _ _) |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.withdrawal ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)
  · rw [fallback_read d b h0 hi hn hh ha 12]
    exact (schedule_holds_iff _ _).mp (HonestLinkedTrace.five_families d).2.2.1 |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.withdrawal ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)

 theorem schedule_holds (d : HonestSpend.Data) :
    Holds scheduleFamily (HonestSpend.statement d) (trace d) := by
  rw [schedule_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hf c
    have ht : b.val/16 < 57 := by unfold ScheduleFull at hf; rcases hf with h|h|h|h|h|⟨_,h|h⟩ <;> omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    have hd : (poseidonBlockRow block 0).val/16 = block.val := by dsimp [poseidonBlockRow]; omega
    rw [hd]
    exact full_initial d block hf c
  · intro b hb hn c
    have ht : b.val/16 < 57 := by unfold ScheduleNode at hn; omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact node_initial d block hn c
  · intro b hb c hc
    have ht : b.val/16 < 57 := by unfold ScheduleAbsorbs at hc; split_ifs at hc <;> omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 12 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact absorption d block c hc

#print axioms fallback_read
#print axioms full_initial
#print axioms node_initial
#print axioms absorption
#print axioms schedule_holds
end AspisRefine.HonestPlacedSchedule
