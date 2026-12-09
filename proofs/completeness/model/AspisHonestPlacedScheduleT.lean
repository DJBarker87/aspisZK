import AspisHonestPlacedFamiliesT

/-! W1 for private transfers, step 7: the placed blocks of a general transfer
(`HonestSpend.DataT`) keep the schedule at the transfer variant. Differences from the withdrawal:
block 27 is a full initial row with the note domain and length (`scheduleTarget` at
`privateTransfer`, h = 27), read from the recipient chain's `spongeInit 0x4153_0003 18`; blocks 28
and 29 carry no initial constraint; the absorption rows constrain block 29's lanes 2..7 (the
recipient salt tail's zeros) and no lane 0..1 of blocks 27..29. Append blocks are read through
`append_readT` (block 33 = (recipient, change)); membership blocks through the linked trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedSchedule
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem absorbs_transfer (h lane : Nat) :
    ScheduleAbsorbs Variant.privateTransfer h lane ↔
      (¬ lane < 2 ∧ lane < 8 ∧ (h = 3 ∨ h = 32 ∨ h = 29)) ∨ (¬ lane < 8 ∧ h < 57) := by
  unfold ScheduleAbsorbs
  by_cases h2 : lane < 2
  · simp only [if_pos h2]
    constructor
    · rintro ⟨hv, _⟩
      cases hv
    · omega
  · by_cases h8 : lane < 8
    · simp only [if_neg h2, if_pos h8]
      constructor
      · rintro (h | h | h | ⟨hv, _⟩)
        · omega
        · omega
        · omega
        · cases hv
      · omega
    · simp only [if_neg h2, if_neg h8]
      omega

section transfer
variable (g : HonestSpend.DataT)

theorem fallback_readT (b : Fin 57)
    (h0 : b.val ≠ 0) (hi : ¬ (1 ≤ b.val ∧ b.val < 4))
    (hn : ¬ (25 ≤ b.val ∧ b.val < 27)) (hr : ¬ (27 ≤ b.val ∧ b.val < 30))
    (hc : ¬ (30 ≤ b.val ∧ b.val < 33))
    (ha : ¬ (33 ≤ b.val ∧ b.val < 54)) (r : Fin 16) :
    poseidonState (traceT g) b r = poseidonState (HonestLinkedTrace.traceT g) b r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right h0, dite_eq_right hi, dite_eq_right hn, dite_eq_right hr,
    dite_eq_right hc, ite_eq_right ha]
  rfl

theorem linked_scheduleT :
    Holds scheduleFamily (HonestSpend.statementT g) (HonestLinkedTrace.traceT g) :=
  HonestScheduleTrace.schedule_holds _ _

theorem full_initialT (b : Fin 57)
    (hb : ScheduleFull (HonestSpend.statementT g).variant b.val) (c : Fin 16) :
    poseidonState (traceT g) b 0 c = scheduleTarget (HonestSpend.statementT g).variant b.val c := by
  change ScheduleFull Variant.privateTransfer b.val at hb
  change _ = scheduleTarget Variant.privateTransfer b.val c
  rcases hb with hb | hb | hb | hb | hb | ⟨hv, _⟩
  · have he : b = 0 := Fin.ext hb
    subst b
    rw [owner_readT g 0, HonestHashChain.initial_read]
    simp [HonestHashChain.states, spongeInit, scheduleTarget]
  · have he : b = 1 := Fin.ext hb
    subst b
    have h := congrFun (input_readT g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 25 := Fin.ext hb
    subst b
    have h := congrFun (nullifier_readT g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 30 := Fin.ext hb
    subst b
    have h := congrFun (change_readT g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · have he : b = 27 := Fin.ext hb
    subst b
    have h := congrFun (recipient_readT g 0 0) c
    rw [HonestHashChain.initial_read] at h
    exact h.trans (by simp [HonestHashChain.states, spongeInit, scheduleTarget])
  · cases hv

/-- Node capacity halves start at zero; the append nodes are read with `leftT g` / `rightT g`. -/
theorem node_initialT (b : Fin 57)
    (hb : ScheduleNode b.val) (c : Fin 8) : poseidonState (traceT g) b 0 (c.castAdd 8) = 0 := by
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_readT g b ha 0]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds (HonestSpend.statementT g)
      (HonestNodeTrace.seed (HonestLinkedTrace.traceT g) (HonestAppendTrace.leftT g)
        (HonestAppendTrace.rightT g))) |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c
  · have hm : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val := by
      unfold ScheduleNode at hb; omega
    rw [membership_readT g b hm 0]
    exact (schedule_holds_iff _ _).mp (linked_scheduleT g) |>.2.1
      (poseidonBlockRow b 0) (by dsimp [poseidonBlockRow]; omega)
      (by dsimp [poseidonBlockRow]; simpa using hb) c

theorem absorptionT (b : Fin 57) (c : Fin 16)
    (hc : ScheduleAbsorbs (HonestSpend.statementT g).variant b.val c.val) :
    poseidonState (traceT g) b 12 c = 0 := by
  have hc' := (absorbs_transfer b.val c.val).mp hc
  by_cases h0 : b.val = 0
  · have he : b = 0 := Fin.ext h0
    subst b
    rw [owner_readT g 12, HonestHashChain.absorption_read]
    have hn : ¬ c.val < 8 := by omega
    exact dite_eq_right hn
  by_cases hi : 1 ≤ b.val ∧ b.val < 4
  · let n : Fin 3 := ⟨b.val-1, by omega⟩
    have he : b = ⟨1+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, input_readT g n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hn : n.val = 2 := by dsimp [n]; omega
      have hc2 : ¬ c.val < 2 := by omega
      simp [HonestHashChain.noteChunks, hn, hc2]
    · exact dite_eq_right h
  by_cases hn : 25 ≤ b.val ∧ b.val < 27
  · let n : Fin 2 := ⟨b.val-25, by omega⟩
    have he : b = ⟨25+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, nullifier_readT g n 12, HonestHashChain.absorption_read]
    have h : ¬ c.val < 8 := by omega
    exact dite_eq_right h
  by_cases hr : 27 ≤ b.val ∧ b.val < 30
  · let n : Fin 3 := ⟨b.val-27, by omega⟩
    have he : b = ⟨27+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, recipient_readT g n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hnn : n.val = 2 := by dsimp [n]; omega
      have hc2 : ¬ c.val < 2 := by omega
      simp [recipientChunksT, HonestHashChain.noteChunks, hnn, hc2]
    · exact dite_eq_right h
  by_cases hh : 30 ≤ b.val ∧ b.val < 33
  · let n : Fin 3 := ⟨b.val-30, by omega⟩
    have he : b = ⟨30+n.val, by omega⟩ := Fin.ext (by dsimp [n]; omega)
    rw [he, change_readT g n 12, HonestHashChain.absorption_read]
    dsimp only [Fin.val_castLE]
    by_cases h : c.val < 8
    · rw [dite_eq_left h]
      have hnn : n.val = 2 := by dsimp [n]; omega
      have hc2 : ¬ c.val < 2 := by omega
      simp [HonestHashChain.noteChunks, hnn, hc2]
    · exact dite_eq_right h
  by_cases ha : 33 ≤ b.val ∧ b.val < 54
  · rw [append_readT g b ha 12]
    exact (schedule_holds_iff _ _).mp (HonestScheduleTrace.schedule_holds (HonestSpend.statementT g)
      (HonestNodeTrace.seed (HonestLinkedTrace.traceT g) (HonestAppendTrace.leftT g)
        (HonestAppendTrace.rightT g))) |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.privateTransfer ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)
  · rw [fallback_readT g b h0 hi hn hr hh ha 12]
    exact (schedule_holds_iff _ _).mp (linked_scheduleT g) |>.2.2
      (poseidonBlockRow b 12) (by dsimp [poseidonBlockRow]; omega) c
      (by
        change ScheduleAbsorbs Variant.privateTransfer ((16*b.val+12)/16) c.val
        have hd : (16*b.val+12)/16 = b.val := by omega
        rw [hd]; exact hc)

theorem schedule_holdsT : Holds scheduleFamily (HonestSpend.statementT g) (traceT g) := by
  rw [schedule_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hf c
    have ht : b.val/16 < 57 := by unfold ScheduleFull at hf; rcases hf with h|h|h|h|h|⟨_,h|h⟩ <;> omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    have hd : (poseidonBlockRow block 0).val/16 = block.val := by dsimp [poseidonBlockRow]; omega
    rw [hd]
    exact full_initialT g block hf c
  · intro b hb hn c
    have ht : b.val/16 < 57 := by unfold ScheduleNode at hn; omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 0 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact node_initialT g block hn c
  · intro b hb c hc
    have ht : b.val/16 < 57 := by have := (absorbs_transfer _ _).mp hc; omega
    let block : Fin 57 := ⟨b.val/16, ht⟩
    have he : b = poseidonBlockRow block 12 := Fin.ext (by dsimp [poseidonBlockRow, block]; omega)
    rw [he]
    exact absorptionT g block c hc

end transfer

#print axioms absorbs_transfer
#print axioms fallback_readT
#print axioms full_initialT
#print axioms node_initialT
#print axioms absorptionT
#print axioms schedule_holdsT
end AspisRefine.HonestPlacedSchedule
