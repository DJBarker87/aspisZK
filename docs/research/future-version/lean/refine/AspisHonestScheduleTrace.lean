import AspisHonestPoseidonTrace
import R0P.Schedule

/-! Fill schedule constraints before computing Poseidon successors. Free node
right halves and permitted absorptions remain data from A; only the exact
schedule supports are overwritten. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestScheduleTrace
attribute [local instance] Classical.propDecidable
open R0P
variable {K : Type} [Field K]

def seed (pub : Public K) (A : Trace K) : Trace K := fun c b =>
  if hc : c.val < 16 then
    if b.val%16 = 0 then
      if ScheduleFull pub.variant (b.val/16) then
        scheduleTarget pub.variant (b.val/16) ⟨c.val,hc⟩
      else if ScheduleNode (b.val/16) ∧ c.val < 8 then 0 else A c b
    else if b.val%16 = 12 ∧ ScheduleAbsorbs pub.variant (b.val/16) c.val then 0
    else A c b
  else A c b

theorem schedule_seed (pub : Public K) (A : Trace K) :
    Holds scheduleFamily pub (seed pub A) := by
  classical
  rw [schedule_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hf c
    simp only [seed, Fin.val_castAdd, dite_eq_left c.isLt, if_pos hb, if_pos hf]
  · intro b hb hn c
    have hf : ¬ ScheduleFull pub.variant (b.val/16) := by
      unfold ScheduleFull ScheduleNode at *; omega
    simp only [seed, Fin.val_castAdd, dite_eq_left (show c.val < 16 by omega),
      if_pos hb, if_neg hf, if_pos (And.intro hn c.isLt)]
  · intro b hb c hc
    have hz : b.val%16 ≠ 0 := by omega
    simp only [seed, Fin.val_castAdd, dite_eq_left c.isLt, if_neg hz,
      if_pos (And.intro hb hc)]

def trace (pub : Public K) (A : Trace K) : Trace K :=
  HonestPoseidonTrace.fill (seed pub A)

theorem poseidon_holds (pub : Public K) (A : Trace K) :
    Holds poseidonScalarFamily pub (trace pub A) :=
  HonestPoseidonTrace.poseidon_holds pub _

theorem schedule_holds (pub : Public K) (A : Trace K) :
    Holds scheduleFamily pub (trace pub A) := by
  have h := (schedule_holds_iff pub (seed pub A)).mp (schedule_seed pub A)
  rw [schedule_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hf c
    rw [trace, HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inl hb)))]
    exact h.1 b hb hf c
  · intro b hb hn c
    rw [trace, HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inl hb)))]
    exact h.2.1 b hb hn c
  · intro b hb c hc
    rw [trace, HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inr (by omega))))]
    exact h.2.2 b hb c hc

theorem preserves_late (pub : Public K) (A : Trace K) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) : trace pub A c b = A c b := by
  classical
  rw [trace, HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inl hb))]
  have hf : ¬ ScheduleFull pub.variant (b.val/16) := by unfold ScheduleFull; omega
  have hn : ¬ ScheduleNode (b.val/16) := by unfold ScheduleNode; omega
  have ha : ¬ ScheduleAbsorbs pub.variant (b.val/16) c.val := by
    unfold ScheduleAbsorbs; split_ifs <;> omega
  simp [seed, hf, hn, ha]

#print axioms schedule_seed
#print axioms poseidon_holds
#print axioms schedule_holds
#print axioms preserves_late
end AspisRefine.HonestScheduleTrace
