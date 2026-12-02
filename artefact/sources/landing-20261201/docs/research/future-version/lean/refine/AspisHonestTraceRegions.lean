import AspisHonestScheduleTrace
import AspisHonestPathTrace
import AspisHonestValueTrace

/-! One constructed trace satisfies the value, path, schedule and Poseidon
families simultaneously. The independent path digests are data; linkage to
hash outputs, public digests, occupancy and copy helpers is still open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestTraceRegions
open R0P
variable {K : Type} [Field K]

def trace (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Trace K :=
  HonestScheduleTrace.trace pub (HonestPathTrace.fill (HonestValueTrace.putValues A) cur path)

theorem late_read (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace pub A cur path c b = HonestValueTrace.putValues A c b := by
  rw [trace, HonestScheduleTrace.preserves_late _ _ _ _ (by omega),
    HonestPathTrace.preserves_values _ _ _ _ _ hb]

theorem value_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (hfee : pub.fee_amount.val = 0) :
    Holds valueFamily pub (trace pub A cur path) := by
  have hv := (value_holds_rows_iff pub (HonestValueTrace.putValues A)).mp
    (HonestValueTrace.value_holds pub A hfee)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (trace pub A cur path) b = rowOpenings (HonestValueTrace.putValues A) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (trace pub A cur path) 1014 =
        rowOpenings (HonestValueTrace.putValues A) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_read pub A cur path 0 1014 (by decide),
      late_read pub A cur path 1 1014 (by decide),
      late_read pub A cur path 2 1014 (by decide)] using hv.2.2.1
  · simpa only [late_read pub A cur path 0 1015 (by decide),
      late_read pub A cur path 1 1015 (by decide)] using hv.2.2.2

theorem path_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (trace pub A cur path) := by
  have hp := (path_holds_iff pub (HonestPathTrace.fill (HonestValueTrace.putValues A) cur path)).mp
    (HonestPathTrace.path_holds pub _ cur path)
  rw [path_holds_iff]
  intro b hb
  have hb' := hb
  unfold PathRow at hb'
  have hlt : b.val+1 < 1024 := by omega
  have hd : (b.val+1)/16 = b.val/16 := by omega
  have hread (c : Fin 29) : trace pub A cur path c b =
      HonestPathTrace.fill (HonestValueTrace.putValues A) cur path c b :=
    HonestScheduleTrace.preserves_late _ _ _ _ hb'.1
  have hsucc (c : Fin 29) : trace pub A cur path c (succRow b) =
      HonestPathTrace.fill (HonestValueTrace.putValues A) cur path c (succRow b) := by
    apply HonestScheduleTrace.preserves_late
    simpa only [succRow, Nat.mod_eq_of_lt hlt, hd] using hb'.1
  simpa only [hread, hsucc] using hp b hb

theorem schedule_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds scheduleFamily pub (trace pub A cur path) :=
  HonestScheduleTrace.schedule_holds pub _

theorem poseidon_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds poseidonScalarFamily pub (trace pub A cur path) :=
  HonestScheduleTrace.poseidon_holds pub _

#print axioms late_read
#print axioms value_holds
#print axioms path_holds
#print axioms schedule_holds
#print axioms poseidon_holds
end AspisRefine.HonestTraceRegions
