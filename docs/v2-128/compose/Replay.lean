import compose.Adapter
import DispatchVerifier

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace V2.Compose
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Sound.RO.Exchange

/-- Agreement is required only on the calls performed by this verifier. -/
def Call.logged (c : Call) (z : Trace) : Prop :=
  ∃ H, SHA H ∧
    ∀ p, keyBytes p ∈ callsOf
      (Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()) H →
      V2.Refine.Fwd8.recordedHandler z p = syscall p

theorem replay {α} {x : Program α} {ps r} (ev : Executes x ps r)
    (d : Handler) (agrees : ∀ p ∈ ps, d p = syscall p) : x.run d = r := by
  induction ev with
  | silent => rw [Program.run]
  | @digest p _ _ call read =>
    rw [Program.run,agrees p (by simp),syscall,call,bind_ok,read]
  | seq _ _ ih jh =>
    rw [Program.run,ih (fun p hp => agrees p (List.mem_append_left _ hp)),bind_ok]
    exact jh fun p hp => agrees p (List.mem_append_right _ hp)
  | abort _ ih => rw [Program.run,ih agrees,bind_fail]
  | done _ ih => rw [Program.run,loop,ih agrees,bind_ok]
  | cont _ _ ih jh =>
    rw [Program.run,loop,ih (fun p hp => agrees p (List.mem_append_left _ hp)),bind_ok]
    rw [Program.run] at jh
    exact jh fun p hp => agrees p (List.mem_append_right _ hp)
  | error _ ih => rw [Program.run,loop,ih agrees,bind_fail]

theorem Call.recorded_of_actual {c : Call} {z : Trace}
    (ok : c.actual) (logged : c.logged z) : c.recorded z := by
  obtain ⟨H,spec,agree⟩ := logged
  obtain ⟨ps,ev,keys⟩ := (verifier_execution H spec c.pub (some c.slices) c.proof ()
    (callsOf (Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()) H)
    (.ok (.Ok ()))).mpr ⟨ok,ok_not_div,rfl⟩
  have recorded := replay ev (V2.Refine.Fwd8.recordedHandler z) (fun p mem =>
    agree p (keys ▸ List.mem_map_of_mem mem))
  rw [dispatch_verify_unobserved_with_slices] at recorded
  exact recorded

#print axioms replay
#print axioms Call.recorded_of_actual
end V2.Compose
