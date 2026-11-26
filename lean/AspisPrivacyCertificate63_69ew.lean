import AspisPrivacyCertificate63_69eq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Extend a reached receipt by its ACTUAL refusal and threaded store.
ADDED room is necessary: the final refusal has no following attempt. -/
theorem reached_next69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (root : Store) (k : Nat) (st : Store) (why : Refusal21)
    (reached_added : Reached35 H s fuel start root k st)
    (refused_added : (eval H (attemptCode21 s k st)).2.outcome = .refused why)
    (room_added : k+1 < start+fuel) :
    Reached35 H s fuel start root (k+1) (eval H (attemptCode21 s k st)).2.store := by
  induction reached_added with
  | here n k st =>
    cases n with
    | zero => omega
    | succ n =>
      exact .next (n+1) k st why (k+1) _ refused_added (.here n (k+1) _)
  | next n j root prior k st prior_added tail_added ih =>
    have room_tail_added : k+1 < (j+1)+n := by omega
    have next_tail_added := ih refused_added room_tail_added
    exact .next n j root prior (k+1) _ prior_added next_tail_added

#print axioms reached_next69
end PTOP.AspisPrivacyCertificate62
