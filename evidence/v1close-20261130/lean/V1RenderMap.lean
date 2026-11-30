import ComposeReplayXve
import V1AttemptExpectation

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeReplayX
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Outcome relabeling preserves each terminal/refusal branch of late control. -/
theorem lateControl_map {PC C Pi Pi' : Type} (f : Pi → Pi')
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (c : C) :
    (lateControl32 (Pi:=Pi) e g pc c).map (mapOutcomeX f) =
      lateControl32 (Pi:=Pi') e g pc c := by
  unfold lateControl32
  split_ifs <;> rfl

/-- Rendering commutes with relabeling the publisher output. No finite raw
publication carrier is required. -/
theorem render32_map {PC C Y R Pi Pi' : Type} (f : Pi → Pi')
    (e : Environment32 PC) (g : Gates32 C) (publish : Y → R → Pi)
    (pc : PC) (c : C) (r : R) (sampled : Option (Option Y)) :
    mapOutcomeX f (render32 e g publish pc c r sampled) =
      render32 e g (fun y r => f (publish y r)) pc c r sampled := by
  unfold render32
  cases he : e.prelude pc with
  | some tag => rfl
  | none =>
    cases sampled with
    | none => rfl
    | some y =>
      have h := lateControl_map f e g pc c
      cases hl : lateControl32 (Pi:=Pi) e g pc c with
      | none =>
        rw [hl] at h
        rw [← h]
        cases y <;> rfl
      | some tag =>
        rw [hl] at h
        rw [← h]
        rfl

#print axioms lateControl_map
#print axioms render32_map
end V1Close
