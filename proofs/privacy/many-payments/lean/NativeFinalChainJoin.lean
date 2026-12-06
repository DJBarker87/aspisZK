import NativeOperationalJoin

/-! The same receipt congruence carried to the final chain's labelled call
and extended/native emission. All programs remain abstract. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.OperationalJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62

/-- Exact ordered read/result join at the labelled guarded33 program which
nativeAdaptive and the final 63/69 chain evaluate. Any pure receipt map may
retain the final store and every read; this is not acceptance-only transport. -/
theorem labelled_receipt_join {C D T Public Request Publication Ctx : Type}
    (s : CallInputs21 C D) (store : Store) (H : Bytes → State)
    (origin : HonestCall.Origin) (f : List (Bytes × State) × CallResult21 → T) :
    (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) origin ((convert (PVSim.Causal.record (honestCallGuarded21 s store))).bind
        (fun z => .done (f z)))).run H =
      let z := eval (nativeLabelHash36s H) (guarded33 s store)
      (f (z.1.map (fun e => (e.1.2,e.2)),z.2),
        z.1.map (fun e => HonestCall.Entry.read origin e.1.2 e.2)) := by
  have h := run_receipt (honestCallGuarded21 s store) H origin f
    (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
  have he := erase_eval36s H (guarded33 s store)
  rw [guarded_program] at he
  rw [he] at h
  have hu : unlabelRead36s = (fun e : (Occurrence33 × Bytes) × State => (e.1.2,e.2)) := by
    funext e
    rfl
  simpa only [hu, List.map_map, Function.comp_def] using h

/-- The final chain's extended observation is the direct-reader emission of
exactly that labelled receipt, for all coins and all oracle functions. -/
theorem final_observation_join {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : PVSim.Causal.Publication → Pi) (pc : PC50) (H : Bytes → State) :
    (eval (nativeLabelHash36s H) (extendedCode62 (withCoins50 s pc) store publish0)).2 =
      nativeEmitX62 (withCoins50 s pc) publish0 H
        (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)) :=
  native_extended_eval63 s store publish0 pc H

end ManySpend.OperationalJoin
end
#print axioms ManySpend.OperationalJoin.labelled_receipt_join
#print axioms ManySpend.OperationalJoin.final_observation_join
