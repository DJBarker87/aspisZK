import AspisPrivacyCertificate63_64y1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35

/-- A native receipt list supplies exactly the source class map's tags once
its physical tape fits. ADDED inputs name admission and deterministic tape fit. -/
theorem native_pattern_fits64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (native : Hash)
    (precheck_added : publicPrecheck21 s0 = true)
    (fits_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (fun _ => none) 0
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1) :
    let s := withCoins50 s0 (jointCoins62 u)
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    patternTrace21 (evaluatedPattern21 (sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sigma)
      s 8 0 store) =
      (eval native (honestCallGuarded21 s store)).2.attempts.map (fun a => pathClass21 a.result.outcome) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let H := sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sigma
  have admitted : publicPrecheck21 s = true := precheck_added
  have joined := source_eval_fits64 s0 store x u native fits_added
  have eval_eq : callAnswers21 H s 8 0 store = eval native (honestCallGuarded21 s store) := by
    calc
      callAnswers21 H s 8 0 store = eval H (honestCallGuarded21 s store) := by
        rw [honestCallGuarded_eval21,if_pos admitted]
      _ = eval native (honestCallGuarded21 s store) := joined
  change patternTrace21 (evaluatedPattern21 H s 8 0 store) = _
  rw [pattern_receipts21,eval_eq]

#print axioms native_pattern_fits64
end PTOP.AspisPrivacyCertificate62
