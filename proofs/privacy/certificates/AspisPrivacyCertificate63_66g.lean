import AspisPrivacyCertificate63_66f

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def retryFrames66 (x : AspisRR.Public) (v : Fin 256) (changed : Bool) : Prelude.Trace :=
  retryFirstFrames66 x v ++ [retryFrame66 x v 0,retryFrame66 x v (if changed then 5 else 1)]

def retryLog66 (x : AspisRR.Public) (v : Fin 256) (changed : Bool) : List (Bytes × State) :=
  reads (retryHash66 x v) (retryFrames66 x v changed)

/-- Full native call facts for both endpoints. Only the original input
admission and the two availability bits are ADDED local input conditions. -/
theorem native_retry66 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    let s := withCoins50 s0 (jointCoins62 (retryPoint66 changed))
    let r := eval (retryHash66 s0.publicInput s0.variant) (honestCallGuarded21 s retryStore66)
    r.1 = retryLog66 s0.publicInput s0.variant changed ∧
    r.2.outcome = .terminal .reservation ∧
    r.2.attempts.map (fun a => pathClass21 a.result.outcome) =
      [.inl .maskExhausted,.inr (.inl .reservation)] := by
  let s := withCoins50 s0 (jointCoins62 (retryPoint66 changed))
  let H := retryHash66 s0.publicInput s0.variant
  let nonce := if changed then word36s 2 else word36s 1
  let ns := retryStore66 ++ [(word36s 7,word36s 1)]
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have e0 : getSecrets (s.data 0).coins (s.data 0).available =
      .ok ⟨word36s 1,word36s 3,word36s 4⟩ := by
    rw [withCoins_coins_nat50 s0 _ 0 (by decide)]
    have av : (s.data 0).available = (s0.data 0).available := by simp [s,withCoins50]
    rw [av]
    simpa using retryPoint_entropy66 _ available0_added changed 0 (by decide)
  have e1 : getSecrets (s.data 1).coins (s.data 1).available =
      .ok ⟨nonce,word36s 3,word36s 4⟩ := by
    rw [withCoins_coins_nat50 s0 _ 1 (by decide)]
    have av : (s.data 1).available = (s0.data 1).available := by simp [s,withCoins50]
    rw [av]
    simpa [nonce] using retryPoint_entropy66 _ available1_added changed 1 (by decide)
  have p0 := retryPrelude66 ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available guard e0
  change eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available retryStore66) =
    (reads H (retryFirstFrames66 s0.publicInput s0.variant),
      ⟨.Rejected .maskExhausted,ns,retryFirstFrames66 s0.publicInput s0.variant⟩) at p0
  have pv : answer H (.statement s.publicInput.pubBytes) = word36s 7 := retryHash_values66 _ _ guard 0
  have reserved : ∃ old ∈ ns, old.2 = nonce := by
    cases changed <;> simp [ns,nonce,retryStore66]
  have p1 : eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
      (s.data 1).encoder (s.data 1).available ns) =
      (reads H [retryFrame66 s0.publicInput s0.variant 0,
        retryFrame66 s0.publicInput s0.variant (if changed then 5 else 1)],
       ⟨.Rejected .reservation,ns,[retryFrame66 s0.publicInput s0.variant 0,
         retryFrame66 s0.publicInput s0.variant (if changed then 5 else 1)]⟩) := by
    rw [preludeCode_eval]
    simp only [prelude,e1,pv,reserve,if_pos reserved,finiteResult,finiteOutcome]
    cases changed <;> rfl
  have hp0 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 retryStore66) s.publicInput)).2.outcome = .Rejected .maskExhausted := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      (s.data 0).encoder (s.data 0).available retryStore66)).2.outcome = _
    rw [p0]
  have hp1 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 1
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 retryStore66) s.publicInput)).2.store) s.publicInput)).2.outcome = .Rejected .reservation := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
      (s.data 1).encoder (s.data 1).available (eval H (preludeCode ⟨s.publicInput,s.variant⟩
        (s.data 0).witness (s.data 0).coins (s.data 0).encoder (s.data 0).available retryStore66)).2.store)).2.outcome = _
    rw [p0,p1]
  have call := call_mask_reservation66 H s 6 0 retryStore66 hp0 hp1
  simp only [preludeProgram14m,attemptData7,backbone21] at call
  rw [p0,p1] at call
  have admitted : publicPrecheck21 s = true := precheck_added
  change (eval H (honestCallGuarded21 s retryStore66)).1 = _ ∧
    (eval H (honestCallGuarded21 s retryStore66)).2.outcome = _ ∧
    (eval H (honestCallGuarded21 s retryStore66)).2.attempts.map (fun a => pathClass21 a.result.outcome) = _
  simp only [honestCallGuarded21,admitted,ite_true,honestCall21,call]
  simp [H,retryLog66,retryFrames66,reads,List.map_append,pathClass21]

#print axioms native_retry66
end PTOP.AspisPrivacyCertificate62
