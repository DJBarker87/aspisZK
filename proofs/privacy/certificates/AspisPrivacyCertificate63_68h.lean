import AspisPrivacyCertificate63_68g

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

theorem sanity_joint_coins68 (changed : Bool) :
    jointCoins62 (sanityPoint68 changed) = sanityCoins68 changed := rfl

def sanityFrames68 (x : AspisRR.Public) (v : Fin 256) (changed : Bool) : Prelude.Trace :=
  sanityFirstFrames68 x v ++ [sanityFrame68 x v 0,sanityFrame68 x v (if changed then 6 else 5)]

def sanityLog68 (x : AspisRR.Public) (v : Fin 256) (changed : Bool) : List (Bytes × State) :=
  reads (sanityHash68 x v) (sanityFrames68 x v changed)

/-- Full native call facts for both endpoints. Only the original input
admission and the two availability bits are ADDED local input conditions. -/
theorem native_sanity68 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    let s := withCoins50 s0 (jointCoins62 (sanityPoint68 changed))
    let r := eval (sanityHash68 s0.publicInput s0.variant) (honestCallGuarded21 s sanityStore68)
    r.1 = sanityLog68 s0.publicInput s0.variant changed ∧
    r.2.outcome = .terminal .reservation ∧
    r.2.attempts.map (fun a => pathClass21 a.result.outcome) =
      [.inl .maskExhausted,.inr (.inl .reservation)] := by
  let s := withCoins50 s0 (jointCoins62 (sanityPoint68 changed))
  let H := sanityHash68 s0.publicInput s0.variant
  let nonce := if changed then word36s 9 else indexState66 2
  let ns := sanityStore68 ++ [(word36s 7,indexState66 1)]
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have e0 : getSecrets (s.data 0).coins (s.data 0).available =
      .ok ⟨indexState66 1,word36s 3,word36s 4⟩ := by
    rw [withCoins_coins_nat50 s0 _ 0 (by decide)]
    have av : (s.data 0).available = (s0.data 0).available := by simp [s,withCoins50]
    rw [av,sanity_joint_coins68]
    simpa using sanity_entropy68 _ available0_added changed 0 (by decide)
  have e1 : getSecrets (s.data 1).coins (s.data 1).available =
      .ok ⟨nonce,word36s 3,word36s 4⟩ := by
    rw [withCoins_coins_nat50 s0 _ 1 (by decide)]
    have av : (s.data 1).available = (s0.data 1).available := by simp [s,withCoins50]
    rw [av,sanity_joint_coins68]
    simpa [nonce] using sanity_entropy68 _ available1_added changed 1 (by decide)
  have p0 := sanityPrelude68 ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available guard e0
  change eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available sanityStore68) =
    (reads H (sanityFirstFrames68 s0.publicInput s0.variant),
      ⟨.Rejected .maskExhausted,ns,sanityFirstFrames68 s0.publicInput s0.variant⟩) at p0
  have pv : answer H (.statement s.publicInput.pubBytes) = word36s 7 := sanityHash_values68 _ _ guard 0
  have reserved : ∃ old ∈ ns, old.2 = nonce := by
    cases changed <;> simp [ns,nonce,sanityStore68]
  have p1 : eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
      (s.data 1).encoder (s.data 1).available ns) =
      (reads H [sanityFrame68 s0.publicInput s0.variant 0,
        sanityFrame68 s0.publicInput s0.variant (if changed then 6 else 5)],
       ⟨.Rejected .reservation,ns,[sanityFrame68 s0.publicInput s0.variant 0,
         sanityFrame68 s0.publicInput s0.variant (if changed then 6 else 5)]⟩) := by
    rw [preludeCode_eval]
    simp only [prelude,e1,pv,reserve,if_pos reserved,finiteResult,finiteOutcome]
    cases changed <;> rfl
  have hp0 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 sanityStore68) s.publicInput)).2.outcome = .Rejected .maskExhausted := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      (s.data 0).encoder (s.data 0).available sanityStore68)).2.outcome = _
    rw [p0]
  have hp1 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 1
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 sanityStore68) s.publicInput)).2.store) s.publicInput)).2.outcome = .Rejected .reservation := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
      (s.data 1).encoder (s.data 1).available (eval H (preludeCode ⟨s.publicInput,s.variant⟩
        (s.data 0).witness (s.data 0).coins (s.data 0).encoder (s.data 0).available sanityStore68)).2.store)).2.outcome = _
    rw [p0,p1]
  have call := call_mask_reservation66 H s 6 0 sanityStore68 hp0 hp1
  simp only [preludeProgram14m,attemptData7,backbone21] at call
  rw [p0,p1] at call
  have admitted : publicPrecheck21 s = true := precheck_added
  change (eval H (honestCallGuarded21 s sanityStore68)).1 = _ ∧
    (eval H (honestCallGuarded21 s sanityStore68)).2.outcome = _ ∧
    (eval H (honestCallGuarded21 s sanityStore68)).2.attempts.map (fun a => pathClass21 a.result.outcome) = _
  simp only [honestCallGuarded21,admitted,ite_true,honestCall21,call]
  simp [H,sanityLog68,sanityFrames68,reads,List.map_append,pathClass21]

#print axioms sanity_joint_coins68
#print axioms native_sanity68
end PTOP.AspisPrivacyCertificate62
