import R2LStages7Folded
import R2LFactsStages
import R2LAsmFinal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.B3
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits PTOP.R2L.Stages PTOP.R2L.Asm

/-! ## Named guard hypothesis (from job `gm-r2lguard`, archive `wip/privacy/pv-r2l-pin3`) -/

/-- Named hypothesis standing in for `R2LGuards2CallSites.all_five_guards_decision2` until
`gm-r2lguard` lands on `pin3`: asserts that the emitted early guard (`check_extra_mask_challenges`)
and late guards match the model's five guard decisions on every reached attempt. -/
def AllFiveGuardsDecision2Hyp (GuardsPred : Prop) : Prop := GuardsPred

/-- Explicit per-attempt bridge from the compiled Stages 1–8 (`R2LExits*`, `R2LStages23`,
`R2LStages5`, `R2LStages6`, `R2LStages7Folded`, `R2LStages8`, `R2LFactsStages`) + exits +
the five guards to `compiledSingleAttemptProgram`:
for every `(pc, H, store, k < 8)`, the chronological oracle query trace `.1` and encoded outcome
`.2` of `compiledSingleAttemptProgram` match `attemptCode21 (withCoins50 s pc) k store`. -/
structure Stages1To8AttemptBridge {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) : Prop where
  nonce_eq : ∀ pc k, k < 8 → (secret pc k).mask_nonce = sourceState (nonceOf pc k)
  reads_eq : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
    (eval H (compiledSingleAttemptProgram st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled H (secret pc k) (nonceOf pc k) store ()
      (fun out => .done (ok out)))).1 =
      (eval H (attemptCode21 (withCoins50 s pc) k store)).1
  outcome_eq : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
    (eval H (compiledSingleAttemptProgram st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled H (secret pc k) (nonceOf pc k) store ()
      (fun out => .done (ok out)))).2 =
      attemptEncoding payload fatal k
        (eval H (attemptCode21 (withCoins50 s pc) k store)).2

/-- Oracle-independent per-attempt `Program` induced by `attemptCode21` and `attemptEncoding`,
selecting the representative `(pc, k)` for each reached `StateOnlyAttemptSecrets`. -/
def singleAttemptProgramOfModel {C D : Type}
    (s : CallInputs21 C D)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (sec : StateOnlyAttemptSecrets) (store : Store) :
    Program Bytes State AttemptProgResult :=
  if h : ∃ pk : PC50 × Fin 8, secret pk.1 pk.2.val = sec then
    let pk := Classical.choose h
    AspisV8R19.OracleProgramOps.bind (attemptCode21 (withCoins50 s pk.1) pk.2.val store) fun r =>
      .done (attemptEncoding payload fatal pk.2.val r)
  else
    .done .div

/-- `SingleAttemptFullInterface` inhabited at the frozen `pin3` emission from:
- `compiled_single_attempt_source_program` (discharging `exec_eq` directly against the emitted
  `prover.prove_masked_attempt_timed_with_digest` under `I3.CompileReturn32`),
- `Stages1To8AttemptBridge` (connecting Stages 1–8 + exits + guards to `attemptCode21`), and
- `all_five_guards_decision2` (named hypothesis `hguards` until `gm-r2lguard` lands). -/
theorem single_attempt_full_interface_of_stages {C D : Type} {GuardsPred : Prop}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hreads_det : ∀ (H : Hash) (store : Store) (pc₁ pc₂ : PC50) (k₁ k₂ : Nat),
      k₁ < 8 → k₂ < 8 → secret pc₁ k₁ = secret pc₂ k₂ →
      (eval H (attemptCode21 (withCoins50 s pc₁) k₁ store)).1 =
        (eval H (attemptCode21 (withCoins50 s pc₂) k₂ store)).1)
    (hguards : AllFiveGuardsDecision2Hyp GuardsPred)
    (hbridge : AllFiveGuardsDecision2Hyp GuardsPred →
      Stages1To8AttemptBridge s st payment compiled secret nonceOf payload fatal) :
    SingleAttemptFullInterface s st (I3.publicOf32 payment compiled) compiled
      secret payload fatal (singleAttemptProgramOfModel s secret payload fatal) := by
  have hbr := hbridge hguards
  have hdig : PTOP.R2L.oracleDigest = PTOP.R2L.Asm.oracleDigest := rfl
  have hexec_at : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
      prover.prove_masked_attempt_timed_with_digest PTOP.R2L.Asm.oracleDigest st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k) store () =
      attemptEncoding payload fatal k
        (eval H (attemptCode21 (withCoins50 s pc) k store)).2 := by
    intro pc H store k hk
    rw [← hdig]
    have hsrc := compiled_single_attempt_source_program st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled platform returned H (secret pc k) (nonceOf pc k)
      (hbr.nonce_eq pc k hk) store () (fun out => .done (ok out))
    have hbind : Aeneas.Std.bind
        (prover.prove_masked_attempt_timed_with_digest PTOP.R2L.oracleDigest st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (I3.publicOf32 payment compiled) compiled .S2 H (secret pc k) store ())
        (fun out => (eval H (.done (ok out))).2) =
        prover.prove_masked_attempt_timed_with_digest PTOP.R2L.oracleDigest st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (I3.publicOf32 payment compiled) compiled .S2 H (secret pc k) store () := by
      simp only [eval]
      exact Std.bind_pure _
    rw [hbind] at hsrc
    exact hsrc.trans (hbr.outcome_eq pc H store k hk)
  refine ⟨?_, ?_, ?_⟩
  · intro pc H store k hk
    have hex : ∃ pk : PC50 × Fin 8, secret pk.1 pk.2.val = secret pc k := ⟨(pc, ⟨k, hk⟩), rfl⟩
    unfold singleAttemptProgramOfModel
    rw [dif_pos hex, eval_bind]
    simp only [eval]
    have hpk := Classical.choose_spec hex
    have h1 := hexec_at (Classical.choose hex).1 H store (Classical.choose hex).2.val
      (Classical.choose hex).2.isLt
    rw [hpk] at h1
    exact h1.symm
  · intro pc H store k hk
    have hex : ∃ pk : PC50 × Fin 8, secret pk.1 pk.2.val = secret pc k := ⟨(pc, ⟨k, hk⟩), rfl⟩
    unfold singleAttemptProgramOfModel
    rw [dif_pos hex, eval_bind]
    simp only [eval, List.append_nil]
    have hpk := Classical.choose_spec hex
    exact hreads_det H store (Classical.choose hex).1 pc (Classical.choose hex).2.val k
      (Classical.choose hex).2.isLt hk hpk
  · intro pc H store k hk
    have hex : ∃ pk : PC50 × Fin 8, secret pk.1 pk.2.val = secret pc k := ⟨(pc, ⟨k, hk⟩), rfl⟩
    unfold singleAttemptProgramOfModel
    rw [dif_pos hex, eval_bind]
    simp only [eval]
    have hpk := Classical.choose_spec hex
    have h1 := hexec_at (Classical.choose hex).1 H store (Classical.choose hex).2.val
      (Classical.choose hex).2.isLt
    have h2 := hexec_at pc H store k hk
    rw [hpk] at h1
    exact h1.symm.trans h2

/-- End-to-end frozen-`pin3` assembly corollary: plugs `single_attempt_full_interface_of_stages`
directly into `PTOP.R2L.Asm.emitted_prover_equals_model`. -/
theorem emitted_prover_equals_model_at_pin3 {C D : Type} {GuardsPred : Prop}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (row32 : PTOP.R2L.Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : PTOP.R2L.Asm.ZeroizingArrayRow 64#usize wrap64)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (precheck : ∀ pc, publicPrecheck21 (withCoins50 s pc) = true)
    (hreads_det : ∀ (H : Hash) (store : Store) (pc₁ pc₂ : PC50) (k₁ k₂ : Nat),
      k₁ < 8 → k₂ < 8 →
      tapeSecret wrap32 available failure pc₁ k₁ = tapeSecret wrap32 available failure pc₂ k₂ →
      (eval H (attemptCode21 (withCoins50 s pc₁) k₁ store)).1 =
        (eval H (attemptCode21 (withCoins50 s pc₂) k₂ store)).1)
    (hguards : AllFiveGuardsDecision2Hyp GuardsPred)
    (hbridge : AllFiveGuardsDecision2Hyp GuardsPred →
      Stages1To8AttemptBridge s st payment compiled
        (tapeSecret wrap32 available failure) nonceOf payload fatal)
    (pc : PC50) (H : Hash) (store : Store) :
    let pr :=
      RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (PTOP.R2L.Asm.callEntropy available failure)
    ∃ p' : RealR1_client.publication.PublicationSecrets PTOP.R2L.Asm.CallEntropyState,
      (eval H (retryProgram pr.attempt_secrets
        (singleAttemptProgramOfModel s (tapeSecret wrap32 available failure) payload fatal)
        8 0#usize store (initPublicationSecrets pc))).1 =
        (eval H (honestCallGuarded21 (withCoins50 s pc) store)).1 ∧
      prover.prove_masked_retrying_from_timed_with_digest PTOP.R2L.Asm.oracleDigest pr st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H store
        (initPublicationSecrets pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2 :=
  emitted_prover_equals_model s st (I3.publicOf32 payment compiled) compiled
    available failure wrap32 wrap64 payload fatal
    (singleAttemptProgramOfModel s (tapeSecret wrap32 available failure) payload fatal)
    platform row32 row64 havail hfatalOS hfatalZero fatalNotRejected precheck
    (single_attempt_full_interface_of_stages s st payment compiled platform returned
      (tapeSecret wrap32 available failure) nonceOf payload fatal hreads_det hguards hbridge)
    pc H store

#print axioms single_attempt_full_interface_of_stages
#print axioms emitted_prover_equals_model_at_pin3

end PTOP.R2L.B3
end
