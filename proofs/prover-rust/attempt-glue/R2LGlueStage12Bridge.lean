import R2LGlueStage2Eq
import R2LGluePrelude
import R2LGlueCpsBindStages234
import R2LModelPrelude

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages
open PTOP.R2L.Model

/-!
# Stages 1–2 Emitted ↔ Model Bridge (Reservation Refusal & `21345`-Mask Exhaustion)

Discharges BOTH `.1` (exact oracle read list) and `.2` (outcome & store) of
`compiledSingleAttemptProgram` against `attemptCode21 (withCoins50 s pc) k store`
with zero witness structures, zero `hmodel_*`, and zero `hr*`.
-/

private theorem cps_bind_of_eval_eq {Out : Type} (H : Hash)
    (P : ∀ {B : Type}, (Out → Program Bytes State (Result B)) → Program Bytes State (Result B))
    (hlaw : CpsBindLaw H P) (r : List (Bytes × State)) (v : Out)
    (heq : eval H (P (fun out => .done (ok out))) = (r, ok v)) :
    ∀ (A : Type) (k : Out → Program Bytes State (Result A)),
      (eval H (P k)).1 = r ++ (eval H (k v)).1 ∧
      (eval H (P k)).2 = (eval H (k v)).2 := by
  intro A k
  have hl := hlaw.law k
  dsimp only at hl
  have hex : ∃ out, (eval H (P (fun out => .done (ok out)))).2 = ok out :=
    ⟨v, congrArg Prod.snd heq⟩
  rw [dif_pos hex] at hl
  have hch : Classical.choose hex = v :=
    Result.ok_injective ((Classical.choose_spec hex).symm.trans (congrArg Prod.snd heq))
  rw [hch, congrArg Prod.fst heq] at hl
  exact hl

/-- Stage 1–2 reservation-refusal bridge: when `reserve digest nonce store = none` and
`st.reserve` returns `ok (false, store)`, the emitted single attempt and model attempt
have identical read lists `reads H [pf, bf]` and identical encoded outcomes. -/
theorem stage12_exit_reservation_bridge {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue) (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) (sec : Secrets)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (hsec : getSecrets (modelAttemptData (withCoins50 s pc) k store).coins
      (modelAttemptData (withCoins50 s pc) k store).available = .ok sec)
    (hnonce_eq : sec.nonce = nonceOf pc k)
    (hattempt_nonce : (secret pc k).mask_nonce = sourceState (nonceOf pc k))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k).field_mask_entropy = ok (sourceState sec.root))
    (hres_model : reserve (answer H (ExtraFrame.statement
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)) (nonceOf pc k) store = none)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState (nonceOf pc k)) = ok (false, store))
    (hmap_err : core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (.Err .ReusedMaskNonce : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError)
      prover.mask_error = ok (.Err (fatal .reservation))) :
    let emitted := eval H (compiledSingleAttemptProgram st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled H (secret pc k) (nonceOf pc k) store () (fun out => .done (ok out)))
    let model := eval H (attemptCode21 (withCoins50 s pc) k store)
    emitted.1 = model.1 ∧
    emitted.2 = attemptEncoding payload fatal k model.2 := by
  intro emitted model
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest (nonceOf pc k)
  let binding := answer H bf
  let ctx : Context := ⟨digest, binding, nonceOf pc k⟩
  have h2 := stage2_reused_nonce_eq st H ctx sec.root (secret pc k) store store
    hattempt_nonce hderef hres_rust
  have h2_cps := cps_bind_of_eval_eq H
    (fun {B} cont => reserveAndBuildMaterialProgram st H (secret pc k) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState (nonceOf pc k))) store cont)
    (reserve_and_build_material_bind_law H st H (secret pc k) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState (nonceOf pc k))) store)
    [] (.Err .ReusedMaskNonce, store) h2
  have hem := compiled_attempt_stage2_err_exit st
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    payment compiled H (secret pc k) (nonceOf pc k) store store ()
    .ReusedMaskNonce (fatal .reservation) [] (h2_cps _) hmap_err (fun out => .done (ok out))
  have hpub' : (withCoins50 s pc).publicInput = pub := hpub
  have hvar' : (withCoins50 s pc).variant = 2 := hvar
  have hres' : reserve (answer H (ExtraFrame.statement (withCoins50 s pc).publicInput.pubBytes))
      sec.nonce store = none := by
    rw [hpub', hnonce_eq]; exact hres_model
  have hmod := attemptCode21_exit_reservation (withCoins50 s pc) H store k sec hsec hres'
  refine ⟨?_, ?_⟩
  · dsimp only [emitted, model]
    rw [hem.1, hmod.1]
    dsimp only [modelPhase1Reads]
    rw [hpub', hvar', hnonce_eq]
    dsimp only [pub, pf, bf, digest]
    simp only [eval, List.append_nil]
  · dsimp only [emitted, model]
    rw [hem.2, hmod.2]
    rfl

/-- Stage 1–2 mask-exhaustion bridge at exact frozen `pin3` count `21345`:
when `reserve digest nonce store = some ns` and `stream H false mseed 21345 initial` returns `none`,
the emitted single attempt and model attempt have identical read lists
`reads H [pf, bf] ++ modelPhase2Reads H ctx sec.root` and identical encoded outcomes
`ok (.Err verifier.Error.Rejected, ns, ())`. -/
theorem stage12_exit_mask_exhausted_bridge {C D : Type}
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue) (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (hsec : getSecrets (modelAttemptData (withCoins50 s pc) k store).coins
      (modelAttemptData (withCoins50 s pc) k store).available = .ok sec)
    (hroot : nonzero sec.root)
    (hnonce_eq : sec.nonce = nonceOf pc k)
    (hattempt_nonce : (secret pc k).mask_nonce = sourceState (nonceOf pc k))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k).field_mask_entropy = ok (sourceState sec.root))
    (hres_model : reserve (answer H (ExtraFrame.statement
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)) (nonceOf pc k) store = some ns)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState (nonceOf pc k)) = ok (true, ns))
    (hnone :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) (nonceOf pc k)
      let ctx : Context := ⟨answer H pf, answer H bf, nonceOf pc k⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = none)
    (hmap_err : core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (.Err .MaskSampleExhausted : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError)
      prover.mask_error = ok (.Err verifier.Error.Rejected)) :
    let emitted := eval H (compiledSingleAttemptProgram st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled H (secret pc k) (nonceOf pc k) store () (fun out => .done (ok out)))
    let model := eval H (attemptCode21 (withCoins50 s pc) k store)
    emitted.1 = model.1 ∧
    emitted.2 = attemptEncoding payload fatal k model.2 := by
  intro emitted model
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest (nonceOf pc k)
  let binding := answer H bf
  let ctx : Context := ⟨digest, binding, nonceOf pc k⟩
  have h2 := stage2_mask_exhausted_21345_eq platform hcells hactive st H ctx sec.root hroot hnone
    (secret pc k) store ns hattempt_nonce hderef hres_rust
  have h2_cps := cps_bind_of_eval_eq H
    (fun {B} cont => reserveAndBuildMaterialProgram st H (secret pc k) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState (nonceOf pc k))) store cont)
    (reserve_and_build_material_bind_law H st H (secret pc k) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState (nonceOf pc k))) store)
    (reads H (maskFrame ctx sec.root :: (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).trace))
    (.Err .MaskSampleExhausted, ns) h2
  have hem := compiled_attempt_stage2_err_exit st
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    payment compiled H (secret pc k) (nonceOf pc k) store ns ()
    .MaskSampleExhausted verifier.Error.Rejected _ (h2_cps _) hmap_err (fun out => .done (ok out))
  have hpub' : (withCoins50 s pc).publicInput = pub := hpub
  have hvar' : (withCoins50 s pc).variant = 2 := hvar
  have hres' : reserve (answer H (ExtraFrame.statement (withCoins50 s pc).publicInput.pubBytes))
      sec.nonce store = some ns := by
    rw [hpub', hnonce_eq]; exact hres_model
  have hm' :
      let pf' := ExtraFrame.statement (withCoins50 s pc).publicInput.pubBytes
      let bf' := ExtraFrame.precommit (withCoins50 s pc).publicInput.pubBytes (withCoins50 s pc).variant
        (answer H pf') sec.nonce
      let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
      (stream H false (answer H (maskFrame ctx' sec.root)) 21345 initial).value = none := by
    dsimp only; rw [hpub', hvar', hnonce_eq]; exact hnone
  have hmod := attemptCode21_exit_mask_exhausted (withCoins50 s pc) H store ns k sec hsec hres' hm'
  dsimp only at hmod
  refine ⟨?_, ?_⟩
  · dsimp only [emitted, model]
    rw [hem.1, hmod.1]
    dsimp only [modelPhase1Reads, modelPhase2Reads]
    rw [hpub', hvar', hnonce_eq]
    dsimp only [pub, pf, bf, digest, binding, ctx]
    simp only [eval, List.append_nil]
  · dsimp only [emitted, model]
    rw [hem.2, hmod.2]
    rfl

#print axioms stage12_exit_reservation_bridge
#print axioms stage12_exit_mask_exhausted_bridge

end PTOP.R2L.Glue
