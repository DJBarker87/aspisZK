import R2LAsm2Target
import R2LGlueStage12Bridge
import R2LGlueMaskLayoutCounts

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Model PTOP.R2L.Asm PTOP.R2L.Asm2

/-!
# Stage 1–2 Outcome Bridges Directly on `prover.prove_masked_attempt_timed_with_digest`

Parameterized over arbitrary `chk : prover.AttemptCheck Unit` and
`dec : PublicChallenges7 → Bool` (serving both `CoreCheck` and `NonDegenerateCheck`),
matching `PTOP.R2L.Asm2.AttemptOutcomeTarget` directly:
- `getSecrets_ok_props`: `getSecrets c avail = .ok sec → nonzero sec.root ∧ nonzero sec.saltSeed ∧ sec.nonce = c.1`
- `emitted_timed_attempt_eq_eval`: connects `prover.prove_masked_attempt_timed_with_digest`
  directly to `(eval H (compiledSingleAttemptProgram ...)).2`
- `stage12_exit_reservation_target`: reservation-refusal branch of `AttemptOutcomeTarget`
- `stage12_exit_mask_exhausted_target`: 21345-mask-exhaustion branch of `AttemptOutcomeTarget`
  (discharging `hcells`, `hactive`, `hroot` via `pin3_mask_layout_counts` and `getSecrets_ok_props`)
-/

private theorem entropy_ok_props (nonce : State) (t : Fin 16 → State × State)
    (avail : Fin 16 → Bool) (l : List (Fin 16)) (sec : Secrets)
    (h : entropy nonce t avail l = .ok sec) :
    nonzero sec.root ∧ nonzero sec.saltSeed ∧ sec.nonce = nonce := by
  induction l with
  | nil =>
    simp [entropy] at h
  | cons i rest ih =>
    unfold entropy at h
    split_ifs at h with ha hnz
    · cases h
      exact ⟨hnz.1, hnz.2, rfl⟩
    · exact ih h

/-- Any successful `getSecrets` draw produces nonzero `root` and `saltSeed` and `sec.nonce = c.1`. -/
theorem getSecrets_ok_props (c : Coins) (avail : Fin 16 → Bool) (sec : Secrets)
    (h : getSecrets c avail = .ok sec) :
    nonzero sec.root ∧ nonzero sec.saltSeed ∧ sec.nonce = c.1 := by
  unfold getSecrets at h
  split_ifs at h with hn
  exact entropy_ok_props c.1 c.2 avail (List.finRange 16) sec h

private theorem result_bind_ok_id {α : Type} (m : Result α) :
    Aeneas.Std.bind m (fun x => ok x) = m := by
  simpa [bind_tc_eq] using (bind_pure m)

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

/-- Direct reduction of `prover.prove_masked_attempt_timed_with_digest` to
`(eval H (compiledSingleAttemptProgram ...)).2`. -/
theorem emitted_timed_attempt_eq_eval
    (st : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (hnonce : attempt.mask_nonce = sourceState nonce)
    (store : Store) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H attempt store () =
      (eval H (compiledSingleAttemptProgram st chk payment compiled H attempt nonce store ()
        (fun out => .done (ok out)))).2 := by
  have h := compiled_single_attempt_source_program st chk payment compiled
    platform returned H attempt nonce hnonce store () (fun out => .done (ok out))
  simpa [eval, result_bind_ok_id] using h

/-- Stage 1–2 reservation-refusal branch of `AttemptOutcomeTarget` for arbitrary `chk` and `dec`. -/
theorem stage12_exit_reservation_target {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue) (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : (s.data k.val).available = available k)
    (hsec : getSecrets (coinsOf50 pc k) (available k) = .ok sec)
    (hattempt_nonce : (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hres_model : reserve (answer H (ExtraFrame.statement
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)) sec.nonce store = none)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (false, store))
    (hfatal_res : prover.mask_error .ReusedMaskNonce = ok (fatal .reservation)) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
      attemptEncoding payload fatal k.val
        (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2 := by
  rw [emitted_timed_attempt_eq_eval st chk payment compiled platform returned
    H (secret pc k.val) sec.nonce hattempt_nonce store]
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
  let binding := answer H bf
  let ctx : Context := ⟨digest, binding, sec.nonce⟩
  have h2 := stage2_reused_nonce_eq st H ctx sec.root (secret pc k.val) store store
    hattempt_nonce hderef hres_rust
  have h2_cps := cps_bind_of_eval_eq H
    (fun {B} cont => reserveAndBuildMaterialProgram st H (secret pc k.val) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState sec.nonce)) store cont)
    (reserve_and_build_material_bind_law H st H (secret pc k.val) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState sec.nonce)) store)
    [] (.Err .ReusedMaskNonce, store) h2
  have hmap_err : core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (.Err .ReusedMaskNonce : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError)
      prover.mask_error = ok (.Err (fatal .reservation)) := by
    simp [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once, hfatal_res]
  have hem := compiled_attempt_stage2_err_exit st chk
    payment compiled H (secret pc k.val) sec.nonce store store ()
    .ReusedMaskNonce (fatal .reservation) [] (h2_cps _) hmap_err (fun out => .done (ok out))
  let s' := { s with publicCheck := dec }
  have hsec' : getSecrets (modelAttemptData (withCoins50 s' pc) k.val store).coins
      (modelAttemptData (withCoins50 s' pc) k.val store).available = .ok sec := by
    simp [modelAttemptData, attemptData7, backbone21, withCoins50, s', k.isLt, havail, hsec]
  have hres' : reserve (answer H (ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes))
      sec.nonce store = none := by
    change reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = none
    rw [hpub]; exact hres_model
  have hmod := attemptCode21_exit_reservation (withCoins50 s' pc) H store k.val sec hsec' hres'
  rw [hem.2, hmod.2]
  rfl

/-- Stage 1–2 mask-exhaustion branch of `AttemptOutcomeTarget` at exact frozen `pin3` count `21345`,
for arbitrary `chk` and `dec`, discharging `hcells`, `hactive`, and `nonzero sec.root`. -/
theorem stage12_exit_mask_exhausted_target {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (returned : I3.CompileReturn32 payment compiled)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue) (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8) (sec : Secrets)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : (s.data k.val).available = available k)
    (hsec : getSecrets (coinsOf50 pc k) (available k) = .ok sec)
    (hattempt_nonce : (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hres_model : reserve (answer H (ExtraFrame.statement
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)) sec.nonce store = some ns)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hnone :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = none) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
      attemptEncoding payload fatal k.val
        (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2 := by
  rw [emitted_timed_attempt_eq_eval st chk payment compiled platform returned
    H (secret pc k.val) sec.nonce hattempt_nonce store]
  obtain ⟨hcells, hactive⟩ := pin3_mask_layout_counts platform contents reserve72 hrange hpair
    sortTotal sortPerm dedupTotal dedupMem
  have hroot : nonzero sec.root := (getSecrets_ok_props (coinsOf50 pc k) (available k) sec hsec).1
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
  let binding := answer H bf
  let ctx : Context := ⟨digest, binding, sec.nonce⟩
  have h2 := stage2_mask_exhausted_21345_eq platform hcells hactive st H ctx sec.root hroot hnone
    (secret pc k.val) store ns hattempt_nonce hderef hres_rust
  have h2_cps := cps_bind_of_eval_eq H
    (fun {B} cont => reserveAndBuildMaterialProgram st H (secret pc k.val) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState sec.nonce)) store cont)
    (reserve_and_build_material_bind_law H st H (secret pc k.val) (sourceState binding)
      (timedSourceContext (sourceState digest) (sourceState sec.nonce)) store)
    (reads H (maskFrame ctx sec.root :: (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).trace))
    (.Err .MaskSampleExhausted, ns) h2
  have hmap_err : core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (.Err .MaskSampleExhausted : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError)
      prover.mask_error = ok (.Err verifier.Error.Rejected) := by
    simp [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once,
      prover.mask_error,
      StateOnlyMaskBuildError.Insts.CoreCmpPartialEqStateOnlyMaskBuildError.eq]
  have hem := compiled_attempt_stage2_err_exit st chk
    payment compiled H (secret pc k.val) sec.nonce store ns ()
    .MaskSampleExhausted verifier.Error.Rejected _ (h2_cps _) hmap_err (fun out => .done (ok out))
  let s' := { s with publicCheck := dec }
  have hsec' : getSecrets (modelAttemptData (withCoins50 s' pc) k.val store).coins
      (modelAttemptData (withCoins50 s' pc) k.val store).available = .ok sec := by
    simp [modelAttemptData, attemptData7, backbone21, withCoins50, s', k.isLt, havail, hsec]
  have hres' : reserve (answer H (ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes))
      sec.nonce store = some ns := by
    change reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns
    rw [hpub]; exact hres_model
  have hm' :
      let pf' := ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes
      let bf' := ExtraFrame.precommit (withCoins50 s' pc).publicInput.pubBytes (withCoins50 s' pc).variant
        (answer H pf') sec.nonce
      let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
      (stream H false (answer H (maskFrame ctx' sec.root)) 21345 initial).value = none := by
    dsimp only
    change (stream H false (answer H (maskFrame ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
      answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
      sec.nonce⟩ sec.root)) 21345 initial).value = none
    rw [hpub, hvar]
    exact hnone
  have hmod := attemptCode21_exit_mask_exhausted (withCoins50 s' pc) H store ns k.val sec hsec' hres' hm'
  rw [hem.2, hmod.2]
  rfl

#print axioms getSecrets_ok_props
#print axioms emitted_timed_attempt_eq_eval
#print axioms stage12_exit_reservation_target
#print axioms stage12_exit_mask_exhausted_target

end PTOP.R2L.Glue
