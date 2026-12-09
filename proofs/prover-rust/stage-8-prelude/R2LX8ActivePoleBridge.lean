import R2LGlueMidStages
import R2LModelSumcheck

/-!
# Deliverable (d), part 2: Round-9 `ActivePole` refusal matches `attemptCode21_exit_early_guard`

Imports ONLY `R2LGlueMidStages` and `R2LModelSumcheck` (never `R2LModelStageBridge`), keeping
peak RSS under the 5 GiB cap. Combines `compiled_attempt_early_guard_rejected` with
`R2LModelSumcheck.attemptCode21_exit_early_guard`: when the round-9 active pole occurs, the
emitted single-attempt program and the model `attemptCode21` perform the exact same oracle
reads and produce the exact same refusal outcome (`verifier.Error.Rejected` / `.refused .extraMask9`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Glue PTOP.R2L.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev X8AttemptOut :=
  (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
    Store × Unit

/-- Main deliverable (d): when the round-9 active pole occurs (causing `buildWithMaterialProgram`
    to exit with `r1_wire.Error.ActivePole` and `sumcheckCode` to cut at `.extraMask r_idx`),
    the emitted single-attempt program and the model `attemptCode21` (`attemptCode21_exit_early_guard`)
    perform the exact same oracle reads and produce the exact same refusal outcome
    (`emitted = ok (.Err verifier.Error.Rejected, ns, ())`, `model = ⟨ns, .refused .extraMask9⟩`). -/
theorem active_pole_matches_model_early_guard {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (H : Hash) (store ns : Store) (k : Nat)
    (sec : Secrets) (ms ds : List Nat) (ready : Ready) (sem : Semantic.Success)
    (r_idx : Nat)
    (w : Stage1To4SuccessWitness st payment compiled H attempt nonce store)
    (hstore1 : w.store1 = ns)
    (backend1 : prover.Backend Hash) (r57 : List (Bytes × State))
    (hbuild :
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      ∀ (kf : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Aeneas.Std.Result X8AttemptOut)),
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 kf)).1 =
          r57 ++ (eval H (kf (.Err r1_wire.Error.ActivePole, backend1))).1 ∧
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 kf)).2 =
          (eval H (kf (.Err r1_wire.Error.ActivePole, backend1))).2)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hnonce_eq : sec.nonce = nonce)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          let sf := sourceFrame ctx sec.root
          let af := bindingFrame ctx
          let df := ExtraFrame.dSeed (answer H af) (answer H sf)
          (stream H true (answer H df) 4096 initial).value = some ds)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hsem :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad)
        b.encodeC2 b.maskSum)).2.outcome = .success sem)
    (hcut :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2.cut = some (.extraMask r_idx))
    (hr23 : let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
            let pf := ExtraFrame.statement pub.pubBytes
            let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) nonce
            let ctx : Context := ⟨answer H pf, answer H bf, nonce⟩
            w.r2 ++ w.r3 = modelPhase2Reads H ctx sec.root ++ modelPhase3Reads H ctx sec.root)
    (hr4_1 : let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
             let pf := ExtraFrame.statement pub.pubBytes
             let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) nonce
             let ctx : Context := ⟨answer H pf, answer H bf, nonce⟩
             w.r4_c1 = reads H (saltTrace H ctx sec.saltSeed 0x71))
    (hr4_2 : let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
             let pf := ExtraFrame.statement pub.pubBytes
             let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) nonce
             let ctx : Context := ⟨answer H pf, answer H bf, nonce⟩
             w.r4_c2 = reads H (saltTrace H ctx sec.saltSeed 0xf1))
    (hr57 :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      let semRun := eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad)
        b.encodeC2 b.maskSum)
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))
      r57 = tree.1 ++ semRun.1 ++ sc.1) :
    let emitted := eval H (compiledSingleAttemptProgram st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      payment compiled H attempt nonce store ()
      (fun out => .done (Aeneas.Std.Result.ok out)))
    let model := eval H (attemptCode21 s k store)
    emitted.1 = model.1 ∧
    emitted.2 = Aeneas.Std.Result.ok (.Err verifier.Error.Rejected, ns, ()) ∧
    model.2 = ⟨ns, .refused .extraMask9⟩ := by
  have hem := compiled_attempt_early_guard_rejected st
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    payment compiled H attempt nonce store () w backend1 r57 hbuild
    (fun out => .done (Aeneas.Std.Result.ok out))
  have hex := attemptCode21_exit_early_guard s H store ns k ready sem r_idx
    hacc hstore hsem hcut
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  have hpre := preludeProgram14m_accepted_reads s H store ns k sec ms ds
    hsec hres hm hd
  dsimp only [eval] at hem hex h3 hpre hm hd hr23 hr4_1 hr4_2 hr57 ⊢
  refine ⟨?_, ?_, hex.2⟩
  · rw [hem.1, hex.1, h3.1, hpre, hr57, List.append_nil]
    simp only [hpub, hvar, hnonce_eq]
    rw [← hr4_1, ← hr4_2]
    simp only [List.append_assoc]
    rw [← List.append_assoc w.r2 w.r3, hr23]
    simp only [List.append_assoc]
    rfl
  · rw [hem.2, hstore1]

#print axioms active_pole_matches_model_early_guard

end PTOP.R2L.X8
end
