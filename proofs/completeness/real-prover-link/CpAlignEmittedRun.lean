import PlatformWord
import CpAlignEmittedBase
import R2LRepairJoinEvents
import CpLinkComposed

/-!
# CpAlign Part 2(a): Instantiating `HonestCompactPub` and Run Data from `EmittedCallPublished` (`CpAlignEmittedRun`)

Combines `CpAlignEmittedBase.honestCompactPub_of_stage27` with `R2LRepairJoinModel.rowOf_encodeC2_eq`
and `R2LRepairJoinEvents.stage8_rows_invariants_of_accepted` to construct `k : Fin 8`, `modelPub`,
`runOf := runOfEmitted c pc H`, `nodeVal := nodeValOfEvents es`, `HonestCompactPub modelPub nodeVal`,
`PVSim.Prelude.material` acceptance, and all PVSim guard passes directly from
`EmittedCallPublished c st failure pc H` with ZERO extra hypotheses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Causal
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Repair PTOP.R2L.Asm
open ManySpend.Multi ManySpend.Quick
open CpLink CpTrace

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private theorem attemptInput_encodeC2_length (c : CompiledPayment) (pc : PC50)
    (r : Ready) (hs : List Semantic.Q) (i : Nat) :
    ((backbone21 (attemptInput c pc)).encodeC2 r hs i).length = 128 := by
  change ((rowOf c realModelGuard4).encodeC2 (restrictReady21 r) hs i).length = 128
  rw [rowOf_encodeC2_eq c realModelGuard4]
  exact encodeC223_length _ _ _ _ _ _ _ _ _ _ _ _ _ i

private theorem attemptInput_prior_invariants
    (c : CompiledPayment) (pc : PC50) (H : Hash) (k : Fin 8) (st_k : Store)
    (modelPub : Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k) modelPub) :
    let o := (body27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k)).2
    (∀ z ∈ o.priorResult.rows, z.row < 27) ∧ SemanticRowsHighZero (priorRecords o) := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k.val st_k
  let d := attemptData7 (backbone21 s).data k.val st_k
  let o := (body27 H s7 d).2
  have hpre_store : (eval H (preludeProgram14m d (backbone21 s).publicInput)).2.outcome = .Accepted q.ready := q.accepted
  have hpad_eq : s7.padding = (rowOf c realModelGuard4).padding (restrictReady21 q.ready) := by
    change paddingAt14m H (backbone21 s) (padding21 s) d = _
    unfold paddingAt14m selectPadding14m
    rw [hpre_store]
    dsimp only [padding21]
    have hsp : s.padding = (rowOf c realModelGuard4).padding := rfl
    have hrr : restrictReady21 (restrictReady q.ready) = restrictReady21 q.ready := rfl
    rw [hsp, hrr]
  have hm4 := (prefix_materials26 H s7 d q.ready q.sem q.accepted q.semantic).1
  have h4closed := honestCode4_closed (fun _ : Unit => d) () s7.publicInput s7.history H
    s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4
  dsimp only at h4closed
  rw [hm4] at h4closed
  obtain ⟨sc_act, hpath, h4eq⟩ := h4closed
  obtain ⟨hsc_eq, hsc_cut, hcirc_eq⟩ := stage_sumcheck27 H s7 d modelPub q
  have hsc_act_eq : sc_act = q.sc := by
    have hsum_eq := congrArg Prod.snd (sumcheckCode_path _ _ _ _ _ _ _ _ _ hpath)
    dsimp only at hsum_eq
    exact hsum_eq.symm.trans hsc_eq.symm
  subst hsc_act_eq
  have ho_prior : o.priorResult = finishCircle4
      (eval H (honestCode3 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum)).2 q.sc q.circ := by
    have h6 := six_priorResult26 H s7 d
    change o.priorResult = _ at h6
    rw [h6, h4eq]
    simp only [closedSuffix4, hsc_cut]
    have hcir_ev := congrArg Prod.snd (circleCode_eval s7.arith4
      (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
      s7.publicInput H q.sc.cursor)
    dsimp only at hcir_ev
    rw [← hcir_ev, ← hcirc_eq]
  have hjcall := honestCode3_val_eq_call3 s H st_k
    (eval H (preludeProgram14m d s.publicInput)).2.store k.val q.ready q.accepted rfl
  have hinv := stage8_rows_invariants_of_accepted c realModelGuard4 s.publicInput H
    (received (eval H (preludeProgram14m d s.publicInput)).1) s.history (nonceId d.coins.1)
    d.coins (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
    (eval H (preludeProgram14m d s.publicInput)).2.trace
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.sem
    (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)
    o.opening
    (by
      have hsem := q.semantic
      unfold semanticRun26 at hsem
      dsimp only at hsem
      rw [hpad_eq] at hsem
      exact hsem)
    (by
      have hcut' : (eval H (sumcheckCode s7.arith4
          (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          q.sem s7.publicInput 10 0
          (initialCursor4 s7.arith4
            (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem))).2.cut = none := by
        rw [← hsc_eq]; exact hsc_cut
      exact hcut')
  have hr4_eq : o.priorResult =
      finishCircle4
        (call3 s.publicInput s.history (received (eval H (preludeProgram14m d s.publicInput)).1)
          (eval H (preludeProgram14m d s.publicInput)).2.trace.length
          (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
            (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
            (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)).2)
            ((eval H (preludeProgram14m d s.publicInput)).2.trace.map EEvent.read ++
              (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)).2.events.map
                (fun e => .structured (relocate (eval H (preludeProgram14m d s.publicInput)).2.trace.length e)))
            (rowOf c realModelGuard4).helper
            (Semantic.applyPadding ((rowOf c realModelGuard4).padding (restrictReady21 q.ready)))
            (backbone21 s).encodeC2 (backbone21 s).maskSum)).2)
        (eval H (sumcheckCode (backbone21 (rowOf c realModelGuard4)).arith4
          ((backbone21 (rowOf c realModelGuard4)).arith4.columns
            (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          q.sem s.publicInput 10 0
          (initialCursor4 (backbone21 (rowOf c realModelGuard4)).arith4
            ((backbone21 (rowOf c realModelGuard4)).arith4.columns
              (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem))).2
        (eval H (circleCode (backbone21 (rowOf c realModelGuard4)).arith4
          ((backbone21 (rowOf c realModelGuard4)).arith4.columns
            (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
          s.publicInput
          (eval H (sumcheckCode (backbone21 (rowOf c realModelGuard4)).arith4
            ((backbone21 (rowOf c realModelGuard4)).arith4.columns
              (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
            q.sem s.publicInput 10 0
            (initialCursor4 (backbone21 (rowOf c realModelGuard4)).arith4
              ((backbone21 (rowOf c realModelGuard4)).arith4.columns
                (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
              q.sem))).2.cursor)).2 := by
    rw [ho_prior, hcirc_eq, hsc_eq]
    have hjc : (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s7.padding (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 = _ := hjcall
    change finishCircle4 (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s7.padding (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 _ _ = _
    rw [hjc]
    have hmp : Model.modelPad s H st_k k.val = (rowOf c realModelGuard4).padding (restrictReady21 q.ready) := hpad_eq
    have hd_eq : Model.modelAttemptData s k.val st_k = d := rfl
    have hh_eq : s.helper = (rowOf c realModelGuard4).helper := rfl
    have ha4_eq : s7.arith4 = (backbone21 (rowOf c realModelGuard4)).arith4 := rfl
    have hsp_eq : s7.publicInput = s.publicInput := rfl
    rw [hmp, hd_eq, hh_eq, ha4_eq, hsp_eq]
  dsimp only
  have hpri : priorRecords o = priorRecords ⟨o.priorResult, o.opening⟩ := rfl
  change (∀ z ∈ o.priorResult.rows, z.row < 27) ∧ SemanticRowsHighZero (priorRecords o)
  rw [hpri, hr4_eq]
  exact hinv

theorem honestCompactPub_of_attempt_published
    (c : CompiledPayment) (pc : PC50) (H : Hash) (k : Fin 8) (st_k : Store)
    (modelPub : Publication)
    (hp : (eval H (attemptCode21 (attemptInput c pc) k.val st_k)).2.outcome = .published modelPub) :
    ∃ (q : Stage27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k) modelPub)
      (ns : Store) (readyRaw : Ready),
      let es := (body27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k)).2.priorResult.priorCall.privateRun.events ++
          q.op.tree
      let d := attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k
      let run := runOfEmitted c pc H k
      HonestCompactPub modelPub (nodeValOfEvents es) ∧
      PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok run.2 ∧
      PVSim.Prelude.reserve run.1.digest run.2.nonce st_k = some ns ∧
      (PVSim.Prelude.material H (eraseEncoder d.encoder) d.witness run.1 run.2 ns).outcome = .Accepted readyRaw ∧
      finiteReady readyRaw = q.ready ∧
      c.effects.traceGuard q.received = true ∧
      realModelGuard4 q.received = true ∧
      realModelNonDegenerateCheck q.received = true := by
  obtain ⟨q⟩ := stages27 H (attemptInput c pc) k.val st_k modelPub hp
  obtain ⟨hgs, ⟨ns, readyRaw, hres, hmat, hfin, _, _, _⟩, hc1_width⟩ :=
    prelude_accepted_on_runOfEmitted c pc H k st_k q.ready q.accepted
  obtain ⟨hr4_lt, hhigh⟩ := attemptInput_prior_invariants c pc H k st_k modelPub q
  obtain ⟨hpub, htg, hg4, hnd⟩ := honestCompactPub_of_stage27 (attemptInput c pc) H k.val st_k modelPub
    hp q hc1_width (attemptInput_encodeC2_length c pc) hr4_lt hhigh
  exact ⟨q, ns, readyRaw, hpub, hgs, hres, hmat, hfin, htg, hg4, hnd⟩

/-- **Main Part 2(a) Theorem**: From `EmittedCallPublished c st failure pc H`, constructs
`(retried, k : Fin 8, modelPub, st_k, q, ns, readyRaw)` with `runOf := runOfEmitted c pc H` and
`nodeVal := nodeValOfEvents es`, proving:
1. Emitted proof bytes equal `compactProofVecOfPublication modelPub`,
2. `HonestCompactPub modelPub nodeVal` (ALL 16 fields),
3. `PVSim.Prelude.material` accepted `readyRaw` on `runOfEmitted c pc H k`,
4. All PVSim post-query guards passed.
ZERO extra hypotheses! -/
theorem from_emittedCallPublished
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (H : Hash)
    (hemit : EmittedCallPublished c st failure pc H) :
    ∃ (retried : prover.RetriedProof) (st' : Store)
      (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
      (k : Fin 8) (modelPub : Publication) (st_k : Store)
      (q : Stage27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k) modelPub)
      (ns : Store) (readyRaw : Ready),
      let es := (body27 H (attemptInput27 H (attemptInput c pc) k.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k)).2.priorResult.priorCall.privateRun.events ++
          q.op.tree
      let d := attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k
      let run := runOfEmitted c pc H k
      prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun j : Fin 8 => (c.effects.data j.val).available) failure))
        st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
        transport.Variant.S2 H [] (initPublicationSecrets pc) () =
        ok (.Ok retried, st', p', ()) ∧
      retried.proof = compactProofVecOfPublication modelPub ∧
      HonestCompactPub modelPub (nodeValOfEvents es) ∧
      PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok run.2 ∧
      PVSim.Prelude.reserve run.1.digest run.2.nonce st_k = some ns ∧
      (PVSim.Prelude.material H (eraseEncoder d.encoder) d.witness run.1 run.2 ns).outcome = .Accepted readyRaw ∧
      finiteReady readyRaw = q.ready ∧
      c.effects.traceGuard q.received = true ∧
      realModelGuard4 q.received = true ∧
      realModelNonDegenerateCheck q.received = true := by
  obtain ⟨retried, st', p', kNat, modelPub, hrust, hcall, hproof⟩ := hemit
  obtain ⟨_, hklt, st_k, hatt⟩ := callCode21_published_attempt (attemptInput c pc) H 8 0 [] kNat modelPub hcall
  let k : Fin 8 := ⟨kNat, by omega⟩
  obtain ⟨q, ns, readyRaw, hpub, hgs, hres, hmat, hfin, htg, hg4, hnd⟩ :=
    honestCompactPub_of_attempt_published c pc H k st_k modelPub hatt
  exact ⟨retried, st', p', k, modelPub, st_k, q, ns, readyRaw,
    hrust, hproof, hpub, hgs, hres, hmat, hfin, htg, hg4, hnd⟩

#print axioms honestCompactPub_of_attempt_published
#print axioms from_emittedCallPublished

end CpAlign
end
