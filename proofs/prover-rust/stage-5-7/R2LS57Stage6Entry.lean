import R2LS57Stage6Exec
import R2LS7Entry

/-!
# Stage 5–6 Delivery of `PTOP.R2L.S7.Stage7Entry` (`R2LS57Stage6Entry`)

Bridges `R2LS57Stage6Exec.stage56_exec_forward` directly to partner `pv-r2l-s7`'s
`PTOP.R2L.S7.Stage7Entry` and `PTOP.R2L.S7.stage7EmittedCont` (from `R2LS7Entry.lean`,
archive branch `wip/privacy/pv-r2l-s7`):
- For every oracle `H` and prelude `pre : List ExtraFrame` (including `pre = []` with `n_pre = 0`),
  either `host_semantic.build_with_material` returns a matched Stage 6 helper refusal
  (`.ActivePole` ↔ `.stopped (.helper .activePole)` or `.Public` ↔ `.stopped (.helper .publicError)`),
  or `host_semantic.build_with_material` equals `PTOP.R2L.S7.stage7EmittedCont` AND ALL 13 fields of
  `PTOP.R2L.S7.Stage7Entry` hold for the concrete values returned in THIS run.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S7

attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root eval call3 lastState3
  s57HelperExact s57EncodeC2 s57MaskSum

/-- Stage 5–6 outcome directly delivering `PTOP.R2L.S7.Stage7Entry` and
`PTOP.R2L.S7.stage7EmittedCont` in the accepted case. -/
inductive Stage56To7Outcome
    (H H_call : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
    (ready : Ready) (pad : Semantic.Padding)
    (pre : List ExtraFrame)
    (semRun : Semantic.Run) : Prop where
  | helperActivePole (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.ActivePole, backend1) →
      semRun.outcome = .stopped (.helper .activePole) →
      prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected →
      Stage56To7Outcome H H_call payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad pre semRun
  | helperPublicError (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.Public, backend1) →
      semRun.outcome = .stopped (.helper .publicError) →
      prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic →
      Stage56To7Outcome H H_call payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad pre semRun
  | accepted
      (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
        aspis_core.field.QM31)
      (bytes15 : alloc.vec.Vec U8)
      (backend2 : prover.Backend Hash)
      (tr15 : r1_wire.SemanticTranscript Hash)
      (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
      (dc : Array aspis_core.field.QM31 1024#usize)
      (initial_claim : aspis_core.field.QM31)
      (val val10 : Array U8 32#usize)
      (semSucc : Semantic.Success) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        stage7EmittedCont (I3.publicOf32 payment compiled) columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim →
      Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad
        (pre.map EEvent.read ++
          (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled))
            (PVSim.PreludeJoin.input a ready) 18)).2.events.map
            (fun e => .structured (relocate pre.length e)))
        H_call pre.length (s57HelperExact payment compiled)
        (mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
          val30 val32 val34 eta)
        eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc →
      (∀ c, backend2.c1 = some c → ∀ w ∈ c.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) →
      (∀ c, backend2.c2 = some c → ∀ w ∈ c.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) →
      ColumnsH1Balanced columns →
      Stage56To7Outcome H H_call payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad pre semRun

/-- Delivers `PTOP.R2L.S7.Stage7Entry` and `PTOP.R2L.S7.stage7EmittedCont` in the accepted case
(or a matched Stage 6 helper refusal) directly from `R2LS57Stage6Exec.stage56_exec_forward`. -/
theorem stage56_delivers_stage7_entry
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H H_call : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
    (pre : List ExtraFrame) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let prior := pre.map EEvent.read ++
      tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        (s57HelperExact payment compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    Stage56To7Outcome H H_call payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad pre semRun := by
  dsimp only
  have h56 := stage56_exec_forward guard2 reserve72
    sortTotal dedupTotal hAlloc payment compiled hcomp hst noised_c1 mask_only
    d_arr g_arr h1_pad_arr c1_salts c2_salts domain hdom_xy messages0 ready pad
    hEntry hpad_active H H_call a c0 store0 hist0 pre
  dsimp only at h56
  cases h56 with
  | helperActivePole backend1 hbuild hout herr =>
    exact Stage56To7Outcome.helperActivePole backend1 hbuild hout herr
  | helperPublicError backend1 hbuild hout herr =>
    exact Stage56To7Outcome.helperPublicError backend1 hbuild hout herr
  | accepted val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc
      hbuild hsem hchal htr15 hbytes15 hroots hcols hdc hinit hdom hmsgs hc1 hc2 hbal =>
    refine Stage56To7Outcome.accepted
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc hbuild ?_
      (fun c hc => by obtain ⟨cc1, hcc1, _, hw1⟩ := hc1; rw [hcc1] at hc; injection hc with heq; subst heq; exact hw1)
      (fun c hc => by obtain ⟨cc2, hcc2, _, hw2⟩ := hc2; rw [hcc2] at hc; injection hc with heq; subst heq; exact hw2)
      hbal
    obtain ⟨c1, hv, s4, s6, h1, hc1_from, hhv, hs4, hs6, hh1, hh1_c, hq4, hsemc⟩ := hcols
    have hh1_c' : ∀ {I : Inhabited aspis_core.field.QM31} (r : Nat), r < 1024 →
        PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
          aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I h1.val r) := by
      intro I r hr
      have h1024 : (1024#usize).val = 1024 := rfl
      have hlt : r < h1.val.length := by have := h1.property; omega
      have hc := hh1_c r hr
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hc ⊢
      exact hc
    exact
      { sem_accepted := hsem
        prior_no_semantic := prior_no_semantic_of_prelude_tree1
          (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready) 18 pre
        challenges_eq := ⟨hchal.1, hchal.2.1, hchal.2.2.1, hchal.2.2.2.1, hchal.2.2.2.2.1, rfl,
          hchal.2.2.2.2.2⟩
        tr15_eq := htr15
        bytes15_eq := hbytes15
        roots_eq := hroots
        columns_built := ⟨c1, hv, s4, s6, h1, hc1_from, hhv, hs4, hs6, hh1, fun r hr => hh1_c' r hr, hq4, hsemc⟩
        dc_eq := hdc
        initial_claim_eq := hinit
        backend2_domain := hdom
        backend2_messages := hmsgs
        c1_values := ⟨hc1.choose, hc1.choose_spec.1, hc1.choose_spec.2.1⟩
        c2_values := ⟨hc2.choose, hc2.choose_spec.1, hc2.choose_spec.2.1⟩ }

#print axioms stage56_delivers_stage7_entry

end PTOP.R2L.S57
end
