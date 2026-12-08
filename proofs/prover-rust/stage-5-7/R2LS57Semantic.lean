import R2LS57Columns
import R2LGlueStages567
import R2LModelSemantic
import Pin3ConTranscriptTotal

/-!
# Stage 5–6 Semantic Transcript & Refusal Equivalence (`R2LS57Semantic`)

Connects the emitted `ProverAspis` Stage 5 (C1 tree + `SemanticTranscript.new`) and Stage 6
(rows 0–1, helper/padding/length/sum checks, C2 tree, rows 2–14) to the privacy model's
`treeCode` and `semanticCode` (`R2LModelSemantic`) for EVERY oracle `H`:
1. `semantic_error_public`: `prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic`
   (companion to `semantic_error_active_pole` / `semantic_error_equal_circle_points`).
2. `stage5_c1_tree_and_sem_new_eq`: from `Stage5EntryRelation`, the emitted C1 salted leaves +
   binary tree + `SemanticTranscript.new` produce exact C1 root, exact initial transcript
   `{ state := sourceState (lastState3 (PModel.run x H d1 18)), hash := H, next_row := 0#u8 }`,
   exact `.1` read list equal to `(eval H (treeCode x d1 18)).1`, and exact `.2` continuation
   pass-through.
3. `stage6_scalar_step_eq`: single semantic row step (`row ≤ 14`) combining `r1_wire_record_ok_bytes`,
   `Pin3Con.qm31_sample_total`, `Pin3Con.vec_extend_u8_total`, and `semantic_scalar_step_cps_eq`,
   producing exact reads `(eval H (stepCode3 x s row.val tag p)).1`, canonical `QM31`, and exact
   advanced transcript.
4. `stage6_semantic_stopped_eq`: on ANY semantic stop immediately after rows 0–1 (helper error,
   padding error, helper length ≠ 1024, or helper sum ≠ 0), emitted reads equal
   `(eval H (treeCode x d1 18)).1 ++ (eval H (semanticCode ...)).1` (via
   `R2LModelSemantic.semanticCode_stopped_reads`) and emitted outcome stops with `(.Err e, commitments1)`.
5. `stage6_semantic_accepted_eq`: when all 4 checks pass, Stage 6 (rows 0–1 + C2 tree + rows 2–14)
   produces exact reads `(eval H (semanticCode ...)).1` (via `R2LModelSemantic.semanticCode_accepted_reads`),
   canonical challenges, output transcript `{ state := sourceState sem.state, hash := H, next_row := 15#u8 }`,
   and bounded transcript buffer length (`bytes15.val.length + 9010 ≤ Usize.max`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model

private local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

/-- `prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic` (exact match to
non-pole semantic stops in `semanticFailure21`). -/
theorem semantic_error_public :
    prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic := by
  unfold prover.semantic_error r1_wire.Error.Insts.CoreCmpPartialEqError.eq
  simp [r1_wire.Error.read_discriminant, bind_tc_eq, bind_ok]

/-- Stage 5 (C1 salted leaves + binary tree + `SemanticTranscript.new`) exact `.1` and `.2`
equivalence with the model's `treeCode x (input a ready) 18` for every oracle `H`. -/
theorem stage5_c1_tree_and_sem_new_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding} (a : Nat)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 27) (hwlen : 27 ≤ words.val.length)
    (hbase_lane : ∀ j, j < 26 → lanes.val[j]!.val < 26)
    (hsec_lane : 26 ≤ lanes.val[26]!.val)
    (hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      words.val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length)
    (hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = ready.payload u)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18)
    (pubBytes : Slice U8) (lenU32 : U32)
    (htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pubBytes) =
      ok (.Ok lenU32))
    (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length) :
    let d1 := input a ready
    let dm := alloc.vec.Vec.deref_mut initLeaves
    let root := PModel.foldRow x H d1 18 0
    let semStart := lastState3 (PModel.run x H d1 18)
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState root] ∧
      ∀ {A : Type} (cont : core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error →
          Program Bytes State (Result A)),
        let prog := saltedLeavesProgram 113#u8 lanes words c1_salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) fun treeOpt =>
            match treeOpt with
            | none => cont (.Err r1_wire.Error.Public)
            | some tr => semanticTranscriptNewProgram H pubBytes (tr.levels.val[18]!).val[0]! cont
        (eval H prog).1 =
          (eval H (treeCode x d1 18)).1 ++
            (eval H (cont (.Ok { state := sourceState semStart, hash := H, next_row := 0#u8 }))).1 ∧
        (eval H prog).2 =
          (eval H (cont (.Ok { state := sourceState semStart, hash := H, next_row := 0#u8 }))).2 := by
  dsimp only
  let d1 := input a ready
  have hsalt : PrivateSaltsMatchesModel c1_salts d1 := c1_salts_matches_model a hEntry
  obtain ⟨tree, htl, hroot, htree_cps⟩ := stage5_c1_tree_cps_eq platform H x lanes words
    hlenLanes hwlen hbase_lane hsec_lane hbase_word hsec_word c1_salts d1 hmodel hsalt
    initLeaves hinitLen
  refine ⟨tree, htl, hroot, ?_⟩
  intro A cont
  have hstep := htree_cps (fun treeOpt =>
    match treeOpt with
    | none => cont (.Err r1_wire.Error.Public)
    | some tr => semanticTranscriptNewProgram H pubBytes (tr.levels.val[18]!).val[0]! cont)
  have hroot0 : (tree.levels.val[18]!).val[0]! = sourceState (PModel.foldRow x H d1 18 0) := by
    rw [hroot]; rfl
  have hsem := stage6_semantic_new_cps_eq H x pubBytes (PModel.foldRow x H d1 18 0) lenU32
    htry hpub hlen cont
  have hstart : H (frameAddress x (.start (PModel.foldRow x H d1 18 0))) =
      lastState3 (PModel.run x H d1 18) :=
    (lastState3_run x H d1 18).symm
  have htree_reads :
      ((List.range (2 ^ 18)).map (fun i =>
        let addr := frameAddress x (.leaf (sourceByte 113#u8) (d1.payload i) (d1.salt i))
        (addr, H addr)) ++
      ((List.range 18).flatMap fun lv =>
        (List.range (PModel.width 18 (lv + 1))).map fun j =>
          (frameAddress x (.node (iterNodeRow x H (PModel.leafWord x H d1) lv (2 * j))
            (iterNodeRow x H (PModel.leafWord x H d1) lv (2 * j + 1))),
           iterNodeRow x H (PModel.leafWord x H d1) (lv + 1) j))) ++
      [(frameAddress x (.start (PModel.foldRow x H d1 18 0)),
        H (frameAddress x (.start (PModel.foldRow x H d1 18 0))))] =
      (eval H (treeCode x d1 18)).1 := by
    have hwhole := stage5_c1_tree_whole_eq_free platform H x lanes words hlenLanes hwlen
      hbase_lane hsec_lane hbase_word hsec_word c1_salts d1 hmodel hsalt initLeaves hinitLen
      pubBytes lenU32 htry hpub hlen
    obtain ⟨_, _, _, _, heq⟩ := hwhole
    have hunit := htree_cps (fun treeOpt =>
      match treeOpt with
      | none => .done (ok ())
      | some tr => semanticTranscriptNewProgram H pubBytes (tr.levels.val[18]!).val[0]! fun _ => .done (ok ()))
    have hsem0 := stage6_semantic_new_cps_eq H x pubBytes (PModel.foldRow x H d1 18 0) lenU32
      htry hpub hlen (fun _ => .done (ok ()))
    have h1 := hunit.1
    dsimp only at h1 hsem0 heq
    rw [hroot0, hsem0.1] at h1
    simp only [eval, List.append_nil] at h1
    have h2 := h1.symm.trans heq
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2
  dsimp only at hstep hsem
  constructor
  · rw [hstep.1, hroot0, hsem.1]
    simp only [List.append_assoc]
    rw [← List.singleton_append (x := (frameAddress x (.start (PModel.foldRow x H d1 18 0)),
      H (frameAddress x (.start (PModel.foldRow x H d1 18 0)))))]
    rw [← List.append_assoc, ← List.append_assoc, htree_reads, hstart]
  · rw [hstep.2, hroot0, hsem.2, hstart]

/-- Single Stage 6 semantic row step (`row ≤ 14`) combining `r1_wire_record_ok_bytes`,
`Pin3Con.qm31_sample_total`, `Pin3Con.vec_extend_u8_total`, and `semantic_scalar_step_cps_eq`.
Produces exact reads `(eval H (stepCode3 x s row.val tag p)).1`, canonical `QM31`,
exact buffer growth, and exact advanced transcript. -/
theorem stage6_scalar_step_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (s : State) (row : U8) (hrow : row.val ≤ 14) (p : Bytes)
    (bytes : alloc.vec.Vec U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (rec : alloc.vec.Vec U8)
    (hrec : r1_wire.record row payload = ok (.Ok rec))
    (hparsed : ∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref rec) = ok (.Ok parsed))
    (hpay : payload.val.map sourceByte = p)
    (hfit : bytes.val.length + rec.val.length ≤ Usize.max) :
    let tag := semanticRowTag row.val
    let z := Semantic.step x H s row.val tag p
    ∃ (chal : aspis_core.field.QM31) (bytes1 : alloc.vec.Vec U8),
      Pin3Fold.CanonQM31 chal ∧
      bytes1.val = bytes.val ++ rec.val ∧
      ∀ {A : Type}
        (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
          Program Bytes State (Result A))
        (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let tr1 : r1_wire.SemanticTranscript Hash :=
          { state := sourceState z.state, hash := H, next_row := U8.wrapping_add row 1#u8 }
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).1 =
          (eval H (stepCode3 x s row.val tag p)).1 ++ (eval H (cont chal bytes1 tr1)).1 ∧
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).2 =
          (eval H (cont chal bytes1 tr1)).2 := by
  dsimp only
  let tag := semanticRowTag row.val
  have hframed : (alloc.vec.Vec.deref rec).val.map sourceByte = framed4 tag p := by
    have hbytes := r1_wire_record_ok_bytes platform row hrow payload rec hrec
    have hderef : (alloc.vec.Vec.deref rec).val = rec.val := by simp [alloc.vec.Vec.deref]
    rw [hderef, hbytes, hpay]
  obtain ⟨chal, hchal, cchal⟩ :=
    Pin3Con.qm31_sample_total (sourceState (rowAnswers4 x H s row.val tag p).squeezed)
  obtain ⟨bytes1, hext, hbytes1⟩ :=
    Pin3Con.vec_extend_u8_total bytes (alloc.vec.Vec.deref rec)
      (by simpa [alloc.vec.Vec.deref] using hfit)
  have hrow24 : ¬(row > 24#u8) := by
    change ¬(row.val > (24#u8).val)
    have : (24#u8).val = 24 := rfl
    omega
  refine ⟨chal, bytes1, cchal, by simpa [alloc.vec.Vec.deref] using hbytes1, ?_⟩
  intro A cont next
  have hstep := semantic_scalar_step_cps_eq H x s row hrow24 tag p bytes payload commitments rec
    hrec hparsed hframed chal hchal bytes1 hext cont next
  dsimp only at hstep
  have hreads_eq : (eval H (rowCode4 x s row.val tag p)).1 =
      (eval H (stepCode3 x s row.val tag p)).1 :=
    rowCode4_eq_stepCode3_reads x H s row.val tag p
  have hadv_eq : (rowAnswers4 x H s row.val tag p).advanced =
      (Semantic.step x H s row.val tag p).state :=
    rowAnswers4_advanced_eq_step_state x H s row.val tag p
  rw [hreads_eq, hadv_eq] at hstep
  exact hstep

/-- Stage 6 semantic-stop refusal equivalence: when `semanticCode` stops after rows 0–1
(`helper`, `padding`, `helperLength`, or `helperSum`), the emitted two-row prefix reads
`(eval H (stepCode3 x semStart 0 0 [])).1 ++ (eval H (stepCode3 x z0.state 1 0 [])).1`,
which equals `(eval H (semanticCode ...)).1` by `R2LModelSemantic.semanticCode_stopped_reads`,
and routes directly to `next (.Err e, commitments1)` with zero further oracle reads. -/
theorem stage6_semantic_stopped_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (a : Nat) (c : Coins) (store : Store) (r : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Semantic.Stop)
    (hstop : (eval H (semanticCode x a c store r semStart prior helper pad enc mask)).2.outcome =
      .stopped why)
    (bytes0 : alloc.vec.Vec U8) (commitments1 : prover.Backend Hash)
    (empty : Slice U8) (hempty : empty.val = [])
    (rec0 rec1 : alloc.vec.Vec U8)
    (hrec0 : r1_wire.record 0#u8 empty = ok (.Ok rec0))
    (hparsed0 : ∃ parsed, r1_wire.parse_record 0#u8 (alloc.vec.Vec.deref rec0) = ok (.Ok parsed))
    (hrec1 : r1_wire.record 1#u8 empty = ok (.Ok rec1))
    (hparsed1 : ∃ parsed, r1_wire.parse_record 1#u8 (alloc.vec.Vec.deref rec1) = ok (.Ok parsed))
    (hfit0 : bytes0.val.length + rec0.val.length ≤ Usize.max)
    (hfit1 : bytes0.val.length + rec0.val.length + rec1.val.length ≤ Usize.max)
    (e : r1_wire.Error) :
    ∀ {A : Type}
      (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result A)),
      let prog :=
        semanticScalarStepProgram bytes0
          { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8 empty commitments1
          (fun _ bytes1 tr1 =>
            semanticScalarStepProgram bytes1 tr1 1#u8 empty commitments1
              (fun _ _ _ => next (.Err e, commitments1)) next)
          next
      (eval H prog).1 =
        (eval H (semanticCode x a c store r semStart prior helper pad enc mask)).1 ++
          (eval H (next (.Err e, commitments1))).1 ∧
      (eval H prog).2 =
        (eval H (next (.Err e, commitments1))).2 := by
  have hsem_stop := semanticCode_stopped_reads x H a c store r semStart prior helper pad enc mask why hstop
  have hpay_empty : empty.val.map sourceByte = [] := by rw [hempty]; rfl
  obtain ⟨chal0, bytes1, _, hbytes1, hstep0⟩ :=
    stage6_scalar_step_eq platform H x semStart 0#u8 (by decide) [] bytes0 empty commitments1
      rec0 hrec0 hparsed0 hpay_empty hfit0
  have htag0 : semanticRowTag 0 = 0 := by decide
  have hlen1 : bytes1.val.length + rec1.val.length ≤ Usize.max := by
    rw [hbytes1, List.length_append]; exact hfit1
  let z0 := Semantic.step x H semStart 0 0 []
  obtain ⟨chal1, bytes2, _, _, hstep1⟩ :=
    stage6_scalar_step_eq platform H x z0.state 1#u8 (by decide) [] bytes1 empty commitments1
      rec1 hrec1 hparsed1 hpay_empty hlen1
  have htag1 : semanticRowTag 1 = 0 := by decide
  intro A next
  have h0 := hstep0
    (fun _ b1 t1 =>
      semanticScalarStepProgram b1 t1 1#u8 empty commitments1
        (fun _ _ _ => next (.Err e, commitments1)) next)
    next
  have h1 := hstep1 (fun _ _ _ => next (.Err e, commitments1)) next
  have h01 : U8.wrapping_add 0#u8 1#u8 = 1#u8 := by decide
  have hval0 : (0#u8).val = 0 := rfl
  have hval1 : (1#u8).val = 1 := rfl
  have hz0_eval : (eval H (stepCode3 x semStart 0 0 [])).2 = z0 := by
    rw [stepCode3_eval]
  dsimp only at h0 h1 ⊢
  rw [hval0, htag0, h01] at h0
  rw [hval1, htag1] at h1
  constructor
  · rw [h0.1, h1.1, hsem_stop, hz0_eval, List.append_assoc]
  · rw [h0.2, h1.2]

#print axioms semantic_error_public
#print axioms stage5_c1_tree_and_sem_new_eq
#print axioms stage6_scalar_step_eq
#print axioms stage6_semantic_stopped_eq

end PTOP.R2L.S57
end
