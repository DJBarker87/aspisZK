import R2LGlueMidStages

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages PTOP.R2L.Facts

private local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

/-! ## Generic CPS `.1 → (.1 ∧ .2)` lifter

Every compiled stage theorem in `R2LStages5`, `R2LStages6`, `R2LStages7Folded`, and `R2LFactsStages`
proves exact chronological oracle reads `(eval H (P cont)).1 = pre ++ (eval H (cont out)).1` for
arbitrary continuations `cont`. Whenever `P` satisfies `CpsBindLaw H P`, the exact same prefix and
continuation value ALSO govern `.2` (outcome), without duplicating any stage-level induction. -/

structure CpsBindLaw {Out : Type} (H : Hash)
    (P : ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A)) :
    Prop where
  law : ∀ {A : Type} (cont : Out → Program Bytes State (Result A)),
    let p0 := eval H (P (fun out => .done (ok out)))
    if h : ∃ out, p0.2 = ok out then
      (eval H (P cont)).1 = p0.1 ++ (eval H (cont (Classical.choose h))).1 ∧
      (eval H (P cont)).2 = (eval H (cont (Classical.choose h))).2
    else
      (eval H (P cont)).1 = p0.1 ∧ ¬∃ y, (eval H (P cont)).2 = ok y

private theorem choose_ok_eq {α : Type} (a : α) (h : ∃ x, (ok a : Result α) = ok x) :
    Classical.choose h = a :=
  (Result.ok_injective (Classical.choose_spec h)).symm

private theorem bind_div_ne_ok {α β : Type} (r : Result α) (hr : ¬∃ a, r = ok a) :
    ¬∃ y, Aeneas.Std.bind r (fun _ => (Result.div : Result β)) = ok y := by
  rintro ⟨y, hok⟩
  rcases ledger_result_cases r with ⟨a, h⟩ | ⟨e, h⟩ | h
  · exact hr ⟨a, h⟩
  · rw [h] at hok; simp at hok
  · rw [h] at hok; simp at hok

theorem cps_bind_law_pure {Out : Type} (H : Hash) (out : Out) :
    CpsBindLaw H (fun {_} cont => cont out) := ⟨by
  intro A cont
  have h : ∃ x, (eval H (.done (ok out))).2 = ok x := ⟨out, rfl⟩
  dsimp only
  rw [dif_pos h, choose_ok_eq out h]
  simp [eval]⟩

theorem cps_bind_law_result {Out B : Type} (H : Hash) (r : Result B)
    (P : B → ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hP : ∀ b, CpsBindLaw H (P b)) :
    CpsBindLaw H (fun {_} cont => resultProgram r (fun b => P b cont)) := ⟨by
  intro A cont
  by_cases hr : ∃ b, r = ok b
  · obtain ⟨b, rfl⟩ := hr
    simpa only [result_program_ok] using (hP b).law cont
  · dsimp only
    simp only [resultProgram, dif_neg hr, eval]
    rw [dif_neg (bind_div_ne_ok r hr)]
    exact ⟨trivial, bind_div_ne_ok r hr⟩⟩

theorem cps_bind_law_ask {Out : Type} (H : Hash) (addr : Bytes)
    (P : State → ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hP : ∀ s, CpsBindLaw H (P s)) :
    CpsBindLaw H (fun {_} cont => .ask addr (fun s => P s cont)) := ⟨by
  intro A cont
  have h := (hP (H addr)).law cont
  dsimp only [eval] at h ⊢
  split_ifs at h ⊢ with hex
  · exact ⟨by rw [h.1, List.cons_append], h.2⟩
  · exact ⟨congrArg (List.cons (addr, H addr)) h.1, h.2⟩⟩

theorem cps_bind_law_comp {B Out : Type} (H : Hash)
    (P : ∀ {A : Type}, (B → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (Q : B → ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hP : CpsBindLaw H P) (hQ : ∀ b, CpsBindLaw H (Q b)) :
    CpsBindLaw H (fun {_} cont => P (fun b => Q b cont)) := ⟨by
  intro A cont
  have hP1 := hP.law (fun b => Q b cont)
  have hP0 := hP.law (fun b => Q b (fun out => .done (ok out)))
  dsimp only at hP1 hP0 ⊢
  by_cases hPb : ∃ b, (eval H (P (fun b => .done (ok b)))).2 = ok b
  · rw [dif_pos hPb] at hP1 hP0
    have hQb := (hQ (Classical.choose hPb)).law cont
    dsimp only at hQb
    rw [hP1.1, hP1.2, hP0.1, hP0.2]
    split_ifs at hQb ⊢ with hQo
    · exact ⟨by rw [hQb.1, List.append_assoc], hQb.2⟩
    · exact ⟨by rw [hQb.1], hQb.2⟩
  · rw [dif_neg hPb] at hP1 hP0
    rw [dif_neg hP0.2]
    exact ⟨hP1.1.trans hP0.1.symm, hP1.2⟩⟩

/-- Lift any `.1`-only existential CPS theorem to BOTH `.1` and `.2` for a single continuation-independent
output `out0` satisfying `Q out0`. -/
theorem cps_exists_reads_to_eval_eq {Out : Type} (H : Hash)
    (P : ∀ {A : Type}, (Out → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hbind : CpsBindLaw H P)
    (Q : Out → Prop) (pre : List (Bytes × State))
    (hreads : ∀ (cont : Out → Program Bytes State (Result Unit)),
      ∃ out, Q out ∧ (eval H (P cont)).1 = pre ++ (eval H (cont out)).1) :
    ∃ out0, Q out0 ∧
      ∀ {A : Type} (cont : Out → Program Bytes State (Result A)),
        (eval H (P cont)).1 = pre ++ (eval H (cont out0)).1 ∧
        (eval H (P cont)).2 = (eval H (cont out0)).2 := by
  obtain ⟨_, _, h1⟩ := hreads (fun _ => .done (ok ()))
  obtain ⟨_, _, h2⟩ := hreads (fun _ => .ask [] (fun _ => .done (ok ())))
  have hb1 := hbind.law (fun _ => (.done (ok ()) : Program Bytes State (Result Unit)))
  have hb2 := hbind.law (fun _ => (.ask [] (fun _ => .done (ok ())) : Program Bytes State (Result Unit)))
  dsimp only [eval] at h1 h2 hb1 hb2
  by_cases hex : ∃ out, (eval H (P (fun out => .done (ok out)))).2 = ok out
  · rw [dif_pos hex] at hb1 hb2
    simp only [eval, List.append_nil] at h1 hb1
    have hp0_eq : (eval H (P (fun out => .done (ok out)))).1 = pre := hb1.1.symm.trans h1
    let out0 := Classical.choose hex
    let probe : Out → Program Bytes State (Result Unit) :=
      fun x => if x = out0 then .ask [] (fun _ => .done (ok ())) else .done (ok ())
    obtain ⟨out3, hQ3, h3⟩ := hreads probe
    have hb3 := hbind.law probe
    dsimp only at hb3
    rw [dif_pos hex, hp0_eq] at hb3
    have hprobe0 : (eval H (probe out0)).1 = [([], H [])] := by
      simp [probe, eval]
    rw [hprobe0] at hb3
    have hcancel : (eval H (probe out3)).1 = [([], H [])] :=
      List.append_cancel_left (h3.symm.trans hb3.1)
    have hout3 : out3 = out0 := by
      by_contra hne
      have hnil : (eval H (probe out3)).1 = [] := by simp [probe, hne, eval]
      rw [hnil] at hcancel
      exact List.cons_ne_nil _ _ hcancel.symm
    refine ⟨out0, hout3 ▸ hQ3, fun cont => ?_⟩
    have hb := hbind.law cont
    dsimp only at hb
    rw [dif_pos hex, hp0_eq] at hb
    exact hb
  · rw [dif_neg hex] at hb1 hb2
    simp only [List.append_nil] at h1
    have heq : pre = pre ++ [([], H [])] := h1.symm.trans (hb1.1.trans (hb2.1.symm.trans h2))
    have hlen := congrArg List.length heq
    simp at hlen

/-! ## `CpsBindLaw` instances for Stages 5, 6, 7 programs -/

theorem private_leaf_hash_bind_law (H : Hash) (tag : U8) (value : Slice U8) (salt : Array U8 32#usize) :
    CpsBindLaw H (fun {_} cont => privateLeafHashProgram tag value salt cont) := by
  unfold privateLeafHashProgram
  exact cps_bind_law_ask H _ _ (fun _ => cps_bind_law_pure H _)

theorem salted_leaves_loop_bind_law (H : Hash) (tag : U8) (lanes : Slice Usize)
    (words : Slice host_commitment.Word) (salts : host_commitment.PrivateSalts) :
    ∀ (n : Nat) (leaves : Slice (Array U8 32#usize)) (u : Usize),
      CpsBindLaw H (fun {_} cont => saltedLeavesLoopProgram tag lanes words salts n leaves u cont) := by
  intro n
  induction n with
  | zero =>
    intro leaves u
    exact cps_bind_law_pure H leaves
  | succ m ih =>
    intro leaves u
    unfold saltedLeavesLoopProgram
    refine cps_bind_law_result H _ _ fun p =>
      cps_bind_law_result H _ _ fun s =>
      cps_bind_law_result H _ _ fun a =>
      cps_bind_law_comp H
        (fun {_} k => privateLeafHashProgram tag s a k)
        (fun a1 {_} k => resultProgram (Slice.update leaves u a1) fun s1 =>
          saltedLeavesLoopProgram tag lanes words salts m s1 (Usize.wrapping_add u 1#usize) k)
        (private_leaf_hash_bind_law H tag s a)
        (fun a1 => cps_bind_law_result H _ _ fun s1 => ih s1 _)

theorem salted_leaves_bind_law (H : Hash) (tag : U8) (lanes : Slice Usize)
    (words : Slice host_commitment.Word) (salts : host_commitment.PrivateSalts)
    (leaves : Slice (Array U8 32#usize)) :
    CpsBindLaw H (fun {_} cont => saltedLeavesProgram tag lanes words salts leaves cont) :=
  salted_leaves_loop_bind_law H tag lanes words salts (Slice.len leaves).val leaves 0#usize

theorem binary_parent_bind_law (H : Hash) (left right : Array U8 32#usize) :
    CpsBindLaw H (fun {_} cont => binaryParentProgram left right cont) := by
  unfold binaryParentProgram
  exact cps_bind_law_ask H _ _ (fun _ => cps_bind_law_pure H _)

theorem binary_parent_level_loop_bind_law (H : Hash) (level : Slice (Array U8 32#usize)) :
    ∀ (n : Nat) (next : alloc.vec.Vec (Array U8 32#usize)) (i : Usize),
      CpsBindLaw H (fun {_} cont => binaryParentLevelLoopProgram level n next i cont) := by
  intro n
  induction n with
  | zero =>
    intro next i
    exact cps_bind_law_pure H next
  | succ m ih =>
    intro next i
    unfold binaryParentLevelLoopProgram
    refine cps_bind_law_result H _ _ fun a =>
      cps_bind_law_result H _ _ fun a1 =>
      cps_bind_law_comp H
        (fun {_} k => binaryParentProgram a a1 k)
        (fun a2 {_} k => resultProgram (alloc.vec.Vec.push next a2) fun next1 =>
          binaryParentLevelLoopProgram level m next1 (Usize.wrapping_add i 2#usize) k)
        (binary_parent_bind_law H a a1)
        (fun a2 => cps_bind_law_result H _ _ fun next1 => ih next1 _)

theorem binary_parent_level_bind_law (H : Hash) (level : Slice (Array U8 32#usize)) :
    CpsBindLaw H (fun {_} cont => binaryParentLevelProgram level cont) := by
  unfold binaryParentLevelProgram
  exact cps_bind_law_result H _ _ fun i1 =>
    binary_parent_level_loop_bind_law H level ((Slice.len level).val / 2) _ 0#usize

theorem binary_tree_new_loop_bind_law (H : Hash) :
    ∀ (n : Nat) (iter : core.ops.range.Range Usize)
      (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))),
      CpsBindLaw H (fun {_} cont => binaryTreeNewLoopProgram n iter levels cont) := by
  intro n
  induction n with
  | zero =>
    intro iter levels
    exact cps_bind_law_pure H levels
  | succ m ih =>
    intro iter levels
    unfold binaryTreeNewLoopProgram
    refine cps_bind_law_result H _ _ fun p => ?_
    cases p.1 with
    | none => exact cps_bind_law_pure H levels
    | some depth =>
      refine cps_bind_law_result H _ _ fun v =>
        cps_bind_law_comp H
          (fun {_} k => binaryParentLevelProgram (alloc.vec.Vec.deref v) k)
          (fun next {_} k => resultProgram (alloc.vec.Vec.push levels next) fun levels1 =>
            binaryTreeNewLoopProgram m p.2 levels1 k)
          (binary_parent_level_bind_law H _)
          (fun next => cps_bind_law_result H _ _ fun levels1 => ih p.2 levels1)

theorem binary_tree_new_bind_law (H : Hash) (leaves : alloc.vec.Vec (Array U8 32#usize)) :
    CpsBindLaw H (fun {_} cont => binaryTreeNewProgram leaves cont) := by
  unfold binaryTreeNewProgram
  dsimp only
  split_ifs
  · exact cps_bind_law_pure H none
  · refine cps_bind_law_result H _ _ fun levels1 =>
      cps_bind_law_comp H
        (fun {_} k => binaryTreeNewLoopProgram _ _ levels1 k)
        (fun levels2 {_} k => k (some ({ levels := levels2 } : multiproof.BinaryTree)))
        (binary_tree_new_loop_bind_law H _ _ levels1)
        (fun levels2 => cps_bind_law_pure H _)

theorem semantic_sample_block_validated_bind_law (H : Hash)
    (self : r1_wire.SemanticTranscript Hash) (row : U8) (framed : Slice U8) :
    CpsBindLaw H (fun {_} cont => semanticSampleBlockValidatedProgram self row framed cont) := by
  unfold semanticSampleBlockValidatedProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · exact cps_bind_law_ask H _ _ fun _ =>
      cps_bind_law_ask H _ _ fun _ =>
      cps_bind_law_ask H _ _ fun _ =>
      cps_bind_law_pure H _

theorem semantic_sample_block_bind_law (H : Hash)
    (self : r1_wire.SemanticTranscript Hash) (row : U8) (framed : Slice U8) :
    CpsBindLaw H (fun {_} cont => semanticSampleBlockProgram self row framed cont) := by
  unfold semanticSampleBlockProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · refine cps_bind_law_result H _ _ fun r => ?_
    cases r with
    | Err e => exact cps_bind_law_pure H _
    | Ok _ => exact semantic_sample_block_validated_bind_law H self row framed

theorem semantic_transcript_semantic_bind_law (H : Hash)
    (self : r1_wire.SemanticTranscript Hash) (row : U8) (framed : Slice U8) :
    CpsBindLaw H (fun {_} cont => semanticTranscriptSemanticProgram self row framed cont) := by
  unfold semanticTranscriptSemanticProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · refine cps_bind_law_comp H
      (fun {_} k => semanticSampleBlockProgram self row framed k)
      _
      (semantic_sample_block_bind_law H self row framed)
      (fun p => by
        rcases p with ⟨r, tr⟩
        cases r with
        | Err e => exact cps_bind_law_pure H _
        | Ok val => exact cps_bind_law_result H _ _ fun q => cps_bind_law_pure H _)

theorem finish_round_bind_law (H : Hash)
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (values : Array aspis_core.field.QM31 28#usize) :
    CpsBindLaw H (fun {_} cont => finishRoundProgram transcript output point running round values cont) := by
  unfold finishRoundProgram
  refine cps_bind_law_result H _ _ fun poly =>
    cps_bind_law_result H _ _ fun q =>
    cps_bind_law_result H _ _ fun b => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    exact cps_bind_law_pure H _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine cps_bind_law_result H _ _ fun a =>
      cps_bind_law_result H _ _ fun v =>
      cps_bind_law_result H _ _ fun r1 => ?_
    cases r1 with
    | Err e => exact cps_bind_law_pure H _
    | Ok val1 =>
      refine cps_bind_law_comp H
        (fun {_} k => semanticTranscriptSemanticProgram transcript
          (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref val1) k)
        _
        (semantic_transcript_semantic_bind_law H _ _ _)
        (fun p => by
          rcases p with ⟨r2, tr2⟩
          cases r2 with
          | Err e => exact cps_bind_law_pure H _
          | Ok val2 =>
            refine cps_bind_law_result H _ _ fun point1 =>
              cps_bind_law_result H _ _ fun r3 => ?_
            cases r3 with
            | Err e => exact cps_bind_law_pure H _
            | Ok _ =>
              exact cps_bind_law_result H _ _ fun _ =>
                cps_bind_law_result H _ _ fun _ =>
                cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem prove_folded_round_bind_law {F : Type} (H : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32) (compose : F) :
    CpsBindLaw H (fun {_} cont =>
      proveFoldedRoundProgram fnInst transcript output tables columns point running round compose cont) := by
  unfold proveFoldedRoundProgram
  refine cps_bind_law_result H _ _ fun p0 => ?_
  rcases p0 with ⟨r0, point0, compose0⟩
  cases r0 with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    refine cps_bind_law_comp H
      (fun {_} k => finishRoundProgram transcript output point0 running round val k)
      _
      (finish_round_bind_law H _ _ _ _ _ _)
      (fun p1 => by
        rcases p1 with ⟨r1, tr1, out1, pt1⟩
        cases r1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok val1 =>
          split_ifs
          · exact cps_bind_law_result H _ _ fun _ =>
              cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _
          · exact cps_bind_law_pure H _)

theorem prove_sumcheck_folded_loop_bind_law {F : Type} (H : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error)) :
    ∀ (n : Nat) (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
      (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
      (compose : F) (tables : host_sumcheck.Folded)
      (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32),
      CpsBindLaw H (fun {_} cont =>
        proveSumcheckFoldedLoopProgram fnInst n transcript output columns compose tables point running round cont) := by
  intro n
  induction n with
  | zero =>
    intro transcript output columns compose tables point running round
    unfold proveSumcheckFoldedLoopProgram
    refine cps_bind_law_result H _ _ fun r => ?_
    cases r with
    | Err e => exact cps_bind_law_pure H _
    | Ok val =>
      refine cps_bind_law_result H _ _ fun p => ?_
      rcases p with ⟨r1, c1⟩
      cases r1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok val1 =>
        refine cps_bind_law_result H _ _ fun b => ?_
        cases b <;> exact cps_bind_law_pure H _
  | succ m ih =>
    intro transcript output columns compose tables point running round
    unfold proveSumcheckFoldedLoopProgram
    refine cps_bind_law_comp H
      (fun {_} k => proveFoldedRoundProgram fnInst transcript output tables columns point running round compose k)
      _
      (prove_folded_round_bind_law H fnInst transcript output tables columns point running round compose)
      (fun p => by
        rcases p with ⟨r1, tr1, out1, tbl1, pt1, c1⟩
        cases r1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok val => exact ih _ _ _ _ _ _ _ _)

theorem challenge_reference_circle_point_bind_law (H : Hash)
    (self : r1_wire.SemanticTranscript Hash) (row : U8) (framed : Slice U8) :
    CpsBindLaw H (fun {_} cont => challengeReferenceCirclePointProgram self row framed cont) := by
  unfold challengeReferenceCirclePointProgram
  split_ifs
  · refine cps_bind_law_comp H
      (fun {_} k => semanticSampleBlockProgram self row framed k)
      _
      (semantic_sample_block_bind_law H self row framed)
      (fun p => by
        rcases p with ⟨r, tr⟩
        cases r with
        | Err e => exact cps_bind_law_pure H _
        | Ok val => exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)
  · refine cps_bind_law_comp H
      (fun {_} k => semanticSampleBlockProgram self row framed k)
      _
      (semantic_sample_block_bind_law H self row framed)
      (fun p => by
        rcases p with ⟨r, tr⟩
        cases r with
        | Err e => exact cps_bind_law_pure H _
        | Ok val => exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)
  · exact cps_bind_law_pure H _

theorem build_helper_tail_bind_law (H : Hash)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (val37 : r1_wire.SemanticTranscript Hash) (bytes16 : alloc.vec.Vec U8)
    (val38 : (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31) :
    CpsBindLaw H (fun {_} cont =>
      buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
        val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 val37 bytes16 val38 cont) := by
  unfold buildHelperTailProgram
  refine cps_bind_law_result H _ _ fun r26 => ?_
  cases r26 with
  | Err e => exact cps_bind_law_pure H _
  | Ok val39 =>
    refine cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_result H _ _ fun r27 => ?_
    cases r27 with
    | Err e => exact cps_bind_law_pure H _
    | Ok val40 =>
      refine cps_bind_law_comp H
        (fun {_} k => challengeReferenceCirclePointProgram val37 25#u8 (alloc.vec.Vec.deref val40) k)
        _
        (challenge_reference_circle_point_bind_law H _ _ _)
        (fun p25 => by
          rcases p25 with ⟨r25, tr25⟩
          cases r25 with
          | Err e => exact cps_bind_law_pure H _
          | Ok val42 =>
            refine cps_bind_law_result H _ _ fun _ =>
              cps_bind_law_result H _ _ fun _ =>
              cps_bind_law_result H _ _ fun _ =>
              cps_bind_law_result H _ _ fun r29 => ?_
            cases r29 with
            | Err e => exact cps_bind_law_pure H _
            | Ok val43 =>
              refine cps_bind_law_comp H
                (fun {_} k => challengeReferenceCirclePointProgram tr25 26#u8 (alloc.vec.Vec.deref val43) k)
                _
                (challenge_reference_circle_point_bind_law H _ _ _)
                (fun p26 => by
                  rcases p26 with ⟨r26', tr26⟩
                  cases r26' with
                  | Err e => exact cps_bind_law_pure H _
                  | Ok val45 =>
                    refine cps_bind_law_result H _ _ fun _ =>
                      cps_bind_law_result H _ _ fun b2 => ?_
                    cases b2 <;> exact cps_bind_law_pure H _))

theorem prove_sumcheck_tail_bind_law {F : Type} (H : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize) :
    CpsBindLaw H (fun {_} next =>
      proveSumcheckProgram fnInst transcript output initial_claim columns compose fun p =>
        match p.1 with
        | .Err e => next (.Err e, commitments2)
        | .Ok val38 =>
          buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
            val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38 next) := by
  unfold proveSumcheckProgram
  refine cps_bind_law_result H _ _ fun b => ?_
  cases b with
  | false => exact cps_bind_law_pure H _
  | true =>
    simp only [↓reduceIte]
    refine cps_bind_law_result H _ _ fun tables =>
      cps_bind_law_comp H
        (fun {_} k => proveSumcheckFoldedLoopProgram fnInst 10 transcript output columns compose tables
          (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 k)
        (fun out {_} next => match out.1 with
          | .Err e => next (.Err e, commitments2)
          | .Ok val38 =>
            buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
              val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 out.2.1 out.2.2.1 val38 next)
        (prove_sumcheck_folded_loop_bind_law H fnInst 10 transcript output columns compose tables _ _ _)
        (fun out => by
          rcases out with ⟨r, tr, outv, comp⟩
          cases r with
          | Err e => exact cps_bind_law_pure H _
          | Ok val38 => exact build_helper_tail_bind_law H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## Lifted `.1 ∧ .2` CPS theorems for Stages 5, 6, and 7 -/

/-- Stage 5 (C1 leaves + binary tree + semantic transcript init), lifted to BOTH `.1` and `.2`. -/
theorem stage5_c1_tree_cps_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 27) (hwlen : 27 ≤ words.val.length)
    (hbase_lane : ∀ j, j < 26 → lanes.val[j]!.val < 26)
    (hsec_lane : 26 ≤ lanes.val[26]!.val)
    (hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      words.val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length)
    (hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState (PModel.foldRow x H d 18 0)] ∧
      ∀ {A : Type} (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)),
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          ((List.range (2 ^ 18)).map (fun i =>
            let addr := frameAddress x (.leaf (sourceByte 113#u8) (d.payload i) (d.salt i))
            (addr, H addr)) ++
          ((List.range 18).flatMap fun lv =>
            (List.range (PModel.width 18 (lv + 1))).map fun j =>
              (frameAddress x (.node (iterNodeRow x H (PModel.leafWord x H d) lv (2 * j))
                (iterNodeRow x H (PModel.leafWord x H d) lv (2 * j + 1))),
               iterNodeRow x H (PModel.leafWord x H d) (lv + 1) j))) ++
          (eval H (cont (some tree))).1 ∧
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).2 =
          (eval H (cont (some tree))).2 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have hpay := fibre_payload_matches_model_c1 platform lanes words hlenLanes hwlen hbase_lane
    hsec_lane hbase_word hsec_word d hmodel
  have hbind : CpsBindLaw H (fun {_} cont =>
      saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) cont) :=
    cps_bind_law_comp H
      (fun {_} k => saltedLeavesProgram 113#u8 lanes words salts dm.1 k)
      (fun leafSlice {_} k => binaryTreeNewProgram (dm.2 leafSlice) k)
      (salted_leaves_bind_law H 113#u8 lanes words salts dm.1)
      (fun leafSlice => binary_tree_new_bind_law H (dm.2 leafSlice))
  let pre :=
    (List.range (2 ^ 18)).map (fun i =>
      let addr := frameAddress x (.leaf (sourceByte 113#u8) (d.payload i) (d.salt i))
      (addr, H addr)) ++
    ((List.range 18).flatMap fun lv =>
      (List.range (PModel.width 18 (lv + 1))).map fun j =>
        (frameAddress x (.node (iterNodeRow x H (PModel.leafWord x H d) lv (2 * j))
          (iterNodeRow x H (PModel.leafWord x H d) lv (2 * j + 1))),
         iterNodeRow x H (PModel.leafWord x H d) (lv + 1) j))
  have hreads : ∀ (cont : Option multiproof.BinaryTree → Program Bytes State (Result Unit)),
      ∃ out : Option multiproof.BinaryTree,
        (∃ tree : multiproof.BinaryTree, out = some tree ∧
          tree.levels.val.length = 19 ∧
          (tree.levels.val[18]!).val = [sourceState (PModel.foldRow x H d 18 0)]) ∧
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 = pre ++ (eval H (cont out)).1 := by
    intro cont
    have hdm1 : dm.1.val = initLeaves.val := rfl
    have hdm2 : ∀ s : Slice (Array U8 32#usize), (dm.2 s).val = s.val := fun _ => rfl
    have hlen_dm1 : (Slice.len dm.1).val = 2 ^ 18 := by simpa [Slice.len, hdm1] using hinitLen
    obtain ⟨leaves', hlen', hget', hleavesEval⟩ :=
      salted_leaves_loop_whole_eq platform H x 113#u8 lanes words salts d hpay hsalt
        (2 ^ 18) dm.1 0#usize
        (fun leafSlice => binaryTreeNewProgram (dm.2 leafSlice) cont)
        (by rw [hdm1]; exact hinitLen) (by simp)
    have hrow0 : ∀ j, j < 2 ^ 18 →
        (dm.2 leaves').val[j]! = sourceState (PModel.leafWord x H d j) := by
      intro j hj
      have h0 := hget' j hj
      have h0u : (0#usize).val = 0 := rfl
      have htag : sourceByte 113#u8 = 0x71 := rfl
      simp only [h0u, Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte, htag] at h0
      rw [hdm2, h0]
      rfl
    obtain ⟨tree, htl, hroot, htreeEval⟩ :=
      binary_tree_new_whole_eq platform H x (PModel.leafWord x H d) (dm.2 leaves')
        (by rw [hdm2]; exact hlen') hrow0 cont
    refine ⟨some tree, ⟨tree, rfl, htl, ?_⟩, ?_⟩
    · rw [hroot, iterNodeRow_eq_foldRow]
    · unfold saltedLeavesProgram
      have h0u : (0#usize).val = 0 := rfl
      rw [hlen_dm1, hleavesEval, htreeEval, h0u, ← List.range_eq_range', List.append_assoc]
  obtain ⟨out0, ⟨tree, rfl, htl, hroot⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ pre hreads
  exact ⟨tree, htl, hroot, hall⟩

/-- Stage 6 C2 tree (`saltedLeavesProgram 241#u8` + `binaryTreeNewProgram`), lifted to BOTH `.1` and `.2`. -/
theorem stage6_c2_tree_cps_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 2) (hwlen : 2 ≤ words.val.length)
    (hsec_lane : ∀ j, j < 2 → 26 ≤ lanes.val[j]!.val)
    (hsec_word : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d 18)] ∧
      ∀ {A : Type} (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)),
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          (eval H (c2Code3 x d 18)).1 ++ (eval H (cont (some tree))).1 ∧
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).2 =
          (eval H (cont (some tree))).2 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have hpay := fibre_payload_matches_model_c2 platform lanes words hlenLanes hwlen hsec_lane
    hsec_word d hmodel
  have hbind : CpsBindLaw H (fun {_} cont =>
      saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) cont) :=
    cps_bind_law_comp H
      (fun {_} k => saltedLeavesProgram 241#u8 lanes words salts dm.1 k)
      (fun leafSlice {_} k => binaryTreeNewProgram (dm.2 leafSlice) k)
      (salted_leaves_bind_law H 241#u8 lanes words salts dm.1)
      (fun leafSlice => binary_tree_new_bind_law H (dm.2 leafSlice))
  have hreads : ∀ (cont : Option multiproof.BinaryTree → Program Bytes State (Result Unit)),
      ∃ out : Option multiproof.BinaryTree,
        (∃ tree : multiproof.BinaryTree, out = some tree ∧
          tree.levels.val.length = 19 ∧
          (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d 18)]) ∧
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          (eval H (c2Code3 x d 18)).1 ++ (eval H (cont out)).1 := by
    intro cont
    obtain ⟨tree, htl, hroot, hev⟩ :=
      stage6_c2_tree_whole_eq platform H x lanes words salts d hpay hsalt initLeaves hinitLen cont
    exact ⟨some tree, ⟨tree, rfl, htl, hroot⟩, hev⟩
  obtain ⟨out0, ⟨tree, rfl, htl, hroot⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ (eval H (c2Code3 x d 18)).1 hreads
  exact ⟨tree, htl, hroot, hall⟩

/-- Stage 6 semantic transcript init (`semanticTranscriptNewProgram`), BOTH `.1` and `.2`. -/
theorem stage6_semantic_new_cps_eq {A : Type} (H : Hash) (x : Public)
    (pubBytes : Slice U8) (root : State) (lenU32 : U32)
    (htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pubBytes) =
      ok (.Ok lenU32))
    (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length)
    (next : core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error →
      Program Bytes State (Result A)) :
    let addr := frameAddress x (.start root)
    (eval H (semanticTranscriptNewProgram H pubBytes (sourceState root) next)).1 =
      (addr, H addr) :: (eval H (next (.Ok
        { state := sourceState (H addr), hash := H, next_row := 0#u8 }))).1 ∧
    (eval H (semanticTranscriptNewProgram H pubBytes (sourceState root) next)).2 =
      (eval H (next (.Ok
        { state := sourceState (H addr), hash := H, next_row := 0#u8 }))).2 := by
  unfold semanticTranscriptNewProgram
  simp only [htry, core.result.Result.map_err, result_program_ok,
    semantic_transcript_new_model_address x pubBytes root lenU32 hpub hlen, eval, and_self]

/-- Single `semanticScalarStepProgram` reduction, BOTH `.1` and `.2`. -/
theorem semantic_scalar_step_cps_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (row : U8) (hrow : ¬(row > 24#u8)) (tag : Fin 256) (p : Bytes)
    (bytes : alloc.vec.Vec U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (rec : alloc.vec.Vec U8)
    (hrec : r1_wire.record row payload = ok (.Ok rec))
    (hparsed : ∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref rec) = ok (.Ok parsed))
    (hframed : (alloc.vec.Vec.deref rec).val.map sourceByte = framed4 tag p)
    (chal : aspis_core.field.QM31)
    (hchal : sampler.qm31_sample (sourceState (rowAnswers4 x H s row.val tag p).squeezed) = ok chal)
    (bytes1 : alloc.vec.Vec U8)
    (hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes (alloc.vec.Vec.deref rec) = ok bytes1)
    (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      Program Bytes State (Result A))
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s row.val tag p
    let tr1 : r1_wire.SemanticTranscript Hash :=
      { state := sourceState z.advanced, hash := H, next_row := U8.wrapping_add row 1#u8 }
    (eval H (semanticScalarStepProgram bytes
      { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).1 =
      (eval H (rowCode4 x s row.val tag p)).1 ++ (eval H (cont chal bytes1 tr1)).1 ∧
    (eval H (semanticScalarStepProgram bytes
      { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).2 =
      (eval H (cont chal bytes1 tr1)).2 := by
  dsimp only
  obtain ⟨parsed, hparse⟩ := hparsed
  have h1 : (eval H (semanticSampleBlockValidatedProgram
      { state := sourceState s, hash := H, next_row := row } row (alloc.vec.Vec.deref rec)
      (fun q => match q.1 with
        | .Err e => next (.Err e, commitments)
        | .Ok val => resultProgram (sampler.qm31_sample val) fun val1 =>
            resultProgram (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes (alloc.vec.Vec.deref rec))
              fun b1 => cont val1 b1 q.2))).1 =
      (eval H (rowCode4 x s row.val tag p)).1 ++
        (eval H (cont chal bytes1
          { state := sourceState (rowAnswers4 x H s row.val tag p).advanced,
            hash := H, next_row := U8.wrapping_add row 1#u8 })).1 := by
    rw [stage6_7_semantic_row_queries_eq H x s row tag p (alloc.vec.Vec.deref rec) hframed]
    simp only [hchal, hext, result_program_ok]
  have h2 : (eval H (semanticSampleBlockValidatedProgram
      { state := sourceState s, hash := H, next_row := row } row (alloc.vec.Vec.deref rec)
      (fun q => match q.1 with
        | .Err e => next (.Err e, commitments)
        | .Ok val => resultProgram (sampler.qm31_sample val) fun val1 =>
            resultProgram (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes (alloc.vec.Vec.deref rec))
              fun b1 => cont val1 b1 q.2))).2 =
      (eval H (cont chal bytes1
        { state := sourceState (rowAnswers4 x H s row.val tag p).advanced,
          hash := H, next_row := U8.wrapping_add row 1#u8 })).2 := by
    have hbind := semantic_sample_block_validated_bind_law H
      { state := sourceState s, hash := H, next_row := row } row (alloc.vec.Vec.deref rec)
    have hreads : ∀ (k : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
          r1_wire.SemanticTranscript Hash → Program Bytes State (Result Unit)),
        ∃ out, out = (.Ok (sourceState (rowAnswers4 x H s row.val tag p).squeezed),
          { state := sourceState (rowAnswers4 x H s row.val tag p).advanced,
            hash := H, next_row := U8.wrapping_add row 1#u8 }) ∧
          (eval H (semanticSampleBlockValidatedProgram
            { state := sourceState s, hash := H, next_row := row } row (alloc.vec.Vec.deref rec) k)).1 =
          (eval H (rowCode4 x s row.val tag p)).1 ++ (eval H (k out)).1 :=
      fun k => ⟨_, rfl, stage6_7_semantic_row_queries_eq H x s row tag p (alloc.vec.Vec.deref rec) hframed k⟩
    obtain ⟨out0, hout0, hall⟩ :=
      cps_exists_reads_to_eval_eq H _ hbind _ (eval H (rowCode4 x s row.val tag p)).1 hreads
    subst hout0
    rw [(hall _).2]
    simp only [hchal, hext, result_program_ok]
  unfold semanticScalarStepProgram semanticScalarProgram semanticTranscriptSemanticProgram
    semanticSampleBlockProgram
  have hne : (row != row) = false := by simp
  simp only [hrec, result_program_ok, if_neg hrow, hne, Bool.false_eq_true, ↓reduceIte, hparse]
  exact ⟨h1, h2⟩

/-- Whole Stage 7 equality (sumcheck rows 15–24 + tail rows 25–26), lifted to BOTH `.1` and `.2`,
AND explicitly linked to `Stage7SumcheckContracts` (`ComposeSpec` + `FoldedSumcheckHonest`, AUDIT19)
via `prove_sumcheck_folded_of_named_contracts`. -/
theorem stage7_whole_cps_eq {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (s : State) (bytes15 : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (compose : F) (tables0 : host_sumcheck.Folded)
    (htables : host_sumcheck.Folded.new columns = ok tables0)
    (htrace :
      let s25 := (Semantic.rows x H payload 15 10 s).state
      let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
      let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
      FoldedLoopModelTrace fnInst H x payload columns 10 s bytes15 compose tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32
      (fun alpha _ bytes16 _ =>
        ∃ (val39 : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
          (st_b : Array U8 32#usize) (q4 q5 : aspis_core.field.QM31)
          (extras : Array aspis_core.field.QM31 29#usize)
          (a1 : Array aspis_core.field.wide_exact.WideExact 116#usize)
          (v25 rec25 bytes17 : alloc.vec.Vec U8)
          (scp25 : aspis_core.circle.SecureCirclePoint)
          (endpoint : Array aspis_core.field.wide_exact.WideExact 29#usize)
          (v26 rec26 bytes18 : alloc.vec.Vec U8)
          (scp26 : aspis_core.circle.SecureCirclePoint),
          host_semantic.point_claims columns alpha = ok (.Ok val39) ∧
          r1_wire.SemanticTranscript.impl.state oracleDigest
            { state := sourceState s25, hash := H, next_row := 25#u8 } = ok st_b ∧
          Array.index_usize alpha 8#usize = ok q4 ∧
          Array.index_usize alpha 9#usize = ok q5 ∧
          host_semantic.column_extras columns variant q4 q5 = ok extras ∧
          host_semantic.before_z0_values val39 extras = ok a1 ∧
          r1_wire.encode_value_slice (Array.to_slice a1) = ok v25 ∧
          r1_wire.record 25#u8 (alloc.vec.Vec.deref v25) = ok (.Ok rec25) ∧
          (∃ parsed, r1_wire.parse_record 25#u8 (alloc.vec.Vec.deref rec25) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec25).val.map sourceByte = framed4 (payload 25).1 (payload 25).2 ∧
          sampler.circle_sample (sourceState z25.squeezed)
            aspis_core.r0_transcript.CircleRow.First = ok scp25 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes16 (alloc.vec.Vec.deref rec25) =
            ok bytes17 ∧
          host_semantic.endpoint_values columns variant { x := scp25.x, y := scp25.y } =
            ok endpoint ∧
          r1_wire.encode_value_slice (Array.to_slice endpoint) = ok v26 ∧
          r1_wire.record 26#u8 (alloc.vec.Vec.deref v26) = ok (.Ok rec26) ∧
          (∃ parsed, r1_wire.parse_record 26#u8 (alloc.vec.Vec.deref rec26) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec26).val.map sourceByte = framed4 (payload 26).1 (payload 26).2 ∧
          sampler.circle_sample (sourceState z26.squeezed)
            aspis_core.r0_transcript.CircleRow.Second = ok scp26 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes17 (alloc.vec.Vec.deref rec26) =
            ok bytes18 ∧
          aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
            scp25 scp26 = ok false)) :
    ∃ (built : host_semantic.BuiltSemantics Hash),
      built.transcript =
        { state := sourceState (Semantic.rows x H payload 15 12 s).state,
          hash := H, next_row := 27#u8 } ∧
      ∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).1 =
          (eval H (rowsCode3 x payload 15 12 s)).1 ++
            (eval H (next (.Ok built, commitments2))).1 ∧
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).2 =
          (eval H (next (.Ok built, commitments2))).2 := by
  have hbind := prove_sumcheck_tail_bind_law H fnInst
    { state := sourceState s, hash := H, next_row := 15#u8 } bytes15 initial_claim columns compose
    variant commitments2 val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30
    val32 val34 val36 val val10
  have hreads : ∀ (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result Unit)),
      ∃ out : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) × prover.Backend Hash,
        (∃ built : host_semantic.BuiltSemantics Hash,
          out = (.Ok built, commitments2) ∧
          built.transcript =
            { state := sourceState (Semantic.rows x H payload 15 12 s).state,
              hash := H, next_row := 27#u8 }) ∧
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).1 =
          (eval H (rowsCode3 x payload 15 12 s)).1 ++ (eval H (next out)).1 := by
    intro next
    obtain ⟨built, htr, hev⟩ := stage7_whole_eq fnInst H x payload columns hcols variant commitments2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36
      val val10 s bytes15 initial_claim compose tables0 htables next htrace
    exact ⟨(.Ok built, commitments2), ⟨built, rfl, htr⟩, hev⟩
  obtain ⟨out0, ⟨built, rfl, htr⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ (eval H (rowsCode3 x payload 15 12 s)).1 hreads
  exact ⟨built, htr, hall⟩

/-- Direct split link between `Stage7SumcheckContracts` at the real `build_with_helper_mode`
closure call site (`realComposeInst`) and `proveSumcheckProgram`'s `.1`/`.2` outcome:
- `allPass`: returns `(.Ok (pointF, runningF), transcriptF, outputF)` with canonical outputs;
- `roundFail`: round `r < 10` fails with semantic error `e`, returning `(.Err e, transcriptR, outputR)`
  with reads up to round `r` (routing `buildHelperSumcheckProgram` to `(.Err e, commitments2)` and
  the attempt to `compiled_attempt_stage5_to_7_err_exit`). -/
theorem stage7_prove_sumcheck_outcome_of_named_contracts {A : Type}
    (platform : I1.PlatformWord64) (H : Hash) (sp : I3.DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31) (coefficients : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (transcript : r1_wire.SemanticTranscript Hash) (hthash : transcript.hash = H)
    (output : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim) (compose : RealComposeClosureType)
    (eclaim : Pin3Fold.absQM31 initial_claim =
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1)
    (hcontracts : Stage7SumcheckContracts sp columns c eta coefficients
      transcript output initial_claim compose)
    (next : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
        r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
      Program Bytes State (Result A)) :
    (∃ pointF runningF transcriptF outputF,
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF ∧
      (eval H (proveSumcheckProgram realComposeInst transcript output initial_claim columns compose next)).2 =
        (eval H (next (.Ok (pointF, runningF), transcriptF, outputF))).2) ∨
    (∃ r, r < 10 ∧ ∃ e transcriptR outputR,
      let r_upto := (eval H (proveSumcheckProgram realComposeInst transcript output
        initial_claim columns compose (fun o => .done (ok o)))).1
      (eval H (proveSumcheckProgram realComposeInst transcript output initial_claim columns compose next)).1 =
        r_upto ++ (eval H (next (.Err e, transcriptR, outputR))).1 ∧
      (eval H (proveSumcheckProgram realComposeInst transcript output initial_claim columns compose next)).2 =
        (eval H (next (.Err e, transcriptR, outputR))).2) := by
  have hsplit := prove_sumcheck_folded_of_named_contracts platform sp c eta coefficients
    columns hcols ccols transcript output initial_claim cclaim compose eclaim hcontracts
  rcases hsplit with ⟨pointF, runningF, transcriptF, outputF, hres, cpts, crun⟩ |
    ⟨r, hr, e, transcriptR, outputR, hErr⟩
  · left
    refine ⟨pointF, runningF, transcriptF, outputF, cpts, crun, ?_⟩
    rw [← prove_sumcheck_source_program H realComposeInst transcript hthash output initial_claim
      columns compose next]
    rw [hres, bind_ok]
  · right
    refine ⟨r, hr, e, transcriptR, outputR, ?_⟩
    have hbind : CpsBindLaw H (fun {_} k =>
        proveSumcheckProgram realComposeInst transcript output initial_claim columns compose k) := by
      unfold proveSumcheckProgram
      refine cps_bind_law_result H _ _ fun b => ?_
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact cps_bind_law_pure H _
      | true =>
        simp only [ite_true]
        refine cps_bind_law_result H _ _ fun tables =>
          cps_bind_law_comp H
            (fun {_} k => proveSumcheckFoldedLoopProgram realComposeInst 10 transcript output
              columns compose tables (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
              initial_claim 0#u32 k)
            (fun out {_} k => k (out.1, out.2.1, out.2.2.1))
            (prove_sumcheck_folded_loop_bind_law H realComposeInst 10 transcript output
              columns compose tables _ _ _)
            (fun _ => cps_bind_law_pure H _)
    have h0 := prove_sumcheck_source_program H realComposeInst transcript hthash output
      initial_claim columns compose (fun o => .done (ok o))
    rw [hErr, bind_ok] at h0
    simp only [eval] at h0
    have hex : ∃ out, (eval H (proveSumcheckProgram realComposeInst transcript output
        initial_claim columns compose (fun o => .done (ok o)))).2 = ok out :=
      ⟨(.Err e, transcriptR, outputR), h0.symm⟩
    have hlaw := hbind.law next
    dsimp only at hlaw
    rw [dif_pos hex] at hlaw
    have hch : Classical.choose hex = (.Err e, transcriptR, outputR) :=
      Result.ok_injective ((Classical.choose_spec hex).symm.trans h0.symm)
    rw [hch] at hlaw
    exact hlaw

#print axioms cps_exists_reads_to_eval_eq
#print axioms stage5_c1_tree_cps_eq
#print axioms stage6_c2_tree_cps_eq
#print axioms semantic_scalar_step_cps_eq
#print axioms stage7_whole_cps_eq
#print axioms stage7_prove_sumcheck_outcome_of_named_contracts

end PTOP.R2L.Glue
end
