import R2LS7Entry
import R2LS57EncodeCore

/-!
# Stage 7 Step 1a: Prefix Wire Payloads, `bytes15` Fit & `s57Arith4` Alignment (`R2LS7PrefixPayloads`)

Consumes `Stage5EntryRelation` and `Stage7Entry` at the Stage 6 → Stage 7 boundary and proves:
1. `stage7_bytes15_len_and_fit`: `bytes15.val.length = 171` and `bytes15.val.length + 9010 ≤ Usize.max`.
2. `stage7_prior_records_and_bytes15_eq`: exact alignment between `bytes15` and rows `0..14` of
   `s57SemanticPayloadOf c2Root (s57PriorRecords o)` for every `o : Result6` with `o.priorResult = r4`,
   plus reduction of rows `15..26` of `s57SemanticPayloadOf` to `r4.rows`.
3. `stage7_arith4_columns_and_initial_eq`: exact equality `s57Arith4.columns (restrictMaterial4 m4) =
   (columns, dc, c, eta)`, `qm31ToQ4 initial_claim = s57Arith4.initial ... semSucc`, canonicality of
   `c`, `eta`, `dc`, and `ColumnShape columns`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History Witness)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

/-! ## 1. Exact Byte Length and `Usize.max` Fit of `bytes15` -/

private theorem framed4_len (t : Fin 256) (p : Bytes) :
    (framed4 t p).length = 5 + p.length := by
  simp [framed4, le]
  omega

private theorem wide_len (q : Semantic.Q) :
    (Semantic.wide q).length = 32 := by
  have hf4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp [Semantic.wide, hf4, le]

private theorem payloads_row_len (c2Root : State) (maskSum : Semantic.Q) (r : Nat) :
    (Semantic.payloads c2Root maskSum r).2.length =
      if r = 2 then 32 else if r = 14 then 32 else 0 := by
  unfold Semantic.payloads
  by_cases h2 : r = 2
  · simp [h2, bytes_length]
  · by_cases h14 : r = 14
    · simp [h14, wide_len]
    · simp [h2, h14]

/-- `bytes15` after Stage 6 row 14 has exact length `171` bytes (`32` C1 root + `15` framed rows),
so `bytes15.val.length + 9010 ≤ Usize.max` holds unconditionally on 64-bit targets. -/
theorem stage7_bytes15_len_and_fit
    (_platform : I1.PlatformWord64)
    {bytes15 : alloc.vec.Vec U8} {c1Root c2Root : State} {maskSum : Semantic.Q}
    (hb15 : bytes15.val.map sourceByte =
      bytes c1Root ++
      framed4 0 [] ++ framed4 0 [] ++
      ((List.range 13).flatMap fun i =>
        framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2)) :
    bytes15.val.length = 171 ∧ bytes15.val.length + 9010 ≤ Usize.max := by
  have hlen := congrArg List.length hb15
  rw [List.length_map] at hlen
  have hr13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hr13] at hlen
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, framed4_len,
    payloads_row_len, bytes_length, List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff,
    ↓reduceIte] at hlen
  have h171 : bytes15.val.length = 171 := by omega
  refine ⟨h171, ?_⟩
  have hsz := Pin3Fold.usize_size_ge
  have hm : Usize.max = UScalar.size .Usize - 1 := by
    simp [Usize.max, UScalar.size_def, Usize.numBits, UScalarTy.numBits]
  rw [h171, hm]
  omega

/-! ## 2. Row-14 Event Extraction & Prefix Wire Payload Alignment (`rows 0..14` and `15..26`) -/

private def row14Proj (n_pre : Nat) (e : EEvent) : Option PublishedRecord8 :=
  match e with
  | .read _ => none
  | .structured s =>
    match restore n_pre s with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
      if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none

private theorem row14Proj_structured_of_no_sem (n_pre : Nat) (s : SEvent)
    (hno : ∀ st0 r tag p v a1 a2 a3,
      restore n_pre s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3)) :
    row14Proj n_pre (.structured s) = none := by
  unfold row14Proj
  dsimp only
  generalize hrest : restore n_pre s = t
  cases t <;> try rfl
  rename_i ev
  cases ev <;> try rfl
  rename_i f v0 a1 a2 a3
  cases f <;> try rfl
  rename_i st0 r0 tag0 p0
  exact absurd hrest (hno st0 r0 tag0 p0 v0 a1 a2 a3)

private theorem filterMap_row14_eq_row14Proj (n_pre : Nat) (es : List EEvent) :
    (es.filterMap (fun e => match e with
      | .read _ => none
      | .structured s => some (restore n_pre s))).filterMap
      (fun s => match s with
        | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
          if r = 14 then some (PublishedRecord8.mk r p) else none
        | _ => none) =
      es.filterMap (row14Proj n_pre) := by
  rw [List.filterMap_filterMap]
  apply List.filterMap_congr
  intro e _
  cases e <;> rfl

private theorem step_row14Proj (n_pre : Nat) (x : Public) (H : Hash) (st : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (Semantic.step x H st row tag p).events.filterMap (row14Proj n_pre) =
      if row = 14 then [PublishedRecord8.mk 14 p] else [] := by
  rw [Semantic.step_frames]
  by_cases hr : row = 14
  · subst hr
    simp [Semantic.query, row14Proj, restore]
  · simp [Semantic.query, row14Proj, restore, hr]

private theorem c2Tree_row14Proj (n_pre off : Nat) (x : Public) (H : Hash)
    (d : PModel.Input) (h : Nat) :
    ((Semantic.tree x H d h).map (fun e => EEvent.structured (relocate off e))).filterMap
      (row14Proj n_pre) = [] := by
  rw [Semantic.tree_exact]
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  unfold Semantic.treeClosed at hs
  rcases List.mem_append.mp hs with hclosed | htail
  · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hclosed
    unfold PModel.closed at hs0
    rcases List.mem_append.mp hs0 with hleaf | hnodes
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hleaf
      simp [PModel.leafEvent, Semantic.c2Event, relocate, restore, row14Proj]
    · obtain ⟨l, _, hnode⟩ := List.mem_flatMap.mp hnodes
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnode
      simp [PModel.nodeEvent, Semantic.c2Event, relocate, restore, row14Proj]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    subst htail
    simp [relocate, restore, row14Proj]

private theorem ite_class_pos {α : Type} {P : Prop} {d : Decidable P} (h : P) (a b : α) :
    @ite α P d a b = a := by
  cases d with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private theorem ite_class_neg {α : Type} {P : Prop} {d : Decidable P} (h : ¬ P) (a b : α) :
    @ite α P d a b = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

/-- Exact alignment between `Stage7Entry` (`bytes15`, `sem_accepted`, `prior_no_semantic`, `roots_eq`)
and `s57SemanticPayloadOf` / `s57PriorRecords` for ANY `r4 : Result4` with `r4.priorCall = jcall`
and ANY `o : Result6` with `o.priorResult = r4`:
1. `bytes15` equals `bytes c1Root` followed by the 15 `framed4` records of rows `0..14`;
2. For rows `15..26`, `s57SemanticPayloadOf` skips `row14` and looks up `r4.rows` directly. -/
theorem stage7_prior_records_and_bytes15_eq
    {H : Hash}
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a : Nat} {c0 : Coins} {store0 : Store} {hist0 : History}
    {ready : Ready} {pad : Semantic.Padding}
    {prior : List EEvent} {H_call : Hash} {n_pre : Nat} {helper : Semantic.Helper}
    {c : aspis_core.state_only_prefix.r0.Challenges} {eta : aspis_core.field.QM31}
    {bytes15 : alloc.vec.Vec U8} {backend2 : prover.Backend Hash}
    {tr15 : r1_wire.SemanticTranscript Hash}
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {initial_claim : aspis_core.field.QM31}
    {val val10 : Array U8 32#usize} {semSucc : Semantic.Success}
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      c eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc)
    (r4 : Result4) (o : Result6) (ho : o.priorResult = r4)
    (hr4 :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let d1 := PVSim.PreludeJoin.input a ready
      let tree1 := (eval H (treeCode x d1 18)).2
      let semStart := lastState3 tree1
      let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
          helper (Semantic.applyPadding pad)
          (s57EncodeC2 domain messages0 g_arr)
          (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
      r4.priorCall = call3 x hist0 H_call n_pre semRun) :
    let c1Root := rootData8 o.priorResult.priorCall.privateRun.events .C1
    let c2Root := rootData8 o.priorResult.priorCall.privateRun.events .C2
    let payload := s57SemanticPayloadOf c2Root (s57PriorRecords o)
    bytes15.val.map sourceByte =
      bytes c1Root ++
      ((List.range 15).flatMap fun r => framed4 (payload r).1 (payload r).2) ∧
    (∀ r, 15 ≤ r → r ≤ 26 →
      payload r =
        (s57WireTag r,
          match (r4.rows.map fun z => PublishedRecord8.mk z.row z.payload).find?
            (fun rec => rec.row == r) with
          | some rec => rec.payload
          | none => [])) := by
  dsimp only at hr4 ⊢
  set x := Compile.sourcePublic (I3.publicOf32 payment compiled)
  set d1 := PVSim.PreludeJoin.input a ready
  have hb15 := h7.bytes15_eq
  have hroots := h7.roots_eq
  have hsem := h7.sem_accepted
  dsimp only at hb15 hroots hsem
  change bytes15.val.map sourceByte = _ at hb15
  generalize hstart : lastState3 (eval H (treeCode x d1 18)).2 = semStart at hr4 hb15 hroots hsem
  generalize h18 : (18 : Nat) = h_c2
  have h18' : h_c2 = 18 := h18.symm
  set semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
      helper (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr)
      (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
  set jcall := call3 x hist0 H_call n_pre semRun
  have hsem_eq : semRun =
      semanticFrom3 x H a c0 store0 ready semStart prior helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr) := by
    dsimp only [semRun]; rw [semanticCode_eval]
  have hjcall_ev : jcall.privateRun.events =
      semRun.events.filterMap (fun e => match e with
        | .read _ => none
        | .structured s => some (restore n_pre s)) := rfl
  have hrow14_list :
      (jcall.privateRun.events.filterMap fun e =>
        match e with
        | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
          if r = 14 then some (PublishedRecord8.mk r p) else none
        | _ => none) =
      [PublishedRecord8.mk 14
        (Semantic.payloads semSucc.c2
          (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper) 14).2] := by
    rw [hjcall_ev, filterMap_row14_eq_row14Proj]
    have hsem' : (semanticFrom3 x H a c0 store0 ready semStart prior helper
        (Semantic.applyPadding pad) (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr)).outcome = .success semSucc := by
      rw [← hsem_eq]; exact hsem
    rw [hsem_eq]
    unfold semanticFrom3 at hsem' ⊢
    dsimp only at hsem' ⊢
    revert hsem'
    cases helper (Semantic.step x H semStart 0 0 []).value
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value with
    | error why => intro hsem'; cases hsem'
    | ok raw =>
      dsimp only
      cases Semantic.applyPadding pad raw with
      | error why => intro hsem'; cases hsem'
      | ok hs =>
        dsimp only
        by_cases hlen : hs.length ≠ 1024
        · rw [ite_class_pos hlen]; intro hsem'; cases hsem'
        · rw [ite_class_neg hlen]
          by_cases hsum : Semantic.sum hs ≠ Semantic.zero
          · rw [ite_class_pos hsum]; intro hsem'; cases hsem'
          · rw [ite_class_neg hsum]
            intro hsem'
            have hhs : semSucc.helper = hs :=
              congrArg (fun out => match out with | .success s => s.helper | .stopped _ => []) hsem'.symm
            have hc2 : semSucc.c2 = Semantic.root x H
                (Semantic.c2Input a ready hs (fun _ =>
                  s57EncodeC2 domain messages0 g_arr (restrictReady ready))) 18 :=
              congrArg (fun out => match out with | .success s => s.c2 | .stopped _ => zero) hsem'.symm
            rw [hhs, hc2, ← h18']
            simp only [List.filterMap_append]
            have hprior_nil : prior.filterMap (row14Proj n_pre) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro e he
              cases e with
              | read _ => rfl
              | structured s => exact row14Proj_structured_of_no_sem n_pre s (h7.prior_no_semantic s he)
            have hz0_nil := step_row14Proj n_pre x H semStart 0 0 []
            have hz1_nil := step_row14Proj n_pre x H (Semantic.step x H semStart 0 0 []).state 1 0 []
            have htree_nil := c2Tree_row14Proj n_pre
              (prior ++ (Semantic.step x H semStart 0 0 []).events ++
                (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).events).length
              x H (Semantic.c2Input a ready hs (fun _ =>
                s57EncodeC2 domain messages0 g_arr (restrictReady ready))) h_c2
            rw [hprior_nil, hz0_nil, hz1_nil, htree_nil]
            simp only [show (0 = 14) = False by decide, show (1 = 14) = False by decide,
              ↓reduceIte, List.nil_append]
            rw [Semantic.rows_exact]
            unfold Semantic.rowClosed
            have hr13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
            rw [hr13]
            simp only [List.flatMap_cons, List.flatMap_nil, List.filterMap_append,
              step_row14Proj, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, List.nil_append,
              List.append_nil]
  have ho_call : o.priorResult.priorCall = jcall := by rw [ho]; exact hr4
  have hc2_eq : rootData8 jcall.privateRun.events .C2 = semSucc.c2 := hroots.2.2
  have hpr : s57PriorRecords o =
      PublishedRecord8.mk 14
        (Semantic.payloads semSucc.c2
          (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper) 14).2 ::
      (r4.rows.map fun z => PublishedRecord8.mk z.row z.payload) := by
    unfold s57PriorRecords
    rw [ho_call, ho]
    dsimp only
    rw [← List.singleton_append]
    refine congrArg (· ++ (r4.rows.map fun z => PublishedRecord8.mk z.row z.payload)) ?_
    refine Eq.trans ?_ hrow14_list
    apply List.filterMap_congr
    intro e _
    cases e <;> rfl
  refine ⟨?_, ?_⟩
  · rw [ho_call, hb15]
    have hpay_lt14 : ∀ r, r < 14 →
        s57SemanticPayloadOf (rootData8 jcall.privateRun.events .C2) (s57PriorRecords o) r =
          if r = 2 then (1, bytes (rootData8 jcall.privateRun.events .C2)) else (0, []) := by
      intro r hr
      have hnot : ¬ (14 ≤ r ∧ r ≤ 26) := by omega
      unfold s57SemanticPayloadOf
      by_cases h2 : r = 2 <;> simp [h2, hnot]
    have hpay14 : s57SemanticPayloadOf (rootData8 jcall.privateRun.events .C2) (s57PriorRecords o) 14 =
        (3, (Semantic.payloads (rootData8 jcall.privateRun.events .C2)
          (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper) 14).2) := by
      unfold s57SemanticPayloadOf
      rw [hpr, hc2_eq]
      have htag14 : s57WireTag 14 = 3 := by decide
      simp [htag14]
    have hr15 : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
    have hr13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
    rw [hr15, hr13]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
    rw [hpay_lt14 0 (by omega), hpay_lt14 1 (by omega), hpay_lt14 2 (by omega),
      hpay_lt14 3 (by omega), hpay_lt14 4 (by omega), hpay_lt14 5 (by omega),
      hpay_lt14 6 (by omega), hpay_lt14 7 (by omega), hpay_lt14 8 (by omega),
      hpay_lt14 9 (by omega), hpay_lt14 10 (by omega), hpay_lt14 11 (by omega),
      hpay_lt14 12 (by omega), hpay_lt14 13 (by omega), hpay14]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, semanticRowTag, Semantic.payloads]
  · intro r hr15 hr26
    have hr_ne2 : r ≠ 2 := by omega
    have hr_1426 : 14 ≤ r ∧ r ≤ 26 := ⟨by omega, hr26⟩
    unfold s57SemanticPayloadOf
    rw [hpr]
    simp only [hr_ne2, hr_1426, and_self, ↓reduceIte, List.find?_cons]
    have h14_ne : ¬ (14 = r) := by omega
    have hb14 : ((PublishedRecord8.mk 14
        (Semantic.payloads semSucc.c2
          (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper) 14).2).row == r) = false := by
      simp [BEq.beq, h14_ne]
    rw [hb14]
    rfl

/-! ## 3. Exact `s57Arith4` Columns, Initial Claim, and Canonicality Alignment -/

/-- Under `Stage5EntryRelation` and `Stage7Entry`:
1. `a4.columns (restrictMaterial4 m4) = (columns, dc, c, eta)` for every `m4` with `m4.semantic = semSucc`;
2. `qm31ToQ4 initial_claim = a4.initial (a4.columns (restrictMaterial4 m4)) semSucc`;
3. `c.lambda`, `c.chi`, `c.theta`, `c.mu`, `c.zc`, `eta`, and `dc` all have canonical `QM31` limbs;
4. `Pin3Fold.ColumnShape columns`, `I3.ColumnShape columns`, and `CanonQM31` hold across all 29 columns. -/
theorem stage7_arith4_columns_and_initial_eq
    (platform : I1.PlatformWord64)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    (hst : I2.CompilationStorage compiled)
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    {H : Hash} {a : Nat} {c0 : Coins} {store0 : Store} {hist0 : History}
    {prior : List EEvent} {H_call : Hash} {n_pre : Nat} {helper : Semantic.Helper}
    {c : aspis_core.state_only_prefix.r0.Challenges} {eta : aspis_core.field.QM31}
    {bytes15 : alloc.vec.Vec U8} {backend2 : prover.Backend Hash}
    {tr15 : r1_wire.SemanticTranscript Hash}
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {initial_claim : aspis_core.field.QM31}
    {val val10 : Array U8 32#usize} {semSucc : Semantic.Success}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      c eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc)
    (m4 : Material4) (hm4 : m4.semantic = semSucc) :
    let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    a4.columns (restrictMaterial4 m4) = (columns, dc, c, eta) ∧
    qm31ToQ4 initial_claim = a4.initial (a4.columns (restrictMaterial4 m4)) semSucc ∧
    PVQM31.CanonQM31 c.lambda ∧
    PVQM31.CanonQM31 c.chi ∧
    PVQM31.CanonQM31 c.theta ∧
    PVQM31.CanonQM31 c.mu ∧
    (∀ q ∈ c.zc.val, PVQM31.CanonQM31 q) ∧
    PVQM31.CanonQM31 eta ∧
    (∀ q ∈ dc.val, PVQM31.CanonQM31 q) ∧
    Pin3Fold.ColumnShape columns ∧
    I3.ColumnShape columns ∧
    (∀ l, l < 29 → ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x) := by
  dsimp only
  have h1024 : (1024#usize).val = 1024 := rfl
  obtain ⟨c1, hv, s4, s6, h1, hfrom, _, _, _, _, hh1_canon, hh1_q4, hsem_cols⟩ := h7.columns_built
  obtain ⟨hlam, hchi, hth, hzc, hmu, hc_eta, heta⟩ := h7.challenges_eq
  obtain ⟨dc', hdc', hdc'_canon⟩ := variant_s2_coefficients_canon platform d_arr
    (fun r hr => by
      have hr_len : r < d_arr.val.length := by rw [d_arr.property, h1024]; exact hr
      have hc := hEntry.d_canon r hr
      simp only [getElem!_def, List.getElem?_eq_getElem hr_len] at hc ⊢
      exact hc)
  have hdc_eq : dc' = dc := Result.ok_injective (hdc'.symm.trans h7.dc_eq)
  subst hdc_eq
  obtain ⟨_, _, _, _, _, hcolsF, ccolsF, _⟩ :=
    stage5_columns_all_29_eq platform hst hEntry c1 h1
      (fun r hr => by
        have hr_len : r < h1.val.length := by rw [h1.property, h1024]; exact hr
        have hc := hh1_canon r hr
        simp only [getElem!_def, List.getElem?_eq_getElem hr_len] at hc ⊢
        exact hc)
      columns hfrom hsem_cols
  have hcolsI3 : I3.ColumnShape columns := by
    intro v hv_mem
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv_mem
    have hl29 : l < 29 := by simpa [columns.property] using hl
    have hget : columns.val[l] = columns.val[l]! := (getElem!_pos columns.val l hl).symm
    rw [hget]
    exact ⟨hcolsF l hl29, ccolsF l hl29⟩
  have hh1_eq : q4ListToArray1024 semSucc.helper = h1 := by
    rw [← hh1_q4]
    exact q4ListToArray1024_qm31ListToQ4
      (fun r hr => by
        have hr_len : r < h1.val.length := by rw [h1.property, h1024]; exact hr
        have hc := hh1_canon r hr
        simp only [getElem!_def, List.getElem?_eq_getElem hr_len] at hc ⊢
        exact hc)
  have hc_eq :
      ({ lambda := q4ToQM31 semSucc.lambda
         chi := q4ToQM31 semSucc.chi
         theta := q4ToQM31 (semSucc.later.getD 0 Semantic.zero)
         zc := Array.from
           ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero))
           (by simp)
         mu := q4ToQM31 (semSucc.later.getD 11 Semantic.zero)
         eta := q4ToQM31 (semSucc.later.getD 12 Semantic.zero) } :
        aspis_core.state_only_prefix.r0.Challenges) = c := by
    cases c with
    | mk lam chi th zc mu et =>
      dsimp only at hlam hchi hth hzc hmu hc_eta heta
      have hzc' :
          Array.from
            ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero))
            (by simp) = zc := by
        apply Aeneas.Std.Array.ext
        rw [Array.from_val]
        exact hzc.symm
      rw [← hlam, ← hchi, ← hth, hzc', ← hmu, hc_eta, ← heta]
  have hcols4 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).columns
      (restrictMaterial4 m4) = (columns, dc', c, eta) := by
    unfold s57Arith4 restrictMaterial4
    dsimp only
    rw [hm4, hh1_eq, hc_eq, ← heta]
    have hrCols : (do
        let c1' ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised_c1, mask_only)
        host_semantic.semantic_columns c1' h1 g_arr d_arr) = ok columns := by
      simp only [hfrom, hsem_cols, bind_ok]
    have hexCols : ∃ v, (do
        let c1' ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised_c1, mask_only)
        host_semantic.semantic_columns c1' h1 g_arr d_arr) = ok v := ⟨columns, hrCols⟩
    have hexDc : ∃ v, transport.Variant.coefficients
        aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok v := ⟨dc', h7.dc_eq⟩
    simp only [hexCols, hexDc, ↓reduceDIte]
    have hch1 := Result.ok_injective ((Classical.choose_spec hexCols).symm.trans hrCols)
    have hch2 := Result.ok_injective ((Classical.choose_spec hexDc).symm.trans h7.dc_eq)
    rw [hch1, hch2]
  have hinit_eq : qm31ToQ4 initial_claim =
      (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).initial
        ((s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).columns (restrictMaterial4 m4))
        semSucc := by
    obtain ⟨total, q0, q1, s1, q2, q3, htot, hq0, hq1, hs1, hq2, hq3, hclaim⟩ := h7.initial_claim_eq
    unfold s57Arith4 s57MaskSumOfHs
    dsimp only
    rw [hh1_eq]
    have hrMask : (do
        let c1' ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised_c1, mask_only)
        let columns' ← host_semantic.semantic_columns c1' h1 g_arr d_arr
        let dc'' ← transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr
        let mask_sum ← host_semantic.rows_mask_sum columns'
        let q ← host_semantic.side_fold dc'' 0#usize
        let q1' ← aspis_core.field.QM31.mul_m31 q 512#u32
        let mask_sum1 ← aspis_core.field.QM31.add mask_sum q1'
        let q2' ← host_semantic.side_fold dc'' 1#usize
        let q3' ← aspis_core.field.QM31.mul_m31 q2' 512#u32
        aspis_core.field.QM31.add mask_sum1 q3') = ok initial_claim := by
      simp only [hfrom, hsem_cols, h7.dc_eq, htot, hq0, hq1, hs1, hq2, hq3, hclaim, bind_ok]
    have hexMask : ∃ q, _ = ok q := ⟨initial_claim, hrMask⟩
    simp only [hexMask, ↓reduceDIte]
    have hch := Result.ok_injective ((Classical.choose_spec hexMask).symm.trans hrMask)
    rw [hch]
  refine ⟨hcols4, hinit_eq, ?_, ?_, ?_, ?_, ?_, ?_, hdc'_canon, hcolsF, hcolsI3, ccolsF⟩
  · rw [hlam]; exact q4ToQM31_canon _
  · rw [hchi]; exact q4ToQM31_canon _
  · rw [hth]; exact q4ToQM31_canon _
  · rw [hmu]; exact q4ToQM31_canon _
  · intro q hq
    rw [hzc] at hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact q4ToQM31_canon _
  · rw [heta]; exact q4ToQM31_canon _

#print axioms stage7_bytes15_len_and_fit
#print axioms stage7_prior_records_and_bytes15_eq
#print axioms stage7_arith4_columns_and_initial_eq

end PTOP.R2L.S7
end
