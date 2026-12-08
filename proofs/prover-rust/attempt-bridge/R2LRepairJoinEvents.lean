import R2LRepairJoinSuffix
import R2LModelSemantic

/-!
# G4/G5 Symbolic Event & Row Invariants (`R2LRepairJoinEvents`)

Split out from `R2LRepairJoinBranches` with symbolic `tree1_events` / `es2` parameters so the
Lean kernel never reduces `treeCode ... 18` or `Semantic.tree ... 18`:
1. `noFoldedEvents_of_semRun_success`: `NoFoldedEvents` for `jcall.privateRun.events`.
2. `stage8_rows_invariants_of_accepted`: `hr4_rows_lt27` and
   `SemanticRowsHighZero (priorRecords ⟨r4, opOpt⟩)`.
3. `helperPublicError_impossible`, `rowOf_arith5_eq`, `s57SemanticPayloadOf_eq_semanticPayloadOf`,
   `honestCode3_val_eq_call3`, `commitmentWordsLenOk_of_clean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PVSim.Causal PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  treeCode Semantic.tree semanticCode Semantic.rows lastState3
  PModel.foldRow Semantic.root PModel.closed Semantic.treeClosed

/-! ## 1. Symbolic `NoFoldedEvents` on `jcall.privateRun.events` -/

private theorem noFolded_restore (n : Nat) (e : SEvent)
    (h : (∀ l v p c o, e ≠ .commit .folded l v p c o) ∧
         (∀ id l i le re a b v p c o, e ≠ .buildNode id .folded l i le re a b v p c o) ∧
         (∀ id ht j r, e ≠ .treeBuilt id .folded ht j r)) :
    (∀ l v p c o, restore n e ≠ .commit .folded l v p c o) ∧
    (∀ id l i le re a b v p c o, restore n e ≠ .buildNode id .folded l i le re a b v p c o) ∧
    (∀ id ht j r, restore n e ≠ .treeBuilt id .folded ht j r) := by
  cases e with
  | ordinary q => simp [restore]
  | commit t l v p c o =>
    simp only [restore]
    refine ⟨fun l' v' p' c' o' heq => ?_, by simp, by simp⟩
    injection heq with ht; subst ht; exact h.1 l v p c o rfl
  | buildNode id t l i le re a b v p c o =>
    simp only [restore]
    refine ⟨by simp, fun id' l' i' le' re' a' b' v' p' c' o' heq => ?_, by simp⟩
    injection heq with _ ht; subst ht; exact h.2.1 id l i le re a b v p c o rfl
  | treeBuilt id t ht j r =>
    simp only [restore]
    refine ⟨by simp, by simp, fun id' ht' j' r' heq => ?_⟩
    injection heq with _ ht_eq; subst ht_eq; exact h.2.2 id ht j r rfl

private theorem noFolded_relocate (n : Nat) (e : SEvent)
    (h : (∀ l v p c o, e ≠ .commit .folded l v p c o) ∧
         (∀ id l i le re a b v p c o, e ≠ .buildNode id .folded l i le re a b v p c o) ∧
         (∀ id ht j r, e ≠ .treeBuilt id .folded ht j r)) :
    (∀ l v p c o, relocate n e ≠ .commit .folded l v p c o) ∧
    (∀ id l i le re a b v p c o, relocate n e ≠ .buildNode id .folded l i le re a b v p c o) ∧
    (∀ id ht j r, relocate n e ≠ .treeBuilt id .folded ht j r) := by
  cases e with
  | ordinary q => simp [relocate]
  | commit t l v p c o =>
    simp only [relocate]
    refine ⟨fun l' v' p' c' o' heq => ?_, by simp, by simp⟩
    injection heq with ht; subst ht; exact h.1 l v p c o rfl
  | buildNode id t l i le re a b v p c o =>
    simp only [relocate]
    refine ⟨by simp, fun id' l' i' le' re' a' b' v' p' c' o' heq => ?_, by simp⟩
    injection heq with _ ht; subst ht; exact h.2.1 id l i le re a b v p c o rfl
  | treeBuilt id t ht j r =>
    simp only [relocate]
    refine ⟨by simp, by simp, fun id' ht' j' r' heq => ?_⟩
    injection heq with _ ht_eq; subst ht_eq; exact h.2.2 id ht j r rfl

private theorem tree1_events_noFolded (x : Public) (H : Hash) (d1 : PModel.Input) (h : Nat) :
    NoFoldedEvents (eval H (treeCode x d1 h)).2.events := by
  intro e he
  rw [treeCode_eval, PModel.events_exact] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlf
      simp [PModel.leafEvent]
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'
      simp [PModel.nodeEvent]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> simp

private theorem tree2_events_noFolded (x : Public) (H : Hash) (d2 : PModel.Input) (h : Nat) :
    NoFoldedEvents (Semantic.tree x H d2 h) := by
  intro e he
  rw [Semantic.tree_exact, Semantic.treeClosed.eq_def] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def, List.map_append] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hlf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      simp [Semantic.c2Event, PModel.leafEvent]
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hnd
      obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'
      simp [Semantic.c2Event, PModel.nodeEvent]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    subst htail; simp

private theorem step_events_is_ordinary (x : Public) (H : Hash) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) :
    ∀ ev ∈ (Semantic.step x H s row tag p).events,
      ∃ q, ev = .structured (.ordinary q) := by
  intro ev hev
  rw [Semantic.step_frames] at hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem rows_events_is_ordinary (x : Public) (H : Hash) (payload : Nat → Fin 256 × Bytes) :
    ∀ (n row : Nat) (s : State),
      ∀ ev ∈ (Semantic.rows x H payload row n s).events,
        ∃ q, ev = .structured (.ordinary q) := by
  intro n
  induction n with
  | zero => intro row s ev hev; rw [Semantic.rows.eq_def] at hev; simp at hev
  | succ m ih =>
    intro row s ev hev
    rw [Semantic.rows.eq_def] at hev
    simp only [List.mem_append] at hev
    rcases hev with h1 | h2
    · exact step_events_is_ordinary x H s row (payload row).1 (payload row).2 ev h1
    · exact ih (row + 1) _ ev h2

private theorem semRun_events_of_success (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success)
    (hsem : (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .success semSucc) :
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let before := prior ++ z0.events ++ z1.events
    let d2 := Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))
    ∃ k : Nat,
      (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.events =
        before ++
        (Semantic.tree x H d2 18).map (fun e => .structured (relocate k e)) ++
        (Semantic.rows x H (Semantic.payloads (Semantic.root x H d2 18)
          (mask (restrictReady ready) semSucc.helper)) 2 13 z1.state).events := by
  dsimp only
  rw [semanticCode_eval] at hsem ⊢
  dsimp only at hsem ⊢
  unfold semanticFrom3 at hsem ⊢
  dsimp only at hsem ⊢
  cases hh : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value with
  | error why => rw [hh] at hsem; simp at hsem
  | ok raw =>
    rw [hh] at hsem; dsimp only at hsem ⊢
    cases hp : pad raw with
    | error _ => rw [hp] at hsem; simp at hsem
    | ok hs =>
      rw [hp] at hsem; dsimp only at hsem ⊢
      by_cases hl : hs.length ≠ 1024
      · rw [ite_eq_left hl] at hsem; simp at hsem
      · rw [ite_eq_right hl] at hsem ⊢
        by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · rw [ite_eq_left hsum] at hsem; simp at hsem
        · rw [ite_eq_right hsum] at hsem ⊢
          simp only [Semantic.Outcome.success.injEq] at hsem
          subst hsem
          exact ⟨_, rfl⟩

/-- Pure symbolic `NoFoldedEvents` lemma over free event lists `es1`, `es2` (never touches `18`). -/
private theorem noFoldedEvents_of_sym (x : Public) (H H_call : Hash) (hist0 : History)
    (pre : List ExtraFrame) (semStart : State) (es1 es2 : List SEvent)
    (h1 : NoFoldedEvents es1) (h2 : NoFoldedEvents es2)
    (payload : Nat → Fin 256 × Bytes) (k : Nat) (semRun : Semantic.Run)
    (hev : semRun.events =
      (pre.map EEvent.read ++ es1.map (fun e => .structured (relocate pre.length e)) ++
        (Semantic.step x H semStart 0 0 []).events ++
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).events) ++
      es2.map (fun e => .structured (relocate k e)) ++
      (Semantic.rows x H payload 2 13
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state).events) :
    NoFoldedEvents (call3 x hist0 H_call pre.length semRun).privateRun.events := by
  intro e he
  change e ∈ semRun.events.filterMap
    (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s)) at he
  rw [hev, List.mem_filterMap] at he
  obtain ⟨ev, hev_mem, hmap_ev⟩ := he
  simp only [List.mem_append] at hev_mem
  rcases hev_mem with ((((hpre | he1) | hst0) | hst1) | he2) | hrows
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpre
    simp at hmap_ev
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he1
    simp only [Option.some.injEq] at hmap_ev; subst hmap_ev
    exact noFolded_restore _ _ (noFolded_relocate _ _ (h1 e0 he0))
  · obtain ⟨q, rfl⟩ := step_events_is_ordinary _ _ _ _ _ _ ev hst0
    simp only [Option.some.injEq] at hmap_ev; subst hmap_ev; simp [restore]
  · obtain ⟨q, rfl⟩ := step_events_is_ordinary _ _ _ _ _ _ ev hst1
    simp only [Option.some.injEq] at hmap_ev; subst hmap_ev; simp [restore]
  · obtain ⟨e2, he2', rfl⟩ := List.mem_map.mp he2
    simp only [Option.some.injEq] at hmap_ev; subst hmap_ev
    exact noFolded_restore _ _ (noFolded_relocate _ _ (h2 e2 he2'))
  · obtain ⟨q, rfl⟩ := rows_events_is_ordinary _ _ _ 13 2 _ ev hrows
    simp only [Option.some.injEq] at hmap_ev; subst hmap_ev; simp [restore]

/-- Discharges `NoFoldedEvents` for every successful Stage 6 `jcall.privateRun.events`. -/
theorem noFoldedEvents_of_semRun_success (x : Public) (H H_call : Hash) (hist0 : History)
    (a : Nat) (c0 : Coins) (store0 : Store) (ready : Ready) (pre : List ExtraFrame)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success)
    (hsem : (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2.outcome = .success semSucc) :
    let tree1 := (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2
    let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready (lastState3 tree1) prior helper pad enc mask)).2
    NoFoldedEvents (call3 x hist0 H_call pre.length semRun).privateRun.events := by
  obtain ⟨k, hev⟩ := semRun_events_of_success x H a c0 store0 ready
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
      (fun e => .structured (relocate pre.length e)))
    helper pad enc mask semSucc hsem
  exact noFoldedEvents_of_sym x H H_call hist0 pre
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events
    (Semantic.tree x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
    (tree1_events_noFolded x H _ 18)
    (tree2_events_noFolded x H _ 18)
    (Semantic.payloads
      (Semantic.root x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
      (mask (restrictReady ready) semSucc.helper))
    k
    (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2
    hev

/-! ## 2. `row14` Extraction and `SemanticRowsHighZero` -/

private def row14Filter (e : SEvent) : Option PublishedRecord8 :=
  match e with
  | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
      if r = 14 then some (PublishedRecord8.mk r p) else none
  | _ => none

private theorem row14Filter_restore_relocate (n k : Nat) (e : SEvent) :
    row14Filter (restore n (relocate k e)) = row14Filter e := by
  cases e <;> rfl

private theorem row14Filter_tree1_none (x : Public) (H : Hash) (d1 : PModel.Input) (h : Nat) :
    ∀ e ∈ (eval H (treeCode x d1 h)).2.events, row14Filter e = none := by
  intro e he
  rw [treeCode_eval, PModel.events_exact] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlf; rfl
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> rfl

private theorem row14Filter_tree2_none (x : Public) (H : Hash) (d2 : PModel.Input) (h : Nat) :
    ∀ e ∈ Semantic.tree x H d2 h, row14Filter e = none := by
  intro e he
  rw [Semantic.tree_exact, Semantic.treeClosed.eq_def] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def, List.map_append] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hlf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem; rfl
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hnd
      obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    subst htail; rfl

private theorem filterMap_restore_step_row14 (n : Nat) (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    ((Semantic.step x H s row tag p).events.filterMap
        (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
      row14Filter =
    if row = 14 then [PublishedRecord8.mk 14 p] else [] := by
  rw [Semantic.step_frames]
  by_cases hr : row = 14
  · subst hr; simp [Semantic.query, restore, row14Filter]
  · simp [Semantic.query, restore, row14Filter, hr]

private theorem filterMap_restore_rows_2_13 (n : Nat) (x : Public) (H : Hash)
    (payload : Nat → Fin 256 × Bytes) (s : State) :
    ((Semantic.rows x H payload 2 13 s).events.filterMap
        (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
      row14Filter = [PublishedRecord8.mk 14 (payload 14).2] := by
  have hstep : ∀ (k row : Nat) (s0 : State), row + k = 14 →
      ((Semantic.rows x H payload row (k + 1) s0).events.filterMap
          (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
        row14Filter = [PublishedRecord8.mk 14 (payload 14).2] := by
    intro k
    induction k with
    | zero =>
      intro row s0 h14
      have hr : row = 14 := by omega
      subst hr
      have h1 : (Semantic.rows x H payload 14 1 s0).events =
          (Semantic.step x H s0 14 (payload 14).1 (payload 14).2).events ++ [] := by
        rw [Semantic.rows.eq_def]; simp [Semantic.rows.eq_def]
      rw [h1, List.append_nil, filterMap_restore_step_row14, ite_eq_left rfl]
    | succ j ih =>
      intro row s0 h14
      have hev_step : (Semantic.rows x H payload row (j + 1 + 1) s0).events =
          (Semantic.step x H s0 row (payload row).1 (payload row).2).events ++
          (Semantic.rows x H payload (row + 1) (j + 1)
            (Semantic.step x H s0 row (payload row).1 (payload row).2).state).events := by
        rw [Semantic.rows.eq_def]
      rw [hev_step, List.filterMap_append, List.filterMap_append,
        filterMap_restore_step_row14, ite_eq_right (by omega), List.nil_append]
      exact ih (row + 1) (Semantic.step x H s0 row (payload row).1 (payload row).2).state (by omega)
  exact hstep 12 2 s rfl

/-- Pure symbolic `row14` extraction over free event lists `es1`, `es2` (never touches `18`). -/
private theorem row14_of_sym (x : Public) (H H_call : Hash) (hist0 : History)
    (pre : List ExtraFrame) (semStart : State) (es1 es2 : List SEvent)
    (h1 : ∀ e ∈ es1, row14Filter e = none) (h2 : ∀ e ∈ es2, row14Filter e = none)
    (payload : Nat → Fin 256 × Bytes) (k : Nat) (semRun : Semantic.Run)
    (hev : semRun.events =
      (pre.map EEvent.read ++ es1.map (fun e => .structured (relocate pre.length e)) ++
        (Semantic.step x H semStart 0 0 []).events ++
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).events) ++
      es2.map (fun e => .structured (relocate k e)) ++
      (Semantic.rows x H payload 2 13
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state).events) :
    (call3 x hist0 H_call pre.length semRun).privateRun.events.filterMap row14Filter =
      [PublishedRecord8.mk 14 (payload 14).2] := by
  change (semRun.events.filterMap
    (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14Filter = _
  rw [hev]
  simp only [List.filterMap_append]
  have hpre_nil : ((pre.map EEvent.read).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))) = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have he1_nil : ((es1.map (fun e => EEvent.structured (relocate pre.length e))).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14Filter = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [List.mem_filterMap] at he
    obtain ⟨ev, hev_m, hfm⟩ := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hev_m
    simp only [Option.some.injEq] at hfm
    subst hfm
    rw [row14Filter_restore_relocate]
    exact h1 e0 he0
  have he2_nil : ((es2.map (fun e => EEvent.structured (relocate k e))).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14Filter = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [List.mem_filterMap] at he
    obtain ⟨ev, hev_m, hfm⟩ := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hev_m
    simp only [Option.some.injEq] at hfm
    subst hfm
    rw [row14Filter_restore_relocate]
    exact h2 e0 he0
  rw [hpre_nil, List.filterMap_nil, he1_nil, he2_nil,
    filterMap_restore_step_row14, filterMap_restore_step_row14,
    ite_eq_right (by omega), ite_eq_right (by omega), filterMap_restore_rows_2_13]
  simp

private theorem row14_of_semRun_success (x : Public) (H H_call : Hash) (hist0 : History)
    (a : Nat) (c0 : Coins) (store0 : Store) (ready : Ready) (pre : List ExtraFrame)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success)
    (hsem : (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2.outcome = .success semSucc) :
    let tree1 := (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2
    let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready (lastState3 tree1) prior helper pad enc mask)).2
    (call3 x hist0 H_call pre.length semRun).privateRun.events.filterMap row14Filter =
      [PublishedRecord8.mk 14 (Semantic.wide (mask (restrictReady ready) semSucc.helper))] := by
  obtain ⟨k, hev⟩ := semRun_events_of_success x H a c0 store0 ready
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
      (fun e => .structured (relocate pre.length e)))
    helper pad enc mask semSucc hsem
  exact row14_of_sym x H H_call hist0 pre
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events
    (Semantic.tree x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
    (row14Filter_tree1_none x H _ 18)
    (row14Filter_tree2_none x H _ 18)
    (Semantic.payloads
      (Semantic.root x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
      (mask (restrictReady ready) semSucc.helper))
    k
    (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2
    hev

private theorem encodeQ23_len {n : Nat} (v : Values4 n) :
    (encodeQ23 v).1.length = 32 * n := by
  have hwide_len : ∀ q : Semantic.Q, (Semantic.wide q).length = 32 := by
    intro q
    unfold Semantic.wide
    rw [List.length_append, List.length_replicate]
    simp [List.length_flatMap, le]
  unfold encodeQ23
  dsimp only
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun j => (Semantic.wide (v j)).length) = List.replicate n 32 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [hwide_len]
  rw [hmap, List.sum_replicate]
  simp [Nat.mul_comm]

private theorem sumcheckCode_rows_encode {C : Type} (a : Arith4 C) (cols : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) :
    ∀ (n r : Nat) (cur : Cursor4),
      (eval H (sumcheckCode a cols sem x n r cur)).2.cut = none →
      (eval H (sumcheckCode a cols sem x n r cur)).2.rows.length = n ∧
      ∀ (i : Fin n), ∃ (rk : Row4) (v : Values4 28),
        (eval H (sumcheckCode a cols sem x n r cur)).2.rows[i.val]? = some rk ∧
        rk.row = 15 + r + i.val ∧ rk.payload = (a.encodeRound v).1 := by
  intro n
  induction n with
  | zero =>
    intro r cur _
    refine ⟨by simp [sumcheckCode, eval], fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro r cur hcut
    unfold sumcheckCode at hcut ⊢
    dsimp only at hcut ⊢
    by_cases hb : a.boundaryOk (roundPolynomial4 a cols cur r) cur.running = true
    · rw [ite_eq_left hb] at hcut ⊢
      simp only [eval_bind, rowCode4_eval] at hcut ⊢
      set z := rowAnswers4 x H cur.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a cols cur r)).1
      by_cases he : a.extraMaskOk r (cur.alpha ++ [z.challenge]) = true
      · rw [ite_eq_left he] at hcut ⊢
        simp only [eval_bind, eval] at hcut ⊢
        have htail_cut : (eval H (sumcheckCode a cols sem x m (r + 1)
            (acceptedRound4 a cur (roundPolynomial4 a cols cur r) z))).2.cut = none := by
          simpa [prepend4] using hcut
        obtain ⟨hlen_t, hrows_t⟩ := ih (r + 1) _ htail_cut
        constructor
        · simp [prepend4, hlen_t]
        · intro i
          cases hi : i.val with
          | zero =>
            refine ⟨z, roundPolynomial4 a cols cur r, by simp [prepend4], by simp [z, rowAnswers4], rfl⟩
          | succ j =>
            have hj : j < m := by omega
            obtain ⟨rk, v, hget, hrow, hpay⟩ := hrows_t ⟨j, hj⟩
            refine ⟨rk, v, ?_, by dsimp only at hrow; omega, hpay⟩
            simpa [prepend4] using hget
      · rw [ite_eq_right he] at hcut; simp [eval] at hcut
    · rw [ite_eq_right hb] at hcut; simp [eval] at hcut

private theorem list_find?_map_published (xs : List Row4) (r : Nat) (i : Nat) (hi : i < xs.length)
    (hidx : ∀ j (hj : j < xs.length), (xs[j]'hj).row = 15 + j) (hr : r = 15 + i) :
    (xs.map fun z => PublishedRecord8.mk z.row z.payload).find? (fun rec => rec.row == r) =
      some (PublishedRecord8.mk (xs[i]'hi).row (xs[i]'hi).payload) := by
  have haux : ∀ (ys : List Row4) (base : Nat) (k : Nat) (hk : k < ys.length),
      (∀ j (hj : j < ys.length), (ys[j]'hj).row = base + j) →
      (ys.map fun z => PublishedRecord8.mk z.row z.payload).find? (fun rec => rec.row == base + k) =
        some (PublishedRecord8.mk (ys[k]'hk).row (ys[k]'hk).payload) := by
    intro ys
    induction ys with
    | nil => intro _ _ hk _; simp at hk
    | cons y ys ih =>
      intro base k hk hrow
      have h0 : y.row = base := by
        have := hrow 0 (by simp)
        simpa using this
      cases k with
      | zero => simp [h0]
      | succ k' =>
        have hne : (y.row == base + (k' + 1)) = false := by rw [h0]; simp
        simp only [List.map_cons, List.find?_cons, hne]
        have hsub : base + (k' + 1) = (base + 1) + k' := by omega
        rw [hsub]
        exact ih (base + 1) k' (by simpa using hk) (fun j hj => by
          have := hrow (j + 1) (by simpa using hj)
          simpa [Nat.add_assoc, Nat.add_comm 1] using this)
  rw [hr]
  exact haux xs 15 i hi hidx

/-- Pure list lemma over FREE `scRows, u, v` (never unfolds `rowOf` or `sumcheckCode`). -/
private theorem rows_invariants_of_parts
    (r4 : Result4) (opOpt : Option OpeningResult6)
    (q14 : Semantic.Q)
    (hrow14 : r4.priorCall.privateRun.events.filterMap row14Filter =
      [PublishedRecord8.mk 14 (Semantic.wide q14)])
    (scRows : List Row4) (u v : Row4)
    (v25 : Values4 116) (v26 : Values4 29)
    (hr4_rows : r4.rows = scRows ++ [u, v])
    (hsc_len : scRows.length = 10)
    (hsc_rows : ∀ i : Fin 10, ∃ (rk : Row4) (vr : Values4 28),
      scRows[i.val]? = some rk ∧ rk.row = 15 + i.val ∧ rk.payload = (encodeQ23 vr).1)
    (hu_row : u.row = 25) (hv_row : v.row = 26)
    (hu_pay : u.payload = (encodeQ23 v25).1) (hv_pay : v.payload = (encodeQ23 v26).1) :
    (∀ z ∈ r4.rows, z.row < 27) ∧
    SemanticRowsHighZero (priorRecords ⟨r4, opOpt⟩) := by
  have hall_len : (scRows ++ [u, v]).length = 12 := by rw [List.length_append, hsc_len]; rfl
  have hr4_lt : ∀ z ∈ r4.rows, z.row < 27 := by
    intro z hz
    rw [hr4_rows] at hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz1
      have hi10 : i < 10 := by omega
      obtain ⟨rk, _, hget, hrow, _⟩ := hsc_rows ⟨i, hi10⟩
      rw [List.getElem?_eq_getElem hi] at hget
      injection hget with hrk; subst hrk; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl <;> omega
  refine ⟨hr4_lt, ?_⟩
  have hidx_all : ∀ j (hj : j < (scRows ++ [u, v]).length),
      ((scRows ++ [u, v])[j]'hj).row = 15 + j := by
    intro j hj
    by_cases hj10 : j < 10
    · have hj_sc : j < scRows.length := by omega
      rw [List.getElem_append_left hj_sc]
      obtain ⟨rk, _, hget, hrow, _⟩ := hsc_rows ⟨j, hj10⟩
      rw [List.getElem?_eq_getElem hj_sc] at hget
      injection hget with hrk; subst hrk; omega
    · have hge : scRows.length ≤ j := by omega
      rw [List.getElem_append_right hge]
      have hj_sub : j = 10 ∨ j = 11 := by omega
      rcases hj_sub with rfl | rfl
      · have h0 : 10 - scRows.length = 0 := by omega
        simp only [h0, List.getElem_cons_zero]; omega
      · have h1 : 11 - scRows.length = 1 := by omega
        simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; omega
  have hpr : priorRecords ⟨r4, opOpt⟩ =
      PublishedRecord8.mk 14 (Semantic.wide q14) ::
        ((scRows ++ [u, v]).map fun z => PublishedRecord8.mk z.row z.payload) := by
    unfold priorRecords
    change r4.priorCall.privateRun.events.filterMap row14Filter ++
      (r4.rows.map fun z => PublishedRecord8.mk z.row z.payload) = _
    rw [hrow14, hr4_rows]
    rfl
  intro r hr1 hr2
  by_cases hr14 : r = 14
  · subst hr14
    have hrec : recordPayload (priorRecords ⟨r4, opOpt⟩) 14 = Semantic.wide q14 := by
      unfold recordPayload; rw [hpr]; simp
    rw [hrec]
    have hwide_len : (Semantic.wide q14).length = 32 := by
      unfold Semantic.wide; rw [List.length_append, List.length_replicate]; simp [List.length_flatMap, le]
    refine ⟨by simpa [semanticRowSize] using hwide_len, fun i hi k hk1 hk2 => ?_⟩
    have hi0 : i = 0 := by simp [semanticRowSize] at hi; omega
    subst hi0
    simpa using wide_high_bytes_zero q14 k hk1 hk2
  · have hne14 : ((14 : Nat) == r) = false := by simp; omega
    have hr_idx : r - 15 < (scRows ++ [u, v]).length := by omega
    have hrec : recordPayload (priorRecords ⟨r4, opOpt⟩) r = ((scRows ++ [u, v])[r - 15]'hr_idx).payload := by
      unfold recordPayload
      rw [hpr, List.find?_cons, hne14]
      rw [list_find?_map_published (scRows ++ [u, v]) r (r - 15) hr_idx hidx_all (by omega)]
    rw [hrec]
    by_cases hr25 : r < 25
    · have hi10 : r - 15 < 10 := by omega
      have hi_sc : r - 15 < scRows.length := by omega
      obtain ⟨rk, v_r, hget, _, hpay⟩ := hsc_rows ⟨r - 15, hi10⟩
      rw [List.getElem?_eq_getElem hi_sc] at hget
      injection hget with hrk
      rw [List.getElem_append_left hi_sc, hrk, hpay]
      have hsz : semanticRowSize r = 896 := by
        unfold semanticRowSize
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hsz]
      exact ⟨by simpa using encodeQ23_len v_r, fun i hi k hk1 hk2 => encodeQ23_high_bytes_zero v_r i (by omega) k hk1 hk2⟩
    · by_cases hr25eq : r = 25
      · subst hr25eq
        have hge10 : scRows.length ≤ 10 := by omega
        rw [List.getElem_append_right hge10]
        have h0 : 10 - scRows.length = 0 := by omega
        simp only [h0, List.getElem_cons_zero, hu_pay]
        have hsz : semanticRowSize 25 = 3712 := by decide
        rw [hsz]
        exact ⟨by simpa using encodeQ23_len v25, fun i hi k hk1 hk2 => encodeQ23_high_bytes_zero v25 i (by omega) k hk1 hk2⟩
      · have hr26 : r = 26 := by omega
        subst hr26
        have hge11 : scRows.length ≤ 11 := by omega
        rw [List.getElem_append_right hge11]
        have h1 : 11 - scRows.length = 1 := by omega
        simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, hv_pay]
        have hsz : semanticRowSize 26 = 928 := by decide
        rw [hsz]
        exact ⟨by simpa using encodeQ23_len v26, fun i hi k hk1 hk2 => encodeQ23_high_bytes_zero v26 i (by omega) k hk1 hk2⟩

/-- Pure symbolic row-invariants lemma over `jcall` once `row14` is extracted (never touches `18`). -/
private theorem stage8_rows_invariants_of_row14
    (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (x : Public) (H : Hash) (jcall : JointCall SRun) (q14 : Semantic.Q)
    (hrow14 : jcall.privateRun.events.filterMap row14Filter =
      [PublishedRecord8.mk 14 (Semantic.wide q14)])
    (semSucc : Semantic.Success) (m4 : Material4) (opOpt : Option OpeningResult6)
    (hcut :
      let a4 := (backbone21 (rowOf c g4)).arith4
      let cols := a4.columns (restrictMaterial4 m4)
      (eval H (sumcheckCode a4 cols semSucc x 10 0 (initialCursor4 a4 cols semSucc))).2.cut = none) :
    let a4 := (backbone21 (rowOf c g4)).arith4
    let cols := a4.columns (restrictMaterial4 m4)
    let sc := eval H (sumcheckCode a4 cols semSucc x 10 0 (initialCursor4 a4 cols semSucc))
    let circ := eval H (circleCode a4 cols x sc.2.cursor)
    let r4 := finishCircle4 jcall sc.2 circ.2
    (∀ z ∈ r4.rows, z.row < 27) ∧
    SemanticRowsHighZero (priorRecords ⟨r4, opOpt⟩) := by
  dsimp only at hcut ⊢
  set a4 := (backbone21 (rowOf c g4)).arith4
  set cols := a4.columns (restrictMaterial4 m4)
  set sc := eval H (sumcheckCode a4 cols semSucc x 10 0 (initialCursor4 a4 cols semSucc))
  set circ := eval H (circleCode a4 cols x sc.2.cursor)
  set r4 := finishCircle4 jcall sc.2 circ.2
  have ha4_encR : ∀ v : Values4 28, a4.encodeRound v = encodeQ23 v := by
    intro v; change (liftArith421 (rowOf c g4).arith4).encodeRound v = encodeQ23 v
    rw [rowOf_arith4_eq]; rfl
  have ha4_encC : ∀ v : Values4 116, a4.encodeClaims v = encodeQ23 v := by
    intro v; change (liftArith421 (rowOf c g4).arith4).encodeClaims v = encodeQ23 v
    rw [rowOf_arith4_eq]; rfl
  have ha4_encE : ∀ v : Values4 29, a4.encodeEndpoint v = encodeQ23 v := by
    intro v; change (liftArith421 (rowOf c g4).arith4).encodeEndpoint v = encodeQ23 v
    rw [rowOf_arith4_eq]; rfl
  obtain ⟨hsc_len, hsc_rows⟩ :=
    sumcheckCode_rows_encode a4 cols semSucc x H 10 0 (initialCursor4 a4 cols semSucc) hcut
  set v25 : Values4 116 := a4.claimsRecord cols sc.2.cursor.alpha
  set u : Row4 := rowAnswers4 x H sc.2.cursor.state 25 4 (a4.encodeClaims v25).1
  set v26 : Values4 29 := a4.endpointRecord cols (circleSample4 false u.squeezed)
  set v : Row4 := rowAnswers4 x H u.advanced 26 5 (a4.encodeEndpoint v26).1
  have hcr_eq : circ.2.rows = [u, v] := by simp only [circ, circleCode_eval, u, v, v25, v26]
  have hr4_rows : r4.rows = sc.2.rows ++ [u, v] := by simp [r4, finishCircle4, Result4.rows, hcr_eq]
  exact rows_invariants_of_parts r4 opOpt q14 hrow14 sc.2.rows u v v25 v26 hr4_rows hsc_len
    (fun i => by
      obtain ⟨rk, vr, hg, hr, hp⟩ := hsc_rows i
      exact ⟨rk, vr, hg, by simpa using hr, by rw [hp, ha4_encR]⟩)
    rfl rfl (by simp only [u, rowAnswers4, ha4_encC]) (by simp only [v, rowAnswers4, ha4_encE])

/-- Discharges both `hr4_rows_lt27` and `SemanticRowsHighZero (priorRecords ⟨r4, opOpt⟩)` for the
row model's accepted Stage 7 run. -/
theorem stage8_rows_invariants_of_accepted
    (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (x : Public) (H H_call : Hash) (hist0 : History) (a : Nat) (c0 : Coins) (store0 : Store)
    (ready : Ready) (pre : List ExtraFrame)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success) (m4 : Material4) (opOpt : Option OpeningResult6)
    (hsem : (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (rowOf c g4).helper (Semantic.applyPadding ((rowOf c g4).padding (restrictReady21 ready)))
      enc mask)).2.outcome = .success semSucc)
    (hcut :
      let a4 := (backbone21 (rowOf c g4)).arith4
      let cols := a4.columns (restrictMaterial4 m4)
      (eval H (sumcheckCode a4 cols semSucc x 10 0 (initialCursor4 a4 cols semSucc))).2.cut = none) :
    let tree1 := (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2
    let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready (lastState3 tree1) prior
      (rowOf c g4).helper (Semantic.applyPadding ((rowOf c g4).padding (restrictReady21 ready)))
      enc mask)).2
    let jcall := call3 x hist0 H_call pre.length semRun
    let a4 := (backbone21 (rowOf c g4)).arith4
    let cols := a4.columns (restrictMaterial4 m4)
    let sc := eval H (sumcheckCode a4 cols semSucc x 10 0 (initialCursor4 a4 cols semSucc))
    let circ := eval H (circleCode a4 cols x sc.2.cursor)
    let r4 := finishCircle4 jcall sc.2 circ.2
    (∀ z ∈ r4.rows, z.row < 27) ∧
    SemanticRowsHighZero (priorRecords ⟨r4, opOpt⟩) :=
  stage8_rows_invariants_of_row14 c g4 x H _ (mask (restrictReady ready) semSucc.helper)
    (row14_of_semRun_success x H H_call hist0 a c0 store0 ready pre _ _ enc mask semSucc hsem)
    semSucc m4 opOpt hcut

/-! ## 3. Small Bridge Helpers -/

theorem s57SemanticPayloadOf_eq_semanticPayloadOf (c2Root : State) (o : Result6) :
    s57SemanticPayloadOf c2Root (s57PriorRecords o) =
      semanticPayloadOf c2Root (priorRecords o) := by
  funext r
  unfold s57SemanticPayloadOf semanticPayloadOf s57PriorRecords priorRecords recordPayload
  have htag : s57WireTag r = semanticWireTag r := by
    unfold s57WireTag semanticWireTag; rfl
  rw [htag]
  rfl

private theorem realG_node_eq_nativeNode :
    (realTemplate Compile.unissuedPublic).node = PTOP.Satisfier.Native.node := by
  funext idx
  change Compile.interpolationNode idx = PTOP.Satisfier.Native.node idx
  unfold Compile.interpolationNode Compile.wideEmbedding PTOP.Satisfier.Native.node
    PTOP.Satisfier.Native.embedding PTOP.Satisfier.Native.queryPoint
  rfl

private theorem exact_field_qm31_eq :
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ AspisV8R15.ExactTowerBase.m31PrimeFact)
        _ _ AspisV8R15.ExactTowerBase.cm31Rootless)
      _ _ AspisV8R15.ExactTowerBase.qm31Rootless) =
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ FieldInstance54.m31PrimeFact)
        _ _ FieldInstance54.cm31Rootless)
      _ _ FieldInstance54.qm31Rootless) := by
  have h1 : AspisV8R15.ExactTowerBase.m31PrimeFact = FieldInstance54.m31PrimeFact := Subsingleton.elim _ _
  have h2 : AspisV8R15.ExactTowerBase.cm31Rootless = FieldInstance54.cm31Rootless := Subsingleton.elim _ _
  have h3 : AspisV8R15.ExactTowerBase.qm31Rootless = FieldInstance54.qm31Rootless := Subsingleton.elim _ _
  cases h1; cases h2; cases h3; rfl

private theorem exact_field_wide_eq {K : Type} {f1 f2 : Field K} (hf : f1 = f2) {a b : K} :
    ∀ r1 r2,
      @QuadraticAlgebra.instField K f1 a b r1 = @QuadraticAlgebra.instField K f2 a b r2 := by
  subst hf
  intro r1 r2
  have hr : r1 = r2 := Subsingleton.elim _ _
  subst hr
  rfl

private theorem arith523_congr_fields
    {f1 f2 : Field PTOP.Satisfier.F} (hf : f1 = f2)
    {e1 e2 : Field PTOP.Satisfier.E} (he : e1 = e2) :
    ∀ (g1 g2) (_ : HEq g1 g2)
      (b1 b2) (_ : HEq b1 b2)
      (l1 l2) (_ : HEq l1 l2)
      (w1 w2) (_ : HEq w1 w2)
      (t1 t2) (_ : HEq t1 t2)
      (rep : _root_.Equiv Q4 PTOP.Satisfier.F) (ext : _root_.Equiv E5 PTOP.Satisfier.E)
      (pre : Columns PTOP.Satisfier.F 10) (index : Nat) (variant : R0P.Variant)
      (dn1 dn2 : Nat → PTOP.Satisfier.E) (_ : dn1 = dn2)
      (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool),
      @arithmetic523 Compile.maskPivot PTOP.Satisfier.F PTOP.Satisfier.E f1 e1 g1 b1 l1 w1 t1
        rep ext pre index variant dn1 aw ae =
      @arithmetic523 Compile.maskPivot PTOP.Satisfier.F PTOP.Satisfier.E f2 e2 g2 b2 l2 w2 t2
        rep ext pre index variant dn2 aw ae := by
  subst hf; subst he
  intro g1 g2 hg b1 b2 hb l1 l2 hl w1 w2 hw t1 t2 ht rep ext pre index variant dn1 dn2 hdn aw ae
  cases hg; cases hb; cases hl; cases hw; cases ht; subst hdn; rfl

theorem rowOf_arith5_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (backbone21 (rowOf c g4)).arith5 =
      liftArith521 (arithmetic523 Compile.maskPivot (realTemplate Compile.unissuedPublic)
        PTOP.Satisfier.base (protocolLayout (PR c)) PTOP.Satisfier.words PTOP.Satisfier.tower
        realRep PTOP.Satisfier.ext (WR c).pre (WR c).index (WR c).variant
        PTOP.Satisfier.Native.node (compiledRow c).aw (compiledRow c).ae) := by
  change liftArith521 (rowOf c g4).arith5 = _
  apply congrArg liftArith521
  dsimp only [rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  exact arith523_congr_fields exact_field_qm31_eq
    (exact_field_wide_eq exact_field_qm31_eq _ _)
    _ _ HEq.rfl _ _ HEq.rfl _ _ HEq.rfl _ _ HEq.rfl _ _ HEq.rfl
    realRep PTOP.Satisfier.ext (WR c).pre (WR c).index (WR c).variant
    _ _ realG_node_eq_nativeNode (compiledRow c).aw (compiledRow c).ae

theorem helperPublicError_impossible (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (x : Public) (H : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (ready : Ready)
    (semStart : State) (prior : List EEvent) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (h : (eval H (semanticCode x a c0 store0 ready semStart prior
      (rowOf c g4).helper pad enc mask)).2.outcome = .stopped (.helper .publicError)) : False := by
  rw [semanticCode_eval] at h
  dsimp only at h
  unfold semanticFrom3 at h
  dsimp only at h
  rw [rowOf_helper_eq] at h
  cases hh : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (I3.preOf39 (I3.canonicalEmbedding42 base) c.compiled)
      (I3.indexOf47 c.compiled) (I3.modelVariantOf48 c.payment)
      (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value with
  | error why =>
    rw [hh] at h
    simp only [Semantic.Outcome.stopped.injEq, Semantic.Stop.helper.injEq] at h
    subst h
    exact helperAllSlots23_ne_publicError modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (I3.preOf39 (I3.canonicalEmbedding42 base) c.compiled)
      (I3.indexOf47 c.compiled) (I3.modelVariantOf48 c.payment) _ _ hh
  | ok raw =>
    rw [hh] at h; dsimp only at h
    cases hp : pad raw with
    | error _ => rw [hp] at h; simp at h
    | ok hs =>
      rw [hp] at h; dsimp only at h
      by_cases hl : hs.length ≠ 1024
      · rw [ite_eq_left hl] at h; simp at h
      · rw [ite_eq_right hl] at h
        by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · rw [ite_eq_left hsum] at h; simp at h
        · rw [ite_eq_right hsum] at h; simp at h

theorem commitmentWordsLenOk_of_clean (cc : host_commitment.Commitment)
    (h : ∀ w ∈ cc.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) :
    PTOP.R2L.S8.CommitmentWordsLenOk cc := h

theorem honestCode3_val_eq_call3 {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r := eval H (preludeProgram14m d s.publicInput)
    let tree := eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)
    let prior := r.2.trace.map EEvent.read ++
      tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
    let semRun := (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
      (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)).2 =
      call3 s.publicInput s.history (received r.1) r.2.trace.length semRun := by
  dsimp only
  unfold honestCode3
  simp only [eval_bind, record_eval]
  change (eval H (match (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome with
    | .Rejected why => _
    | .Accepted ready' => _)).2 = _
  rw [hacc]
  dsimp only
  simp only [eval_bind]
  have hst' : (eval H (preludeCode ⟨s.publicInput, (modelAttemptData s k store).variant⟩
      (modelAttemptData s k store).witness (modelAttemptData s k store).coins
      (modelAttemptData s k store).encoder (modelAttemptData s k store).available
      (modelAttemptData s k store).store)).2.store = ns := hstore
  rw [hst']
  rfl

#print axioms noFoldedEvents_of_semRun_success
#print axioms stage8_rows_invariants_of_accepted
#print axioms helperPublicError_impossible
#print axioms rowOf_arith5_eq

end PTOP.R2L.Repair
end
