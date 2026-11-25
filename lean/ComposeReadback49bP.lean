import ComposeReadback47P
/- Pass 36 pivot port of lean/ComposeReadback49b.lean (sha256 403aec2bc70c1868): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-third pass (ComposeReadback49bP).  NEW file; imports ComposeReadback47P only; no existing file edited.
(2) c2_events49 and folded_events49: (a) lookups skip every event of another tree (Foreign49); (b) lookup invariance of
    restore n o relocate m; (c) the success-branch event list of semanticCode with the C2 segment named; (d) the folded case.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback49P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv
local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)


section Lookup49

/-- An event that no lookup for tree `t` can match. -/
def Foreign49 (t : Tree) : SEvent → Prop
  | .ordinary _ => True
  | .commit t' _ _ _ _ _ => t ≠ t'
  | .buildNode _ t' _ _ _ _ _ _ _ _ _ _ => t ≠ t'
  | .treeBuilt _ t' _ _ _ => t ≠ t'

theorem leafData8_foreign49 (A B : List SEvent) (t : Tree) (i : Nat) (hA : ∀ e ∈ A, Foreign49 t e) :
    leafData8 (A ++ B) t i = leafData8 B t i := by
  have h : leafData8 A t i = none := by
    unfold leafData8
    rw [List.findSome?_eq_none_iff]
    intro e he
    have := hA e he
    cases e <;> simp_all [Foreign49]
  unfold leafData8 at h ⊢
  rw [List.findSome?_append, h]
  rfl

theorem nodeData8_foreign49 (A B : List SEvent) (t : Tree) (l i : Nat) (hA : ∀ e ∈ A, Foreign49 t e) :
    nodeData8 (A ++ B) t l i = nodeData8 B t l i := by
  cases l with
  | zero => simp only [nodeData8, leafData8_foreign49 A B t i hA]
  | succ l =>
    have h : nodeData8 A t (l+1) i = none := by
      simp only [nodeData8]
      rw [List.findSome?_eq_none_iff]
      intro e he
      have := hA e he
      cases e <;> simp_all [Foreign49]
    simp only [nodeData8] at h ⊢
    rw [List.findSome?_append, h]
    rfl

def rootOpt49 (es : List SEvent) (t : Tree) : Option State :=
  es.findSome? fun e => match e with
    | .treeBuilt _ t' _ _ r => if t = t' then some r else none
    | _ => none

theorem rootData8_eq49 (es : List SEvent) (t : Tree) : rootData8 es t = (rootOpt49 es t).getD zero := rfl

theorem rootData8_foreign49 (A B : List SEvent) (t : Tree) (hA : ∀ e ∈ A, Foreign49 t e) :
    rootData8 (A ++ B) t = rootData8 B t := by
  have h : rootOpt49 A t = none := by
    unfold rootOpt49
    rw [List.findSome?_eq_none_iff]
    intro e he
    have := hA e he
    cases e <;> simp_all [Foreign49]
  rw [rootData8_eq49, rootData8_eq49]
  unfold rootOpt49 at h ⊢
  rw [List.findSome?_append, h]
  rfl

/-- (b) lookup invariance of `restore n o relocate m`: the two relocated fields are never inspected. -/
def rr49 (n m : Nat) (e : SEvent) : SEvent := restore n (relocate m e)

theorem leafData_rr49 (es : List SEvent) (n m : Nat) (t : Tree) (i : Nat) :
    leafData8 (es.map (rr49 n m)) t i = leafData8 es t i := by
  unfold leafData8
  simp only [List.findSome?_map]
  congr 1
  funext e
  cases e <;> rfl

theorem nodeData_rr49 (es : List SEvent) (n m : Nat) (t : Tree) (l i : Nat) :
    nodeData8 (es.map (rr49 n m)) t l i = nodeData8 es t l i := by
  cases l with
  | zero => simp only [nodeData8, leafData_rr49]
  | succ l =>
    unfold nodeData8
    simp only [List.findSome?_map]
    congr 1
    funext e
    cases e <;> rfl

theorem rootData_rr49 (es : List SEvent) (n m : Nat) (t : Tree) :
    rootData8 (es.map (rr49 n m)) t = rootData8 es t := by
  unfold rootData8
  simp only [List.findSome?_map]
  congr 2
  funext e
  cases e <;> rfl

theorem rr49_tree (e : SEvent) (n m : Nat) (t : Tree) (h : Foreign49 t e) : Foreign49 t (rr49 n m e) := by
  cases e <;> exact h

/-- the events of the C1 body belong to C1 only -/
theorem body_foreign49 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) (t : Tree) (ht : t ≠ .C1) :
    ∀ e ∈ bodyEvents3 x H d h, Foreign49 t e := by
  intro e he
  simp only [bodyEvents3, PModel.closed, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (⟨a, _, rfl⟩ | ⟨a, _, b, _, rfl⟩) | rfl
  · simp [Foreign49, PModel.leafEvent, ht]
  · simp [Foreign49, PModel.nodeEvent, ht]
  · simp [Foreign49, ht]

theorem c2tree_foreign49 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) (t : Tree) (ht : t ≠ .C2)
    (n m : Nat) : ∀ e ∈ (Semantic.tree x H d h).map (rr49 n m), Foreign49 t e := by
  intro e he
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
  rw [Semantic.tree_exact] at he1
  simp only [Semantic.treeClosed, PModel.closed, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he1
  rcases he1 with ⟨e0, (⟨a, _, rfl⟩ | ⟨a, _, b, _, rfl⟩), rfl⟩ | rfl
  · simp [Foreign49, rr49, relocate, restore, Semantic.c2Event, PModel.leafEvent, ht]
  · simp [Foreign49, rr49, relocate, restore, Semantic.c2Event, PModel.nodeEvent, ht]
  · simp [Foreign49, rr49, relocate, restore, Semantic.c2Event, ht]

end Lookup49

#print axioms leafData8_foreign49
#print axioms nodeData8_foreign49
#print axioms rootData8_foreign49
#print axioms leafData_rr49
#print axioms nodeData_rr49
#print axioms rootData_rr49
#print axioms body_foreign49
#print axioms c2tree_foreign49


section Semantic49

def Ord49 (e : EEvent) : Prop := ∃ q, e = EEvent.structured (SEvent.ordinary q)

theorem step_ord49 (x : AspisRR.Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    ∀ e ∈ (Semantic.step x H s row tag p).events, Ord49 e := by
  intro e he
  simp only [Semantic.step, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem rows_ord49 (x : AspisRR.Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (n row : Nat) (s : State) :
    ∀ e ∈ (Semantic.rows x H p row n s).events, Ord49 e := by
  induction n generalizing row s with
  | zero => intro e he; simp [Semantic.rows] at he
  | succ n ih =>
    intro e he
    simp only [Semantic.rows, List.mem_append] at he
    rcases he with he | he
    · exact step_ord49 _ _ _ _ _ _ e he
    · exact ih _ _ e he

/-- (c) the success-branch event list of semanticCode, with the C2 segment named. -/
theorem semantic_events_success49 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsucc : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome =
      .success sem) :
    ∃ (hs : List Semantic.Q) (Zb Zr : List EEvent) (m : Nat), hs = sem.helper ∧ (∀ e ∈ Zb, Ord49 e) ∧ (∀ e ∈ Zr, Ord49 e) ∧
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.events =
        prior ++ Zb ++ (Semantic.tree x H (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18).map
          (fun e => EEvent.structured (relocate m e)) ++ Zr := by
  have hs2 : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2 =
      semanticFrom3 x H attempt coins store r state prior helper pad enc mask := by
    simp only [semanticCode_eval]
  rw [hs2] at hsucc ⊢
  revert hsucc
  unfold semanticFrom3
  dsimp only
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i hs hpad
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · intro h
          refine ⟨hs, (Semantic.step x H state 0 0 []).events ++
            (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).events,
            (Semantic.rows x H (Semantic.payloads
              (Semantic.root x H (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)
              (mask (restrictReady r) hs)) 2 13
              (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).state).events,
            (prior ++ ((Semantic.step x H state 0 0 []).events ++
              (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).events)).length, ?_, ?_, ?_, ?_⟩
          · injection h with h'
            subst h'
            rfl
          · intro e he
            simp only [List.mem_append] at he
            rcases he with he | he
            · exact step_ord49 _ _ _ _ _ _ e he
            · exact step_ord49 _ _ _ _ _ _ e he
          · exact rows_ord49 _ _ _ _ _ _
          · simp only [List.append_assoc]

end Semantic49

#print axioms step_ord49
#print axioms rows_ord49
#print axioms semantic_events_success49


section Honest49

theorem prior_filter49 (rs : List ExtraFrame) (L : List SEvent) (n : Nat) :
    (rs.map EEvent.read ++ L.map (fun e => EEvent.structured (relocate n e))).filterMap
      (fun e => match e with | .read _ => none | .structured s => some (restore n s)) = L := by
  rw [List.filterMap_append]
  have h0 : ∀ {α : Type} (l : List α), l.filterMap (fun _ => (none : Option SEvent)) = [] := by
    intro α l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filterMap_cons, ih]
  have h1 : ∀ (l : List SEvent), l.filterMap (fun x => some x) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filterMap_cons, ih]
  simp only [List.filterMap_map, Function.comp_def, restore_relocate]
  rw [h0, h1, List.nil_append]

theorem prior_filter49s (rs : List ExtraFrame) (L : List SEvent) (n : Nat) :
    (rs.map EEvent.read).filterMap
      (fun e => match e with | .read _ => none | .structured s => some (restore n s)) ++
    (L.map (fun e => EEvent.structured (relocate n e))).filterMap
      (fun e => match e with | .read _ => none | .structured s => some (restore n s)) = L := by
  rw [← List.filterMap_append]
  exact prior_filter49 rs L n

theorem c2seg_filter49 (L : List SEvent) (n m : Nat) :
    (L.map (fun e => EEvent.structured (relocate m e))).filterMap
      (fun e => match e with | .read _ => none | .structured s => some (restore n s)) = L.map (rr49 n m) := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.filterMap_cons, ih]; rfl

theorem ord_filter49 (Z : List EEvent) (hZ : ∀ e ∈ Z, Ord49 e) (n : Nat) :
    ∀ e ∈ Z.filterMap (fun e => match e with | .read _ => none | .structured s => some (restore n s)),
      ∃ q, e = SEvent.ordinary q := by
  intro e he
  rw [List.mem_filterMap] at he
  obtain ⟨e0, h0, h1⟩ := he
  obtain ⟨q, rfl⟩ := hZ e0 h0
  simp only [Option.some.injEq] at h1
  exact ⟨q, h1.symm⟩

theorem foreign_ord49 (A : List SEvent) (hA : ∀ e ∈ A, ∃ q, e = SEvent.ordinary q) (t : Tree) :
    ∀ e ∈ A, Foreign49 t e := by
  intro e he
  obtain ⟨q, rfl⟩ := hA e he
  trivial

set_option maxRecDepth 32768 in
theorem honest3_events49 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (ready : Ready)
    (accepted : (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted ready)
    (sem : Semantic.Success)
    (hsucc : (eval H (semanticCode x (nonceId d.coins.1) d.coins
      (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.store ready
      (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
      ((eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
        (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map (fun e => .structured (relocate
          (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
      helper (Semantic.applyPadding padding) enc mask)).2.outcome = .success sem) :
    ∃ (hs : List Semantic.Q) (A B : List SEvent) (n m : Nat), hs = sem.helper ∧
      (∀ e ∈ A, ∃ q, e = SEvent.ordinary q) ∧ (∀ e ∈ B, ∃ q, e = SEvent.ordinary q) ∧
      ((eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).2).privateRun.events =
        (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events ++ A ++
          (Semantic.tree x H (Semantic.c2Input (nonceId d.coins.1) ready hs
              (fun _ => enc (restrictReady ready))) 18).map (rr49 n m) ++ B := by
  obtain ⟨hs, Zb, Zr, m, hhs, hZb, hZr, hev⟩ := semantic_events_success49 _ _ _ _ _ _ _ _ _ _ _ _ _ hsucc
  refine ⟨hs, _, _, (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length,
    m, hhs, ord_filter49 Zb hZb ((eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length), ord_filter49 Zr hZr ((eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length), ?_⟩
  simp only [honestCode3, eval_bind, record_eval, accepted]
  simp only [eval, call3, toCall, projected]
  rw [hev]
  simp only [List.filterMap_append]
  generalize (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events = L
  generalize (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace = rs
  erw [prior_filter49s]
  generalize Semantic.tree x H (Semantic.c2Input (nonceId d.coins.1) ready hs
    (fun _ => enc (restrictReady ready))) 18 = T
  erw [c2seg_filter49]
  rfl

end Honest49

#print axioms prior_filter49
#print axioms ord_filter49
#print axioms honest3_events49


section RootOpt49

theorem rootOpt_rr49 (es : List SEvent) (n m : Nat) (t : Tree) :
    rootOpt49 (es.map (rr49 n m)) t = rootOpt49 es t := by
  unfold rootOpt49
  simp only [List.findSome?_map]
  congr 1
  funext e
  cases e <;> rfl

theorem root_opt_c2_49 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    rootOpt49 (Semantic.tree x H d h) .C2 = some (Semantic.root x H d h) := by
  rw [Semantic.tree_exact]
  unfold Semantic.treeClosed rootOpt49
  rw [List.findSome?_append]
  have hn : (((PModel.closed x (Semantic.c2Hash H) d h (Semantic.root x H d h) h).map Semantic.c2Event).findSome?
      (fun e => match e with
        | .treeBuilt _ t' _ _ r => if Tree.C2 = t' then some r else none
        | _ => none)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro e he
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
    simp only [PModel.closed, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he1
    rcases he1 with ⟨a, _, rfl⟩ | ⟨a, _, b, _, rfl⟩
    · simp [Semantic.c2Event, PModel.leafEvent]
    · simp [Semantic.c2Event, PModel.nodeEvent]
  rw [hn]
  simp

end RootOpt49

section C2Events49

theorem c2_events49 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    let es := (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    let d2 := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))
    rootData8 es .C2 = Semantic.root s.publicInput H d2 18 ∧
    (∀ i, i < 2^18 → leafData8 es .C2 i =
      some ⟨0xf1, d2.payload i, d2.salt i, PModel.leafWord s.publicInput (Semantic.c2Hash H) d2 i⟩) ∧
    (∀ l i, l < 18 → i < PModel.width 18 (l+1) →
      nodeData8 es .C2 (l+1) i = some (PModel.foldRow s.publicInput (Semantic.c2Hash H) d2 (l+1) i)) := by
  intro es d2
  have hp := prior_call47 H (backbone21 s).arith4 (backbone21 s).arith5 (attemptData7 (backbone21 s).data k st)
    s.publicInput s.history s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
  have hb : (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall =
      (eval H (honestCode3 (fun _ : Unit => attemptData7 (backbone21 s).data k st) () s.publicInput s.history s.helper
        (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 := hp
  have accepted : (eval H (preludeCode ⟨s.publicInput,(attemptData7 (backbone21 s).data k st).variant⟩
      (attemptData7 (backbone21 s).data k st).witness (attemptData7 (backbone21 s).data k st).coins
      (attemptData7 (backbone21 s).data k st).encoder (attemptData7 (backbone21 s).data k st).available
      (attemptData7 (backbone21 s).data k st).store)).2.outcome = .Accepted q.ready := q.accepted
  obtain ⟨hs, A, B, n, m, hhs, hA, hB, hev⟩ := honest3_events49 H (attemptData7 (backbone21 s).data k st)
    s.publicInput s.history s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.ready accepted q.sem q.semantic
  have hd2 : d2 = Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
      (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready)) := by
    rw [hhs]
  have hes : es = ((eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2.events ++ A) ++
      ((Semantic.tree s.publicInput H d2 18).map (rr49 n m) ++ (B ++ q.op.tree)) := by
    change (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree = _
    rw [hb, hev, hd2]
    simp only [List.append_assoc]
  have hfor : ∀ e ∈ (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2.events ++ A,
      Foreign49 .C2 e := by
    intro e he
    rw [tree_events47] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | he
    · exact body_foreign49 _ _ _ _ _ (by decide) e he
    · subst he; trivial
    · exact foreign_ord49 A hA _ e he
  refine ⟨?_, ?_, ?_⟩
  · have ho : rootOpt49 ((Semantic.tree s.publicInput H d2 18).map (rr49 n m)) .C2 =
        some (Semantic.root s.publicInput H d2 18) := by
      rw [rootOpt_rr49]
      exact root_opt_c2_49 _ _ _ _
    rw [hes, rootData8_foreign49 _ _ _ hfor, rootData8_eq49]
    unfold rootOpt49 at ho ⊢
    rw [List.findSome?_append, ho]
    rfl
  · intro i hi
    rw [hes, leafData8_foreign49 _ _ _ _ hfor]
    refine leafData8_append_some47 _ _ _ _ _ ?_
    rw [leafData_rr49]
    exact c2_retained_leaf11 _ _ _ _ _ (by simpa [PModel.width] using hi)
  · intro l i hl hi
    rw [hes, nodeData8_foreign49 _ _ _ _ _ hfor]
    refine nodeData8_append_some47 _ _ _ _ _ _ ?_
    rw [nodeData_rr49]
    exact c2_retained_node11 _ _ _ _ _ _ hl hi

end C2Events49

#print axioms c2_events49


section Folded49

theorem opening_block49 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State)
      (before after : List (Bytes × State)),
      before.length = 10 + 2*2^18 ∧
      (sourceOpening36s H s k st).1 = before ++ (eval H (foldedTreeCode6 s.publicInput d 18)).1 ++ after ∧
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) ∧
      (∀ j, j < 2*2^18 → before[10+j]? = (eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).1[j]?) ∧
      q.op.tree = foldedEvents6 s.publicInput H d 18 := by
  obtain ⟨m, ctx, seed, st', hm, hop⟩ := body_opening26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.op q.opening
  have hre : (sourceOpening36s H s k st).1 =
      (eval H (openingCode (backbone21 s).arith5 m s.publicInput (attemptData7 (backbone21 s).data k st).variant
        st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed)).1 := by
    unfold sourceOpening36s
    have hm' : openingMaterial6 (attemptData7 (backbone21 s).data k st) s.publicInput (sourcePrefix435 H s k st).1
        s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
        (backbone21 s).encodeC2 (backbone21 s).maskSum (sourcePrefix435 H s k st).2 =
        some (m, ctx, seed, st') := hm
    simp only [afterPrefix6, hm', eval_bind, eval, List.append_nil]
  have ev := openingCode_eval (backbone21 s).arith5 m s.publicInput H
    (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed
  have hq : q.op = closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed :=
    hop.trans (congrArg Prod.snd ev)
  have hcut : (closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed).cut = .success := by
    rw [← hq]; exact q.op_cut
  obtain ⟨d, word, htree, hpay, hsalt, hstart, hfirst, hsl, hsr⟩ := closed_opening_input47 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed hcut
  generalize hO : closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
    st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed = op at htree hstart hfirst hsl hsr ev hq hcut
  have hf : ∀ bs : List Block5, (bs.flatMap Block5.reads).length = 3*bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.flatMap_cons,List.length_append,blockReads5_length,List.length_cons]; omega
  have hlen : (op.start ++ op.first.flatMap Block5.reads ++ op.saltReads).length = 10 + 2*2^18 := by
    simp only [List.length_append, hf, hstart, hfirst, hsl]
  refine ⟨d, word, ctx, seed, op.start ++ op.first.flatMap Block5.reads ++ op.saltReads,
    (op.second.map Block5.reads).getD [] ++ (op.queries.map QueryReceipt5.reads).getD [] ++
      (op.rho.map Block5.reads).getD [], hlen, ?_, hpay, hsalt, ?_, ?_⟩
  · have ft : (eval H (foldedTreeCode6 s.publicInput d 18)).1 =
        sreads s.publicInput (foldedEvents6 s.publicInput H d 18) := by
      rw [foldedTreeCode6_eval]
    have hrd : op.reads s.publicInput = (op.start ++ op.first.flatMap Block5.reads ++ op.saltReads) ++
        sreads s.publicInput op.tree ++ ((op.second.map Block5.reads).getD [] ++
          (op.queries.map QueryReceipt5.reads).getD [] ++ (op.rho.map Block5.reads).getD []) := by
      unfold OpeningResult6.reads
      simp only [List.append_assoc]
    have h1 := congrArg Prod.fst ev
    dsimp only at h1
    rw [hre, h1, hrd, htree, ft]
  · intro j hj
    rw [List.getElem?_append_right (by rw [List.length_append, hf, hstart, hfirst]; omega)]
    have e : 10 + j - (op.start ++ op.first.flatMap Block5.reads).length = j := by
      rw [List.length_append, hf, hstart, hfirst]; omega
    rw [e, hsr]
    simp only [saltsCode_eval]
    rfl
  · rw [hq]; exact htree


#print axioms opening_block49

theorem folded_value_at49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State)
    (before after : List (Bytes × State))
    (hlen : before.length = 10 + 2*2^18)
    (hreads : (sourceOpening36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1 = before ++ (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (foldedTreeCode6 s.publicInput d 18)).1 ++ after)
    (hpay : ∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1)
    (hsalt : ∀ i, i < 2^18 → d.salt i = answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) ctx seed 0x72 i))
    (hbefore : ∀ j, j < 2*2^18 → before[10+j]? = (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (saltsCode ctx seed 0x72 (List.range (2^18)))).1[j]?)
    (m : Nat) (hm : m < PModel.offset 18 19) :
    ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ m = PModel.offset 18 l + idx ∧
      PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
        d l idx = ρ (k, .opening, 10+2*2^18+m) := by
  obtain ⟨l, lb, idx, ib, same, slot0⟩ := native_tree_ordinal36s s.publicInput
    (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded 18 m hm
  refine ⟨l, lb, idx, ib, same, ?_⟩
  have slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st
      .opening)[10+2*2^18+m]? = some (nativeTreeAddress36s s.publicInput
        (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded l idx,
      PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
        d l idx) := by
    change (sourceOpening36s _ s k st).1[10+2*2^18+m]? = _
    rw [hreads, List.getElem?_append_left (by
      rw [List.length_append]
      have cnt := native_tree_count36s s.publicInput (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        d .folded 18
      change _ < before.length + (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length
      rw [hlen]
      have : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (foldedTreeCode6 s.publicInput d 18)).1.length
          = PModel.offset 18 (18+1) := cnt
      have e19 : PModel.offset 18 (18+1) = PModel.offset 18 19 := rfl
      omega), List.getElem?_append_right (by omega)]
    have e : 10 + 2*2^18 + m - before.length = m := by omega
    rw [e]
    exact slot0
  have hs' : site33 .opening (10+2*2^18+m) = treeSite33 2 m := opening_tree_site36s m hm
  have h1 : site33 .opening (10+2*2^18+m) ≠ .statement := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have h2 : site33 .opening (10+2*2^18+m) ≠ .precommit := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .opening (10+2*2^18+m) →
      e0.ra.1.2 = (.opening, 10+2*2^18+m) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_open_tree_inj47 _ _ m hm h
    exact Prod.ext c1 c2
  cases l with
  | zero =>
    have hw : (d.payload idx).length + 34 = length35 s.publicInput.pubBytes.length .folded := by
      rw [hpay]
      change (foldedPayload5 (backbone21 s).arith5 word idx).1.length + 34 = 162
      rw [foldedPayload5_width]
    have sh := leaf_shape35 s.publicInput.pubBytes.length .folded (d.payload idx) (d.salt idx)
      (Or.inr (Or.inr rfl)) hw
    have e : (if Kind35.folded = Kind35.c1 then (0x71 : Fin 256) else if Kind35.folded = Kind35.c2 then 0xf1 else 0x72) = 0x72 := by
      decide
    rw [e] at sh
    exact tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .folded sh (by decide) h1 h2 uniq
  | succ l' =>
    exact tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .parent
      (parent_shape35 _ _ _) (by decide) h1 h2 uniq


#print axioms folded_value_at49

theorem folded_salt_at49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State)
    (before after : List (Bytes × State))
    (hlen : before.length = 10 + 2*2^18)
    (hreads : (sourceOpening36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1 = before ++ (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (foldedTreeCode6 s.publicInput d 18)).1 ++ after)
    (hpay : ∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1)
    (hsalt : ∀ i, i < 2^18 → d.salt i = answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) ctx seed 0x72 i))
    (hbefore : ∀ j, j < 2*2^18 → before[10+j]? = (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (saltsCode ctx seed 0x72 (List.range (2^18)))).1[j]?)
    (i : Nat) (hi : i < 2^18) :
    d.salt i = ρ (k, .opening, 10+(2*i+1)) := by
  rw [hsalt i hi]
  have hj : 2*i+1 < 2*2^18 := by omega
  have slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st
      .opening)[10+(2*i+1)]? = some ((saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        ctx seed 0x72 i).address, answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) ctx seed 0x72 i)) := by
    change (sourceOpening36s _ s k st).1[10+(2*i+1)]? = _
    rw [hreads, List.getElem?_append_left (by
      rw [List.length_append]; omega), List.getElem?_append_left (by omega), hbefore _ hj,
      salts_native_slot36s _ _ _ _ _ hj]
    have e1 : ¬ (2*i+1) % 2 = 0 := by omega
    have e2 : (2*i+1)/2 = i := by omega
    rw [if_neg e1, e2]
  have hs' : site33 .opening (10+(2*i+1)) = Site33.salt 2 i := salt_site47 i hi
  have h1 : site33 .opening (10+(2*i+1)) ≠ .statement := by rw [hs']; simp
  have h2 : site33 .opening (10+(2*i+1)) ≠ .precommit := by rw [hs']; simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .opening (10+(2*i+1)) →
      e0.ra.1.2 = (.opening, 10+(2*i+1)) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_open_salt_inj47 _ _ (2*i+1) hj (by omega) h
    exact Prod.ext c1 c2
  have sh : Shape35 s.publicInput.pubBytes.length .salt (saltFrame (sourceHash35 s store (cut38 store)
      (replay38 s store G.g) sigma) ctx seed 0x72 i).address :=
    extra_shape35 s.publicInput G.guard (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      ctx seed 0x72 i) trivial
  exact (tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .salt sh (by decide) h1 h2 uniq)


#print axioms folded_salt_at49

theorem folded_events49 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub)
    (d : PModel.Input) (hd : q.op.tree = foldedEvents6 s.publicInput H d 18) :
    let es := (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    rootData8 es .folded = foldedRoot6 s.publicInput H d 18 ∧
    (∀ i, i < 2^18 → leafData8 es .folded i =
      some ⟨0x72, d.payload i, d.salt i, PModel.leafWord s.publicInput (foldedHash6 H) d i⟩) ∧
    (∀ l i, l < 18 → i < PModel.width 18 (l+1) →
      nodeData8 es .folded (l+1) i = some (PModel.foldRow s.publicInput (foldedHash6 H) d (l+1) i)) := by
  intro es
  have hp := prior_call47 H (backbone21 s).arith4 (backbone21 s).arith5 (attemptData7 (backbone21 s).data k st)
    s.publicInput s.history s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
  have hb : (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall =
      (eval H (honestCode3 (fun _ : Unit => attemptData7 (backbone21 s).data k st) () s.publicInput s.history s.helper
        (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 := hp
  have accepted : (eval H (preludeCode ⟨s.publicInput,(attemptData7 (backbone21 s).data k st).variant⟩
      (attemptData7 (backbone21 s).data k st).witness (attemptData7 (backbone21 s).data k st).coins
      (attemptData7 (backbone21 s).data k st).encoder (attemptData7 (backbone21 s).data k st).available
      (attemptData7 (backbone21 s).data k st).store)).2.outcome = .Accepted q.ready := q.accepted
  obtain ⟨hs, A, B, n, m, hhs, hA, hB, hev⟩ := honest3_events49 H (attemptData7 (backbone21 s).data k st)
    s.publicInput s.history s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.ready accepted q.sem q.semantic
  have hes : es = (((eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2.events ++ A) ++
      (Semantic.tree s.publicInput H (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18).map (rr49 n m) ++ B) ++
      foldedEvents6 s.publicInput H d 18 := by
    change (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree = _
    rw [hb, hev, hd]
  have hfor : ∀ e ∈ ((eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2.events ++ A) ++
      (Semantic.tree s.publicInput H (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18).map (rr49 n m) ++ B,
      Foreign49 .folded e := by
    intro e he
    rw [tree_events47] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (((he | he) | he) | he) | he
    · exact body_foreign49 _ _ _ _ _ (by decide) e he
    · subst he; trivial
    · exact foreign_ord49 A hA _ e he
    · exact c2tree_foreign49 _ _ _ _ _ (by decide) n m e he
    · exact foreign_ord49 B hB _ e he
  refine ⟨?_, ?_, ?_⟩
  · rw [hes, rootData8_foreign49 _ _ _ hfor]
    exact folded_retained_root11 _ _ _ _
  · intro i hi
    rw [hes, leafData8_foreign49 _ _ _ _ hfor]
    exact folded_retained_leaf11 _ _ _ _ _ (by simpa [PModel.width] using hi)
  · intro l i hl hi
    rw [hes, nodeData8_foreign49 _ _ _ _ _ hfor]
    exact folded_retained_node11 _ _ _ _ _ _ hl hi

#print axioms folded_events49

end Folded49

end PTOP.ComposeReadback49P
end
