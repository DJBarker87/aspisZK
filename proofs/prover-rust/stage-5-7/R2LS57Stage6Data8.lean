import R2LS57TreeValues

/-!
# Stage 6 C1/C2 Tree Readback (`leafData8` / `nodeData8` / `rootData8`) (`R2LS57Stage6Data8`)

Symbolic-height readback of `leafData8`, `nodeData8`, and `rootData8` on
`jcall.privateRun.events` for both `.C1` and `.C2` (instantiated at `height = 18`
without ever reducing `treeCode` or `Semantic.tree` at concrete `18`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace PTOP.R2L.S57

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.Stages

/-! ## 4. Symbolic-Height `leafData8` / `nodeData8` / `rootData8` on `jcall.privateRun.events` -/

private theorem findSome?_append_some {α β : Type} (l1 l2 : List α) (f : α → Option β) (y : β)
    (h1 : l1.findSome? f = some y) : (l1 ++ l2).findSome? f = some y := by
  induction l1 with
  | nil => simp at h1
  | cons a t ih =>
    simp only [List.findSome?_cons] at h1
    simp only [List.cons_append, List.findSome?_cons]
    cases hfa : f a with
    | none => rw [hfa] at h1; exact ih h1
    | some b => rw [hfa] at h1; exact h1

private theorem findSome?_append_none {α β : Type} (l1 l2 : List α) (f : α → Option β)
    (h1 : ∀ a ∈ l1, f a = none) : (l1 ++ l2).findSome? f = l2.findSome? f := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.findSome?_cons, h1 a List.mem_cons_self]
    exact ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))

private theorem findSome?_map_range_unique {α β : Type} (n : Nat) (g : Nat → α) (f : α → Option β)
    (k : Nat) (hk : k < n) (y : β)
    (hit : f (g k) = some y)
    (miss : ∀ j, j < n → j ≠ k → f (g j) = none) :
    ((List.range n).map g).findSome? f = some y := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    by_cases hkm : k < m
    · exact findSome?_append_some _ _ f y
        (ih hkm (fun j hj hne => miss j (by omega) hne))
    · have hkeq : k = m := by omega
      rw [findSome?_append_none _ _ f]
      · rw [← hkeq]; simp [hit]
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have hjm : j < m := List.mem_range.mp hj
        exact miss j (by omega) (by omega)

private theorem findSome?_flatMap_range_unique {α β : Type} (n : Nat)
    (g : Nat → List α) (f : α → Option β) (k : Nat) (hk : k < n) (y : β)
    (hit : (g k).findSome? f = some y)
    (miss : ∀ j, j < n → j ≠ k → ∀ a ∈ g j, f a = none) :
    ((List.range n).flatMap g).findSome? f = some y := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hkm : k < m
    · exact findSome?_append_some _ _ f y
        (ih hkm (fun j hj hne => miss j (by omega) hne))
    · have hkeq : k = m := by omega
      rw [findSome?_append_none _ _ f]
      · rw [← hkeq]; exact hit
      · intro a ha
        obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp ha
        have hjm : j < m := List.mem_range.mp hj
        exact miss j (by omega) (by omega) a haj

private theorem filterMap_proj_read (n_pre : Nat) (pre : List ExtraFrame) :
    (pre.map EEvent.read).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore n_pre s)) = [] := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem filterMap_proj_relocate_same (n_pre : Nat) (es : List SEvent) :
    (es.map fun e => EEvent.structured (relocate n_pre e)).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore n_pre s)) = es := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [restore_relocate, ih]

private theorem filterMap_proj_relocate_gen (n_pre k : Nat) (es : List SEvent) :
    (es.map fun e => EEvent.structured (relocate k e)).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore n_pre s)) =
    es.map (fun e => restore n_pre (relocate k e)) := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem c2Hash_node_eq (x : Public) (H : Hash) (a b : State) :
    Semantic.c2Hash H (frameAddress x (.node a b)) = H (frameAddress x (.node a b)) := rfl

/-- `PModel.foldRow` under `H` agrees with `iterNodeRow x H (PModel.leafWord x H d)`. -/
theorem foldRow_eq_iterNodeRow_c1 (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ lv i, PModel.foldRow x H d lv i = iterNodeRow x H (PModel.leafWord x H d) lv i := by
  intro lv
  induction lv with
  | zero => intro i; rfl
  | succ lv ih =>
    intro i
    simp only [PModel.foldRow, PModel.parentRow, iterNodeRow, ih]

/-- `PModel.foldRow` under `Semantic.c2Hash H` agrees with `iterNodeRow x H (PModel.leafWord x (c2Hash H) d)`. -/
theorem foldRow_eq_iterNodeRow_c2 (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ lv i, PModel.foldRow x (Semantic.c2Hash H) d lv i =
      iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d) lv i := by
  intro lv
  induction lv with
  | zero => intro i; rfl
  | succ lv ih =>
    intro i
    simp only [PModel.foldRow, PModel.parentRow, iterNodeRow, ih, c2Hash_node_eq]

private theorem findSome?_map_congr {α β : Type} (l : List α) (g : α → α) (f : α → Option β)
    (h : ∀ a, f (g a) = f a) : (l.map g).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.findSome?_cons, h a, ih]

private theorem leafData8_filterMap_relocate (n_pre k : Nat) (es : List SEvent)
    (t : PVSim.Round23.Provenance.Tree) (u : Nat) :
    leafData8 (es.map fun e => restore n_pre (relocate k e)) t u = leafData8 es t u := by
  unfold leafData8
  exact findSome?_map_congr es _ _ (fun e => by cases e <;> rfl)

private theorem nodeData8_filterMap_relocate (n_pre k : Nat) (es : List SEvent)
    (t : PVSim.Round23.Provenance.Tree) (lv u : Nat) :
    nodeData8 (es.map fun e => restore n_pre (relocate k e)) t lv u = nodeData8 es t lv u := by
  cases lv with
  | zero =>
    unfold nodeData8
    rw [leafData8_filterMap_relocate]
  | succ l =>
    unfold nodeData8
    exact findSome?_map_congr es _ _ (fun e => by cases e <;> rfl)

private theorem rootData8_findSome?_relocate (n_pre k : Nat) (es : List SEvent)
    (t : PVSim.Round23.Provenance.Tree) :
    (es.map fun e => restore n_pre (relocate k e)).findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if t = t' then some r else none | _ => none) =
    es.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if t = t' then some r else none | _ => none) :=
  findSome?_map_congr es _ _ (fun e => by cases e <;> rfl)

private theorem tree1_events_no_c2 (x : Public) (H : Hash) (d1 : PModel.Input) (h : Nat) :
    ∀ e ∈ (eval H (treeCode x d1 h)).2.events,
      (match e with | .commit t' _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .buildNode _ t' _ _ _ _ _ _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .treeBuilt _ t' _ _ _ => t' ≠ .C2 | _ => True) := by
  intro e he
  rw [treeCode_eval, PModel.events_exact] at he
  rcases List.mem_append.mp he with hcl | htail
  · unfold PModel.closed at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlf
      simp [PModel.leafEvent]
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'
      simp [PModel.nodeEvent]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> simp

private theorem leafData8_tree1_c1 (x : Public) (H : Hash) (d1 : PModel.Input) (h u : Nat)
    (hu : u < 2 ^ h) :
    leafData8 (eval H (treeCode x d1 h)).2.events .C1 u =
      some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u)) := by
  rw [treeCode_eval, PModel.events_exact]
  unfold leafData8 PModel.closed
  rw [List.append_assoc]
  apply findSome?_append_some
  apply findSome?_map_range_unique (PModel.width h 0) _ _ u (by simpa [PModel.width] using hu)
  · simp [PModel.leafEvent, PModel.leaf]
  · intro j _ hne
    simp [PModel.leafEvent, PModel.leaf, Ne.symm hne]

private theorem nodeData8_tree1_c1 (x : Public) (H : Hash) (d1 : PModel.Input) (h lv i : Nat)
    (hlv : lv ≤ h) (hi : i < 2 ^ (h - lv)) :
    nodeData8 (eval H (treeCode x d1 h)).2.events .C1 lv i =
      some (PModel.foldRow x H d1 lv i) := by
  cases lv with
  | zero =>
    unfold nodeData8
    rw [leafData8_tree1_c1 x H d1 h i (by simpa using hi)]
    rfl
  | succ l =>
    rw [treeCode_eval, PModel.events_exact]
    unfold nodeData8 PModel.closed
    simp only [List.append_assoc]
    rw [findSome?_append_none]
    · apply findSome?_append_some
      apply findSome?_flatMap_range_unique h _ _ l (by omega)
      · apply findSome?_map_range_unique (PModel.width h (l + 1)) _ _ i
          (by simpa [PModel.width] using hi)
        · simp [PModel.nodeEvent, PModel.foldRow]
        · intro j _ hne
          simp [PModel.nodeEvent, Ne.symm hne]
      · intro j _ hne a ha
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
        simp [PModel.nodeEvent, Ne.symm hne]
    · intro a ha
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
      simp [PModel.leafEvent]

private theorem rootData8_findSome?_tree1_c1 (x : Public) (H : Hash) (d1 : PModel.Input) (h : Nat) :
    (eval H (treeCode x d1 h)).2.events.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C1 = t' then some r else none | _ => none) =
    some (PModel.foldRow x H d1 h 0) := by
  rw [treeCode_eval, PModel.events_exact]
  rw [findSome?_append_none]
  · simp
  · intro a ha
    unfold PModel.closed at ha
    rcases List.mem_append.mp ha with hlf | hnd
    · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hlf
      simp [PModel.leafEvent]
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hnd'
      simp [PModel.nodeEvent]

private theorem leafData8_tree2_c2 (x : Public) (H : Hash) (d2 : PModel.Input) (h u : Nat)
    (hu : u < 2 ^ h) :
    leafData8 (Semantic.tree x H d2 h) .C2 u =
      some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u)) := by
  rw [Semantic.tree_exact]
  unfold leafData8 Semantic.treeClosed PModel.closed
  rw [List.map_append, List.map_map, List.append_assoc]
  apply findSome?_append_some
  apply findSome?_map_range_unique (PModel.width h 0) _ _ u (by simpa [PModel.width] using hu)
  · simp [Function.comp, Semantic.c2Event, Semantic.c2Leaf, PModel.leafEvent, PModel.leaf]
  · intro j _ hne
    simp [Function.comp, Semantic.c2Event, Semantic.c2Leaf, PModel.leafEvent, PModel.leaf, Ne.symm hne]

private theorem nodeData8_tree2_c2 (x : Public) (H : Hash) (d2 : PModel.Input) (h lv i : Nat)
    (hlv : lv ≤ h) (hi : i < 2 ^ (h - lv)) :
    nodeData8 (Semantic.tree x H d2 h) .C2 lv i =
      some (PModel.foldRow x (Semantic.c2Hash H) d2 lv i) := by
  cases lv with
  | zero =>
    unfold nodeData8
    rw [leafData8_tree2_c2 x H d2 h i (by simpa using hi)]
    rfl
  | succ l =>
    rw [Semantic.tree_exact]
    unfold nodeData8 Semantic.treeClosed PModel.closed
    rw [List.map_append]
    simp only [List.append_assoc]
    rw [findSome?_append_none]
    · apply findSome?_append_some
      rw [List.map_flatMap]
      apply findSome?_flatMap_range_unique h _ _ l (by omega)
      · rw [List.map_map]
        apply findSome?_map_range_unique (PModel.width h (l + 1)) _ _ i
          (by simpa [PModel.width] using hi)
        · simp [Function.comp, Semantic.c2Event, PModel.nodeEvent, PModel.foldRow]
        · intro j _ hne
          simp [Function.comp, Semantic.c2Event, PModel.nodeEvent, Ne.symm hne]
      · intro j _ hne a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
        simp [Semantic.c2Event, PModel.nodeEvent, Ne.symm hne]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
      simp [Semantic.c2Event, PModel.leafEvent]

private theorem rootData8_findSome?_tree2_c2 (x : Public) (H : Hash) (d2 : PModel.Input) (h : Nat) :
    (Semantic.tree x H d2 h).findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C2 = t' then some r else none | _ => none) =
    some (Semantic.root x H d2 h) := by
  rw [Semantic.tree_exact]
  unfold Semantic.treeClosed
  rw [findSome?_append_none]
  · simp
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    unfold PModel.closed at hb
    rcases List.mem_append.mp hb with hlf | hnd
    · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hlf
      simp [Semantic.c2Event, PModel.leafEvent]
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hnd'
      simp [Semantic.c2Event, PModel.nodeEvent]

private theorem step_events_proj_ordinary (x : Public) (H : Hash) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) (n_pre : Nat) :
    ∀ e ∈ (Semantic.step x H s row tag p).events.filterMap (fun ev => match ev with
        | .read _ => none | .structured s => some (restore n_pre s)),
      ∃ f v b1 b2 pr, e = .ordinary (.query f v b1 b2 pr) := by
  intro e he
  rw [Semantic.step_frames] at he
  simp only [Semantic.query, List.filterMap_cons, List.filterMap_nil, restore,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩

/-- Abstract decomposition readback over free `List SEvent` variables so neither `treeCode` nor
`Semantic.tree` is ever reduced at concrete height `18`. -/
private theorem events_data8_of_decomp
    (es1 esMid es2 esTail : List SEvent) (n_pre k : Nat)
    (x : Public) (H : Hash) (d1 d2 : PModel.Input) (h1 h2 : Nat)
    (hleaf1 : ∀ u, u < 2 ^ h1 →
      leafData8 es1 .C1 u = some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u)))
    (hnode1 : ∀ lv, lv ≤ h1 → ∀ i, i < 2 ^ (h1 - lv) →
      nodeData8 es1 .C1 lv i = some (PModel.foldRow x H d1 lv i))
    (hroot1 : es1.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C1 = t' then some r else none | _ => none) =
      some (PModel.foldRow x H d1 h1 0))
    (hno_c2_1 : ∀ e ∈ es1,
      (match e with | .commit t' _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .buildNode _ t' _ _ _ _ _ _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .treeBuilt _ t' _ _ _ => t' ≠ .C2 | _ => True))
    (hord_mid : ∀ e ∈ esMid, ∃ f v b1 b2 pr, e = .ordinary (.query f v b1 b2 pr))
    (hleaf2 : ∀ u, u < 2 ^ h2 →
      leafData8 es2 .C2 u = some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u)))
    (hnode2 : ∀ lv, lv ≤ h2 → ∀ i, i < 2 ^ (h2 - lv) →
      nodeData8 es2 .C2 lv i = some (PModel.foldRow x (Semantic.c2Hash H) d2 lv i))
    (hroot2 : es2.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C2 = t' then some r else none | _ => none) =
      some (Semantic.root x H d2 h2)) :
    let ev := es1 ++ (esMid ++ ((es2.map fun e => restore n_pre (relocate k e)) ++ esTail))
    (∀ u, u < 2 ^ h1 →
      leafData8 ev .C1 u =
        some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u))) ∧
    (∀ lv, lv ≤ h1 → ∀ i, i < 2 ^ (h1 - lv) →
      nodeData8 ev .C1 lv i =
        some (iterNodeRow x H (PModel.leafWord x H d1) lv i)) ∧
    rootData8 ev .C1 = PModel.foldRow x H d1 h1 0 ∧
    (∀ u, u < 2 ^ h2 →
      leafData8 ev .C2 u =
        some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u))) ∧
    (∀ lv, lv ≤ h2 → ∀ i, i < 2 ^ (h2 - lv) →
      nodeData8 ev .C2 lv i =
        some (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv i)) ∧
    rootData8 ev .C2 = Semantic.root x H d2 h2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact findSome?_append_some es1 _ _ _ (hleaf1 u hu)
  · intro lv hlv i hi
    rw [← foldRow_eq_iterNodeRow_c1]
    cases lv with
    | zero =>
      unfold nodeData8
      have hl := findSome?_append_some es1 (esMid ++ ((es2.map fun e => restore n_pre (relocate k e)) ++ esTail))
        _ _ (hleaf1 i (by simpa using hi))
      change (leafData8 _ .C1 i).map OpenedLeaf8.digest = _
      unfold leafData8
      rw [hl]; rfl
    | succ l =>
      exact findSome?_append_some es1 _ _ _ (hnode1 (l + 1) hlv i hi)
  · unfold rootData8
    exact congrArg (Option.getD · Causal.zero) (findSome?_append_some es1 _ _ _ hroot1)
  · intro u hu
    unfold leafData8
    rw [findSome?_append_none es1]
    · rw [findSome?_append_none esMid]
      · have h2 := hleaf2 u hu
        rw [← leafData8_filterMap_relocate n_pre k es2 .C2 u] at h2
        exact findSome?_append_some _ _ _ _ h2
      · intro e he; obtain ⟨_, _, _, _, _, rfl⟩ := hord_mid e he; rfl
    · intro e he
      have hnc := (hno_c2_1 e he).1
      cases e with
      | commit t' _ _ _ _ _ => simp [Ne.symm hnc]
      | _ => rfl
  · intro lv hlv i hi
    rw [← foldRow_eq_iterNodeRow_c2]
    cases lv with
    | zero =>
      unfold nodeData8
      have hl : leafData8 (es1 ++ (esMid ++ ((es2.map fun e => restore n_pre (relocate k e)) ++ esTail))) .C2 i =
          some (OpenedLeaf8.mk 0xf1 (d2.payload i) (d2.salt i) (PModel.leafWord x (Semantic.c2Hash H) d2 i)) := by
        unfold leafData8
        rw [findSome?_append_none es1]
        · rw [findSome?_append_none esMid]
          · have h2 := hleaf2 i (by simpa using hi)
            rw [← leafData8_filterMap_relocate n_pre k es2 .C2 i] at h2
            exact findSome?_append_some _ _ _ _ h2
          · intro e he; obtain ⟨_, _, _, _, _, rfl⟩ := hord_mid e he; rfl
        · intro e he
          have hnc := (hno_c2_1 e he).1
          cases e with
          | commit t' _ _ _ _ _ => simp [Ne.symm hnc]
          | _ => rfl
      rw [hl]; rfl
    | succ l =>
      dsimp only [nodeData8]
      rw [findSome?_append_none es1]
      · rw [findSome?_append_none esMid]
        · have h2 := hnode2 (l + 1) hlv i hi
          rw [← nodeData8_filterMap_relocate n_pre k es2 .C2 (l + 1) i] at h2
          exact findSome?_append_some _ _ _ _ h2
        · intro e he; obtain ⟨_, _, _, _, _, rfl⟩ := hord_mid e he; rfl
      · intro e he
        have hnc := (hno_c2_1 e he).2.1
        cases e with
        | buildNode _ t' _ _ _ _ _ _ _ _ _ _ => simp [Ne.symm hnc]
        | _ => rfl
  · unfold rootData8
    change _ = (some (Semantic.root x H d2 h2)).getD Causal.zero
    apply congrArg (Option.getD · Causal.zero)
    rw [findSome?_append_none es1]
    · rw [findSome?_append_none esMid]
      · have h2' : (es2.map fun e => restore n_pre (relocate k e)).findSome?
            (fun e => match e with | .treeBuilt _ t' _ _ r => if .C2 = t' then some r else none | _ => none) =
            some (Semantic.root x H d2 h2) := by
          rw [rootData8_findSome?_relocate n_pre k es2 .C2]
          exact hroot2
        exact findSome?_append_some _ _ _ _ h2'
      · intro e he; obtain ⟨_, _, _, _, _, rfl⟩ := hord_mid e he; rfl
    · intro e he
      have hnc := (hno_c2_1 e he).2.2
      cases e with
      | treeBuilt _ t' _ _ _ => simp [Ne.symm hnc]
      | _ => rfl

private theorem list_reassoc5 {α : Type} (a b c d e : List α) :
    ((((a ++ b) ++ c) ++ d) ++ e) = a ++ ((b ++ c) ++ (d ++ e)) := by
  simp only [List.append_assoc]

private theorem filterMap_proj_all (pre : List ExtraFrame) (es1 : List SEvent)
    (e0 e1 : List EEvent) (es2 : List SEvent) (ez : List EEvent) (k : Nat) :
    let proj := fun ev : EEvent => match ev with
      | .read _ => none | .structured s => some (restore pre.length s)
    let prior := pre.map EEvent.read ++ es1.map (fun e => EEvent.structured (relocate pre.length e))
    let before := prior ++ e0 ++ e1
    (before ++ es2.map (fun e => EEvent.structured (relocate k e)) ++ ez).filterMap proj =
      es1 ++ ((e0.filterMap proj ++ e1.filterMap proj) ++
        ((es2.map fun e => restore pre.length (relocate k e)) ++ ez.filterMap proj)) := by
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append,
    List.filterMap_append, List.filterMap_append,
    filterMap_proj_read, List.nil_append,
    filterMap_proj_relocate_same, filterMap_proj_relocate_gen]
  exact list_reassoc5 _ _ _ _ _

private theorem call3_privateRun_events (x : Public) (hist0 : History) (H_call : Hash)
    (n_pre : Nat) (semRun : Semantic.Run) :
    (call3 x hist0 H_call n_pre semRun).privateRun.events =
      semRun.events.filterMap (fun ev => match ev with
        | .read _ => none | .structured s => some (restore n_pre s)) := rfl

private theorem semanticCode_accepted_events (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (raw hs : List Semantic.Q)
    (hhelp : helper (Semantic.step x H semStart 0 0 []).value
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value = .ok raw)
    (hpad : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    ∃ (k : Nat) (zTail : List EEvent),
      (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.events =
        (prior ++ (Semantic.step x H semStart 0 0 []).events ++
          (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).events) ++
        (Semantic.tree x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) 18).map
          (fun e => .structured (relocate k e)) ++ zTail := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  rw [hhelp]
  dsimp only
  rw [hpad]
  dsimp only
  rw [if_neg (not_not.mpr hlen), if_neg (not_not.mpr hsum)]
  exact ⟨_, _, rfl⟩

/-- Symbolic-height readback over arbitrary C1/C2 heights `h1`, `h2` and opaque `tree1`/`es2`,
avoiding any kernel reduction of `treeCode` or `Semantic.tree` at concrete height `18`. -/
private theorem jcall_c1_c2_data8_sym (x : Public) (H H_call : Hash) (a : Nat)
    (hist0 : History) (ready : Ready) (pre : List ExtraFrame)
    (enc : Semantic.EncodeC2) (hs : List Semantic.Q) (h1 h2 : Nat)
    (tree1 : SRun)
    (hleaf1 : ∀ u, u < 2 ^ h1 →
      leafData8 tree1.events .C1 u =
        some (OpenedLeaf8.mk 0x71 ((PVSim.PreludeJoin.input a ready).payload u)
          ((PVSim.PreludeJoin.input a ready).salt u)
          (PModel.leafWord x H (PVSim.PreludeJoin.input a ready) u)))
    (hnode1 : ∀ lv, lv ≤ h1 → ∀ i, i < 2 ^ (h1 - lv) →
      nodeData8 tree1.events .C1 lv i =
        some (PModel.foldRow x H (PVSim.PreludeJoin.input a ready) lv i))
    (hroot1 : tree1.events.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C1 = t' then some r else none | _ => none) =
      some (PModel.foldRow x H (PVSim.PreludeJoin.input a ready) h1 0))
    (hno_c2_1 : ∀ e ∈ tree1.events,
      (match e with | .commit t' _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .buildNode _ t' _ _ _ _ _ _ _ _ _ _ => t' ≠ .C2 | _ => True) ∧
      (match e with | .treeBuilt _ t' _ _ _ => t' ≠ .C2 | _ => True))
    (es2 : List SEvent)
    (hleaf2 : ∀ u, u < 2 ^ h2 →
      leafData8 es2 .C2 u =
        some (OpenedLeaf8.mk 0xf1 ((Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))).payload u)
          ((Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))).salt u)
          (PModel.leafWord x (Semantic.c2Hash H) (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) u)))
    (hnode2 : ∀ lv, lv ≤ h2 → ∀ i, i < 2 ^ (h2 - lv) →
      nodeData8 es2 .C2 lv i =
        some (PModel.foldRow x (Semantic.c2Hash H) (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) lv i))
    (hroot2 : es2.findSome?
      (fun e => match e with | .treeBuilt _ t' _ _ r => if .C2 = t' then some r else none | _ => none) =
      some (Semantic.root x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) h2))
    (semRun : Semantic.Run)
    (hsem_ev :
      ∃ (k : Nat) (zTail : List EEvent),
        semRun.events =
          ((pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))) ++
            (Semantic.step x H (lastState3 tree1) 0 0 []).events ++
            (Semantic.step x H (Semantic.step x H (lastState3 tree1) 0 0 []).state 1 0 []).events) ++
          es2.map (fun e => .structured (relocate k e)) ++ zTail) :
    let d1 := PVSim.PreludeJoin.input a ready
    let jcall := call3 x hist0 H_call pre.length semRun
    let d2 := Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))
    let c1Root := PModel.foldRow x H d1 h1 0
    let c2Root := Semantic.root x H d2 h2
    (∀ u, u < 2 ^ h1 →
      leafData8 jcall.privateRun.events .C1 u =
        some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u))) ∧
    (∀ lv, lv ≤ h1 → ∀ i, i < 2 ^ (h1 - lv) →
      nodeData8 jcall.privateRun.events .C1 lv i =
        some (iterNodeRow x H (PModel.leafWord x H d1) lv i)) ∧
    rootData8 jcall.privateRun.events .C1 = c1Root ∧
    (∀ u, u < 2 ^ h2 →
      leafData8 jcall.privateRun.events .C2 u =
        some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u))) ∧
    (∀ lv, lv ≤ h2 → ∀ i, i < 2 ^ (h2 - lv) →
      nodeData8 jcall.privateRun.events .C2 lv i =
        some (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv i)) ∧
    rootData8 jcall.privateRun.events .C2 = c2Root := by
  dsimp only
  obtain ⟨k, zTail, hsem_ev'⟩ := hsem_ev
  let d1 := PVSim.PreludeJoin.input a ready
  let semStart := lastState3 tree1
  let d2 := Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))
  let z0 := Semantic.step x H semStart 0 0 []
  let z1 := Semantic.step x H z0.state 1 0 []
  let proj := fun ev : EEvent => match ev with
    | .read _ => none | .structured s => some (restore pre.length s)
  have hevents : (call3 x hist0 H_call pre.length semRun).privateRun.events =
      tree1.events ++ ((z0.events.filterMap proj ++ z1.events.filterMap proj) ++
      ((es2.map (fun e => restore pre.length (relocate k e))) ++ zTail.filterMap proj)) := by
    rw [call3_privateRun_events, hsem_ev']
    exact filterMap_proj_all pre tree1.events z0.events z1.events es2 zTail k
  have hz01_ord : ∀ e ∈ z0.events.filterMap proj ++ z1.events.filterMap proj,
      ∃ f v b1 b2 pr, e = .ordinary (.query f v b1 b2 pr) := by
    intro e he
    rcases List.mem_append.mp he with h0 | h1
    · exact step_events_proj_ordinary x H semStart 0 0 [] pre.length e h0
    · exact step_events_proj_ordinary x H z0.state 1 0 [] pre.length e h1
  rw [hevents]
  exact events_data8_of_decomp tree1.events (z0.events.filterMap proj ++ z1.events.filterMap proj)
    es2 (zTail.filterMap proj) pre.length k x H d1 d2 h1 h2
    hleaf1 hnode1 hroot1 hno_c2_1 hz01_ord hleaf2 hnode2 hroot2

attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root in
/-- Readback of `leafData8`, `nodeData8`, and `rootData8` on `jcall.privateRun.events` for BOTH
`.C1` and `.C2` at height `18`, for any prelude trace `pre` (`pre = []` gives plain
`tree1.events.map EEvent.structured`, `n_pre = 0`). -/
theorem jcall_c1_c2_data8_gen (x : Public) (H H_call : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (hist0 : History) (ready : Ready)
    (pre : List ExtraFrame)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (raw hs : List Semantic.Q)
    (hhelp :
      let d1 := PVSim.PreludeJoin.input a ready
      let tree1 := (eval H (treeCode x d1 18)).2
      let s0 := lastState3 tree1
      let z0 := Semantic.step x H s0 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      helper z0.value z1.value = .ok raw)
    (hpad : pad raw = .ok hs)
    (hlen : hs.length = 1024)
    (hsum : Semantic.sum hs = Semantic.zero) :
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let prior := pre.map EEvent.read ++
      tree1.events.map (fun e => .structured (relocate pre.length e))
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2
    let jcall := call3 x hist0 H_call pre.length semRun
    let d2 := Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))
    let c1Root := PModel.foldRow x H d1 18 0
    let c2Root := Semantic.root x H d2 18
    (∀ u, u < 2 ^ 18 →
      leafData8 jcall.privateRun.events .C1 u =
        some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u))) ∧
    (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
      nodeData8 jcall.privateRun.events .C1 lv i =
        some (iterNodeRow x H (PModel.leafWord x H d1) lv i)) ∧
    rootData8 jcall.privateRun.events .C1 = c1Root ∧
    (∀ u, u < 2 ^ 18 →
      leafData8 jcall.privateRun.events .C2 u =
        some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u))) ∧
    (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
      nodeData8 jcall.privateRun.events .C2 lv i =
        some (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv i)) ∧
    rootData8 jcall.privateRun.events .C2 = c2Root := by
  dsimp only
  have hall := jcall_c1_c2_data8_sym x H H_call a hist0 ready pre enc hs 18 18
    (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2
    (leafData8_tree1_c1 x H (PVSim.PreludeJoin.input a ready) 18)
    (fun lv hlv i hi => nodeData8_tree1_c1 x H (PVSim.PreludeJoin.input a ready) 18 lv i hlv hi)
    (rootData8_findSome?_tree1_c1 x H (PVSim.PreludeJoin.input a ready) 18)
    (tree1_events_no_c2 x H (PVSim.PreludeJoin.input a ready) 18)
    (Semantic.tree x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) 18)
    (leafData8_tree2_c2 x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) 18)
    (fun lv hlv i hi => nodeData8_tree2_c2 x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) 18 lv i hlv hi)
    (rootData8_findSome?_tree2_c2 x H (Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))) 18)
    (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2
    (semanticCode_accepted_events x H a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask raw hs hhelp hpad hlen hsum)
  exact ⟨hall.1, fun lv hlv => hall.2.1 lv (by omega), hall.2.2.1,
    hall.2.2.2.1, fun lv hlv => hall.2.2.2.2.1 lv (by omega), hall.2.2.2.2.2⟩

#print axioms jcall_c1_c2_data8_gen

end PTOP.R2L.S57
end
