import CausalSalt

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open PModel

/-- The finite answer row produced by askAll at each causal level. -/
def recordedRow (x : Public) (H : Prelude.Hash) (d : Input) (height : Nat) : Nat → Row
  | 0 => answerAt ((List.range (width height 0)).map fun i => leafWord x H d i)
  | l+1 => answerAt ((List.range (width height (l+1))).map fun i =>
      parentRow x H (recordedRow x H d height l) i)

theorem answerAt_range (f : Nat → State) (n i : Nat) (hi : i < n) :
    answerAt ((List.range n).map f) i = f i := by
  simp only [answerAt,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some]

theorem child_bounds (h l i : Nat) (hl : l+1 ≤ h) (hi : i < width h (l+1)) :
    2*i < width h l ∧ 2*i+1 < width h l := by
  have he : h-l = (h-(l+1))+1 := by omega
  simp only [width,he,pow_succ] at *
  omega

/-- Bounded row agreement; no concrete-height reduction. -/
theorem level_agree (x : Public) (H : Prelude.Hash) (d : Input) (height l : Nat)
    (hl : l ≤ height) (i : Nat) (hi : i < width height l) :
    recordedRow x H d height l i = foldRow x H d l i := by
  induction l generalizing i with
  | zero => exact answerAt_range _ _ _ hi
  | succ l ih =>
    rw [recordedRow,answerAt_range _ _ _ hi,foldRow,parentRow]
    obtain ⟨ha,hb⟩ := child_bounds height l i hl hi
    rw [ih (by omega) _ ha,ih (by omega) _ hb]
    rfl

def sreads (x : Public) (es : List SEvent) : List (Bytes × State) :=
  es.flatMap (fun e => e.erase.flatMap (PVSim.Round23.eventReads x))

theorem sreads_append (x : Public) (es fs : List SEvent) :
    sreads x (es ++ fs) = sreads x es ++ sreads x fs := by
  simp [sreads,List.flatMap_append]

def suffixEvents (x : Public) (H : Prelude.Hash) (d : Input) (height : Nat) :
    Nat → Nat → State → List SEvent
  | _,0,root => [.treeBuilt (id d) .C1 height (offset height height) root,
      .ordinary (.query (.start root) (H (frameAddress x (.start root))) false true (root,[]))]
  | l,n+1,root => (List.range (width height (l+1))).map
      (nodeEvent x H d height l (foldRow x H d l)) ++
      suffixEvents x H d height (l+1) n root

theorem flatMap_one {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun a => [f a]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem node_reads (x : Public) (H : Prelude.Hash) (d : Input) (h l : Nat) :
    sreads x ((List.range (width h (l+1))).map
      (nodeEvent x H d h l (foldRow x H d l))) =
      (List.range (width h (l+1))).map (fun i =>
        (frameAddress x (.node (foldRow x H d l (2*i)) (foldRow x H d l (2*i+1))),
         parentRow x H (foldRow x H d l) i)) := by
  simp [sreads,List.flatMap_map,nodeEvent,SEvent.erase,PVSim.Round23.eventReads,flatMap_one]

theorem levelsCode_eval (x : Public) (H : Prelude.Hash) (d : Input) (height l n : Nat)
    (row : Row) (events : State → List SEvent) (hl : l+n = height)
    (agree : ∀ i, i < width height l → row i = foldRow x H d l i) :
    eval H (levelsCode x d height l n row events) =
      let root := foldRow x H d height 0
      (sreads x (suffixEvents x H d height l n root),
       SRun.mk [] (events root ++ suffixEvents x H d height l n root) none) := by
  induction n generalizing l row events with
  | zero =>
    have he : l = height := by omega
    subst l
    have hr := agree 0 (by simp [width])
    simp [levelsCode,askAll_eval,eval,answerAt,hr,suffixEvents,sreads,
      SEvent.erase,PVSim.Round23.eventReads,flatMap_one]
  | succ n ih =>
    let is := List.range (width height (l+1))
    let newer : Row := answerAt (is.map (fun i => parentRow x H row i))
    have hc (i : Nat) (hi : i < width height (l+1)) := child_bounds height l i (by omega) hi
    have hn : ∀ i, i < width height (l+1) → newer i = foldRow x H d (l+1) i := by
      intro i hi
      dsimp [newer,is]
      rw [answerAt_range _ _ _ hi]
      simp only [parentRow,foldRow]
      rw [agree _ (hc i hi).1,agree _ (hc i hi).2]
    have ha : (is.map fun i => frameAddress x (.node (row (2*i)) (row (2*i+1)))) =
        (is.map fun i => frameAddress x (.node (foldRow x H d l (2*i)) (foldRow x H d l (2*i+1)))) := by
      apply List.map_congr_left
      intro i hi
      have hb : i < width height (l+1) := List.mem_range.mp hi
      rw [agree _ (hc i hb).1,agree _ (hc i hb).2]
    have he : (is.map fun i => SEvent.buildNode (id d) .C1 l i
        (offset height l + 2*i) (offset height l + 2*i+1)
        (row (2*i)) (row (2*i+1)) (newer i) false false (row (2*i),[])) =
        is.map (nodeEvent x H d height l (foldRow x H d l)) := by
      apply List.map_congr_left
      intro i hi
      have hb : i < width height (l+1) := List.mem_range.mp hi
      simp only [nodeEvent]
      rw [agree _ (hc i hb).1,agree _ (hc i hb).2,hn i hb]
      rfl
    simp only [levelsCode,askAll_eval,List.map_map]
    let nodes := is.map fun i => SEvent.buildNode (id d) .C1 l i
      (offset height l + 2*i) (offset height l + 2*i+1)
      (row (2*i)) (row (2*i+1)) (newer i) false false (row (2*i),[])
    change ((is.map fun i => (frameAddress x (.node (row (2*i)) (row (2*i+1))),parentRow x H row i)) ++
      (eval H (levelsCode x d height (l+1) n newer (fun root => events root ++ nodes))).1,
      (eval H (levelsCode x d height (l+1) n newer (fun root => events root ++ nodes))).2) = _
    rw [ih (l+1) newer _ (by omega) hn]
    dsimp only [nodes]
    simp only [he,suffixEvents,sreads_append,node_reads,List.append_assoc]
    congr 1
    apply congrArg (fun zs => zs ++ sreads x (suffixEvents x H d height (l+1) n (foldRow x H d height 0)))
    apply List.map_congr_left
    intro i hi
    have hb : i < width height (l+1) := List.mem_range.mp hi
    simp only [parentRow]
    rw [agree _ (hc i hb).1,agree _ (hc i hb).2]

theorem suffix_closed (x : Public) (H : Prelude.Hash) (d : Input) (h l n : Nat)
    (hl : l+n = h) :
    closed x H d h (foldRow x H d h 0) l ++
      suffixEvents x H d h l n (foldRow x H d h 0) = (run x H d h).events := by
  induction n generalizing l with
  | zero =>
    have he : l = h := by omega
    subst l
    exact (events_exact x H d h).symm
  | succ n ih =>
    rw [suffixEvents,← List.append_assoc,← closed_succ]
    exact ih (l+1) (by omega)

theorem leaf_reads (x : Public) (H : Prelude.Hash) (d : Input) (h : Nat) (root : State) :
    sreads x ((List.range (width h 0)).map (leafEvent x H d root)) =
      (List.range (width h 0)).map (fun i =>
        (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),leafWord x H d i)) := by
  simp [sreads,List.flatMap_map,leafEvent,leaf,SEvent.erase,PVSim.Round23.eventReads,flatMap_one]

theorem treeCode_eval (x : Public) (H : Prelude.Hash) (d : Input) (height : Nat) :
    eval H (treeCode x d height) = (sreads x (run x H d height).events,run x H d height) := by
  let vs := (List.range (width height 0)).map (leafWord x H d)
  let row := answerAt vs
  let events := fun root => (List.range (width height 0)).map fun i =>
    SEvent.commit .C1 ⟨id d,root,i,0x71,d.payload i,d.salt i,row i⟩ (row i) false false (root,[])
  have hr : ∀ i, i < width height 0 → row i = foldRow x H d 0 i := by
    intro i hi
    exact answerAt_range _ _ _ hi
  have he (root : State) : events root = closed x H d height root 0 := by
    simp only [events,closed,List.range_zero,List.flatMap_nil,List.append_nil]
    apply List.map_congr_left
    intro i hi
    have ha := hr i (List.mem_range.mp hi)
    simp only [foldRow] at ha
    simp only [leafEvent,leaf]
    rw [ha]
  simp only [treeCode,askAll_eval,List.map_map]
  change (_ ++ (eval H (levelsCode x d height 0 height row events)).1,
    (eval H (levelsCode x d height 0 height row events)).2) = _
  rw [levelsCode_eval x H d height 0 height row events (by omega) hr]
  dsimp only
  have hs := suffix_closed x H d height 0 height (by omega)
  have hev : events (foldRow x H d height 0) ++
      suffixEvents x H d height 0 height (foldRow x H d height 0) = (run x H d height).events := by
    rw [he]
    exact hs
  have hread : (List.range (width height 0)).map (fun i =>
      (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),H (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i))))) =
      sreads x (events (foldRow x H d height 0)) := by
    rw [he]
    simpa [closed,leafWord] using (leaf_reads x H d height (foldRow x H d height 0)).symm
  simp only [Function.comp_def]
  rw [hread,← sreads_append,hev]
  apply Prod.ext rfl
  cases hh : run x H d height
  simp only [run] at hh
  cases hh
  rfl

theorem levelsCode_id_congr (x : Public) (d e : Input) (h l n : Nat) (row : Row)
    (events : State → List SEvent) (hid : PModel.id d = PModel.id e) :
    levelsCode x d h l n row events = levelsCode x e h l n row events := by
  induction n generalizing l row events with
  | zero => simp only [levelsCode,hid]
  | succ n ih => simp only [levelsCode,hid,ih]

theorem treeCode_congr (x : Public) (d e : Input) (h : Nat) (hid : PModel.id d = PModel.id e)
    (hp : ∀ i, i < width h 0 → d.payload i = e.payload i)
    (hs : ∀ i, i < width h 0 → d.salt i = e.salt i) :
    treeCode x d h = treeCode x e h := by
  have ha : (List.range (width h 0)).map (fun i => frameAddress x (.leaf 0x71 (d.payload i) (d.salt i))) =
      (List.range (width h 0)).map (fun i => frameAddress x (.leaf 0x71 (e.payload i) (e.salt i))) := by
    apply List.map_congr_left
    intro i hi
    rw [hp i (List.mem_range.mp hi),hs i (List.mem_range.mp hi)]
  simp only [treeCode]
  rw [ha]
  congr 1
  funext vs
  have he (root : State) : (List.range (width h 0)).map (fun i =>
      SEvent.commit .C1 ⟨id d,root,i,0x71,d.payload i,d.salt i,answerAt vs i⟩ (answerAt vs i) false false (root,[])) =
      (List.range (width h 0)).map (fun i =>
      SEvent.commit .C1 ⟨id e,root,i,0x71,e.payload i,e.salt i,answerAt vs i⟩ (answerAt vs i) false false (root,[])) := by
    apply List.map_congr_left
    intro i hi
    rw [hid,hp i (List.mem_range.mp hi),hs i (List.mem_range.mp hi)]
  simp_rw [he]
  exact levelsCode_id_congr x d e h 0 h (answerAt vs) _ hid

#print axioms level_agree
#print axioms treeCode_eval
#print axioms treeCode_congr
end PVSim.Causal
end
