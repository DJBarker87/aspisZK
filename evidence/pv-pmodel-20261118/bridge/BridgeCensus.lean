import BridgeCall

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Round84
attribute [local instance] Classical.propDecidable

/-- Full carrier census; shape/width side conditions remain necessary. -/
def extendedKind : ExtendedFrame → Kind
  | .inr f => extraKind f
  | .inl (.leaf _ _ _) => .leaf
  | .inl (.node _ _) => .node
  | .inl (.start _) => .initial
  | .inl (.openingStart _ _) => .reseed
  | .inl (.semantic _ _ _ _) => .semantic
  | .inl (.opening _ _ _) => .opening
  | .inl (.challenge _) => .squeeze
  | .inl (.advance _) => .advance

def eventTyped (x : Public) : Event → List (ExtendedFrame × State)
  | .prefix a digest bind => (.inr (.statement x.pubBytes),digest) ::
      (match a.precommit with
       | none => []
       | some (v,d,n) => [(.inr (.precommit x.pubBytes v d n),bind)])
  | .save _ => []
  | .query f v _ _ _ => [(.inl f,v)]
  | .opening l => [(.inl (.leaf l.tag l.payload l.salt),l.label)]

def typedReads (x : Public) (H : Hash) : EEvent → List (ExtendedFrame × State)
  | .read f => [(.inr f,answer H f)]
  | .structured e => e.erase.flatMap (eventTyped x)

theorem extra_precommit_address (x : Public) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit x.pubBytes v d n).address = AspisRR.Fixed.precommitAddress x v d n := by
  have dom : ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" =
      [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] := by
    simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,
      ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
    all_goals decide
  simp only [ExtraFrame.address,AspisRR.Fixed.precommitAddress,dom]

theorem typed_addresses (x : Public) (H : Hash) (e : EEvent) :
    (typedReads x H e).map (fun fv => (fv.1.address x,fv.2)) = PreludeJoin.eventReads x H e := by
  cases e with
  | read f => simp [typedReads,PreludeJoin.eventReads,ExtendedFrame.address]
  | structured e =>
    have aux (q : Event) : (eventTyped x q).map (fun fv => (fv.1.address x,fv.2)) = PVSim.Round23.eventReads x q := by
      cases q with
      | «prefix» a digest bind =>
        cases hp : a.precommit <;> simp [eventTyped,PVSim.Round23.eventReads,hp,ExtendedFrame.address,
          extra_precommit_address,show (ExtraFrame.statement x.pubBytes).address = x.pubBytes from by simp [ExtraFrame.address],
          AspisRR.Fixed.statementDigestAddress]
      | save l => simp [eventTyped,PVSim.Round23.eventReads]
      | query f v p c o => simp [eventTyped,PVSim.Round23.eventReads,ExtendedFrame.address]
      | opening l => simp [eventTyped,PVSim.Round23.eventReads,ExtendedFrame.address,frameAddress,Leaf.address]
    simp only [typedReads,PreludeJoin.eventReads,List.map_flatMap]
    exact congrArg (List.flatMap · e.erase) (funext aux)

/-- Deterministic kind mapping for each reached structured read. -/
theorem c1_typed_frames (x : Public) (pub : SourcePublic x) (H : Hash) (d : PModel.Input)
    (widths : ∀ i, i < PModel.width 18 0 → (d.payload i).length = 480) :
    ∀ e ∈ (PModel.run x H d 18).events, ∀ fv ∈ e.erase.flatMap (eventTyped x),
      Frame x (extendedKind fv.1) (fv.1.address x) := by
  rw [PModel.events_exact]
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  intro e he
  rcases he with (⟨i,hi,rfl⟩ | ⟨l,_,i,_,rfl⟩) | (rfl | rfl)
  · intro fv hf
    have eq : fv = (.inl (.leaf 0x71 (d.payload i) (d.salt i)),PModel.leafWord x H d i) := by
      simpa [PModel.leafEvent,PModel.leaf,SEvent.erase,eventTyped] using hf
    subst fv
    exact Frame.leaf .C1 (PModel.leaf x H d (PModel.foldRow x H d 18 0) i)
      ⟨by simp [PModel.leaf,treeTag],widths i (List.mem_range.mp hi)⟩
  · intro fv hf
    have eq : fv = (.inl (.node (PModel.foldRow x H d l (2*i)) (PModel.foldRow x H d l (2*i+1))),
      PModel.parentRow x H (PModel.foldRow x H d l) i) := by
      simpa [PModel.nodeEvent,SEvent.erase,eventTyped] using hf
    subst fv
    exact Frame.node _ _
  · intro fv hf
    simp [SEvent.erase] at hf
  · intro fv hf
    have eq : fv = (.inl (.start (PModel.foldRow x H d 18 0)),
        H (frameAddress x (.start (PModel.foldRow x H d 18 0)))) := by
      simpa [SEvent.erase,eventTyped] using hf
    subst fv
    exact Frame.initial _ pub

theorem joined_typed_frames (x : Public) (pub : SourcePublic x) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) (operands : PreludeOperands x p) (widths : C1Widths p) :
    ∀ e ∈ (join x H a coins p 18).events, ∀ fv ∈ typedReads x H e,
      Frame x (extendedKind fv.1) (fv.1.address x) := by
  intro e he fv hf
  simp only [join,List.mem_append,List.mem_map] at he
  rcases he with ⟨f,mem,rfl⟩ | he
  · have eq : fv = (.inr f,answer H f) := by simpa [typedReads] using hf
    subst fv
    exact extra_frame x pub f (operands f mem)
  · cases hp : p.outcome with
    | Rejected why => simp [hp] at he
    | Accepted r =>
      simp only [hp,List.mem_map] at he
      obtain ⟨e,he,rfl⟩ := he
      exact c1_typed_frames x pub H (input a r) (widths r hp) e he fv
        (by simpa only [typedReads,relocate_erases] using hf)

theorem c1_not_squeeze (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ e ∈ (PModel.run x H d 18).events, ∀ fv ∈ e.erase.flatMap (eventTyped x),
      extendedKind fv.1 ≠ .squeeze := by
  rw [PModel.events_exact]
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  intro e he
  rcases he with (⟨i,_,rfl⟩ | ⟨l,_,i,_,rfl⟩) | (rfl | rfl)
  all_goals simp [PModel.leafEvent,PModel.nodeEvent,SEvent.erase,eventTyped,extendedKind]

theorem joined_not_squeeze (x : Public) (H : Hash) (a : Nat) (coins : Coins) (p : Prelude.Result) :
    ∀ e ∈ (join x H a coins p 18).events, ∀ fv ∈ typedReads x H e,
      extendedKind fv.1 ≠ .squeeze := by
  intro e he fv hf
  simp only [join,List.mem_append,List.mem_map] at he
  rcases he with ⟨f,_,rfl⟩ | he
  · have eq : fv = (.inr f,answer H f) := by simpa [typedReads] using hf
    subst fv
    cases f <;> simp [extendedKind,extraKind]
  · cases hp : p.outcome with
    | Rejected why => simp [hp] at he
    | Accepted r =>
      simp only [hp,List.mem_map] at he
      obtain ⟨e,he,rfl⟩ := he
      exact c1_not_squeeze x H (input a r) e he fv
        (by simpa only [typedReads,relocate_erases] using hf)

/-- The current prefix has no challenge read. This exact consumer body is
vacuous here; it is not later-row transcript coverage. -/
theorem transcript_chained (x : Public) (pub : SourcePublic x) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) (operands : PreludeOperands x p) (widths : C1Widths p) :
    AspisRR.Round77.LogTranscriptChained x (joinedReads x H (join x H a coins p 18)) := by
  intro i s v hit
  have mem := List.mem_of_getElem? hit
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp mem
  rw [← typed_addresses x H e] at hq
  obtain ⟨fv,hf,eq⟩ := List.mem_map.mp hq
  have frame := joined_typed_frames x pub H a coins p operands widths e he fv hf
  have ne := joined_not_squeeze x H a coins p e he fv hf
  exact False.elim ((frames_separate frame (Frame.squeeze s) ne) (congrArg Prod.fst eq))

/-- A byte read census can fail even though the C1 root construction is valid. -/
def emptyReady (salt : State) : Ready := ⟨fun _ => [],fun _ => salt,fun _ => salt,[],[]⟩
def emptyResult (salt : State) : Prelude.Result := ⟨.Accepted (emptyReady salt),[],[]⟩

theorem structured_join_member (x : Public) (H : Hash) (a : Nat) (coins : Coins)
    (p : Prelude.Result) (r : Ready) (accepted : p.outcome = .Accepted r) (e : SEvent)
    (mem : e ∈ (PModel.run x H (input a r) 18).events) :
    .structured (relocate p.trace.length e) ∈ (join x H a coins p 18).events := by
  simp only [join,accepted,List.mem_append,List.mem_map,List.length_map]
  exact Or.inr ⟨e,mem,Eq.refl _⟩

theorem leaf_event_read (x : Public) (H : Hash) (d : PModel.Input) (root : State) (i n : Nat) :
    (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),
      H (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)))) ∈
      PreludeJoin.eventReads x H (.structured (relocate n (PModel.leafEvent x H d root i))) := by
  simp only [PreludeJoin.eventReads,relocate_erases,PModel.leafEvent,PModel.leaf,SEvent.erase,
    List.flatMap_cons,List.flatMap_nil,PVSim.Round23.eventReads,PModel.leafWord,List.singleton_append]
  exact List.mem_singleton_self _

theorem joined_empty_read (x : Public) (H : Hash) (a : Nat) (coins : Coins) (salt : State) :
    (frameAddress x (.leaf 0x71 [] salt),H (frameAddress x (.leaf 0x71 [] salt))) ∈
      joinedReads x H (join x H a coins (emptyResult salt) 18) := by
  let d := input a (emptyReady salt)
  let e := PModel.leafEvent x H d (PModel.foldRow x H d 18 0) 0
  have leaf := PModel.leaf_member x H d 18 0 (by simp [PModel.width])
  exact List.mem_flatMap.mpr ⟨.structured (relocate (emptyResult salt).trace.length e),
    structured_join_member x H a coins (emptyResult salt) (emptyReady salt)
      (Eq.refl _) e leaf,leaf_event_read x H d _ 0 _⟩

theorem joined_empty_unclassified (x : Public) (H : Hash) (a : Nat) (coins : Coins) (salt : State) :
    ¬ PrefixFrames x (joinedReads x H (join x H a coins (emptyResult salt) 18)) := by
  intro good
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (joined_empty_read x H a coins salt)
  obtain ⟨k,hk,_⟩ := good i _ _ hit
  exact empty_c1_gap x salt ⟨k,hk⟩

#print axioms extra_precommit_address
#print axioms c1_not_squeeze
#print axioms joined_not_squeeze
#print axioms transcript_chained
#print axioms typed_addresses
#print axioms c1_typed_frames
#print axioms joined_typed_frames
#print axioms structured_join_member
#print axioms leaf_event_read
#print axioms joined_empty_read
#print axioms joined_empty_unclassified
end PVSim.ConsumerBridge
end
