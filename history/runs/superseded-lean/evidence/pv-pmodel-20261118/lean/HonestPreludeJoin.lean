import HonestPrelude
import HonestPrefix

/- Authored carrier extension and relocation; no mirrored file is modified.
   Raw prelude reads and structured tree events belong to ONE call instance. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

/-- Precise OwnFrame extension: existing grammar plus the typed prelude frames. -/
abbrev ExtendedFrame := Sum OwnFrame ExtraFrame
def ExtendedFrame.address (x : Public) : ExtendedFrame → Bytes
  | .inl f => frameAddress x f
  | .inr f => f.address

inductive EEvent where
  | read (frame : ExtraFrame)
  | structured (event : SEvent)

def eventReads (x : Public) (H : Hash) : EEvent → List (Bytes × State)
  | .read f => [(f.address,answer H f)]
  | .structured e => e.erase.flatMap (PVSim.Round23.eventReads x)

def eventOrigin (k j : Nat) : EEvent → Origin
  | .read _ => .ordinary k j
  | .structured e => PVSim.Round23.Provenance.eventOrigin k j e

def ledger (x : Public) (H : Hash) (k : Nat) : Nat → List EEvent → List Read
  | _,[] => []
  | j,e::es => ((eventReads x H e).map fun av => ⟨av.1,av.2,eventOrigin k j e⟩) ++
      ledger x H k (j+1) es

/-- Relocate only ABSOLUTE references; leaf position and node level/index stay.
    These are structured-event counts, not erased/read counts. -/
def relocate (n : Nat) : SEvent → SEvent
  | .buildNode id t l i le re a b v p c o => .buildNode id t l i (n+le) (n+re) a b v p c o
  | .treeBuilt id t h j r => .treeBuilt id t h (n+j) r
  | e => e

theorem relocate_erases (n : Nat) (e : SEvent) : (relocate n e).erase = e.erase := by
  cases e <;> rfl

def input (attempt : Nat) (r : Ready) : PModel.Input := ⟨attempt,r.payload,r.c1Salt⟩
structure Joined where
  coins : Coins
  store : Store
  events : List EEvent
  outcome : Outcome

/-- All failed prelude reads retained; C1 starts only on the Accepted arm. -/
def join (x : Public) (H : Hash) (attempt : Nat) (coins : Coins) (p : Result)
    (height : Nat := 18) : Joined :=
  let before := p.trace.map EEvent.read
  let after := match p.outcome with
    | .Rejected _ => []
    | .Accepted r => (PModel.run x H (input attempt r) height).events.map
        (fun e => .structured (relocate before.length e))
  ⟨coins,p.store,before ++ after,p.outcome⟩

def runAttempt (st : Statement) (w : Witness) (coins : Coins) (H : Hash) (enc : Encoder)
    (available : Fin 16 → Bool) (store : Store) (attempt : Nat) : Joined :=
  join st.pub H attempt coins (prelude st w coins H enc available store) 18

/-- Data readback uses exactly slice 1's Input, not supplied labels or salts. -/
theorem input_readback (a : Nat) (r : Ready) :
    (input a r).payload = r.payload ∧ (input a r).salt = r.c1Salt := ⟨rfl,rfl⟩

theorem join_exact (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (h : Nat) :
    (join x H a c p h).events = p.trace.map EEvent.read ++
      match p.outcome with
      | .Rejected _ => []
      | .Accepted r =>
        (PModel.closed x H (input a r) h (PModel.foldRow x H (input a r) h 0) h ++
          [SEvent.treeBuilt (PModel.id (input a r)) .C1 h (PModel.offset h h)
            (PModel.foldRow x H (input a r) h 0),
           SEvent.ordinary (.query (.start (PModel.foldRow x H (input a r) h 0))
            (H (frameAddress x (.start (PModel.foldRow x H (input a r) h 0))))
            false true (PModel.foldRow x H (input a r) h 0,[]))]).map
          (fun e => .structured (relocate p.trace.length e)) := by
  cases hp : p.outcome <;> simp [join,hp,PModel.events_exact]

/-- Generic index relocation applies to leaf receipts, nodes and markers. -/
theorem lookup_shift (before : Trace) (es : List SEvent) (j : Nat) :
    (before.map EEvent.read ++ es.map (fun e => EEvent.structured (relocate before.length e)))[before.length+j]? =
      (es[j]?).map (fun e => EEvent.structured (relocate before.length e)) := by
  simp [List.getElem?_append, List.getElem?_map]

theorem receipt_shift (before : Trace) (es : List SEvent) (prior later : List SEvent)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (he : es = prior ++ .commit t l v p c o :: later) :
    ((before.map EEvent.read) ++ es.map (fun e => EEvent.structured (relocate before.length e)))[before.length+prior.length]? =
      some (.structured (.commit t l v p c o)) := by
  rw [lookup_shift,he]
  simp [relocate]

theorem node_shift (before : Trace) (es prior later : List SEvent)
    (id : CommitmentId) (t : Tree) (level index le re : Nat) (l r v : State)
    (p c : Bool) (o : State × List Bytes)
    (he : es = prior ++ .buildNode id t level index le re l r v p c o :: later) :
    (before.map EEvent.read ++ es.map (fun e => EEvent.structured (relocate before.length e)))[before.length+prior.length]? =
      some (.structured (.buildNode id t level index (before.length+le) (before.length+re) l r v p c o)) := by
  rw [lookup_shift,he]
  simp [relocate]

/-- Specific top-node position and completion marker reference shift together. -/
theorem root_shift (x : Public) (H : Hash) (d : PModel.Input) (before : Trace) (h : Nat) :
    (before.map EEvent.read ++ (PModel.run x H d (h+1)).events.map
      (fun e => EEvent.structured (relocate before.length e)))[before.length+PModel.offset (h+1) (h+1)]? =
        some (.structured (relocate before.length (PModel.nodeEvent x H d (h+1) h (PModel.foldRow x H d h) 0))) := by
  rw [lookup_shift,PModel.root_event_at]
  rfl

theorem completion_shift (n : Nat) (id : CommitmentId) (t : Tree) (h j : Nat) (r : State) :
    relocate n (.treeBuilt id t h j r) = .treeBuilt id t h (n+j) r := rfl

theorem join_hash (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (h : Nat) :
    ∀ e ∈ (join x H a c p h).events, ∀ av ∈ eventReads x H e, av.2 = H av.1 := by
  intro e he av hav
  simp only [join,List.mem_append,List.mem_map] at he
  rcases he with ⟨f,_,rfl⟩ | he
  · simp only [eventReads,List.mem_singleton] at hav
    subst av
    rfl
  · cases hp : p.outcome with
    | Rejected why => simp [hp] at he
    | Accepted r =>
      simp only [hp,List.mem_map] at he
      obtain ⟨q,hq,rfl⟩ := he
      exact PModel.reads_hash x H (input a r) h q hq av (by simpa [eventReads,relocate_erases] using hav)

/-- Ordinary frames need their own exclusive Reuse definition: the old Reuse
    includes ALL ordinary origins, including the wanted ordinary origin itself. -/
def ExtendedReuse (wanted found : Origin) : Prop := found ≠ wanted ∧ ¬ Outside found

theorem ordinary_classification (k j : Nat) (found : Origin) :
    (Owned (.ordinary k j) found ∨ ExtendedReuse (.ordinary k j) found ∨ Outside found) ∧
    ¬ (Owned (.ordinary k j) found ∧ ExtendedReuse (.ordinary k j) found) ∧
    ¬ (Owned (.ordinary k j) found ∧ Outside found) ∧
    ¬ (ExtendedReuse (.ordinary k j) found ∧ Outside found) := by
  by_cases ho : Outside found
  · have hn : found ≠ .ordinary k j := by rintro rfl; simpa [Outside] using ho
    simp [Owned,ExtendedReuse,ho,hn]
  · by_cases he : found = .ordinary k j
    · subst found; simp [Owned,ExtendedReuse,Outside]
    · simp [Owned,ExtendedReuse,ho,he]

theorem first_present (rs : List Read) (r : Read) (hr : r ∈ rs) :
    ∃ q, first rs r.address = some q := by
  induction rs with
  | nil => simp at hr
  | cons a rest ih =>
    by_cases eq : a.address = r.address
    · exact ⟨a,by simp [first,eq]⟩
    · have mem : r ∈ rest := by
        rcases List.mem_cons.mp hr with h | h
        · subst a; exact False.elim (eq rfl)
        · exact h
      obtain ⟨q,hq⟩ := ih mem
      exact ⟨q,by simp [first,eq,hq]⟩

theorem ledger_append (x : Public) (H : Hash) (k j : Nat) (es fs : List EEvent) :
    ledger x H k j (es ++ fs) = ledger x H k j es ++ ledger x H k (j+es.length) fs := by
  induction es generalizing j with
  | nil => simp [ledger]
  | cons e es ih => simp [ledger,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Every actual prelude read in ONE call has a first chronological definer;
    arbitrary earlier reads / collisions remain allowed. Ownership includes k,j. -/
theorem prelude_origin (x : Public) (H : Hash) (k : Nat) (before after : List EEvent) (f : ExtraFrame) :
    ∃ q, first (ledger x H k 0 (before ++ .read f :: after)) f.address = some q ∧
      FirstAt (ledger x H k 0 (before ++ .read f :: after)) f.address q ∧
      (Owned (.ordinary k before.length) q.origin ∨
        ExtendedReuse (.ordinary k before.length) q.origin ∨ Outside q.origin) ∧
      ¬ (Owned (.ordinary k before.length) q.origin ∧ ExtendedReuse (.ordinary k before.length) q.origin) ∧
      ¬ (Owned (.ordinary k before.length) q.origin ∧ Outside q.origin) ∧
      ¬ (ExtendedReuse (.ordinary k before.length) q.origin ∧ Outside q.origin) := by
  have mem : (⟨f.address,answer H f,.ordinary k before.length⟩ : Read) ∈
      ledger x H k 0 (before ++ .read f :: after) := by
    rw [ledger_append]
    simp [ledger,eventReads,eventOrigin]
  obtain ⟨q,hq⟩ := first_present _ _ mem
  exact ⟨q,hq,(first_spec _ _ _).mp hq,ordinary_classification k before.length q.origin⟩

/-- Instantiates the origin theorem at every actual prelude read of the join. -/
theorem join_prelude_origin (x : Public) (H : Hash) (k a : Nat) (coins : Coins)
    (p : Result) (height : Nat) (f : ExtraFrame) (hf : f ∈ p.trace) :
    ∃ j q, first (ledger x H k 0 (join x H a coins p height).events) f.address = some q ∧
      FirstAt (ledger x H k 0 (join x H a coins p height).events) f.address q ∧
      (Owned (.ordinary k j) q.origin ∨ ExtendedReuse (.ordinary k j) q.origin ∨ Outside q.origin) ∧
      ¬ (Owned (.ordinary k j) q.origin ∧ ExtendedReuse (.ordinary k j) q.origin) ∧
      ¬ (Owned (.ordinary k j) q.origin ∧ Outside q.origin) ∧
      ¬ (ExtendedReuse (.ordinary k j) q.origin ∧ Outside q.origin) := by
  obtain ⟨bs,aft,he⟩ := List.mem_iff_append.mp hf
  let tail := match p.outcome with
    | .Rejected _ => []
    | .Accepted r => (PModel.run x H (input a r) height).events.map
        (fun e => EEvent.structured (relocate p.trace.length e))
  have eq : (join x H a coins p height).events =
      bs.map EEvent.read ++ .read f :: (aft.map EEvent.read ++ tail) := by
    simp only [join,List.length_map]
    change p.trace.map EEvent.read ++ tail = _
    rw [he]
    simp [List.map_append,List.append_assoc]
  rw [eq]
  exact ⟨(bs.map EEvent.read).length,prelude_origin x H k (bs.map EEvent.read) (aft.map EEvent.read ++ tail) f⟩

/-- Accepted data comes from the reached streams and the named encoder function;
    this is not an oracle-labelled or desired-output Input supplied as a premise. -/
theorem material_readback (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) (r : Ready)
    (hr : (material H enc w c s store).outcome = .Accepted r) :
    ∃ ms ds,
      (stream H false (answer H (maskFrame c s.root)) 21375 initial).value = some ms ∧
      (stream H true (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c s.root)))) 4096 initial).value = some ds ∧
      r.payload = enc w ⟨ms⟩ ds ∧
      r.c1Salt = (fun i => answer H (saltFrame H c s.saltSeed 0x71 i)) ∧
      r.c2Salt = (fun i => answer H (saltFrame H c s.saltSeed 0xf1 i)) := by
  unfold material at hr
  dsimp only at hr
  split at hr
  · contradiction
  · rename_i ms hm
    split at hr
    · contradiction
    · rename_i ds hd
      cases hr
      exact ⟨ms,ds,hm,hd,rfl,rfl,rfl⟩

/-- Frame agreement with the byte grammar required by the consuming lane. -/
theorem leaf_frame (x : Public) (tag : Fin 256) (payload : Bytes) (salt : State) :
    frameAddress x (.leaf tag payload salt) = [0x10,tag] ++ payload ++ bytes salt := rfl

theorem binary_frame (x : Public) (l r : State) :
    frameAddress x (.node l r) = [0x12] ++ bytes l ++ [0xFF] ++ bytes r := rfl

/-- Counterexample: unchanged Reuse is not disjoint for ordinary ownership. -/
theorem old_ordinary_overlap (k j : Nat) :
    Owned (.ordinary k j) (.ordinary k j) ∧ Reuse (.ordinary k j) (.ordinary k j) := by
  exact ⟨rfl,Or.inl ⟨k,j,rfl⟩⟩

#print axioms relocate_erases
#print axioms input_readback
#print axioms join_exact
#print axioms lookup_shift
#print axioms node_shift
#print axioms join_prelude_origin
#print axioms material_readback
#print axioms leaf_frame
#print axioms binary_frame
#print axioms receipt_shift
#print axioms root_shift
#print axioms completion_shift
#print axioms join_hash
#print axioms ordinary_classification
#print axioms first_present
#print axioms ledger_append
#print axioms prelude_origin
#print axioms old_ordinary_overlap
end PVSim.PreludeJoin
end
