import HonestPreludeJoin

/- Authored slice at aee17fea8c4c1a015fe04de70cef1a283be2519e.
   Arithmetic/encoding functions are explicit data interfaces, not contracts.
   No emitted file or mirrored carrier is changed. -/
set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace PVSim.Semantic
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired
open AspisRR.Fixed (semanticAbsorbAddress saltedLeafAddress nodeAddress)
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

abbrev Q := Fin 4 → Fin 2147483647
def zero : Q := fun _ => 0
def add (a b : Q) : Q := fun i => ⟨(a i + b i) % 2147483647, Nat.mod_lt _ (by omega)⟩
def sum (vs : List Q) : Q := vs.foldl add zero
/-- Little endian rank; four low base-P digits, sampler.rs:8-60. -/
def rank (s : State) : Nat := (List.range 32).foldr (fun i n => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val + 256*n) 0
def sample (s : State) : Q := fun i =>
  ⟨(rank s / 2147483647^i.val) % 2147483647, Nat.mod_lt _ (by omega)⟩
def wide (q : Q) : Bytes :=
  (List.finRange 4).flatMap (fun i => le (q i).val 4) ++ List.replicate 16 0

structure Step where
  state : State
  value : Q
  events : List EEvent

def query (x : Public) (H : Hash) (f : OwnFrame) : EEvent :=
  .structured (.ordinary (.query f (H (frameAddress x f)) false true (H (frameAddress x f),[])))

def step (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) : Step :=
  let a := OwnFrame.semantic s row tag p
  let absorbed := H (frameAddress x a)
  let b := H (frameAddress x (.challenge absorbed))
  ⟨H (frameAddress x (.advance absorbed)),sample b,
    [query x H a, query x H (.challenge absorbed), query x H (.advance absorbed)]⟩

/-- Independent operand equation: advance does not chain from the squeeze. -/
theorem step_frames (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (step x H s row tag p).events =
      [query x H (.semantic s row tag p),
       query x H (.challenge (H (semanticAbsorbAddress s row tag p))),
       query x H (.advance (H (semanticAbsorbAddress s row tag p)))] := by
  simp [step,frameAddress]

theorem query_hash (x : Public) (H : Hash) (f : OwnFrame) :
    ∀ av ∈ PreludeJoin.eventReads x H (query x H f), av.2 = H av.1 := by
  simp [query,PreludeJoin.eventReads,SEvent.erase,PVSim.Round23.eventReads]

theorem step_hash (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    ∀ e ∈ (step x H s row tag p).events, ∀ av ∈ PreludeJoin.eventReads x H e, av.2 = H av.1 := by
  simp only [step,List.mem_cons,List.not_mem_nil,or_false]
  intro e he
  rcases he with rfl | rfl | rfl <;> exact query_hash _ _ _

/-- Reuse the slice-1 counted build by a leaf-domain substitution. It leaves
    binary parent addresses unchanged. No oracle property is presumed. -/
def c2Address : Bytes → Bytes
  | a::rest => if a = 0x10 then
      match rest with
      | b::tail => if b = 0x71 then 0x10::0xf1::tail else a::rest
      | [] => [a]
    else a::rest
  | [] => []

def c2Hash (H : Hash) : Hash := fun a => H (c2Address a)
def c2Id (d : PModel.Input) : CommitmentId := ⟨d.attempt,1⟩
def c2Leaf (l : Leaf) : Leaf := { l with instanceId := ⟨l.instanceId.attempt,1⟩, tag := 0xf1 }
def c2Event : SEvent → SEvent
  | .commit _ l v p c o => .commit .C2 (c2Leaf l) v p c o
  | .buildNode id _ l i le re a b v p c o => .buildNode ⟨id.attempt,1⟩ .C2 l i le re a b v p c o
  | .treeBuilt id _ h j r => .treeBuilt ⟨id.attempt,1⟩ .C2 h j r
  | e => e

def root (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) : State :=
  PModel.foldRow x (c2Hash H) d h 0

def tree (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) : List SEvent :=
  let b := PModel.build x (c2Hash H) d h (root x H d h) h
  b.2.map c2Event ++ [.treeBuilt (c2Id d) .C2 h (PModel.offset h h) (b.1 0)]

def treeClosed (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) : List SEvent :=
  (PModel.closed x (c2Hash H) d h (root x H d h) h).map c2Event ++
    [.treeBuilt (c2Id d) .C2 h (PModel.offset h h) (root x H d h)]

theorem tree_exact (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    tree x H d h = treeClosed x H d h := by
  simp [tree,treeClosed,PModel.build_exact,root]

theorem ids_distinct (a : Nat) (r : Ready) (d : PModel.Input) :
    PModel.id (input a r) ≠ c2Id d := by
  simp [PModel.id,input,c2Id]

theorem c2_leaf_hash (x : Public) (H : Hash) (d : PModel.Input) (r : State) (i : Nat) :
    PModel.HashSound x H (c2Event (PModel.leafEvent x (c2Hash H) d r i)) := by
  simp [PModel.HashSound,c2Event,c2Leaf,PModel.leafEvent,PModel.leaf,
    SEvent.erase,PVSim.Round23.eventReads,PModel.leafWord,
    frameAddress,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,c2Hash,c2Address]

theorem c2_node_hash (x : Public) (H : Hash) (d : PModel.Input) (h l i : Nat) (row : PModel.Row) :
    PModel.HashSound x H (c2Event (PModel.nodeEvent x (c2Hash H) d h l row i)) := by
  simp [PModel.HashSound,c2Event,PModel.nodeEvent,SEvent.erase,PVSim.Round23.eventReads,
    PModel.parentRow,frameAddress,nodeAddress,c2Hash,c2Address]

theorem tree_hash (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    ∀ e ∈ tree x H d h, PModel.HashSound x H e := by
  rw [tree_exact]
  simp only [treeClosed,PModel.closed,List.map_append,List.mem_append,List.mem_map,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  intro e he
  rcases he with (⟨_,⟨i,_,rfl⟩,rfl⟩ | ⟨_,⟨l,_,i,_,rfl⟩,rfl⟩) | rfl
  · exact c2_leaf_hash _ _ _ _ _
  · exact c2_node_hash _ _ _ _ _ _ _
  · simp [PModel.HashSound,SEvent.erase]

theorem c2_built_root (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    root x H d h ∈ PModel.builtRoots (tree x H d h) := by
  rw [tree_exact]
  simp [treeClosed,PModel.builtRoots,List.filterMap_append]

/-- Arithmetic source cuts. Functions compute data; none contains a desired
    event/readback conclusion. Helper failure preserves the ActivePole/Public distinction. -/
inductive HelperError where | activePole | publicError
abbrev Helper := Q → Q → Except HelperError (List Q)
abbrev Pad := List Q → Except Unit (List Q)
abbrev EncodeC2 := Ready → List Q → Nat → Bytes
abbrev MaskSum := Ready → List Q → Q

inductive Stop where
  | prelude (why : Rejection)
  | helper (why : HelperError)
  | padding
  | helperLength
  | helperSum

structure Success where
  lambda : Q
  chi : Q
  later : List Q
  helper : List Q
  c2 : State
  state : State
  nextRow : Nat

inductive Outcome where | stopped (why : Stop) | success (data : Success)
structure Run where
  coins : Coins
  store : Store
  events : List EEvent
  outcome : Outcome

/-- Sequential row loop, retaining every reached triple. -/
structure Rows where
  state : State
  values : List Q
  events : List EEvent
  nextRow : Nat

def rows (x : Public) (H : Hash) (payload : Nat → Fin 256 × Bytes) :
    Nat → Nat → State → Rows
  | row,0,s => ⟨s,[],[],row⟩
  | row,n+1,s =>
    let z := step x H s row (payload row).1 (payload row).2
    let tail := rows x H payload (row+1) n z.state
    ⟨tail.state,z.value::tail.values,z.events ++ tail.events,tail.nextRow⟩

/-- Independently specified state chain and closed event list. -/
def chain (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (start : Nat) (s : State) : Nat → State
  | 0 => s
  | n+1 => (step x H (chain x H p start s n) (start+n) (p (start+n)).1 (p (start+n)).2).state

theorem chain_shift (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    chain x H p row s (n+1) =
      chain x H p (row+1) (step x H s row (p row).1 (p row).2).state n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    change (step x H (chain x H p row s (n+1)) (row+(n+1)) (p (row+(n+1))).1 (p (row+(n+1))).2).state =
      (step x H (chain x H p (row+1) (step x H s row (p row).1 (p row).2).state n)
        (row+1+n) (p (row+1+n)).1 (p (row+1+n)).2).state
    rw [ih]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def rowClosed (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) : List EEvent :=
  (List.range n).flatMap fun j =>
    (step x H (chain x H p row s j) (row+j) (p (row+j)).1 (p (row+j)).2).events

theorem rows_exact (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    (rows x H p row n s).events = rowClosed x H p row n s := by
  induction n generalizing row s with
  | zero => simp [rows,rowClosed]
  | succ n ih =>
    simp [rows,ih,rowClosed,List.range_succ_eq_map,chain_shift,
      List.flatMap_map,Nat.add_comm,Nat.add_left_comm]
    rfl

theorem rows_next (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    (rows x H p row n s).nextRow = row+n := by
  induction n generalizing row s with
  | zero => rfl
  | succ n ih => simpa [rows,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (row+1) (step x H s row (p row).1 (p row).2).state

theorem rows_hash (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    ∀ e ∈ (rows x H p row n s).events, ∀ av ∈ PreludeJoin.eventReads x H e, av.2 = H av.1 := by
  induction n generalizing row s with
  | zero => simp [rows]
  | succ n ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact step_hash _ _ _ _ _ _ e he
    · exact ih _ _ e he

def initialState (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) : State :=
  H (frameAddress x (.start (PModel.foldRow x H (input a r) h 0)))
def first (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) : Step :=
  step x H (initialState x H a r h) 0 0 []
def second (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) : Step :=
  step x H (first x H a r h).state 1 0 []
def beforeHelper (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready) (h : Nat) : List EEvent :=
  (join x H a c p h).events ++ (first x H a r h).events ++ (second x H a r h).events

def c2Input (a : Nat) (r : Ready) (hs : List Q) (enc : EncodeC2) : PModel.Input :=
  ⟨a,enc r hs,r.c2Salt⟩
def payloads (r : State) (mask : Q) (row : Nat) : Fin 256 × Bytes :=
  if row = 2 then (1,bytes r) else if row = 14 then (3,wide mask) else (0,[])

def finish (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) (enc : EncodeC2)
    (mask : MaskSum) (hs : List Q) (before : List EEvent) : List EEvent × Success :=
  let d := c2Input a r hs enc
  let b := tree x H d h
  let z := rows x H (payloads (root x H d h) (mask r hs)) 2 13 (second x H a r h).state
  (before ++ b.map (fun e => .structured (relocate before.length e)) ++ z.events,
    ⟨(first x H a r h).value,(second x H a r h).value,z.values,hs,root x H d h,z.state,z.nextRow⟩)

/-- Both helper and sum cuts precede ALL C2 reads; failed prefixes survive. -/
def run (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat := 18) : Run :=
  let j := join x H a c p h
  match p.outcome with
  | .Rejected why => ⟨c,p.store,j.events,.stopped (.prelude why)⟩
  | .Accepted r =>
    let before := beforeHelper x H a c p r h
    let stop := fun why => Run.mk c p.store before (.stopped why)
    match helper (first x H a r h).value (second x H a r h).value with
    | .error why => stop (.helper why)
    | .ok raw => match pad raw with
      | .error _ => stop .padding
      | .ok hs =>
        if hs.length ≠ 1024 then stop .helperLength else
        if sum hs ≠ zero then stop .helperSum else
        let f := finish x H a r h enc mask hs before
        ⟨c,p.store,f.1,.success f.2⟩

/-- Exact early-exit list at the source cut, not an assumption of nonfailure. -/
theorem helper_exit (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready)
    (why : HelperError) (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .error why) :
    (run x H a c p helper pad enc mask h).events = beforeHelper x H a c p r h := by
  simp [run,hp,hh]

theorem prelude_exit (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (why : Rejection)
    (hp : p.outcome = .Rejected why) :
    (run x H a c p helper pad enc mask h).events = p.trace.map EEvent.read := by
  simp [run,hp,join]

/-- Uniform post-helper cuts, using the actual computed pad and sum. -/
def Cut (pad : Pad) (raw : List Q) : Prop :=
  (∃ u, pad raw = .error u) ∨ (∃ hs, pad raw = .ok hs ∧ (hs.length ≠ 1024 ∨ sum hs ≠ zero))

theorem checked_exit (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready) (raw : List Q)
    (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .ok raw)
    (hc : Cut pad raw) :
    (run x H a c p helper pad enc mask h).events = beforeHelper x H a c p r h := by
  rcases hc with ⟨u,hu⟩ | ⟨hs,hsEq,hn | hz⟩
  · simp [run,hp,hh,hu]
  · simp [run,hp,hh,hsEq,hn]
  · by_cases hl : hs.length = 1024 <;> simp [run,hp,hh,hsEq,hz,hl]

/-- Success event equation expands the tree and the row loop independently. -/
theorem success_events (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready) (raw hs : List Q)
    (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .ok raw)
    (hd : pad raw = .ok hs) (hl : hs.length = 1024) (hz : sum hs = zero) :
    (run x H a c p helper pad enc mask h).events =
      beforeHelper x H a c p r h ++
      (treeClosed x H (c2Input a r hs enc) h).map
        (fun e => .structured (relocate (beforeHelper x H a c p r h).length e)) ++
      rowClosed x H (payloads (root x H (c2Input a r hs enc) h) (mask r hs)) 2 13
        (second x H a r h).state := by
  simp [run,hp,hh,hd,hl,hz,finish,tree_exact,rows_exact]

theorem finish_next (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) (enc : EncodeC2)
    (mask : MaskSum) (hs : List Q) (before : List EEvent) :
    (finish x H a r h enc mask hs before).2.nextRow = 15 := by
  simp [finish,rows_next]

/-- Readback is from the two actual squeeze answers (base-P digit map). -/
theorem success_readback (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (v : Success)
    (hv : (run x H a c p helper pad enc mask h).outcome = .success v) :
    ∃ r, p.outcome = .Accepted r ∧
      v.lambda = sample (H (bytes (H (semanticAbsorbAddress (initialState x H a r h) 0 0 [])) ++ [1])) ∧
      v.chi = sample (H (bytes (H (semanticAbsorbAddress (first x H a r h).state 1 0 [])) ++ [1])) ∧
      v.nextRow = 15 := by
  unfold run at hv
  split at hv
  · contradiction
  · rename_i r hp
    dsimp only at hv
    split at hv
    · contradiction
    · split at hv
      · contradiction
      · split at hv
        · contradiction
        · split at hv
          · contradiction
          · injection hv with he
            subst v
            exact ⟨r,hp,rfl,rfl,finish_next _ _ _ _ _ _ _ _ _⟩

/-- Read erasure commutes with relocation; imported join is reused intact. -/
theorem run_hash (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) :
    ∀ e ∈ (run x H a c p helper pad enc mask h).events,
      ∀ av ∈ PreludeJoin.eventReads x H e, av.2 = H av.1 := by
  have hb : ∀ r, ∀ e ∈ beforeHelper x H a c p r h,
      ∀ av ∈ PreludeJoin.eventReads x H e, av.2 = H av.1 := by
    intro r e he
    simp only [beforeHelper,List.mem_append] at he
    rcases he with (he | he) | he
    · exact join_hash _ _ _ _ _ _ e he
    · exact step_hash _ _ _ _ _ _ e he
    · exact step_hash _ _ _ _ _ _ e he
  unfold run
  split
  · exact join_hash x H a c p h
  · rename_i r hp
    dsimp only
    split
    · exact hb r
    · split
      · exact hb r
      · rename_i hs hd
        split
        · exact hb r
        · split
          · exact hb r
          · intro e he av hav
            simp only [finish,List.mem_append,List.mem_map] at he
            rcases he with (he | ⟨q,hq,rfl⟩) | he
            · exact hb r e he av hav
            · exact tree_hash _ _ _ _ q hq av (by simpa [PreludeJoin.eventReads,relocate_erases] using hav)
            · exact rows_hash _ _ _ _ _ _ e he av hav

/-- Source-compatible padding check, offered as a concrete Pad implementation.
    Active-row extraction is data from the compiled trace, not a no-pole premise. -/
structure Padding where
  active : Fin 1024 → Bool
  values : Fin 1024 → Q

def applyPadding (p : Padding) (raw : List Q) : Except Unit (List Q) :=
  if raw.length ≠ 1024 ∨
      (∃ i, p.active i = true ∧ p.values i ≠ zero) ∨
      sum ((List.finRange 1024).filterMap (fun i => if p.active i then none else some (p.values i))) ≠ zero then
    .error ()
  else .ok (raw.zipWith add ((List.finRange 1024).map p.values))

/-- Natural-number closed forms are symbolic; no concrete tree normalization. -/
theorem offset_mono (h l n : Nat) (hl : l ≤ n) : PModel.offset h l ≤ PModel.offset h n := by
  induction n with
  | zero => have he : l = 0 := by omega
            subst l; exact Nat.le_refl _
  | succ n ih =>
    by_cases hn : l ≤ n
    · exact Nat.le_trans (ih hn) (by simp only [PModel.offset]; omega)
    · have he : l = n+1 := by omega
      subst l; exact Nat.le_refl _

theorem closed_leaf_at (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) (r : State)
    (n i : Nat) (hi : i < PModel.width h 0) :
    (PModel.closed x H d h r n)[i]? = some (PModel.leafEvent x H d r i) := by
  simp [PModel.closed,List.getElem?_append,hi]

theorem closed_node_at (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) (r : State)
    (n l i : Nat) (hl : l < n) (hi : i < PModel.width h (l+1)) :
    (PModel.closed x H d h r n)[PModel.offset h (l+1)+i]? =
      some (PModel.nodeEvent x H d h l (PModel.foldRow x H d l) i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [PModel.closed_succ]
    by_cases hn : l < n
    · have hb : PModel.offset h (l+1)+i < PModel.offset h (n+1) := by
        have hm := offset_mono h (l+2) (n+1) (by omega)
        have hk : PModel.offset h (l+2) = PModel.offset h (l+1) + PModel.width h (l+1) := rfl
        omega
      simp only [List.getElem?_append,PModel.closed_length]
      rw [ite_eq_left hb]
      exact ih hn
    · have he : l = n := by omega
      subst l
      simp [List.getElem?_append,PModel.closed_length,hi]

/-- Generic relocation with an arbitrary EEvent prefix and retained suffix. -/
theorem placed_at (before after : List EEvent) (es : List SEvent) (j : Nat) (e : SEvent)
    (hj : es[j]? = some e) :
    (before ++ es.map (fun q => EEvent.structured (relocate before.length q)) ++ after)[before.length+j]? =
      some (.structured (relocate before.length e)) := by
  have hb : j < es.length := List.getElem?_eq_some_iff.mp hj |>.1
  have hv := (List.getElem?_eq_some_iff.mp hj).2
  simp [List.getElem?_append,List.getElem?_map,hb,hv]

/-- Leaf receipt positions, retaining salt, payload and instance identity. -/
theorem c2_receipt_at (x : Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (before after : List EEvent) (hi : i < PModel.width h 0) :
    (before ++ (tree x H d h).map (fun q => .structured (relocate before.length q)) ++ after)[before.length+i]? =
      some (.structured (.commit .C2 (c2Leaf (PModel.leaf x (c2Hash H) d (root x H d h) i))
        (PModel.leafWord x (c2Hash H) d i) false false (root x H d h,[]))) := by
  have hj : (tree x H d h)[i]? = some (c2Event (PModel.leafEvent x (c2Hash H) d (root x H d h) i)) := by
    rw [tree_exact]
    have he := closed_leaf_at x (c2Hash H) d h (root x H d h) h i hi
    have hb : i < (PModel.closed x (c2Hash H) d h (root x H d h) h).length :=
      List.getElem?_eq_some_iff.mp he |>.1
    simp [treeClosed,List.getElem?_append,List.getElem?_map,hb,(List.getElem?_eq_some_iff.mp he).2]
  simpa [c2Event,PModel.leafEvent,relocate] using placed_at before after _ _ _ hj

/-- Parent positions and BOTH absolute child references relocate together. -/
theorem c2_node_at (x : Public) (H : Hash) (d : PModel.Input) (h l i : Nat)
    (before after : List EEvent) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (before ++ (tree x H d h).map (fun q => .structured (relocate before.length q)) ++ after)[before.length+(PModel.offset h (l+1)+i)]? =
      some (.structured (relocate before.length (c2Event
        (PModel.nodeEvent x (c2Hash H) d h l (PModel.foldRow x (c2Hash H) d l) i)))) := by
  apply placed_at
  rw [tree_exact]
  have he := closed_node_at x (c2Hash H) d h (root x H d h) h l i hl hi
  have hb : PModel.offset h (l+1)+i < (PModel.closed x (c2Hash H) d h (root x H d h) h).length :=
    List.getElem?_eq_some_iff.mp he |>.1
  simp [treeClosed,List.getElem?_append,List.getElem?_map,hb,(List.getElem?_eq_some_iff.mp he).2]

/-- Positive-height root is an actual last buildNode answer. -/
theorem c2_root_answer (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (before after : List EEvent) :
    (before ++ (tree x H d (h+1)).map (fun q => .structured (relocate before.length q)) ++ after)[before.length+PModel.offset (h+1) (h+1)]? =
      some (.structured (.buildNode (c2Id d) .C2 h 0
        (before.length+PModel.offset (h+1) h) (before.length+(PModel.offset (h+1) h+1))
        (PModel.foldRow x (c2Hash H) d h 0) (PModel.foldRow x (c2Hash H) d h 1)
        (root x H d (h+1)) false false (PModel.foldRow x (c2Hash H) d h 0,[]))) := by
  simpa [PModel.nodeEvent,c2Event,relocate,c2Id,root,PModel.foldRow,
    PModel.parentRow,PModel.id] using c2_node_at x H d (h+1) h 0 before after (by omega) (by simp [PModel.width])

/-- The same indexed formula for C1, with slice-2 prefix length. -/
theorem c1_node_at (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready)
    (h l i : Nat) (hp : p.outcome = .Accepted r) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (join x H a c p h).events[p.trace.length+(PModel.offset h (l+1)+i)]? =
      some (.structured (relocate p.trace.length
        (PModel.nodeEvent x H (input a r) h l (PModel.foldRow x H (input a r) l) i))) := by
  simp only [join,hp,List.length_map]
  rw [lookup_shift]
  rw [PModel.events_exact]
  have he := closed_node_at x H (input a r) h (PModel.foldRow x H (input a r) h 0) h l i hl hi
  have hb := List.getElem?_eq_some_iff.mp he |>.1
  simp [List.getElem?_append,hb,(List.getElem?_eq_some_iff.mp he).2]

/-- Read counts count erasure, not ghost completion events. -/
def readCount (x : Public) (H : Hash) (es : List EEvent) : Nat :=
  (es.flatMap (PreludeJoin.eventReads x H)).length

theorem readCount_append (x : Public) (H : Hash) (es fs : List EEvent) :
    readCount x H (es ++ fs) = readCount x H es + readCount x H fs := by
  simp [readCount,List.flatMap_append]

theorem step_count (x : Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    readCount x H (step x H s row tag p).events = 3 := by
  simp [readCount,step,query,PreludeJoin.eventReads,SEvent.erase,PVSim.Round23.eventReads]

theorem rows_count (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes) (row n : Nat) (s : State) :
    readCount x H (rows x H p row n s).events = 3*n := by
  induction n generalizing row s with
  | zero => simp [rows,readCount]
  | succ n ih => simp [rows,readCount_append,step_count,ih]; omega

theorem count_ones (x : Public) (H : Hash) (es : List EEvent)
    (he : ∀ e ∈ es, (PreludeJoin.eventReads x H e).length = 1) :
    readCount x H es = es.length := by
  induction es with
  | nil => simp [readCount]
  | cons e es ih =>
    simp only [readCount,List.flatMap_cons,List.length_append,List.length_cons]
    rw [he e (by simp)]
    have ht := ih (fun q hq => he q (by simp [hq]))
    unfold readCount at ht
    omega

theorem c2_closed_count (x : Public) (H : Hash) (d : PModel.Input) (h shift : Nat) :
    readCount x H ((PModel.closed x (c2Hash H) d h (root x H d h) h).map
      (fun e => .structured (relocate shift (c2Event e)))) = PModel.offset h (h+1) := by
  rw [count_ones]
  · simp [PModel.closed_length]
  · intro e he
    simp only [List.mem_map,PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap] at he
    rcases he with ⟨q, (⟨i,_,rfl⟩ | ⟨l,_,i,_,rfl⟩),rfl⟩
    · simp [PreludeJoin.eventReads,relocate,c2Event,c2Leaf,PModel.leafEvent,
        PModel.leaf,SEvent.erase,PVSim.Round23.eventReads]
    · simp [PreludeJoin.eventReads,relocate,c2Event,PModel.nodeEvent,
        SEvent.erase,PVSim.Round23.eventReads]

theorem tree_count (x : Public) (H : Hash) (d : PModel.Input) (h shift : Nat) :
    readCount x H ((tree x H d h).map (fun e => .structured (relocate shift e))) =
      PModel.offset h (h+1) := by
  rw [tree_exact]
  simp only [treeClosed,List.map_append,List.map_map,List.map_cons,List.map_nil,readCount_append]
  rw [show readCount x H ((PModel.closed x (c2Hash H) d h (root x H d h) h).map
    ((fun e => EEvent.structured (relocate shift e)) ∘ c2Event)) = PModel.offset h (h+1) from
      c2_closed_count x H d h shift]
  simp [readCount,PreludeJoin.eventReads,relocate,SEvent.erase]

theorem before_count (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready) (h : Nat) :
    readCount x H (beforeHelper x H a c p r h) = readCount x H (join x H a c p h).events + 6 := by
  simp [beforeHelper,readCount_append,first,second,step_count,Nat.add_assoc]

theorem finish_count (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) (enc : EncodeC2)
    (mask : MaskSum) (hs : List Q) (before : List EEvent) :
    readCount x H (finish x H a r h enc mask hs before).1 =
      readCount x H before + PModel.offset h (h+1) + 39 := by
  simp [finish,readCount_append,tree_count,rows_count,Nat.add_assoc]

theorem offset_full (h : Nat) : PModel.offset h (h+1) + 1 = 2^(h+1) := by
  have inv : ∀ n, n ≤ h → PModel.offset h n + 2*PModel.width h n = 2^(h+1) := by
    intro n
    induction n with
    | zero => intro _; simp [PModel.offset,PModel.width,Nat.pow_succ,Nat.mul_comm]
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hw : PModel.width h n = 2*PModel.width h (n+1) := by
        unfold PModel.width
        rw [show h-n = h-(n+1)+1 by omega,Nat.pow_succ]
        omega
      change PModel.offset h n + PModel.width h n + 2*PModel.width h (n+1) = _
      omega
  have hi := inv h (Nat.le_refl h)
  have hw : PModel.width h h = 1 := by simp [PModel.width]
  change PModel.offset h h + PModel.width h h + 1 = _
  rw [hw] at hi ⊢
  omega

theorem height18_reads : PModel.offset 18 19 = 524287 := by
  have hi : PModel.offset 18 19 + 1 = 524287 + 1 :=
    (offset_full 18).trans (by norm_num)
  exact Nat.add_right_cancel hi

/-- Exact read increment on successful slice 3: 524287 C2 + 45 semantic. -/
theorem added_reads_general (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (v : Success)
    (hv : (run x H a c p helper pad enc mask h).outcome = .success v) :
    readCount x H (run x H a c p helper pad enc mask h).events =
      readCount x H (join x H a c p h).events + PModel.offset h (h+1) + 45 := by
  cases hp : p.outcome with
  | Rejected why => simp [run,hp] at hv
  | Accepted r =>
    cases hh : helper (first x H a r h).value (second x H a r h).value with
    | error why => simp [run,hp,hh] at hv
    | ok raw =>
      cases hd : pad raw with
      | error u => simp [run,hp,hh,hd] at hv
      | ok hs =>
        by_cases hl : hs.length = 1024
        · by_cases hz : sum hs = zero
          · have he : (run x H a c p helper pad enc mask h).events =
                (finish x H a r h enc mask hs (beforeHelper x H a c p r h)).1 := by
              simp [run,hp,hh,hd,hl,hz]
            rw [he,finish_count,before_count]
            omega
          · simp [run,hp,hh,hd,hl,hz] at hv
        · simp [run,hp,hh,hd,hl] at hv

/-- Fixed-height numerical corollary; the execution cases stay symbolic. -/
theorem added_reads (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (v : Success)
    (hv : (run x H a c p helper pad enc mask 18).outcome = .success v) :
    readCount x H (run x H a c p helper pad enc mask 18).events =
      readCount x H (join x H a c p 18).events + 524332 := by
  have he := added_reads_general x H a c p helper pad enc mask 18 v hv
  rw [height18_reads,Nat.add_assoc] at he
  exact he

/-- Observer restricted to completion markers; no other answer is a built root. -/
def builtRoots (es : List EEvent) : List State := es.filterMap fun e =>
  match e with | .structured (.treeBuilt _ _ _ _ r) => some r | _ => none

theorem finish_built (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat) (enc : EncodeC2)
    (mask : MaskSum) (hs : List Q) (before : List EEvent) :
    (finish x H a r h enc mask hs before).2.c2 ∈
      builtRoots (finish x H a r h enc mask hs before).1 := by
  simp only [finish,tree_exact,treeClosed,List.map_append,List.map_cons,List.map_nil]
  simp [builtRoots,List.filterMap_append,relocate]

/-- Concrete counterexample: a constant oracle permits equal C1/C2 roots
    despite distinct instance identifiers; no root-distinctness premise. -/
theorem constant_fold (x : Public) (s : State) (d : PModel.Input) (n i : Nat) :
    PModel.foldRow x (fun _ => s) d n i = s := by
  cases n <;> rfl

theorem colliding_roots (x : Public) (s : State) (d e : PModel.Input) (h : Nat) :
    PModel.foldRow x (fun _ => s) d h 0 = root x (fun _ => s) e h := by
  change PModel.foldRow x (fun _ => s) d h 0 = PModel.foldRow x (fun _ => s) e h 0
  exact (constant_fold x s d h 0).trans (constant_fold x s e h 0).symm

/-- Concrete entry point: appends to the same prelude/C1 call and uses the
    source padding check. Encoding and row-mask arithmetic remain typed functions. -/
def runAttempt (st : Statement) (w : Witness) (coins : Coins) (H : Hash) (enc1 : Encoder)
    (available : Fin 16 → Bool) (store : Store) (attempt : Nat) (helper : Helper)
    (padding : Padding) (enc2 : EncodeC2) (mask : MaskSum) : Run :=
  run st.pub H attempt coins (prelude st w coins H enc1 available store)
    helper (applyPadding padding) enc2 mask 18

theorem helper_outcome (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready)
    (why : HelperError) (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .error why) :
    (run x H a c p helper pad enc mask h).outcome = .stopped (.helper why) := by
  simp [run,hp,hh]

theorem padding_outcome (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready) (raw : List Q)
    (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .ok raw)
    (hd : pad raw = .error ()) :
    (run x H a c p helper pad enc mask h).outcome = .stopped .padding := by
  simp [run,hp,hh,hd]

theorem length_outcome (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready) (raw hs : List Q)
    (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .ok raw)
    (hd : pad raw = .ok hs) (hl : hs.length ≠ 1024) :
    (run x H a c p helper pad enc mask h).outcome = .stopped .helperLength := by
  simp [run,hp,hh,hd,hl]

theorem sum_outcome (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (r : Ready) (raw hs : List Q)
    (hp : p.outcome = .Accepted r)
    (hh : helper (first x H a r h).value (second x H a r h).value = .ok raw)
    (hd : pad raw = .ok hs) (hl : hs.length = 1024) (hz : sum hs ≠ zero) :
    (run x H a c p helper pad enc mask h).outcome = .stopped .helperSum := by
  simp [run,hp,hh,hd,hl,hz]

theorem success_built_root (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (v : Success)
    (hv : (run x H a c p helper pad enc mask h).outcome = .success v) :
    v.c2 ∈ builtRoots (run x H a c p helper pad enc mask h).events := by
  cases hp : p.outcome with
  | Rejected why => simp [run,hp] at hv
  | Accepted r =>
    cases hh : helper (first x H a r h).value (second x H a r h).value with
    | error why => simp [run,hp,hh] at hv
    | ok raw =>
      cases hd : pad raw with
      | error u => simp [run,hp,hh,hd] at hv
      | ok hs =>
        by_cases hl : hs.length = 1024
        · by_cases hz : sum hs = zero
          · have he : (finish x H a r h enc mask hs (beforeHelper x H a c p r h)).2 = v := by
              simpa [run,hp,hh,hd,hl,hz] using hv
            rw [← he]
            simpa [run,hp,hh,hd,hl,hz] using
              finish_built x H a r h enc mask hs (beforeHelper x H a c p r h)
          · simp [run,hp,hh,hd,hl,hz] at hv
        · simp [run,hp,hh,hd,hl] at hv

theorem c1_receipt_at (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready)
    (h i : Nat) (hp : p.outcome = .Accepted r) (hi : i < PModel.width h 0) :
    (join x H a c p h).events[p.trace.length+i]? =
      some (.structured (PModel.leafEvent x H (input a r) (PModel.foldRow x H (input a r) h 0) i)) := by
  simp only [join,hp,List.length_map]
  rw [lookup_shift,PModel.events_exact]
  have he := closed_leaf_at x H (input a r) h (PModel.foldRow x H (input a r) h 0) h i hi
  have hb := (List.getElem?_eq_some_iff.mp he).1
  simp [List.getElem?_append,hb,(List.getElem?_eq_some_iff.mp he).2,PModel.leafEvent,relocate]

/-- Every stop and success preserves the whole joined prefix. -/
theorem run_extends (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) :
    ∃ suffix, (run x H a c p helper pad enc mask h).events = (join x H a c p h).events ++ suffix := by
  unfold run
  split
  · exact ⟨[],by simp⟩
  · dsimp only
    split
    · exact ⟨_,by simp [beforeHelper,List.append_assoc]; rfl⟩
    · split
      · exact ⟨_,by simp [beforeHelper,List.append_assoc]; rfl⟩
      · split
        · exact ⟨_,by simp [beforeHelper,List.append_assoc]; rfl⟩
        · split
          · exact ⟨_,by simp [beforeHelper,List.append_assoc]; rfl⟩
          · exact ⟨_,by simp [finish,beforeHelper,List.append_assoc]; rfl⟩

theorem prefix_at {α : Type} (before after : List α) (i : Nat) (e : α)
    (he : before[i]? = some e) : (before ++ after)[i]? = some e := by
  have hb := (List.getElem?_eq_some_iff.mp he).1
  simp [List.getElem?_append,hb,(List.getElem?_eq_some_iff.mp he).2]

/-- C1 node receipts remain at the same relocated positions on EVERY later cut. -/
theorem run_c1_node_at (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum)
    (h l i : Nat) (hp : p.outcome = .Accepted r) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (run x H a c p helper pad enc mask h).events[p.trace.length+(PModel.offset h (l+1)+i)]? =
      some (.structured (relocate p.trace.length
        (PModel.nodeEvent x H (input a r) h l (PModel.foldRow x H (input a r) l) i))) := by
  obtain ⟨suffix,he⟩ := run_extends x H a c p helper pad enc mask h
  rw [he]
  exact prefix_at _ _ _ _ (c1_node_at x H a c p r h l i hp hl hi)

theorem c2_completion_at (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (before after : List EEvent) :
    (before ++ (tree x H d h).map (fun q => .structured (relocate before.length q)) ++ after)[before.length+PModel.offset h (h+1)]? =
      some (.structured (.treeBuilt (c2Id d) .C2 h (before.length+PModel.offset h h) (root x H d h))) := by
  have he : (tree x H d h)[PModel.offset h (h+1)]? =
      some (.treeBuilt (c2Id d) .C2 h (PModel.offset h h) (root x H d h)) := by
    rw [tree_exact]
    simp [treeClosed,List.getElem?_append,PModel.closed_length]
  simpa [relocate] using placed_at before after _ _ _ he

/-- The returned C2 root and helper vector are read back from the actual
    helper/padding calls, rather than supplied independently as root data. -/
theorem success_tree_readback (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum) (h : Nat) (v : Success)
    (hv : (run x H a c p helper pad enc mask h).outcome = .success v) :
    ∃ r raw, p.outcome = .Accepted r ∧
      helper (first x H a r h).value (second x H a r h).value = .ok raw ∧
      pad raw = .ok v.helper ∧ v.c2 = root x H (c2Input a r v.helper enc) h := by
  unfold run at hv
  split at hv
  · contradiction
  · rename_i r hp
    dsimp only at hv
    split at hv
    · contradiction
    · rename_i raw hh
      split at hv
      · contradiction
      · rename_i hs hd
        split at hv
        · contradiction
        · split at hv
          · contradiction
          · injection hv with he
            subst v
            exact ⟨r,raw,hp,hh,hd,rfl⟩

theorem run_c1_receipt_at (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Result) (r : Ready)
    (helper : Helper) (pad : Pad) (enc : EncodeC2) (mask : MaskSum)
    (h i : Nat) (hp : p.outcome = .Accepted r) (hi : i < PModel.width h 0) :
    (run x H a c p helper pad enc mask h).events[p.trace.length+i]? =
      some (.structured (PModel.leafEvent x H (input a r) (PModel.foldRow x H (input a r) h 0) i)) := by
  obtain ⟨suffix,he⟩ := run_extends x H a c p helper pad enc mask h
  rw [he]
  exact prefix_at _ _ _ _ (c1_receipt_at x H a c p r h i hp hi)

theorem finish_c2_node_at (x : Public) (H : Hash) (a : Nat) (r : Ready) (h l i : Nat)
    (enc : EncodeC2) (mask : MaskSum) (hs : List Q) (before : List EEvent)
    (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (finish x H a r h enc mask hs before).1[before.length+(PModel.offset h (l+1)+i)]? =
      some (.structured (relocate before.length (c2Event
        (PModel.nodeEvent x (c2Hash H) (c2Input a r hs enc) h l
          (PModel.foldRow x (c2Hash H) (c2Input a r hs enc) l) i)))) := by
  exact c2_node_at x H (c2Input a r hs enc) h l i before _ hl hi

theorem finish_c2_receipt_at (x : Public) (H : Hash) (a : Nat) (r : Ready) (h i : Nat)
    (enc : EncodeC2) (mask : MaskSum) (hs : List Q) (before : List EEvent)
    (hi : i < PModel.width h 0) :
    (finish x H a r h enc mask hs before).1[before.length+i]? =
      some (.structured (.commit .C2
        (c2Leaf (PModel.leaf x (c2Hash H) (c2Input a r hs enc) (root x H (c2Input a r hs enc) h) i))
        (PModel.leafWord x (c2Hash H) (c2Input a r hs enc) i) false false
        (root x H (c2Input a r hs enc) h,[]))) := by
  exact c2_receipt_at x H (c2Input a r hs enc) h i before _ hi

#print axioms step_frames
#print axioms query_hash
#print axioms step_hash
#print axioms tree_exact
#print axioms ids_distinct
#print axioms c2_leaf_hash
#print axioms c2_node_hash
#print axioms tree_hash
#print axioms c2_built_root
#print axioms chain_shift
#print axioms rows_exact
#print axioms rows_next
#print axioms rows_hash
#print axioms helper_exit
#print axioms prelude_exit
#print axioms checked_exit
#print axioms success_events
#print axioms finish_next
#print axioms success_readback
#print axioms run_hash
#print axioms offset_mono
#print axioms closed_leaf_at
#print axioms closed_node_at
#print axioms placed_at
#print axioms c2_receipt_at
#print axioms c2_node_at
#print axioms c2_root_answer
#print axioms c1_node_at
#print axioms readCount_append
#print axioms step_count
#print axioms rows_count
#print axioms count_ones
#print axioms c2_closed_count
#print axioms tree_count
#print axioms before_count
#print axioms finish_count
#print axioms offset_full
#print axioms height18_reads
#print axioms added_reads_general
#print axioms added_reads
#print axioms finish_built
#print axioms constant_fold
#print axioms colliding_roots
#print axioms helper_outcome
#print axioms padding_outcome
#print axioms length_outcome
#print axioms sum_outcome
#print axioms success_built_root
#print axioms c1_receipt_at
#print axioms run_extends
#print axioms prefix_at
#print axioms run_c1_node_at
#print axioms c2_completion_at
#print axioms success_tree_readback
#print axioms run_c1_receipt_at
#print axioms finish_c2_node_at
#print axioms finish_c2_receipt_at
end PVSim.Semantic
end
