import AspisRR320Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.ReadScope AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- The erased-event fold and structured execution share the same interpreter. -/
def rawExecute (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Acc :=
  r.erase.events.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩

theorem execute_eq_raw (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    Round320.execute node x h r = rawExecute node x h r := by
  simp only [Round320.execute, rawExecute, SRun.erase, List.foldl_flatMap]
  rfl

theorem rawExecute_old (x : Public) (h : History) (r : SRun) :
    rawExecute Fixed.nodeAddress x h r = PVSim.Round23.execute x h r.erase := by
  rw [← execute_eq_raw, Round320.execute_old]

def receivedRoots (node : NodeAddress) (x : Public) : Acc → List Event → List State
  | _, [] => []
  | s, e :: es =>
      let rest := receivedRoots node x (Round320.eventStep node x s e) es
      match e with
      | .query frame answer _ _ _ =>
          (s.table (Round320.frameAddress node x frame)).getD answer :: rest
      | _ => rest


def marked (node : NodeAddress) (x : Public) (choose : Bool → Bool → Bool) : Nat → List Event → Finset Nat
  | _, [] => ∅
  | offset, e :: es =>
      let rest := marked node x choose (offset + (Round320.eventReads node x e).length) es
      match e with
      | .query _ _ pole commit _ => if choose pole commit then insert offset rest else rest
      | _ => rest


def annotations (node : NodeAddress) (x : Public) : Nat → List Event → PathAnnotation
  | _, [] => fun _ => none
  | offset, e :: es =>
      let rest := annotations node x (offset + (Round320.eventReads node x e).length) es
      match e with
      | .query f _ _ _ origin => fun i =>
          if i = offset then (if sourceFrame f then some origin else none) else rest i
      | _ => rest


def sites (node : NodeAddress) (x : Public) : Nat → List Event → Finset Nat
  | _, [] => ∅
  | offset, e :: es =>
      let rest := sites node x (offset + (Round320.eventReads node x e).length) es
      match e with
      | .query f _ _ _ _ => if sourceFrame f then insert offset rest else rest
      | _ => rest


def drawData (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Draws :=
  ⟨privateValues r.erase.events,
    receivedRoots node x ⟨h.table,[],[],[],false⟩ r.erase.events, publicData r.erase.events⟩

/-- Every field is computed from private events using the parameterised interpreter. -/
def source (node : NodeAddress) : SourceObserver SRun := fun x h r =>
  { attempts := attempts r.privateRun.erase.events
    draws := drawData node x h r.privateRun
    coins := r.privateRun.coins
    answers := (rawExecute node x h r.privateRun).log
    frames := frames r.privateRun.erase.events
    completion := (rawExecute node x h r.privateRun).tr
    opened := PVSim.Round23.opened r.privateRun.erase.events
    poleReads := marked node x (fun pole _ => pole) 0 r.privateRun.erase.events
    commitReads := marked node x (fun _ commit => commit) 0 r.privateRun.erase.events
    publication := r.privateRun.result
    sourceSites := sites node x 0 r.privateRun.erase.events
    paths := annotations node x 0 r.privateRun.erase.events }

def drawn (node : NodeAddress) : DrawsObserver SRun := fun x h r => drawData node x h r.privateRun
def scope (node : NodeAddress) : ScopeObserver SRun := fun x _ r =>
  (attempts r.privateRun.erase.events).flatMap (attemptPrefix x) ++
    (frames r.privateRun.erase.events).map (Round320.frameAddress node x)
def trace (node : NodeAddress) : Repaired.CompletionObserver SRun := fun x h r =>
  (rawExecute node x h r.privateRun).tr
def opened : Repaired.OpenedObserver SRun := fun _ _ r => PVSim.Round23.opened r.privateRun.erase.events
def pole (node : NodeAddress) : ChronologyObserver SRun := fun x _ r =>
  marked node x (fun pole _ => pole) 0 r.privateRun.erase.events
def commit (node : NodeAddress) : ChronologyObserver SRun := fun x _ r =>
  marked node x (fun _ commit => commit) 0 r.privateRun.erase.events
def publication : PublicationObserver SRun := fun _ _ r => r.privateRun.result
def path (node : NodeAddress) : PathsObserver SRun := fun x _ r =>
  annotations node x 0 r.privateRun.erase.events

def own (node : NodeAddress) (T : VisitTrace.Trace SRun (Outcome × Bool)) : AspisRR.Run → List State :=
  Round37.produced T (drawn node)

def simulator (node : NodeAddress) (runs : Public → History → Law SRun) : Repaired.Simulator SRun :=
  fun x h => (runs x h).map (fun rw => (Round320.replay node x h rw.1,rw.2))

/-- Node-parametric footprint, used by the scope admissibility equation. -/
def sourceFootprint (node : NodeAddress) (x : Public) (s : SourceCall) : List Bytes :=
  s.attempts.flatMap (attemptPrefix x) ++ s.frames.map (Round320.frameAddress node x)

theorem observers_at (node : NodeAddress) (x : Public) (h : History) (r : JointCall SRun) :
    (source node x h r).draws = drawn node x h r ∧
    sourceFootprint node x (source node x h r) = scope node x h r ∧
    (source node x h r).completion = trace node x h r ∧
    (source node x h r).opened = opened x h r ∧
    (source node x h r).poleReads = pole node x h r ∧
    (source node x h r).commitReads = commit node x h r ∧
    (source node x h r).publication = publication x h r ∧
    (source node x h r).paths = path node x h r :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem source_replay_log (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    (source node x h (Round320.replay node x h r)).answers =
      (Round320.replay node x h r).log := by
  exact congrArg Acc.log (execute_eq_raw node x h r).symm

theorem receivedRoots_old (x : Public) (s : Acc) (es : List Event) :
    receivedRoots Fixed.nodeAddress x s es = PVSim.Round23.receivedRoots x s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [receivedRoots, PVSim.Round23.receivedRoots,
      Round320.eventStep_old, Round320.frameAddress_old, ih]

theorem marked_old (x : Public) (choose : Bool → Bool → Bool) (off : Nat) (es : List Event) :
    marked Fixed.nodeAddress x choose off es = PVSim.Round23.marked x choose off es := by
  induction es generalizing off with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [marked, PVSim.Round23.marked, Round320.eventReads_old, ih]

theorem annotations_old (x : Public) (off : Nat) (es : List Event) :
    annotations Fixed.nodeAddress x off es = PVSim.Round23.annotations x off es := by
  induction es generalizing off with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [annotations, PVSim.Round23.annotations, Round320.eventReads_old, ih]

theorem sites_old (x : Public) (off : Nat) (es : List Event) :
    sites Fixed.nodeAddress x off es = PVSim.Round23.sites x off es := by
  induction es generalizing off with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [sites, PVSim.Round23.sites, Round320.eventReads_old, ih]

theorem drawData_old (x : Public) (h : History) (r : SRun) :
    drawData Fixed.nodeAddress x h r = PVSim.Round23.drawData x h r.erase := by
  simp only [drawData, PVSim.Round23.drawData, receivedRoots_old]

theorem source_old : source Fixed.nodeAddress = Round47.source := by
  funext x h r
  simp only [source, Round47.source, PVSim.Round23.source, Round47.eraseCall,
    drawData_old, rawExecute_old, marked_old, annotations_old, sites_old]
  rfl

theorem drawn_old : drawn Fixed.nodeAddress = Round47.drawn := by
  funext x h r
  exact drawData_old x h r.privateRun

theorem scope_old : scope Fixed.nodeAddress = Round47.scope := by
  funext x h r
  exact congrArg (fun f => _ ++ List.map f _) (funext (Round320.frameAddress_old x))

theorem trace_old : trace Fixed.nodeAddress = Round47.trace := by
  funext x h r
  exact congrArg Acc.tr (rawExecute_old x h r.privateRun)

theorem opened_old : opened = Round47.opened := by
  funext x h r
  rfl

theorem pole_old : pole Fixed.nodeAddress = Round47.pole := by
  funext x h r
  exact marked_old x _ _ _

theorem commit_old : commit Fixed.nodeAddress = Round47.commit := by
  funext x h r
  exact marked_old x _ _ _

theorem publication_old : publication = Round47.publication := by
  funext x h r
  rfl

theorem path_old : path Fixed.nodeAddress = Round47.path := by
  funext x h r
  exact annotations_old x _ _

theorem own_old (T : VisitTrace.Trace SRun (Outcome × Bool)) :
    own Fixed.nodeAddress T = Round47.own T := by
  simp only [own, Round47.own, drawn_old]

theorem simulator_old (runs : Public → History → Law SRun) :
    simulator Fixed.nodeAddress runs = Round47.simulator runs := by
  funext x h
  simp only [simulator, Round47.simulator, Round320.replay_old]

#print axioms execute_eq_raw
#print axioms rawExecute_old
#print axioms observers_at
#print axioms source_replay_log
#print axioms receivedRoots_old
#print axioms marked_old
#print axioms annotations_old
#print axioms sites_old
#print axioms drawData_old
#print axioms source_old
#print axioms drawn_old
#print axioms scope_old
#print axioms trace_old
#print axioms opened_old
#print axioms pole_old
#print axioms commit_old
#print axioms publication_old
#print axioms path_old
#print axioms own_old
#print axioms simulator_old
end AspisRR.Round321
end
