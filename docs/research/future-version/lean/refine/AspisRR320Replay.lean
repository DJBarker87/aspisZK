import AspisRR320Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Every frame is interpreted at the selected node grammar. -/
def frameAddress (node : NodeAddress) (x : Public) : OwnFrame → Bytes
  | .leaf tag payload salt => Fixed.saltedLeafAddress tag payload salt
  | .node l r => node l r
  | .openingStart variant s => Repaired.openingStartAddress variant s
  | .start root => Fixed.semanticStartAddress x root
  | .semantic s row tag payload => Fixed.semanticAbsorbAddress s row tag payload
  | .opening s row payload => Fixed.openingAbsorbAddress s row payload
  | .challenge s => Fixed.challengeInput s
  | .advance s => Fixed.advanceInput s

def eventReads (node : NodeAddress) (x : Public) : Event → List (Bytes × State)
  | .prefix a digest bv => (Fixed.statementDigestAddress x,digest) ::
      (match a.precommit with
      | none => []
      | some (variant,d,n) => [(Fixed.precommitAddress x variant d n,bv)])
  | .save _ => []
  | .query f v _ _ _ => [(frameAddress node x f,v)]
  | .opening l => [(l.address,l.label)]

def eventStep (node : NodeAddress) (x : Public) (s : Acc) : Event → Acc
  | .save l => { s with tr := s.tr ++ [l.saved] }
  | .opening l =>
      match s.table l.address with
      | some v => readOne { s with conflict := s.conflict || decide (v ≠ l.label) } (l.address,v)
      | none => readOne { s with table := Repaired.completeEntry s.table l.address l.label, tr := s.tr ++ [l.install], programmed := s.programmed ++ [(l.address,l.label)] } (l.address,l.label)
  | e => (eventReads node x e).foldl readOne s

def step (node : NodeAddress) (x : Public) (s : Acc) (e : SEvent) : Acc :=
  e.erase.foldl (eventStep node x) s

def execute (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Acc :=
  r.events.foldl (step node x) ⟨h.table,[],[],[],false⟩

def replay (node : NodeAddress) (x : Public) (h : History) (r : SRun) : JointCall SRun :=
  let s := execute node x h r
  { reply := r.result, table := s.table, log := s.log, programmed := s.programmed,
    conflict := s.conflict, privateRun := r }

theorem frameAddress_old (x : Public) (f : OwnFrame) :
    frameAddress Fixed.nodeAddress x f = Repaired.frameAddress x f := by
  cases f <;> rfl

theorem eventReads_old (x : Public) (e : Event) :
    eventReads Fixed.nodeAddress x e = PVSim.Round23.eventReads x e := by
  cases e <;> simp only [eventReads, PVSim.Round23.eventReads, frameAddress_old] <;> rfl

theorem eventStep_old (x : Public) (s : Acc) (e : Event) :
    eventStep Fixed.nodeAddress x s e = PVSim.Round23.step x s e := by
  cases e <;> simp only [eventStep, PVSim.Round23.step, eventReads_old] <;> rfl

theorem step_old (x : Public) (s : Acc) (e : SEvent) :
    step Fixed.nodeAddress x s e = sstep x s e := by
  have he : eventStep Fixed.nodeAddress x = PVSim.Round23.step x :=
    funext fun s => funext fun e => eventStep_old x s e
  simp only [step, sstep, he]

theorem execute_old (x : Public) (h : History) (r : SRun) :
    execute Fixed.nodeAddress x h r = PVSim.Round23.execute x h r.erase := by
  rw [erasure_execute]
  have hs : step Fixed.nodeAddress x = sstep x :=
    funext fun s => funext fun e => step_old x s e
  simp only [execute, sexecute, hs]

theorem replay_old (x : Public) (h : History) (r : SRun) :
    replay Fixed.nodeAddress x h r = Round47.replay x h r := by
  simp only [replay, execute_old, Round47.replay, PVSim.Round23.replay]
  rfl

/-- The private run and returned result are retained independently of the grammar. -/
theorem replay_private (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    (replay node x h r).privateRun = r ∧ (replay node x h r).reply = r.result := ⟨rfl,rfl⟩

/-- Query-frame recovery uses the same grammar as execution. -/
def frameFor (node : NodeAddress) (x : Public) (a : Bytes) : OwnFrame :=
  if h : ∃ f : OwnFrame, frameAddress node x f = a then Classical.choose h else .advance (fun _ => 0)

theorem frameFor_address (node : NodeAddress) (x : Public) (a : Bytes)
    (hf : ∃ f : OwnFrame, frameAddress node x f = a) :
    frameAddress node x (frameFor node x a) = a := by
  simp only [frameFor, dif_pos hf]
  exact Classical.choose_spec hf

def queryEvent (node : NodeAddress) (x : Public) (av : Bytes × State) : Event :=
  .query (frameFor node x av.1) av.2 false false (av.2,[])

theorem frameFor_old (x : Public) (a : Bytes) :
    frameFor Fixed.nodeAddress x a = Round87.frameFor x a := by
  have hf : frameAddress Fixed.nodeAddress x = Repaired.frameAddress x :=
    funext fun f => frameAddress_old x f
  simp only [frameFor, Round87.frameFor, hf]

theorem queryEvent_old (x : Public) (av : Bytes × State) :
    queryEvent Fixed.nodeAddress x av = Round87.queryEvent x av := by
  simp only [queryEvent, Round87.queryEvent, frameFor_old]

#print axioms frameAddress_old
#print axioms eventReads_old
#print axioms eventStep_old
#print axioms step_old
#print axioms execute_old
#print axioms replay_old
#print axioms replay_private
#print axioms frameFor_address
#print axioms frameFor_old
#print axioms queryEvent_old
end AspisRR.Round320
end
