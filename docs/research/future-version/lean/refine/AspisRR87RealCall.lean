import AspisRR87SourceChain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable


def capture {O : Type} : Program Bytes State O → Program Bytes State (List (Bytes × State) × O)
  | .done o => .done ([],o)
  | .ask a next => .ask a fun v => bind (capture (next v)) fun result =>
      .done ((a,v)::result.1,result.2)

theorem capture_eval {O : Type} (K : Bytes → State) (P : Program Bytes State O) :
    eval K (capture P) = ((eval K P).1,eval K P) := by
  induction P with
  | done o => rfl
  | ask a next ih => simp [capture,eval_bind,eval,ih]

theorem frameable (x : Public) (a : Bytes) (k : Kind)
    (kind : TranscriptKind k) (fr : Frame x k a) : ∃ f : OwnFrame, frameAddress x f = a := by
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl
  · cases fr with | initial root pub => exact ⟨.start root,rfl⟩
  · cases fr with | reseed s => exact ⟨.openingStart x.tag s,rfl⟩
  · cases fr with | semantic s row n tag raw shape width => exact ⟨.semantic s row tag raw,rfl⟩
  · cases fr with | opening s row n raw shape width => exact ⟨.opening s row raw,rfl⟩
  · cases fr with | advance s => exact ⟨.advance s,rfl⟩
  · cases fr with | squeeze s => exact ⟨.challenge s,rfl⟩

def frameFor (x : Public) (a : Bytes) : OwnFrame :=
  if h : ∃ f : OwnFrame, frameAddress x f = a then Classical.choose h else .advance (fun _ => 0)

theorem frameFor_address (x : Public) (a : Bytes)
    (existsFrame : ∃ f : OwnFrame, frameAddress x f = a) :
    frameAddress x (frameFor x a) = a := by
  simp only [frameFor,dif_pos existsFrame]
  exact Classical.choose_spec existsFrame

def queryEvent (x : Public) (av : Bytes × State) : Event :=
  .query (frameFor x av.1) av.2 false false (av.2,[])

def left (base : Leaf) (a root : State) : Leaf :=
  {base with position := 0, tag := treeTag .C1,
    payload := 0 :: List.replicate 479 0, label := a, root := root}

def right (base : Leaf) (b root : State) : Leaf :=
  {base with position := 1, tag := treeTag .C1,
    payload := 1 :: List.replicate 479 1, label := b, root := root}

theorem left_source (base : Leaf) (a root : State) : SourceLeaf .C1 (left base a root) :=
  ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩

theorem right_source (base : Leaf) (b root : State) : SourceLeaf .C1 (right base b root) :=
  ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩

theorem leaf_different (base : Leaf) (a b root : State) :
    (right base b root).address ≠ (left base a root).address := by
  intro eq
  have octet := congrArg (fun a : Bytes => a[2]?) eq
  change some (1 : Fin 256) = some 0 at octet
  exact (by decide : some (1 : Fin 256) ≠ some 0) octet

def leafA (base : Leaf) : Bytes := (left base base.label base.root).address
def leafB (base : Leaf) : Bytes := (right base base.label base.root).address

def prefixLog (base : Leaf) (K : Bytes → State) : List (Bytes × State) :=
  [(leafA base,K (leafA base)),(leafB base,K (leafB base)),
   (Fixed.nodeAddress (K (leafA base)) (K (leafB base)),
    K (Fixed.nodeAddress (K (leafA base)) (K (leafB base))))]

def rootValue (base : Leaf) (K : Bytes → State) : State :=
  K (Fixed.nodeAddress (K (leafA base)) (K (leafB base)))

def chainLog (base : Leaf) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  Round77.buildLog K x (rootValue base K) payload 71

def challengeState (base : Leaf) (K : Bytes → State) (x : Public) : State :=
  Round77.buildState K x (rootValue base K) payload 71

def suffixLog (base : Leaf) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  [(Fixed.challengeInput (challengeState base K x),K (Fixed.challengeInput (challengeState base K x))),
   (leafA base,K (leafA base)),(leafB base,K (leafB base))]

def fullLog (base : Leaf) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
  prefixLog base K ++ chainLog base K x ++ suffixLog base K x

def callRun (base : Leaf) (K : Bytes → State) (x : Public) : SRun :=
  let root := rootValue base K
  let l := left base (K (leafA base)) root
  let m := right base (K (leafB base)) root
  extend (pairRun .C1 l m root)
    ((chainLog base K x).map (queryEvent x) ++
     [queryEvent x ((suffixLog base K x).head!),.opening l,.opening m])

def finish (x : Public) (h : History) (base : Leaf) (a b root : State)
    (tr : List (Bytes × State)) (s v : State) : JointCall SRun :=
  let l := left base a root
  let m := right base b root
  Round47.replay x h (extend (pairRun .C1 l m root)
    (tr.map (queryEvent x) ++ [queryEvent x (Fixed.challengeInput s,v),.opening l,.opening m]))

def realProgram (base : Leaf) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  .ask (leafA base) fun a => .ask (leafB base) fun b =>
    .ask (Fixed.nodeAddress a b) fun root =>
      bind (capture (Round77.buildProgram x root payload 71)) fun tr =>
        .ask (Fixed.challengeInput tr.2) fun v =>
          .ask (leafA base) fun _ => .ask (leafB base) fun _ =>
            .done (finish x h base a b root tr.1 tr.2 v)

def code (base : Leaf) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => if SourcePublic x then realProgram base x h
    else .done (Round47.replay x h ⟨[],[],none⟩)

theorem real_eval (base : Leaf) (K : Bytes → State) (x : Public) (h : History) :
    eval K (realProgram base x h) = (fullLog base K x,Round47.replay x h (callRun base K x)) := by
  simp only [realProgram,eval,eval_bind,capture_eval,Round77.build_eval,finish,
    callRun,fullLog,prefixLog,chainLog,suffixLog,challengeState,rootValue,
    List.head!_cons,List.singleton_append,List.cons_append,List.nil_append,List.append_assoc]

theorem run_wellformed (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree x h (callRun base (complete h.table H) x) := by
  apply extended_wellformed
  apply pair_history_wellformed
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact leaf_different base _ _ _
  · exact complete_cached h H (leafA base)
  · exact complete_cached h H (leafB base)
  · exact complete_cached h H _

theorem run_structured (base : Leaf) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured (callRun base K x) := by
  intro l
  simp [callRun,extend,pairRun,List.mem_map,queryEvent]

theorem run_marker (base : Leaf) (K : Bytes → State) (x : Public) :
    (callRun base K x).eventAt 3 =
      some (.treeBuilt base.instanceId .C1 1 2 (rootValue base K)) := rfl

#print axioms capture_eval
#print axioms frameable
#print axioms frameFor_address
#print axioms left_source
#print axioms right_source
#print axioms leaf_different
#print axioms real_eval
#print axioms run_wellformed
#print axioms run_structured
#print axioms run_marker
end AspisRR.Round87
end
