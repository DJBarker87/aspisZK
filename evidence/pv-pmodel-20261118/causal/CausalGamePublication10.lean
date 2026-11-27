import CausalCallFacts8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- The enlarged game observation requested by the lead. Its list has 115
entries on a publication; this type alone makes no well-formedness assertion. -/
structure GamePublication where
  pub : Publication
  transcriptAnswers : List State

def GamePublication.answer10 (g : GamePublication) (i : Nat) : State :=
  g.transcriptAnswers[i]?.getD zero

def GamePublication.payload10 (g : GamePublication) (r : Nat) : Bytes :=
  ((g.pub.records.find? (fun p => p.row = r)).map PublishedRecord8.payload).getD []

def semanticPayload10 (g : GamePublication) (r : Nat) : Fin 256 × Bytes :=
  if r = 2 then (1,bytes g.pub.roots.2.1) else
  if r = 14 then (3,g.payload10 r) else
  if 15 ≤ r ∧ r ≤ 24 then (2,g.payload10 r) else
  if r = 25 then (4,g.payload10 r) else
  if r = 26 then (5,g.payload10 r) else (0,[])

def semanticRow10 (g : GamePublication) (r : Nat) : Row4 :=
  let p := semanticPayload10 g r
  ⟨g.answer10 (3*r),r,p.1,p.2,g.answer10 (1+3*r),
    g.answer10 (2+3*r),g.answer10 (3+3*r)⟩

def openingRow10 (g : GamePublication) (r : Nat) : Block5 :=
  ⟨g.answer10 (if r = 27 then 82 else 3*r+1),r,g.payload10 r,
    g.answer10 (3*r+2),g.answer10 (3*r+3),g.answer10 (3*r+4)⟩

def scannerPair10 (g : GamePublication) (i : Nat) : Pair5 :=
  ⟨g.answer10 (95+2*i),g.answer10 (96+2*i),g.answer10 (97+2*i)⟩

def scanner10 (g : GamePublication) : QueryReceipt5 :=
  ⟨g.answer10 94,g.payload10 31,g.answer10 95,(List.range 8).map (scannerPair10 g)⟩

def rhoRow10 (g : GamePublication) : Block5 :=
  let before := match (scanner10 g).outcome with
    | .accepted _ s => s
    | .exhausted _ => zero
  ⟨before,32,[],g.answer10 112,g.answer10 113,g.answer10 114⟩

/-- Pure reconstruction of T: every chain operand is an EARLIER answer.
This definition is not a whole-attempt readback theorem. -/
def transcriptReads10 (x : Public) (g : GamePublication) : List (Bytes × State) :=
  [(frameAddress x (.start g.pub.roots.1),g.answer10 0)] ++
  (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x) ++
  [((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82)] ++
  (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads) ++
  (scanner10 g).reads ++ (rhoRow10 g).reads

def openedLeaves10 (p : Publication) : List OpenedLeaf8 :=
  p.openings.flatMap (fun q => [q.c1.leaf,q.c2.leaf,q.folded.leaf])

def leafReads10 (x : Public) (g : GamePublication) : List (Bytes × State) :=
  (openedLeaves10 g.pub).map (fun l =>
    (frameAddress x (.leaf l.tag l.payload l.salt),l.digest))

/-- T/L projection only. Deliberately NOT called det_of: N and actual-run
coverage have not been discharged. First-address lookup coalesces aliases. -/
def transcriptLeafProjection10 (x : Public) (g : GamePublication) (a : Bytes) : Option State :=
  ((transcriptReads10 x g ++ leafReads10 x g).find? (fun q => q.1 = a)).map Prod.snd

/-- Local two-parent path segment, using exactly the tree's node grammar.
No tree or whole publishing attempt is evaluated by the next lemmas. -/
def nodeSegment10 (x : Public) (a b c : State) : Program Bytes State State :=
  .ask (frameAddress x (.node a b)) fun m =>
  .ask (frameAddress x (.node m c)) fun root => .done root

def nodeSwitch10 (x : Public) (a b m root : State) : Hash := fun addr =>
  if addr = frameAddress x (.node a b) then m else root

theorem nodeSegment_eval10 (x : Public) (a b c m root : State)
    (sep : frameAddress x (.node m c) ≠ frameAddress x (.node a b)) :
    eval (nodeSwitch10 x a b m root) (nodeSegment10 x a b c) =
      ([(frameAddress x (.node a b),m),(frameAddress x (.node m c),root)],root) := by
  simp [nodeSegment10,nodeSwitch10,eval,sep]

/-- A fixed path leaf, two fixed siblings, a fixed root, AND arbitrary fixed
transcript answers do not determine the first parent's answer in this local
segment. Oracle-assisted path evaluation is a different interface. -/
theorem node_answers_not_from_view10 (x : Public) (g : GamePublication)
    (a b c m0 m1 root : State) (hne : m0 ≠ m1)
    (sep0 : frameAddress x (.node m0 c) ≠ frameAddress x (.node a b))
    (sep1 : frameAddress x (.node m1 c) ≠ frameAddress x (.node a b)) :
    ¬ ∃ det : GamePublication → Bytes → Option State,
      ∀ m, m = m0 ∨ m = m1 →
        det g (frameAddress x (.node a b)) =
          some ((eval (nodeSwitch10 x a b m root) (nodeSegment10 x a b c)).1[0]!.2) := by
  rintro ⟨det,hd⟩
  have h0 := hd m0 (Or.inl rfl)
  have h1 := hd m1 (Or.inr rfl)
  rw [nodeSegment_eval10 x a b c m0 root sep0] at h0
  rw [nodeSegment_eval10 x a b c m1 root sep1] at h1
  simp only [List.getElem!_cons_zero] at h0 h1
  exact hne (Option.some.inj (h0.symm.trans h1))

theorem node_right_operand10 (x : Public) (a b c d : State)
    (he : frameAddress x (.node a b) = frameAddress x (.node c d)) : b = d := by
  have hh := congrArg (fun p : Bytes => p.drop 33) he
  have hb : bytes b = bytes d := by
    simpa [frameAddress,AspisRR.Fixed.nodeAddress,List.drop_append,bytes] using hh
  funext j
  fin_cases j <;> simp_all [bytes]

def nodeSegmentObservation10 (x : Public) (g : GamePublication) (a b c : State) :
    Program Bytes State GamePublication :=
  bind (nodeSegment10 x a b c) fun root =>
    .done {g with pub := {g.pub with roots := (root,g.pub.roots.2)}}

/-- A concrete LOCAL segment counterexample with the enlarged observation.
It neither assumes nor asserts whole-attempt reachability of the fixed inputs. -/
theorem no_pure_node_segment_coverage10 (x : Public) (g : GamePublication) :
    ¬ ∃ det : GamePublication → Bytes → Option State,
      ∀ H : Hash, ∃ v,
        det (eval H (nodeSegmentObservation10 x g zero zero (fun _ => 1))).2
          (frameAddress x (.node zero zero)) = some v ∧
        (frameAddress x (.node zero zero),v) ∈
          (eval H (nodeSegmentObservation10 x g zero zero (fun _ => 1))).1 := by
  have hne : (zero : State) ≠ (fun _ => 1) := by
    intro h
    have hb := congrFun h 0
    change (0 : Fin 256) = 1 at hb
    norm_num at hb
  have sep (m : State) : frameAddress x (.node m (fun _ => 1)) ≠ frameAddress x (.node zero zero) := by
    intro he
    have hh := node_right_operand10 x m (fun _ => 1) zero zero he
    exact hne hh.symm
  rintro ⟨det,hd⟩
  obtain ⟨v0,hv0,hm0⟩ := hd (nodeSwitch10 x zero zero zero zero)
  obtain ⟨v1,hv1,hm1⟩ := hd (nodeSwitch10 x zero zero (fun _ => 1) zero)
  have e0 := nodeSegment_eval10 x zero zero (fun _ => 1) zero zero (sep zero)
  have e1 := nodeSegment_eval10 x zero zero (fun _ => 1) (fun _ => 1) zero (sep (fun _ => 1))
  simp only [nodeSegmentObservation10,eval_bind,e0,e1,eval,List.append_nil] at hv0 hv1 hm0 hm1
  have eq0 : v0 = zero := by
    have hh := eval_answers8 (nodeSwitch10 x zero zero zero zero)
      (nodeSegmentObservation10 x g zero zero (fun _ => 1))
      (frameAddress x (.node zero zero),v0)
    simp only [nodeSegmentObservation10,eval_bind,e0,eval,List.append_nil] at hh
    simpa [nodeSwitch10] using hh hm0
  have eq1 : v1 = (fun _ => 1) := by
    have hh := eval_answers8 (nodeSwitch10 x zero zero (fun _ => 1) zero)
      (nodeSegmentObservation10 x g zero zero (fun _ => 1))
      (frameAddress x (.node zero zero),v1)
    simp only [nodeSegmentObservation10,eval_bind,e1,eval,List.append_nil] at hh
    simpa [nodeSwitch10] using hh hm1
  exact hne (eq0.symm.trans ((Option.some.inj (hv0.symm.trans hv1)).trans eq1))

#print axioms no_pure_node_segment_coverage10
#print axioms node_right_operand10
#print axioms nodeSegment_eval10
#print axioms node_answers_not_from_view10
end PVSim.Causal
end
