import CausalCircle4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge

/-- The prefix's consumer CallRecord erased its arithmetic outcome. Recover
that data by interpreting ONLY existing causal prefix code against the finite
received map (zero outside it). This issues no asks, uses no history lookup,
and defines no second arithmetic execution model. restrictMaterial4 is applied
before any slice-4 arithmetic callback. -/
def prefixMaterial4 (d : AttemptData) (x : Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) : Option Material4 :=
  let H := received rs
  let p := (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2
  match p.outcome with
  | .Rejected _ => none
  | .Accepted r =>
    let tree := (eval H (treeCode x (input (nonceId d.coins.1) r) 18)).2
    let prior := p.trace.map EEvent.read ++ tree.events.map
      (fun e => .structured (relocate p.trace.length e))
    let v := (eval H (semanticCode x (nonceId d.coins.1) d.coins p.store r (lastState3 tree)
      prior helper (Semantic.applyPadding padding) enc mask)).2
    match v.outcome with
    | .stopped _ => none
    | .success s => some (restrictMaterial4 ⟨x,d.variant,d.witness,r,s⟩)

def initialCursor4 {C : Type} (a : Arith4 C) (columns : C) (s : Semantic.Success) : Cursor4 :=
  ⟨s.state,[],a.initial columns s,[]⟩

inductive Cut4 where
  | prefix
  | sumcheck (why : SumCut4)
  | equalCirclePoints
  | success

structure Result4 where
  priorCall : JointCall SRun
  sumcheck : Option SumResult4
  circle : Option CircleResult4
  cut : Cut4

def Result4.rows (o : Result4) : List Row4 :=
  (o.sumcheck.map SumResult4.rows).getD [] ++ (o.circle.map CircleResult4.rows).getD []

def finishSum4 (p : JointCall SRun) (o : SumResult4) (why : SumCut4) : Result4 :=
  ⟨p,some o,none,.sumcheck why⟩
def finishCircle4 (p : JointCall SRun) (o : SumResult4) (z : CircleResult4) : Result4 :=
  ⟨p,some o,some z,if z.equalPoints then .equalCirclePoints else .success⟩

def suffixCode4 {C : Type} (a : Arith4 C) (columns : C) (s : Semantic.Success)
    (x : Public) (p : JointCall SRun) : Program Bytes State Result4 :=
  bind (sumcheckCode a columns s x 10 0 (initialCursor4 a columns s)) fun o =>
  match o.cut with
  | some why => .done (finishSum4 p o why)
  | none => bind (circleCode a columns x o.cursor) fun z => .done (finishCircle4 p o z)

def afterPrefix4 {C : Type} (a : Arith4 C) (d : AttemptData) (x : Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × JointCall SRun) :
    Program Bytes State Result4 :=
  match prefixMaterial4 d x p.1 helper padding enc mask with
  | none => .done ⟨p.2,none,none,.prefix⟩
  | some m => suffixCode4 a (a.columns (restrictMaterial4 m)) m.semantic x p.2

/-- Literal reuse by bind. record retains the actual prefix answers because
CallRecord deliberately omits the arithmetic return carrier. -/
def honestCode4 {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    Program Bytes State Result4 :=
  bind (record (honestCode3 data seed x h helper padding enc mask))
    (afterPrefix4 a (data seed) x helper padding enc mask)

def honestCodeGuarded4 {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    Program Bytes State Result4 :=
  if sourcePublicCheck x then honestCode4 data seed x h helper padding enc mask a
  else .done ⟨rejectedCall h,none,none,.prefix⟩

/-- All sumcheck cuts and both circle outcomes, for every oracle. Together
with SumPath4 this is a closed-form answer certificate for the entire suffix. -/
theorem suffixCode4_eval {C : Type} (a : Arith4 C) (columns : C) (s : Semantic.Success)
    (x : Public) (H : Hash) (p : JointCall SRun) :
    ∃ o, SumPath4 a columns s x H 10 0 (initialCursor4 a columns s) o ∧
    eval H (suffixCode4 a columns s x p) =
      match o.cut with
      | some why => (o.rows.flatMap (fun q => q.reads x),finishSum4 p o why)
      | none =>
        let p0 := (a.encodeClaims (a.claimsRecord columns o.cursor.alpha)).1
        let u := rowAnswers4 x H o.cursor.state 25 4 p0
        let p1 := (a.encodeEndpoint (a.endpointRecord columns (circleSample4 false u.squeezed))).1
        let v := rowAnswers4 x H u.advanced 26 5 p1
        let z : CircleResult4 := ⟨v.advanced,o.cursor.records ++ [framed4 4 p0,framed4 5 p1],
          [u,v],circleSample4 false u.squeezed,circleSample4 true v.squeezed,
          decide (circleSample4 false u.squeezed = circleSample4 true v.squeezed),27⟩
        ((o.rows ++ [u,v]).flatMap (fun q => q.reads x),finishCircle4 p o z) := by
  obtain ⟨o,ho,he⟩ := sumcheckCode_eval a columns s x H 10 0 (initialCursor4 a columns s)
  refine ⟨o,ho,?_⟩
  simp only [suffixCode4,eval_bind,he]
  cases hc : o.cut with
  | some why => simp [hc,eval]
  | none => simp [hc,eval_bind,circleCode_eval,eval,List.flatMap_append,List.append_assoc]

/-- The unrestricted composition equation retains exactly honestCode3's
trace. Its suffix is the explicit SumPath4/circleCode_eval list above. This
statement quantifies over histories and every evaluator oracle. -/
theorem honestCode4_eval {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    let p := eval H (honestCode3 data seed x h helper padding enc mask)
    let t := eval H (afterPrefix4 a (data seed) x helper padding enc mask p)
    eval H (honestCode4 data seed x h helper padding enc mask a) = (p.1 ++ t.1,t.2) := by
  simp [honestCode4,eval_bind,record_eval]

theorem afterPrefix4_trace {C : Type} (a : Arith4 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × JointCall SRun) :
    let t := eval H (afterPrefix4 a d x helper padding enc mask p)
    t.1 = t.2.rows.flatMap (fun z => z.reads x) := by
  unfold afterPrefix4
  cases hm : prefixMaterial4 d x p.1 helper padding enc mask with
  | none => simp [eval,Result4.rows]
  | some m =>
    obtain ⟨o,ho,he⟩ := suffixCode4_eval a (a.columns (restrictMaterial4 m)) m.semantic x H p.2
    rw [he]
    cases hc : o.cut with
    | some why => simp [hc,Result4.rows,finishSum4]
    | none => simp [hc,Result4.rows,finishCircle4]

/-- Single trace equation for every path; the answer-indexed suffixCode4_eval
and rowCode4_eval equations give each address and the returned cut. -/
theorem causal_eval4 {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    let p := eval H (honestCode3 data seed x h helper padding enc mask)
    let t := eval H (afterPrefix4 a (data seed) x helper padding enc mask p)
    eval H (honestCode4 data seed x h helper padding enc mask a) =
      (p.1 ++ t.2.rows.flatMap (fun z => z.reads x),t.2) := by
  rw [honestCode4_eval]
  rw [afterPrefix4_trace]

#print axioms suffixCode4_eval
#print axioms honestCode4_eval
#print axioms afterPrefix4_trace
#print axioms causal_eval4
end PVSim.Causal
end
