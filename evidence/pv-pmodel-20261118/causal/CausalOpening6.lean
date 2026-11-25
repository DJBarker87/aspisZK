import CausalFoldTree6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

inductive OpeningCut6 where
  | variant | weightsAllocation | evaluationAllocation | queryExhausted | success
  deriving DecidableEq

structure OpeningResult6 where
  start : List (Bytes × State)
  first : List Block5
  saltReads : List (Bytes × State)
  tree : List SEvent
  second : Option Block5
  queries : Option QueryReceipt5
  rho : Option Block5
  q1 : Option (Vector5 256)
  finalMessage : Option (Vector5 64)
  cut : OpeningCut6

def OpeningResult6.reads (o : OpeningResult6) (x : Public) : List (Bytes × State) :=
  o.start ++ o.first.flatMap Block5.reads ++ o.saltReads ++ sreads x o.tree ++
    (o.second.map Block5.reads).getD [] ++ (o.queries.map QueryReceipt5.reads).getD [] ++
    (o.rho.map Block5.reads).getD []

def emptyOpening6 (why : OpeningCut6) : OpeningResult6 :=
  ⟨[],[],[],[],none,none,none,none,none,why⟩

def finishQuery6 (o : OpeningResult6) (q : QueryReceipt5) :
    Program Bytes State OpeningResult6 :=
  match q.outcome with
  | .exhausted _ => .done {o with queries := some q,cut := .queryExhausted}
  | .accepted _ s => bind (blockCode5 s 32 []) fun rho =>
      .done {o with queries := some q,rho := some rho,cut := .success}

def afterTree6 {C : Type} (a : Arith5 C) (m : Material5)
    (q1 w1 : Vector5 256) (x : Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List SEvent) : Program Bytes State OpeningResult6 :=
  let c1 := a.round q1 w1
  bind (blockCode5 b0.advanced 30 (bytes t.1 ++ (a.encode c1).1)) fun b1 =>
  let finalMessage := a.fold q1 (ordinarySample5 b1.squeezed) false
  let newer := {o with tree := t.2,second := some b1,finalMessage := some finalMessage}
  bind (queryCode5 b1.advanced (a.encode finalMessage).1) (finishQuery6 newer)

def afterAlpha06 {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (attempt : Nat) (ctx : Context) (seed : State) (q w : Vector5 1024)
    (o : OpeningResult6) (b0 : Block5) : Program Bytes State OpeningResult6 :=
  let q1 := a.fold q (ordinarySample5 b0.squeezed) false
  let w1 := a.fold w (ordinarySample5 b0.squeezed) true
  let newer := {o with first := o.first ++ [b0],q1 := some q1}
  match a.evaluate q1 with
  | none => .done {newer with cut := .evaluationAllocation}
  | some word =>
      bind (record (saltsCode ctx seed 0x72 (List.range (2^18)))) fun salts =>
      let d : PModel.Input := ⟨attempt,fun i => (foldedPayload5 a word i).1,answerAt salts.2.1⟩
      bind (foldedTreeCode6 x d 18)
        (afterTree6 a m q1 w1 x b0 {newer with saltReads := salts.1})

/-- Literal opening order: fresh start, row27 y1/gamma, row28 inactive/kappa,
row29 c0/alpha0, folded salts/tree, row30 root||c1/alpha1, row31 final/query
scan, row32 empty/rho. No separate root absorb, semantic record header or reseed.
Every callback sees restrictMaterial5; all addresses use earlier received data. -/
def openingCode {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (variant : Fin 256) (semanticState : State) (attempt : Nat) (ctx : Context)
    (seed : State) : Program Bytes State OpeningResult6 :=
  if variant ≠ 2 then .done (emptyOpening6 .variant) else
  let m := restrictMaterial5 m
  let columns := a.columns m
  let start := (OpeningFrame5.start variant semanticState).address
  .ask start fun s =>
  bind (blockCode5 s 27 (a.encode (a.y1 columns m.z1)).1) fun g =>
  let q := a.batch columns (gammaSample5 g.squeezed)
  let inactive := a.inactive q m
  bind (blockCode5 g.advanced 28 (a.encode (fun _ : Fin 1 => inactive)).1) fun k =>
  let o : OpeningResult6 := {emptyOpening6 .success with start := [(start,s)],first := [g,k]}
  match a.weights m (ordinarySample5 k.squeezed) with
  | none => .done {o with cut := .weightsAllocation}
  | some w => bind (blockCode5 k.advanced 29 (a.encode (a.round q w)).1)
      (afterAlpha06 a m x attempt ctx seed q w o)

/-- Nonrecursive answer-indexed closed form, including both allocation cuts,
all salt reads, every tree node and the full 17-read scanner suffix on failure. -/
def closedOpening6 {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (variant : Fin 256) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) : OpeningResult6 :=
  if variant ≠ 2 then emptyOpening6 .variant else
  let m := restrictMaterial5 m
  let columns := a.columns m
  let start := (OpeningFrame5.start variant semanticState).address
  let s := H start
  let g := blockAnswers5 H s 27 (a.encode (a.y1 columns m.z1)).1
  let q := a.batch columns (gammaSample5 g.squeezed)
  let inactive := a.inactive q m
  let k := blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => inactive)).1
  let o : OpeningResult6 := {emptyOpening6 .success with start := [(start,s)],first := [g,k]}
  match a.weights m (ordinarySample5 k.squeezed) with
  | none => {o with cut := .weightsAllocation}
  | some w =>
    let b0 := blockAnswers5 H k.advanced 29 (a.encode (a.round q w)).1
    let q1 := a.fold q (ordinarySample5 b0.squeezed) false
    let w1 := a.fold w (ordinarySample5 b0.squeezed) true
    let newer := {o with first := o.first ++ [b0],q1 := some q1}
    match a.evaluate q1 with
    | none => {newer with cut := .evaluationAllocation}
    | some word =>
      let saltFrames := saltTrace H ctx seed 0x72
      let d : PModel.Input := ⟨attempt,fun i => (foldedPayload5 a word i).1,
        answerAt ((List.range (2^18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
      let root := foldedRoot6 x H d 18
      let tree := foldedEvents6 x H d 18
      let b1 := blockAnswers5 H b0.advanced 30 (bytes root ++ (a.encode (a.round q1 w1)).1)
      let fm := a.fold q1 (ordinarySample5 b1.squeezed) false
      let o : OpeningResult6 := {newer with saltReads := reads H saltFrames,tree := tree,second := some b1,finalMessage := some fm}
      let qr := queryAnswers5 H b1.advanced (a.encode fm).1
      match qr.outcome with
      | .exhausted _ => {o with queries := some qr,cut := .queryExhausted}
      | .accepted _ st => {o with queries := some qr,rho := some (blockAnswers5 H st 32 []),cut := .success}

theorem openingCode_eval {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State) :
    eval H (openingCode a m x v s attempt ctx seed) =
      let o := closedOpening6 a m x H v s attempt ctx seed; (o.reads x,o) := by
  simp only [openingCode,closedOpening6]
  split
  · simp [eval,emptyOpening6,OpeningResult6.reads,sreads]
  · simp only [eval,eval_bind,blockCode5_eval]
    generalize hg : blockAnswers5 H (H (OpeningFrame5.start v s).address) 27
      (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1 = g
    generalize hq : a.batch (a.columns (restrictMaterial5 m)) (gammaSample5 g.squeezed) = q
    generalize hk : blockAnswers5 H g.advanced 28
      (a.encode (fun _ : Fin 1 => a.inactive q (restrictMaterial5 m))).1 = k
    split
    · simp [eval,OpeningResult6.reads,emptyOpening6,sreads,Block5.reads]
    · rename_i w hw
      simp only [afterAlpha06,eval_bind,blockCode5_eval]
      generalize hb : blockAnswers5 H k.advanced 29 (a.encode (a.round q w)).1 = b0
      generalize hq1 : a.fold (n := 256) q (ordinarySample5 b0.squeezed) false = q1
      generalize hw1 : a.fold (n := 256) w (ordinarySample5 b0.squeezed) true = w1
      split
      · simp [eval,OpeningResult6.reads,emptyOpening6,sreads,Block5.reads]
      · rename_i word heval
        simp only [eval_bind,record_eval,saltsCode_eval,foldedTreeCode6_eval,
          afterTree6,blockCode5_eval,queryCode5_eval,finishQuery6,saltTrace]
        generalize hb1 : blockAnswers5 H b0.advanced 30
          (bytes (foldedRoot6 x H
            ⟨attempt,fun i => (foldedPayload5 a word i).1,
              answerAt ((List.range (2^18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩ 18)
            ++ (a.encode (a.round q1 w1)).1) = b1
        generalize hfm : a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false = fm
        generalize hqr : queryAnswers5 H b1.advanced (a.encode fm).1 = qr
        split <;> rename_i hscan <;>
          simp only [hscan,eval,eval_bind,blockCode5_eval,OpeningResult6.reads,emptyOpening6,
            List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.cons_append,
            List.append_nil,List.nil_append,List.append_assoc,
            Option.map_some,Option.getD_some,Option.map_none,Option.getD_none]

#print axioms openingCode_eval
end PVSim.Causal
end
