import CausalReadback6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

inductive Visibility6 where | hidden | publicationCandidate
inductive Carrier6 where
  | semanticState | previousState | absorbedState | selectedState
  | attemptBinding | saltSeed | leafSalt | leftChild

/-- A structural carrier census, not a publication-determination or hiding law.
The repeated attempt-binding input carries the earlier precommit digest; it is
not silently treated as a public transcript frame. -/
structure ClassifiedRead6 where
  query : Bytes × State
  visibility : Visibility6
  kind : Carrier6
  carrier : State

def classifyBlock6 (b : Block5) : List ClassifiedRead6 :=
  [⟨((OpeningFrame5.absorb b.before b.row b.payload).address,b.absorbed),
      .publicationCandidate,.previousState,b.before⟩,
   ⟨((OpeningFrame5.squeeze b.absorbed).address,b.squeezed),
      .publicationCandidate,.absorbedState,b.absorbed⟩,
   ⟨((OpeningFrame5.advance b.absorbed).address,b.advanced),
      .publicationCandidate,.absorbedState,b.absorbed⟩]

def classifyPair6 (p : Pair5) : List ClassifiedRead6 :=
  [⟨((OpeningFrame5.squeeze p.before).address,p.squeezed),.publicationCandidate,.previousState,p.before⟩,
   ⟨((OpeningFrame5.advance p.before).address,p.advanced),.publicationCandidate,.previousState,p.before⟩]

def classifyQuery6 (q : QueryReceipt5) : List ClassifiedRead6 :=
  ⟨((OpeningFrame5.absorb q.before 31 q.payload).address,q.absorbed),
    .publicationCandidate,.previousState,q.before⟩ :: q.pairs.flatMap classifyPair6

def classifySaltFrames6 (H : Hash) (fs : Trace) : List ClassifiedRead6 :=
  fs.map fun f =>
    let carrier := match f with
      | .attemptBinding b _ _ => (Carrier6.attemptBinding,b)
      | .salt _ _ _ _ s => (Carrier6.saltSeed,s)
      | _ => (Carrier6.saltSeed,zero)
    ⟨(f.address,answer H f),.hidden,carrier.1,carrier.2⟩

/-- On the folded tree there are only commit, buildNode and read-free
completion events. Each leaf input contains its salt; each 0x12 parent input
contains both received child digests (left is the named carrier). -/
def classifyTree6 (x : Public) (es : List SEvent) : List ClassifiedRead6 :=
  es.flatMap fun e =>
    let carrier := match e with
      | .commit _ l _ _ _ _ => (Carrier6.leafSalt,l.salt)
      | .buildNode _ _ _ _ _ _ l _ _ _ _ _ => (Carrier6.leftChild,l)
      | _ => (Carrier6.leftChild,zero)
    (sreads x [e]).map fun q => ⟨q,.hidden,carrier.1,carrier.2⟩

theorem classifyBlock6_exact (b : Block5) :
    (classifyBlock6 b).map ClassifiedRead6.query = b.reads := by rfl
theorem classifyQuery6_exact (q : QueryReceipt5) :
    (classifyQuery6 q).map ClassifiedRead6.query = q.reads := by
  simp [classifyQuery6,QueryReceipt5.reads,List.map_flatMap,Function.comp_def,classifyPair6,Pair5.reads]
  rfl
theorem classifySaltFrames6_exact (H : Hash) (fs : Trace) :
    (classifySaltFrames6 H fs).map ClassifiedRead6.query = reads H fs := by
  simp [classifySaltFrames6,reads,List.map_map]
theorem classifyTree6_exact (x : Public) (es : List SEvent) :
    (classifyTree6 x es).map ClassifiedRead6.query = sreads x es := by
  simp [classifyTree6,List.map_flatMap,List.map_map,Function.comp_def,sreads]

/-- A classification for the ENTIRE closed suffix, with no omitted rejected
suffix. Salt frames are reconstructed only by the already received salt trace;
this pure census issues no reads. -/
def classifyOpening6 (x : Public) (semanticState : State) (H : Hash)
    (ctx : Context) (seed : State) (o : OpeningResult6) : List ClassifiedRead6 :=
  o.start.map (fun q => ⟨q,.publicationCandidate,.semanticState,semanticState⟩) ++
  o.first.flatMap classifyBlock6 ++
  (if o.saltReads = [] then [] else classifySaltFrames6 H (saltTrace H ctx seed 0x72)) ++
  classifyTree6 x o.tree ++ (o.second.map classifyBlock6).getD [] ++
  (o.queries.map classifyQuery6).getD [] ++ (o.rho.map classifyBlock6).getD []

theorem classifyOpening6_exact {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State) :
    let o := closedOpening6 a m x H v s attempt ctx seed
    (classifyOpening6 x s H ctx seed o).map ClassifiedRead6.query = o.reads x := by
  dsimp only
  unfold closedOpening6
  split
  · simp [classifyOpening6,OpeningResult6.reads,emptyOpening6,classifyTree6,sreads]
  · try dsimp only
    split
    · simp [classifyOpening6,OpeningResult6.reads,emptyOpening6,classifyTree6,sreads,
        List.map_flatMap,Function.comp_def,classifyBlock6_exact]
    · try dsimp only
      split
      · simp [classifyOpening6,OpeningResult6.reads,emptyOpening6,classifyTree6,sreads,
          List.map_flatMap,Function.comp_def,classifyBlock6_exact]
      · have hn : reads H (saltTrace H ctx seed 0x72) ≠ [] := by
          intro he
          have hl := congrArg List.length he
          simp only [reads,List.length_map,saltTrace_length3,List.length_nil] at hl
          omega
        try dsimp only
        split <;> simp [classifyOpening6,OpeningResult6.reads,emptyOpening6,hn,
          List.map_flatMap,Function.comp_def,classifyBlock6_exact,classifyQuery6_exact,
          classifySaltFrames6_exact,classifyTree6_exact,List.map_append,List.append_assoc]

/-- Classification concerns the check predicate, not whether a path reaches
it. Variant and scanner exhaustion use public-format/transcript data. Allocation
refusals are private cuts because the callbacks receive witness-derived vectors;
no witness-independent resource/failure law is supplied. Prefix cuts retain
cutVisibility4 and the earlier classifications. -/
def openingCutVisibility6 : OpeningCut6 → Option CutVisibility4
  | .variant | .queryExhausted => some .publicCheck
  | .weightsAllocation | .evaluationAllocation => some .privateCheck
  | .success => none

#print axioms classifyBlock6_exact
#print axioms classifyQuery6_exact
#print axioms classifySaltFrames6_exact
#print axioms classifyTree6_exact
#print axioms classifyOpening6_exact
end PVSim.Causal
end
