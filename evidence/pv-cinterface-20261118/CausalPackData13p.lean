import CausalGamePublication10

/- Authored specification, not emitted code. No byte parser/encoder refinement.
All arithmetic implementations are fixed pure parameters with public operands. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

inductive PackError13p where
  | shape13p | canonical13p | semanticAllocation13p | publicInput13p
  | semanticBoundary13p (round : Nat) | semanticTerminal13p | equalCirclePoints13p
  | queryExhausted13p | preparedClaim13p | geometry13p | foldSums13p | relationView13p
  | relationBoundary13p (round : Nat) | weights13p | accumulatorAllocation13p | pendingAllocation13p
  | nodeCapacity13p (tree : Nat) | missingNode13p (tree depth index : Nat)
  deriving DecidableEq

abbrev Pair13p := E5 × E5
abbrev Certificate13p := {ps : List Pair13p // ps.length = 6}
abbrev MergedSlots13p := List (List State)

structure FinalVectors13p where
  claims13p : Pair13p
  f13p : Vector5 64
  W13p : Vector5 64
  w13p : Fin 64 → Q4

/-- Source arithmetic boundaries are explicit; no callback receives H, witness,
coins, store, hidden columns or a prover material object. `vectors13p` must
return (p1(alpha1), rhs2) in that order (read33Bytes); its concrete arithmetic
instantiation and byte-parser bridge are separate obligations. Allocation
callbacks are deterministic abstract recoverable failures, as in Arith5. -/
structure ArithFinal13p where
  allocation13p : Public → Publication → Bool
  public13p : Public → Publication → Bool
  boundary13p : Public → Publication → List State → Nat → Bool
  terminal13p : Public → Publication → List State → Option Bool
  prepared13p : Public → Publication → List State → Bool
  geometry13p : Public → Publication → List State → Bool
  foldSums13p : Public → Publication → List State → Bool
  relationView13p : Publication → Bool
  relationBoundary13p : Public → Publication → List State → Nat → Bool
  weights13p : Public → Publication → List State → Bool
  accumulator13p : Public → Publication → Bool
  pending13p : Public → Publication → Bool
  vectors13p : Public → Publication → List State → FinalVectors13p
  combine13p : Vector5 64 → (Fin 64 → Q4) → Q4 → List E5
  emit13p : List E5 → List E5 → Pair13p
  fold13p : List E5 → Q4 → List E5

def payload13p (p : Publication) (r : Nat) : Bytes :=
  (GamePublication.mk p []).payload10 r

def limb13p (p : Bytes) : Nat :=
  p.foldr (fun b n => b.val + 256*n) 0

def canonical13p (p : Bytes) : Bool := decide (p.length % 4 = 0 ∧
  ∀ i < p.length / 4, limb13p ((p.drop (4*i)).take 4) < 2147483647)

def baseWide13p (p : Bytes) : Bool := canonical13p p && decide (
  ∀ i < p.length / 32, ((p.drop (32*i+16)).take 16) = List.replicate 16 0)

/-- Structured analogue of shape; magic/header/physical length belong to the
explicitly deferred encoder. Records are the publication's rows14..31. -/
def shape13p (p : Publication) : Bool := decide (
  p.records.map PublishedRecord8.row = List.range' 14 18 ∧
  (payload13p p 14).length = 32 ∧
  (∀ r, 15 ≤ r → r ≤ 24 → (payload13p p r).length = 896) ∧
  (payload13p p 25).length = 3712 ∧ (payload13p p 26).length = 928 ∧
  (payload13p p 27).length = 928 ∧ (payload13p p 28).length = 32 ∧
  (payload13p p 29).length = 224 ∧ (payload13p p 30).length = 256 ∧
  (payload13p p 31).length = 2048 ∧ p.queries.length = 22 ∧
  p.openings.map QueryOpening8.query = p.queries ∧
  ∀ q ∈ p.openings, q.query < 2^18 ∧
    q.c1.position = q.query ∧ q.c2.position = q.query ∧ q.folded.position = q.query/4 ∧
    q.c1.leaf.payload.length = 480 ∧ q.c2.leaf.payload.length = 128 ∧
    q.folded.leaf.payload.length = 128 ∧ q.c1.siblings.length = 18 ∧
    q.c2.siblings.length = 18 ∧ q.folded.siblings.length = 18)

def canonicalPublication13p (p : Publication) : Bool :=
  ((List.range' 14 14).all fun r => baseWide13p (payload13p p r)) &&
  canonical13p (payload13p p 28) && canonical13p (payload13p p 29) &&
  canonical13p ((payload13p p 30).drop 32) && canonical13p (payload13p p 31) &&
  (p.openings.all fun q => canonical13p q.c1.leaf.payload &&
    canonical13p q.c2.leaf.payload && canonical13p q.folded.leaf.payload)

/-- Canonical eight-limb WideExact LE encoding: low component then high.
The claims payload is claim || rhs2, never reversed. -/
def encodeE13p (v : E5) : Bytes := (List.finRange 8).flatMap fun i => le (v i).val 4
def claimsPayload13p (v : Pair13p) : Bytes := encodeE13p v.1 ++ encodeE13p v.2

def nextLevel13p (is : List Nat) : List Nat × List Nat :=
  ((is.filter fun i => !(is.contains (siblingIndex8 i))).map siblingIndex8,
    (is.map (· / 2)).eraseDups)

def positions13p : Nat → Nat → List Nat → List (Nat × Nat)
  | 0,_,_ => []
  | n+1,d,is => let t := nextLevel13p is
    t.1.map (d,·) ++ positions13p n (d+1) t.2

def treeOpening13p (q : QueryOpening8) (t : Nat) : TreeOpening8 :=
  if t = 0 then q.c1 else if t = 1 then q.c2 else q.folded

def mergedTree13p (p : Publication) (t : Nat) : Except PackError13p (List State) := do
  let os := p.openings.map (fun q => treeOpening13p q t)
  let is := (os.map TreeOpening8.position).mergeSort (· ≤ ·) |>.eraseDups
  let needed := positions13p 18 0 is
  let cap := if t = 2 then 254 else 296
  if needed.length > cap then throw (.nodeCapacity13p t)
  let nodes ← needed.mapM fun (d,i) =>
    match os.findSome? (fun o =>
      if siblingIndex8 (o.position / 2^d) = i then o.siblings[d]? else none) with
    | some v => pure v
    | none => throw (.missingNode13p t d i)
  pure (nodes ++ List.replicate (cap-nodes.length) zero)

/-- Supplied path siblings are selected and zero padded; no hash is computed.
This specification consumes structured paths, not a stored node-slot parser. -/
def mergedSlots13p (p : Publication) : Except PackError13p MergedSlots13p :=
  [0,1,2].mapM (mergedTree13p p)

inductive PackResult13p where
  | error13p (why : PackError13p)
  | packed13p (certificate : Certificate13p) (slots : MergedSlots13p)

end PVSim.Causal
end
