import AspisPrivacyCertificate63_70a

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Literal tree-reader coordinates of one replay parent chain. -/
def parentCoordinates70 (block : Block33) (base : Nat) : Nat → Nat → Nat → List (Block33 × Nat)
  | _, _, 0 => []
  | level, pos, n+1 =>
    (block,base + PModel.offset treeHeightX (level+1) + pos/2) ::
      parentCoordinates70 block base (level+1) (pos/2) n

def pathCoordinates70 (block : Block33) (base : Nat) (p : TreeOpening8) : List (Block33 × Nat) :=
  parentCoordinates70 block base 0 p.position p.siblings.length

def queryCoordinates70 (q : QueryOpening8) : List (Block33 × Nat) :=
  pathCoordinates70 .prefixTranscript 0 q.c1 ++
  pathCoordinates70 .prefixTranscript (2*2^18+6) q.c2 ++
  pathCoordinates70 .opening (10+2*2^18) q.folded

/-- All reader coordinates used by replayLogX: 115 transcript slots,
opened parent chains and the two head slots. Leaf fields are in p. -/
def replayCoordinates70 (p : Publication) : List (Block33 × Nat) :=
  (List.range 115).map transcriptCoordinateX ++ p.openings.flatMap queryCoordinates70 ++
    [(.precommit,0),(.sourceBinding,1)]

theorem parentReads_dependencies70 (x : AspisRR.Public) (tr tr' : Block33 → Nat → State)
    (block : Block33) (base level pos : Nat) (current : State) (ss : List State)
    (coordinates_added : ∀ c ∈ parentCoordinates70 block base level pos ss.length,
      tr c.1 c.2 = tr' c.1 c.2) :
    parentReadsX x tr block base level pos current ss =
      parentReadsX x tr' block base level pos current ss := by
  induction ss generalizing level pos current with
  | nil => rfl
  | cons sibling rest ih =>
    have head_added := coordinates_added (block,base + PModel.offset treeHeightX (level+1) + pos/2)
      (by simp [parentCoordinates70])
    simp only [parentReadsX,head_added]
    congr 1
    apply ih
    intro c member_added
    exact coordinates_added c (by simp only [List.length_cons,parentCoordinates70,List.mem_cons]; exact Or.inr member_added)

theorem pathReads_dependencies70 (x : AspisRR.Public) (tr tr' : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8)
    (coordinates_added : ∀ c ∈ pathCoordinates70 block base p, tr c.1 c.2 = tr' c.1 c.2) :
    pathReadsX x tr block base p = pathReadsX x tr' block base p := by
  unfold pathReadsX
  rw [parentReads_dependencies70 x tr tr' block base 0 p.position p.leaf.digest p.siblings coordinates_added]

#print axioms parentReads_dependencies70
#print axioms pathReads_dependencies70
end PTOP.AspisPrivacyCertificate62
