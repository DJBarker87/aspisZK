import ComposeReplayXb

noncomputable section
open Classical
namespace PTOP.ComposeReplayX
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open ComposeWidths35P ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The height used by each of the three parent trees. -/
def treeHeightX : Nat := 18

/-- Replay parent nodes using the tree-coordinate reader at each parent. -/
def parentReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) : Nat → Nat → State → List State → List (Bytes × State)
  | _, _, _, [] => []
  | level, pos, current, sibling :: rest =>
    let answer := tr block (base + PModel.offset treeHeightX (level+1) + pos/2)
    (frameAddress x (if pos % 2 = 0 then .node current sibling else .node sibling current), answer) ::
      parentReadsX x tr block base (level+1) (pos/2) answer rest

def pathReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8) : List (Bytes × State) :=
  (frameAddress x (.leaf p.leaf.tag p.leaf.payload p.leaf.salt), p.leaf.digest) ::
    parentReadsX x tr block base 0 p.position p.leaf.digest p.siblings

def queryPathsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (q : QueryOpening8) : List (Bytes × State) :=
  pathReadsX x tr .prefixTranscript 0 q.c1 ++
  pathReadsX x tr .prefixTranscript (2*2^18+6) q.c2 ++
  pathReadsX x tr .opening (10+2*2^18) q.folded

def forestReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State) (p : Publication) : List (Bytes × State) :=
  p.openings.flatMap (queryPathsX x tr)

def headReadsX (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tr : Block33 → Nat → State) : List (Bytes × State) :=
  let pre := tr .precommit 0
  [((ExtraFrame.precommit x.pubBytes variant pv nonce).address, pre),
   ((ExtraFrame.attemptBinding pre pv nonce).address, tr .sourceBinding 1)]

/-- Full decoder list, including its separate opened-leaf prefix. The public anchor
and published nonce are call context, while tc and tr read this attempt's slices. -/
def replayLogX (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tc : Reader40) (tr : Block33 → Nat → State) : List (Bytes × State) :=
  transcriptLogX x p tc ++ leafReads10 x ⟨p, transcriptAnswersX tc⟩ ++ forestReadsX x tr p ++
    headReadsX x variant pv nonce tr

theorem parentReadsX_length (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) : ∀ (ss : List State) (l i : Nat) (v : State),
    (parentReadsX x tr block base l i v ss).length = ss.length := by
  intro ss
  induction ss with
  | nil => intro l i v; rfl
  | cons s ss ih => intro l i v; simp only [parentReadsX, List.length_cons, ih]

theorem pathReadsX_length (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8) :
    (pathReadsX x tr block base p).length = 1 + p.siblings.length := by
  simp only [pathReadsX, List.length_cons, parentReadsX_length]
  omega

def pathShapeX (q : QueryOpening8) : Prop :=
  q.c1.siblings.length = treeHeightX ∧ q.c2.siblings.length = treeHeightX ∧
    q.folded.siblings.length = treeHeightX

theorem queryPathsX_length (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (q : QueryOpening8) (shape : pathShapeX q) : (queryPathsX x tr q).length = 57 := by
  simp only [queryPathsX, List.length_append, pathReadsX_length]
  rcases shape with ⟨a,b,c⟩
  simp only [treeHeightX] at a b c
  omega

theorem forestReadsX_length_list (x : AspisRR.Public) (tr : Block33 → Nat → State) :
    ∀ (qs : List QueryOpening8), (∀ q ∈ qs, pathShapeX q) →
      (qs.flatMap (queryPathsX x tr)).length = qs.length * 57 := by
  intro qs
  induction qs with
  | nil => intro h; simp
  | cons q qs ih =>
    intro h
    have hq : pathShapeX q := h q (by simp)
    have ht : ∀ q ∈ qs, pathShapeX q := by intro q hmem; exact h q (by simp [hmem])
    simp only [List.flatMap_cons, List.length_append, queryPathsX_length x tr q hq, ih ht, List.length_cons]
    omega

theorem replayLogX_length (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tc : Reader40) (tr : Block33 → Nat → State)
    (count : p.openings.length = 22) (shape : ∀ q ∈ p.openings, pathShapeX q) :
    (replayLogX x p variant pv nonce tc tr).length = 1437 := by
  have hp := forestReadsX_length_list x tr p.openings shape
  have leaves : (leafReads10 x ⟨p, transcriptAnswersX tc⟩).length = p.openings.length * 3 := by
    unfold leafReads10 openedLeaves10
    simp only [List.length_map]
    rw [flatMap_const_lengthX _ _ 3 (fun _ => rfl)]
  simp only [replayLogX, List.length_append, transcriptLogX_length, leaves, forestReadsX,
    hp, headReadsX, List.length_cons, List.length_nil, count]

#print axioms parentReadsX_length
#print axioms pathReadsX_length
#print axioms queryPathsX_length
#print axioms replayLogX_length
end PTOP.ComposeReplayX
end
