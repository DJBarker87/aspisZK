import AspisPrivacyCertificate62b

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate38P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate51P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Forget answers, retaining exactly the opening data used by replayLog51. -/
def pubPath62 (p : TreeOpening8) : PubPath39 :=
  ⟨p.position,p.leaf.tag,p.leaf.payload,p.leaf.salt,p.siblings⟩

def pubPaths62 (p : Publication) : List PubPath39 :=
  p.openings.flatMap (fun q => [pubPath62 q.c1,pubPath62 q.c2,pubPath62 q.folded])

/-- ADDED named premise: equality on the selected list elements. -/
theorem flatMap_ext62 {A B : Type} (l : List A) (f g : A → List B)
    (members_added : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [members_added a (List.mem_cons_self), ih (fun b hb =>
      members_added b (List.mem_cons_of_mem _ hb))]

/-- ADDED named premise: the candidate parent's answers agree with H. -/
theorem parent_replay62 (x : AspisRR.Public) (H : Hash) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) : ∀ (ss : List State) (level pos : Nat) (current : State),
    (∀ e ∈ parentReadsX x tr block base level pos current ss, H e.1 = e.2) →
    (eval H (path38 x pos current ss)).1 = parentReadsX x tr block base level pos current ss := by
  intro ss
  induction ss with
  | nil => intro level pos current faithful_added; rfl
  | cons sibling rest ih =>
    intro level pos current faithful_added
    let a := frameAddress x (if pos % 2 = 0 then .node current sibling else .node sibling current)
    let answer := tr block (base + PModel.offset treeHeightX (level+1) + pos/2)
    have ha : H a = answer := faithful_added (a,answer) (by simp only [parentReadsX,List.mem_cons]; exact Or.inl rfl)
    have ht := ih (level+1) (pos/2) answer (fun e he =>
      faithful_added e (List.mem_cons_of_mem _ he))
    have addr : (if pos % 2 = 0 then frameAddress x (.node current sibling)
      else frameAddress x (.node sibling current)) = a := by dsimp [a]; split_ifs <;> rfl
    simp only [path38,eval,addr,ha,ht,parentReadsX]
    rfl

/-- ADDED named premise: all candidate path answers agree with H. -/
theorem path_replay62 (x : AspisRR.Public) (H : Hash) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8)
    (faithful_added : ∀ e ∈ pathReadsX x tr block base p, H e.1 = e.2) :
    (eval H (replayProg39 x (pubPath62 p))).1 = pathReadsX x tr block base p := by
  have ha : H (frameAddress x (.leaf p.leaf.tag p.leaf.payload p.leaf.salt)) = p.leaf.digest :=
    faithful_added _ (List.mem_cons_self)
  have ht := parent_replay62 x H tr block base p.siblings 0 p.position p.leaf.digest
    (fun e he => faithful_added e (List.mem_cons_of_mem _ he))
  simp only [replayProg39,pubPath62,eval,ha,ht,pathReadsX]

/-- ADDED named premise: the forest segment agrees with H. -/
theorem forest_replay62 (x : AspisRR.Public) (H : Hash) (tr : Block33 → Nat → State)
    (p : Publication)
    (faithful_added : ∀ e ∈ forestReadsX x tr p, H e.1 = e.2) :
    replayLog39 H x (pubPaths62 p) = forestReadsX x tr p := by
  unfold replayLog39 pubPaths62 forestReadsX
  rw [List.flatMap_assoc]
  apply flatMap_ext62
  intro q hq
  have hf : ∀ e ∈ queryPathsX x tr q, H e.1 = e.2 := fun e he =>
    faithful_added e (List.mem_flatMap.mpr ⟨q,hq,he⟩)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  unfold queryPathsX
  rw [path_replay62 x H tr .prefixTranscript 0 q.c1
      (fun e he => hf e (List.mem_append_left _ (List.mem_append_left _ he))),
    path_replay62 x H tr .prefixTranscript (2*2^18+6) q.c2
      (fun e he => hf e (List.mem_append_left _ (List.mem_append_right _ he))),
    path_replay62 x H tr .opening (10+2*2^18) q.folded
      (fun e he => hf e (List.mem_append_right _ he))]
  simp only [List.append_assoc]

/-- ADDED named premise: the two head answers agree with H. -/
theorem head_replay62 (x : AspisRR.Public) (H : Hash) (variant : PVSim.Prelude.Byte)
    (pv nonce : State) (tr : Block33 → Nat → State)
    (faithful_added : ∀ e ∈ headReadsX x variant pv nonce tr, H e.1 = e.2) :
    headReads51 H x variant pv nonce = headReadsX x variant pv nonce tr := by
  have h1 := faithful_added ((ExtraFrame.precommit x.pubBytes variant pv nonce).address,tr .precommit 0)
    (by simp [headReadsX])
  have h2 := faithful_added ((ExtraFrame.attemptBinding (tr .precommit 0) pv nonce).address,tr .sourceBinding 1)
    (by simp [headReadsX])
  simp only [headReads_eq51,precommitFrame51,bindingFrame51,PVSim.Prelude.answer,h1,h2,headReadsX]

#print axioms parent_replay62
#print axioms path_replay62
#print axioms forest_replay62
#print axioms head_replay62
end PTOP.AspisPrivacyCertificate62
