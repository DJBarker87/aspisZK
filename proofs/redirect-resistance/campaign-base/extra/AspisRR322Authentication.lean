import AspisRR322Paths
import AspisRRKS58Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisR1.BinMerkle32Path
open Round50 (TreeBuild RecordedInputs)
open Round51 (position position_slots)
open AspisRefine.HonestMerkleTree (appendPath)

open Round50 (recorded_equal_or_collision)
theorem path_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (l r : State)
    (lr : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) lp l H))
    (rr : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) rp r H))
    (root : RoundKS28.fold (childrenNode node) lp l H = RoundKS28.fold (childrenNode node) rp r H) :
    (l = r ∧ RoundKS28.trace (childrenNode node) lp l H = RoundKS28.trace (childrenNode node) rp r H) ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  left
  induction slots generalizing l r with
  | nil => cases lp; cases rp; exact ⟨root,rfl⟩
  | cons slot slots ih =>
    cases lp with
    | cons ls lt =>
      cases rp with
      | cons rs rt =>
        let a := childrenNode node (fillChild slot ls l)
        let b := childrenNode node (fillChild slot rs r)
        have tl : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) lt (H a) H) := by
          intro q hq; exact lr q (List.mem_cons_of_mem _ hq)
        have tr : RecordedInputs H v.1 (RoundKS28.trace (childrenNode node) rt (H b) H) := by
          intro q hq; exact rr q (List.mem_cons_of_mem _ hq)
        obtain ⟨sameHash,sameTail⟩ := ih lt rt (H a) (H b) tl tr root
        have sameInput : a = b := by
          rcases recorded_equal_or_collision iv Q H v consistent budget a b
            (lr a List.mem_cons_self) (rr b List.mem_cons_self) sameHash with eq | hc
          · exact eq
          · exact False.elim (coll hc)
        have child := congrFun (injective sameInput) slot
        have start : l = r := by simpa [fillChild] using child
        exact ⟨start,by simpa only [RoundKS28.trace,a,b,sameInput] using congrArg (List.cons b) sameTail⟩

theorem leaf_path_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (a b : Bytes)
    (lr : RecordedInputs H v.1 (a :: RoundKS28.trace (childrenNode node) lp (H a) H))
    (rr : RecordedInputs H v.1 (b :: RoundKS28.trace (childrenNode node) rp (H b) H))
    (root : RoundKS28.fold (childrenNode node) lp (H a) H = RoundKS28.fold (childrenNode node) rp (H b) H) :
    (a = b ∧ RoundKS28.trace (childrenNode node) lp (H a) H = RoundKS28.trace (childrenNode node) rp (H b) H) ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  rcases path_authentication node injective iv Q H v consistent budget lp rp (H a) (H b)
    (fun q hq => lr q (List.mem_cons_of_mem _ hq))
    (fun q hq => rr q (List.mem_cons_of_mem _ hq)) root with good | coll
  · rcases recorded_equal_or_collision iv Q H v consistent budget a b
      (lr a List.mem_cons_self) (rr b List.mem_cons_self) good.1 with eq | coll
    · exact Or.inl ⟨eq,good.2⟩
    · exact Or.inr coll
  · exact Or.inr coll


/-- Source heights depend on events alone; publication changes only the result. -/
theorem heights_result (r : SRun) (result : Reply) :
    Round89.SourceHeights {r with result := result} ↔ Round89.SourceHeights r := Iff.rfl

/-- Source heights follow from authored model code, independently of answers. -/
theorem callN_heights (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) :
    Round89.SourceHeights (eval H (callCodeN node tape seed x h)).2.privateRun := by
  simp only [callCodeN,publishedCode,published_eval,Round163Core.publish]
  apply (heights_result _ _).mpr
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt,jointCode,if_pos pub,joint_eval,Round320.replay]
    exact joint_heights node (Round196.saltsN tape h) (Round196.baseN h.replies.length) H x 18 rfl
  · intro done id t n e root hit
    simp [codeAt,jointCode,pub,eval,Round320.replay,SRun.eventAt] at hit

/-- A saved leaf of an actual visit has its height-18 path in the full genNK log. -/
theorem genNK_historical_path (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    ∃ path : Path (BinMultiproof.slots 18 l.position),
      RoundKS28.fold (childrenNode node) path (H l.address) H = l.root ∧
      RecordedInputs H (eval H (erase (genNK node tape C D d))).1 (fullTrace node H path l.address) := by
  obtain ⟨tail,hpref⟩ := genNK_visit_shared_log node tape C D d H v member
  have emb : ∀ q ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      q ∈ (eval H (erase (genNK node tape C D d))).1 := by
    intro q hq
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d)),hpref]
    exact List.mem_append_left _ hq
  have consistent : ∀ q ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      q.2 = H q.1 := fun q hq => FS.eval_consistent H _ q (emb q hq)
  obtain ⟨depth,b,done,root,valid,prior,marker,coverage⟩ :=
    (genNK_visit_wellformed node width head tape C D d H v member).2.1 t l saved
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D d H v member
  have heights := callN_heights node tape seed v.publicInput v.history H
  rw [← code] at heights
  have height : depth = 18 := (heights done l.instanceId t depth b.event l.root marker).trans (Round89.height_eq t)
  subst depth
  obtain ⟨value,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have bmem := (coverage j l).mp ⟨value,p,c,o,hit,rfl⟩
  obtain ⟨slots,len,pos,path,fold,reads⟩ := build_path node H v.publicInput v.history v.call.privateRun
    consistent l.instanceId t l.root b 0 j l valid bmem
  have eq : BinMultiproof.slots 18 l.position = slots := by
    rw [← len,pos]
    exact position_slots slots 0
  rw [eq]
  exact ⟨path,fold.trans root,fun a ha => emb _ (reads a ha)⟩

theorem item29_children_injective : Function.Injective (childrenNode item29Node) := by
  intro a b eq
  have same := item29_node_injective _ _ _ _ eq
  funext i
  fin_cases i
  · exact same.1
  · exact same.2

/-- Authentication of an actual saved leaf against any recorded path at the same slot/root. -/
theorem genNK_saved_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l)
    (path : Path (BinMultiproof.slots 18 l.position)) (a : Bytes)
    (recorded : RecordedInputs H (eval H (erase (genNK node tape C D d))).1 (fullTrace node H path a))
    (root : RoundKS28.fold (childrenNode node) path (H a) H = l.root) :
    l.address = a ∨ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))) := by
  obtain ⟨hp,hr,hl⟩ := genNK_historical_path node width head tape C D d H v member t l saved
  rcases leaf_path_authentication node injective iv Q H _ (FS.eval_consistent H _) budget hp path
    l.address a hl recorded (hr.trans root.symm) with good | collision
  · exact Or.inl good.1
  · exact Or.inr collision

/-- Item-29 authentication has no honest/provider/classifier premise. -/
theorem item29_genNK_saved_authentication {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (v : Invocation SRun)
    (member : v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2)
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l)
    (path : Path (BinMultiproof.slots 18 l.position)) (a : Bytes)
    (recorded : RecordedInputs H (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 (fullTrace item29Node H path a))
    (root : RoundKS28.fold (childrenNode item29Node) path (H a) H = l.root) :
    l.address = a ∨ BinCombinedMerkleCollision.Coll iv Q (eval H (erase
      (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))) :=
  genNK_saved_authentication item29Node item29_node_length item29_head item29_children_injective
    tape C D (RoundKS14.decision RoundKS14.separatedNode) H iv Q budget v member t l saved path a recorded root

#print axioms path_authentication
#print axioms leaf_path_authentication
#print axioms heights_result
#print axioms callN_heights
#print axioms genNK_historical_path
#print axioms item29_children_injective
#print axioms genNK_saved_authentication
#print axioms item29_genNK_saved_authentication
end AspisRR.Round322
end
