import AspisRR50Authentication
import AspisHonestMerkleTree
import BinMultiproof

/-! Paths extracted from completed structured trees, including all received
node equations. These are model lemmas; depth is retained, not assumed 18. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path
open Round50
open AspisRefine.HonestMerkleTree (appendPath fold_append)

/-- Low-to-high slots decode to an absolute leaf index from a subtree index. -/
def position (slots : List (Fin 2)) (i : Nat) : Nat :=
  slots.foldr (fun s j => 2*j+s.val) i

theorem position_slots (slots : List (Fin 2)) (i : Nat) :
    BinMultiproof.slots slots.length (position slots i) = slots := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    have div : (2*position ss i+s.val)/2 = position ss i := by omega
    have rem : BinMultiproof.slot (2*position ss i+s.val) = s := by
      apply Fin.ext
      change (2*position ss i+s.val)%2 = s.val
      omega
    change BinMultiproof.slot (2*position ss i+s.val) ::
      BinMultiproof.slots ss.length ((2*position ss i+s.val)/2) = s :: ss
    rw [rem,div,ih]

theorem trace_append (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    inputTrace H (appendPath p q) v =
      inputTrace H p v ++ inputTrace H q (foldPath H p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons siblings tail ih =>
    simp only [appendPath,inputTrace,foldPath,List.cons_append]
    rw [ih]

/-- The structured byte constructor is exactly the binary Merkle constructor. -/
theorem node_address (a b : State) :
    nodeInput (![a,b] : Children) = Fixed.nodeAddress a b := by
  unfold nodeInput nodeBytes Fixed.nodeAddress bytes
  rw [List.ofFn_add (n := 32) (m := 32)]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp [childByte]
  · apply congrArg List.ofFn
    funext i
    simp [childByte]

/-- Every leaf of a valid build has a complete historical path in the SAME
shared log. The position equation retains the subtree's absolute index. -/
theorem build_path (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    ∃ slots : List (Fin 2), slots.length = n ∧ l.position = position slots i ∧
      ∃ path : Path slots, foldPath H path (H l.address) = b.root ∧
        RecordedInputs H (Round49.sharedLog x h r)
          (BinMerkle32Leaf.fullTrace H path l.address) := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    have el : l = q := congrArg Prod.snd eq
    subst l
    obtain ⟨_,_,pos,v,p,c,o,atEvent,answer⟩ := valid
    have logged := commit_logged x h r k t q v p c o atEvent
    rw [answer] at logged
    have label : q.label = H q.address := consistent _ logged
    refine ⟨[],rfl,pos,.nil,label.symm,?_⟩
    intro a ha
    have ea : a = q.address := List.mem_singleton.mp ha
    subst a
    rw [← label]
    exact logged
  | @node n k a b value ia ib =>
    obtain ⟨v,p,c,o,atEvent,answer⟩ := valid.2.2.1
    have logged := node_logged x h r k id t n i a.event b.event a.root b.root v p c o atEvent
    rw [answer] at logged
    have received : value = H (Fixed.nodeAddress a.root b.root) := consistent _ logged
    have hash : H (nodeInput (![a.root,b.root] : Children)) = value := by
      rw [node_address]
      exact received.symm
    have recorded : (nodeInput (![a.root,b.root] : Children),
        H (nodeInput (![a.root,b.root] : Children))) ∈ Round49.sharedLog x h r := by
      simpa only [node_address,← received] using logged
    have extend (s : Fin 2) (child : TreeBuild n)
        (childRoot : child.root = (![a.root,b.root] : Children) s)
        (result : ∃ slots : List (Fin 2), slots.length = n ∧
          l.position = position slots (2*i+s.val) ∧
          ∃ path : Path slots, foldPath H path (H l.address) = child.root ∧
            RecordedInputs H (Round49.sharedLog x h r)
              (BinMerkle32Leaf.fullTrace H path l.address)) :
        ∃ slots : List (Fin 2), slots.length = n+1 ∧ l.position = position slots i ∧
          ∃ path : Path slots, foldPath H path (H l.address) = value ∧
            RecordedInputs H (Round49.sharedLog x h r)
              (BinMerkle32Leaf.fullTrace H path l.address) := by
      obtain ⟨slots,len,pos,path,fold,reads⟩ := result
      have fill : fillChild s (![a.root,b.root] : Children) child.root =
          (![a.root,b.root] : Children) := by
        rw [childRoot]
        exact Function.update_eq_self _ _
      refine ⟨slots++[s],by simp [len],?_,
        appendPath path (.cons (slot := s) (![a.root,b.root] : Children) .nil),?_,?_⟩
      · simpa only [position,List.foldr_append,List.foldr_cons,List.foldr_nil] using pos
      · rw [fold_append,fold]
        simpa only [foldPath,fill] using hash
      · intro q hq
        simp only [BinMerkle32Leaf.fullTrace,trace_append,fold,inputTrace,fill,
          List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq
        rcases hq with eq | old | eq
        · subst q
          exact reads _ List.mem_cons_self
        · exact reads q (List.mem_cons_of_mem _ old)
        · subst q
          exact recorded
    rcases List.mem_append.mp member with left | right
    · exact extend 0 a rfl (ia (2*i) valid.2.2.2.1 left)
    · exact extend 1 b rfl (ib (2*i+1) valid.2.2.2.2 right)

/-- Completed coverage discharges the historical recorded-path premise for
EVERY saved leaf, at its exact position and its actual (existential) depth. -/
theorem historical_path (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (good : WellFormedTree x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ n, ∃ path : Path (BinMultiproof.slots n l.position),
      foldPath H path (H l.address) = l.root ∧
      RecordedInputs H (Round49.sharedLog x h r)
        (BinMerkle32Leaf.fullTrace H path l.address) := by
  obtain ⟨n,b,done,root,valid,prior,marker,j,member⟩ := saved_build x h r good t l saved
  obtain ⟨slots,len,pos,path,fold,reads⟩ := build_path H x h r consistent
    l.instanceId t l.root b 0 j l valid member
  have eq : BinMultiproof.slots n l.position = slots := by
    rw [← len,pos]
    exact position_slots slots 0
  refine ⟨n,?_⟩
  rw [eq]
  exact ⟨path,fold.trans root,reads⟩

#print axioms position_slots
#print axioms trace_append
#print axioms node_address
#print axioms build_path
#print axioms historical_path
end AspisRR.Round51
end
