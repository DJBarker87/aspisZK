import AspisRR50Authentication
import AspisRRKS14Decision
import AspisRRReadScope

/-! Authentication for paths using the item-29 node layout. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS23
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 BinMerkle32Path AspisRR.Round50 AspisRR.RoundKS9
attribute [local instance] Classical.propDecidable

def node (c : Fin 2 → State) : Bytes := nodeC 0xFF (c 0) (c 1)

theorem node_injective : Function.Injective node := by
  intro a b eq
  have l := congrArg (fun x : Bytes => (x.drop 1).take 32) eq
  have r := congrArg (fun x : Bytes => x.drop 34) eq
  have al : a 0 = b 0 := by
    apply AspisRR.ReadScope.bytes_injective
    simpa [node,nodeC,bytes_length] using l
  have ar : a 1 = b 1 := by
    apply AspisRR.ReadScope.bytes_injective
    simpa [node,nodeC,List.drop_append,bytes_length] using r
  funext i
  fin_cases i <;> assumption

def fold : {slots : List (Fin 2)} → Path slots → State → (Bytes → State) → State
  | _, .nil, x, _ => x
  | slot :: _, .cons s p, x, H => fold p (H (node (fillChild slot s x))) H

def trace : {slots : List (Fin 2)} → Path slots → State → (Bytes → State) → List Bytes
  | _, .nil, _, _ => []
  | slot :: _, .cons s p, x, H => let a := node (fillChild slot s x); a :: trace p (H a) H

theorem path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (l r : State)
    (lr : RecordedInputs H v.1 (trace lp l H))
    (rr : RecordedInputs H v.1 (trace rp r H))
    (root : fold lp l H = fold rp r H) :
    (l = r ∧ trace lp l H = trace rp r H) ∨ BinCombinedMerkleCollision.Coll iv Q v := by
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
        let a := node (fillChild slot ls l)
        let b := node (fillChild slot rs r)
        have tl : RecordedInputs H v.1 (trace lt (H a) H) := by
          intro q hq; exact lr q (List.mem_cons_of_mem _ hq)
        have tr : RecordedInputs H v.1 (trace rt (H b) H) := by
          intro q hq; exact rr q (List.mem_cons_of_mem _ hq)
        obtain ⟨sameHash,sameTail⟩ := ih lt rt (H a) (H b) tl tr root
        have sameInput : a = b := by
          rcases recorded_equal_or_collision iv Q H v consistent budget a b
            (lr a List.mem_cons_self) (rr b List.mem_cons_self) sameHash with eq | hc
          · exact eq
          · exact False.elim (coll hc)
        have child := congrFun (node_injective sameInput) slot
        have start : l = r := by simpa [fillChild] using child
        exact ⟨start,by simpa only [trace,a,b,sameInput] using congrArg (List.cons b) sameTail⟩

theorem leaf_path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (a b : Bytes)
    (lr : RecordedInputs H v.1 (a :: trace lp (H a) H))
    (rr : RecordedInputs H v.1 (b :: trace rp (H b) H))
    (root : fold lp (H a) H = fold rp (H b) H) :
    (a = b ∧ trace lp (H a) H = trace rp (H b) H) ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  rcases path_authentication iv Q H v consistent budget lp rp (H a) (H b)
    (fun q hq => lr q (List.mem_cons_of_mem _ hq))
    (fun q hq => rr q (List.mem_cons_of_mem _ hq)) root with good | coll
  · rcases recorded_equal_or_collision iv Q H v consistent budget a b
      (lr a List.mem_cons_self) (rr b List.mem_cons_self) good.1 with eq | coll
    · exact Or.inl ⟨eq,good.2⟩
    · exact Or.inr coll
  · exact Or.inr coll

#print axioms node_injective
#print axioms path_authentication
#print axioms leaf_path_authentication
end AspisRR.RoundKS23
end
