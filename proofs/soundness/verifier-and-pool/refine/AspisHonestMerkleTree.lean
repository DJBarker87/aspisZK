import BinMerkleProgram

/-! Forward authentication paths of complete binary trees. Trees and paths
stay symbolic. No injectivity, collision freedom, recorded-table recovery or
acceptance assumption is used. Sparse-table serialization remains separate. -/
set_option autoImplicit false
namespace AspisRefine.HonestMerkleTree
open AspisR1.BinMerkle32Path AspisR1.BinMerkleProgram
open AspisV8R19.MemoizedProgramLaw

inductive Tree : Nat → Type where
  | leaf (bytes : List Byte) : Tree 0
  | node {n : Nat} (children : Fin 2 → Tree n) : Tree (n+1)

def root (hash : List Byte → Digest) : {n : Nat} → Tree n → Digest
  | _, .leaf bs => hash bs
  | _, .node children => hash (nodeInput (fun s => root hash (children s)))

def route {n : Nat} (i : Fin 2) (tail : Fin n → Fin 2) : Fin (n+1) → Fin 2 :=
  Fin.cases i tail

def slots : {n : Nat} → (Fin n → Fin 2) → List (Fin 2)
  | 0, _ => []
  | n+1, r => slots (fun i : Fin n => r i.succ) ++ [r 0]

def leafAt : {n : Nat} → Tree n → (Fin n → Fin 2) → List Byte
  | _, .leaf bs, _ => bs
  | n+1, .node children, r => leafAt (children (r 0)) (fun i : Fin n => r i.succ)

def fromLeaves : (n : Nat) → ((Fin n → Fin 2) → List Byte) → Tree n
  | 0, leaves => .leaf (leaves Fin.elim0)
  | n+1, leaves => .node (fun s => fromLeaves n (fun r => leaves (Fin.cons s r)))

theorem fromLeaves_read (n : Nat) (leaves : (Fin n → Fin 2) → List Byte)
    (r : Fin n → Fin 2) : leafAt (fromLeaves n leaves) r = leaves r := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Fin 2) = r := by funext i; exact i.elim0
    exact congrArg leaves h
  | succ n ih =>
    change leafAt (fromLeaves n (fun tail => leaves (Fin.cons (r 0) tail))) (Fin.tail r) = _
    rw [ih, Fin.cons_self_tail]

def appendPath {a b : List (Fin 2)} (p : Path a) (q : Path b) : Path (a ++ b) :=
  match p with
  | .nil => q
  | .cons siblings tail => .cons siblings (appendPath tail q)

theorem fold_append (hash : List Byte → Digest) {a b : List (Fin 2)}
    (p : Path a) (q : Path b) (d : Digest) :
    foldPath hash (appendPath p q) d = foldPath hash q (foldPath hash p d) := by
  induction p generalizing d with
  | nil => rfl
  | cons siblings tail ih => exact ih _

def path (hash : List Byte → Digest) :
    {n : Nat} → (t : Tree n) → (r : Fin n → Fin 2) → Path (slots r)
  | _, .leaf _, _ => .nil
  | n+1, .node children, r =>
      appendPath (path hash (children (r 0)) (fun i : Fin n => r i.succ))
        (.cons (slot := r 0) (fun s => root hash (children s)) .nil)

theorem path_root (hash : List Byte → Digest) :
    ∀ {n : Nat} (t : Tree n) (r : Fin n → Fin 2),
    foldPath hash (path hash t r) (hash (leafAt t r)) = root hash t := by
  intro n t
  induction t with
  | leaf bs => intro r; rfl
  | @node n children ih =>
    intro r
    change foldPath hash
      (appendPath (path hash (children (r 0)) (fun i : Fin n => r i.succ))
        (.cons (slot := r 0) (fun s => root hash (children s)) .nil))
      (hash (leafAt (children (r 0)) (fun i : Fin n => r i.succ))) = _
    rw [fold_append, ih]
    change hash (nodeInput (fillChild (r 0) (fun s => root hash (children s))
      (root hash (children (r 0))))) = _
    have hfill : fillChild (r 0) (fun s => root hash (children s))
        (root hash (children (r 0))) = fun s => root hash (children s) := by
      funext s
      simp only [fillChild, Function.update_eq_self]
    rw [hfill]
    rfl

theorem slots_length {n : Nat} (r : Fin n → Fin 2) : (slots r).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [slots, List.length_append, List.length_singleton] using
      congrArg (fun x => x+1) (ih (fun i => r i.succ))

theorem honest_program (hash : List Byte → Digest) {n : Nat} (t : Tree n)
    (r : Fin n → Fin 2) :
    (eval hash (leafProgram (path hash t r) (leafAt t r))).2 = root hash t := by
  rw [eval_leafProgram]
  exact path_root hash t r

theorem depth18_program (hash : List Byte → Digest)
    (leaves : (Fin 18 → Fin 2) → List Byte) (r : Fin 18 → Fin 2) :
    (slots r).length = 18 ∧
    (eval hash (leafProgram (path hash (fromLeaves 18 leaves) r) (leaves r))).2 =
      root hash (fromLeaves 18 leaves) := by
  refine ⟨slots_length r, ?_⟩
  rw [← fromLeaves_read 18 leaves r]
  exact honest_program hash (fromLeaves 18 leaves) r

#print axioms fromLeaves_read
#print axioms fold_append
#print axioms path_root
#print axioms slots_length
#print axioms honest_program
#print axioms depth18_program
end AspisRefine.HonestMerkleTree
