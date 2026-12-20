import F2AverageReplies

/-! A finite public-reply channel in the exact interactive tree type.
Each bit uses only presence versus absence of a fixed public value. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.ReplyBits
open Classical F2WitnessIdeal F2Reduction IdealKeyRecovery WitnessHardnessN1
attribute [local irreducible] Finset.univ

theorem code_exists : Nonempty (Key ↪ (Fin 248 → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [card_key,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  norm_num [MerkleForest.poseidon2DigestCard]

def code := Classical.choice code_exists
def recover : (Fin 248 → Bool) → Key := Function.invFun code
theorem recover_code (k : Key) : recover (code k) = k :=
  Function.leftInverse_invFun code.injective k

abbrev Reply := Option AspisRR.Public
abbrev Tree := Inter (Option (Fin 248)) AspisRR.Public (Option Key)
def read : (n : Nat) → (Fin n → Fin 248) → ((Fin n → Bool) → Tree) → Tree
  | 0, _, cont => cont Fin.elim0
  | n+1, idx, cont => .pub (some (idx 0)) fun ans =>
      read n (fun i => idx i.succ) (fun rest => cont (Fin.cons ans.isSome rest))

variable (O : Option (Fin 248) → Reply) (H : Key × Option Key → Key)

def vector (n : Nat) (idx : Fin n → Fin 248) : Fin n → Bool :=
  fun i => (O (some (idx i))).isSome

theorem read_result (n : Nat) (idx : Fin n → Fin 248) (cont : (Fin n → Bool) → Tree) :
    ((read n idx cont).eval O H).1 = ((cont (vector O n idx)).eval O H).1 ∧
    (read n idx cont).kdfQs O H = (cont (vector O n idx)).kdfQs O H ∧
    (F2Average.replies O (read n idx cont)).length =
      n + (F2Average.replies O (cont (vector O n idx))).length := by
  induction n with
  | zero =>
    have he : Fin.elim0 = vector O 0 idx := by funext i; exact Fin.elim0 i
    simp only [read,he,zero_add,and_self]
  | succ n ih =>
    let a := O (some (idx 0))
    let tail := fun i : Fin n => idx i.succ
    have he : Fin.cons a.isSome (vector O n tail) = vector O (n+1) idx := by
      funext i
      cases i using Fin.cases <;> simp [vector,a,tail]
    have h := ih tail (fun rest => cont (Fin.cons a.isSome rest))
    rw [he] at h
    refine ⟨h.1,h.2.1,?_⟩
    rw [read,replies,List.length_cons]
    exact (congrArg Nat.succ h.2.2).trans (by omega)

#print axioms code_exists
#print axioms recover_code
#print axioms read_result
end AspisE2E.F2Average.ReplyBits
