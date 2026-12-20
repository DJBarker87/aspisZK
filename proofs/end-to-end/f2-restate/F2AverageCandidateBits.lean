import F2AverageReplySize

/-! Read a complete candidate using an initial public reply followed by presence bits. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.CandidateBits
open Classical F2WitnessIdeal F2Reduction IdealKeyRecovery WitnessHardnessN1
attribute [local irreducible] Finset.univ

open AspisR1.SpendRelation (Wspend)
abbrev Candidate := AspisRR.Public × Wspend
def code := Classical.choice ReplyBits.witness_code_exists
def recover (v : Wspend) : (Fin 8112 → Bool) → Wspend :=
  fun bits => if h : ∃ w, code w = bits then Classical.choose h else v

theorem recover_code (v w : Wspend) : recover v (code w) = w := by
  have he : ∃ u, code u = code w := ⟨w,rfl⟩
  rw [recover,dite_eq_left he]
  exact code.injective (Classical.choose_spec he)

abbrev Reply := Option AspisRR.Public
abbrev Tree := Inter (Option (Fin 8112)) AspisRR.Public (Option Candidate)
def read : (n : Nat) → (Fin n → Fin 8112) → ((Fin n → Bool) → Tree) → Tree
  | 0, _, cont => cont Fin.elim0
  | n+1, idx, cont => .pub (some (idx 0)) fun ans =>
      read n (fun i => idx i.succ) (fun rest => cont (Fin.cons ans.isSome rest))

variable (O : Option (Fin 8112) → Reply) (H : Key × Option Key → Key)

def vector (n : Nat) (idx : Fin n → Fin 8112) : Fin n → Bool :=
  fun i => (O (some (idx i))).isSome

theorem read_result (n : Nat) (idx : Fin n → Fin 8112) (cont : (Fin n → Bool) → Tree) :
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

#print axioms recover_code
#print axioms read_result
end AspisE2E.F2Average.CandidateBits
