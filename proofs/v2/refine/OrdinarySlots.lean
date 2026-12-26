import FieldSlots

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def ordinaryRow (i : Test) (k : ℕ) : ℕ :=
  match i with
  | .copy => k
  | .theta => 4
  | .equality => 5+k
  | .mu => 15
  | .eta => 16
  | .masked => 17+k
  | .kappa => 31
  | .residual => 35
  | .finalBatch => 49
  | .finalRounds => 50+k
  | _ => 0

def coord (i : Test) (k : ℕ) := if i = .masked ∨ i = .finalRounds then k else 0

def Single (i : Test) := i ≠ .ood ∧ i ≠ .queries ∧ i ≠ .fold₀ ∧ i ≠ .fold₁ ∧ i ≠ .affineBatch

theorem ordinary_table (i : Test) (single : Single i) (k : Fin (v2 e i).count) :
    let r := ordinaryRow i k.val
    r ∈ rows ∧ (r ≠ 27 ∧ r ≠ 30 ∧ r ≠ 32 ∧ r ≠ 33 ∧ r ≠ 34) ∧
    (stageOf r).1 = i ∧ position r [1] 0 = some (k.val,0) ∧
    (if r ≤ 3 then (Test.copy,0) else if 5 ≤ r ∧ r ≤ 14 then (.equality,0)
      else stageOf r) = (i,coord i k.val) := by
  revert k
  cases i <;> simp only [Single,ne_eq,not_true_eq_false,
    false_and,and_false] at single
  all_goals first | contradiction | (simp only [v2,fieldStream]; decide)

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}
variable (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
  (ok : parseProof t (script log) x c s pub = some z)

include ord uniq ok

theorem ordinary_slot {i : Test} (single : Single i) (k : Fin (v2 e i).count)
    (j : Fin (width i)) (hj : j.val = 0) :
    (probe e t (script log i (coord i k.val)).pos i k j).isSome := by
  obtain ⟨mem,hr,stage,adr,eq⟩ := ordinary_table i single k
  have p := single_slot ord uniq ok mem hr k j stage (by rw [hj]; exact adr)
  have shift := congrArg (fun q => (script log q.1 q.2).pos) eq
  dsimp only at shift
  unfold startPos at p
  split_ifs at p shift <;> rw [← shift] <;> exact p

theorem all_field_slots (i : Test) (a : i ≠ .ood) (b : i ≠ .queries)
    (k : Fin (v2 e i).count) (j : Fin (width i)) :
    (probe e t (script log i (coord i k.val)).pos i k j).isSome := by
  have hj : j.val = 0 := by
    have h := j.isLt
    have one : width i = 1 := by cases i <;> first | rfl | exact False.elim (a rfl) | exact False.elim (b rfl)
    omega
  by_cases f : i = .fold₀
  · subst i
    exact fold_slot ord uniq ok 32 (.inl rfl) .fold₀ rfl k k.isLt j hj
  by_cases g : i = .fold₁
  · subst i
    exact fold_slot ord uniq ok 33 (.inr rfl) .fold₁ rfl k k.isLt j hj
  by_cases h : i = .affineBatch
  · subst i
    rw [show j = (0 : Fin 1) from Fin.ext hj]
    exact affine_slot ord uniq ok k
  exact ordinary_slot ord uniq ok ⟨a,b,f,g,h⟩ k j hj

#print axioms ordinary_table
#print axioms ordinary_slot
#print axioms all_field_slots
end
end V2.Refine.OnlineProof
