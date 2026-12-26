import P9.History

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (b : Script Q)

/-- Replay a list of state producers from the initial request. The list
stores the newest producer first. Squeezes are absent. -/
def replay : List (Fin Q) → Prop
  | [] => True
  | i::path => producerAt e t i ∧ previousState (key t i) = path.head?.map (output t) ∧
      replay path

theorem prefixReplay (l r : List (Fin Q)) (h : replay e t (l ++ r)) : replay e t r := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.2

theorem links (i : Fin Q) (path : List (Fin Q)) (ok : replay e t (i::path)) :
    chain e t (key t i) path := by
  induction path generalizing i with
  | nil => exact ok.2.1
  | cons j path ih =>
    have prev : previousState (key t i) = some (output t j) := ok.2.1
    refine ⟨ok.2.2.1,prev,?_,ih _ ok.2.2⟩
    have eq : ∀ k : Key Bytes, previousState k = some (output t j) → output t j ∈ refs k := by
      intro k hk
      cases k with
      | ask u v x d r =>
        have hd : d = output t j := by
          cases u <;> cases v <;> first | contradiction | exact Option.some.inj hk
        simp [refs,hd]
      | _ => contradiction
    exact eq _ prev

def descending (u v : Fin Q) :=
  ∀ i k j n, k < arity i → n < arity j →
    label i k (key t u) → label j n (key t v) → Sequential.prior i k j n

structure Ledger (l : List (Fin Q)) : Prop where
  run : replay e t l
  len : l.length ≤ 246
  order : l.Pairwise (descending t)
  visit : ∀ i k, k < arity i →
    let r := b i k
    key t r.pos = .ask i k (input t r.pos) r.prev r.root ∧
    ∃ pre, l = pre ++ r.pos :: r.path

variable {e t b} {l : List (Fin Q)} (ok : Ledger e t b l)
include ok

theorem frame (i k) (hk : k < arity i) : framedAt e t (b i k) i k := by
  obtain ⟨eq,pre,h⟩ := ok.visit i k hk
  have r := ok.run
  rw [h] at r
  have hr := prefixReplay _ _ _ _ r
  refine ⟨hr.1,eq,links _ _ _ _ hr,?_⟩
  have len := ok.len
  rw [h,List.length_append,List.length_cons] at len
  omega

theorem priorPath (i k) (hk : k < arity i) (j n) (hn : n < arity j)
    (rel : Sequential.prior i k j n ∨ (i = j ∧ k = n)) :
    l.find? (fun z => label j n (key t z)) =
    ((b i k).pos :: (b i k).path).find? (fun z => label j n (key t z)) := by
  obtain ⟨eq,pre,h⟩ := ok.visit i k hk
  have sorted := ok.order
  rw [h,List.pairwise_append] at sorted
  have empty : pre.find? (fun z => label j n (key t z)) = none := by
    rw [List.find?_eq_none]
    intro u hu hit
    have after := sorted.2.2 u hu _ List.mem_cons_self j n i k hn hk hit (by simp [eq,label])
    unfold Sequential.prior at after rel
    rcases rel with (a|⟨rfl,a⟩)|⟨rfl,rfl⟩ <;> rcases after with d|⟨e,d⟩ <;> subst_vars <;> omega
  rw [h,List.find?_append,empty]
  rfl

theorem inOrder : ordered t b := by
  intro i k hk j n hn rel
  have ne : ¬(i = j ∧ k = n) := by
    rintro ⟨rfl,rfl⟩
    unfold Sequential.prior at rel
    omega
  have a := priorPath ok i k hk j n hn (.inl rel)
  have h := priorPath ok j n hn j n hn (.inr ⟨rfl,rfl⟩)
  rw [a] at h
  simpa only [List.find?_cons,(ok.visit _ _ hk).1,(ok.visit _ _ hn).1,label,
    decide_true,decide_false,ne,and_self] using h

theorem precedesZero (i j : Test) (lt : j.ctorIdx < i.ctorIdx) :
    select t j (b i 0).path = some (b j 0).pos := by
  have e : (fun z : Fin Q => match key t z with
      | .ask k 0 _ _ _ => decide (j = k)
      | _ => false) = (fun z => label j 0 (key t z)) := by
    funext z
    cases key t z with
    | ask k n => cases n <;> simp [label,eq_comm]
    | _ => rfl
  have z := inOrder ok i 0 (by cases i <;> decide) j 0 (by cases j <;> decide) (.inl lt)
  rw [← e] at z
  exact z

#print axioms prefixReplay
#print axioms links
#print axioms frame
#print axioms priorPath
#print axioms inOrder
#print axioms precedesZero
end V2.Sound.RO.Exchange.Strict.Run
