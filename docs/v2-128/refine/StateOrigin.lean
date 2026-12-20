import CoinIssue

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def Eligible (x : Bytes) := ¬(33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)

def StateKey (x : Bytes) := (∃ r, framed x r) ∨ x.drop 32 = [2] ∨
  (x.length = header.length + 2037 + 32 ∧ x.take header.length = header)

def Consumer (x : Bytes) := (∃ r, framed x r) ∨ x.drop 32 = [2] ∨
  (33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)

structure OrderedStates (t : Trace) (Q : ℕ) : Prop where
  size : t.length = Q
  first : ∀ {x d}, t.lookup x = some d → ∃ a : Fin Q, Fresh t a x d
  separate : ∀ {x y d}, (x,d) ∈ t → (y,d) ∈ t → StateKey x → Eligible y → x = y
  earlier : ∀ {a b : Fin Q} {x y d}, Fresh t a x (digest y 0) → Fresh t b y d →
    StateKey x → Consumer y → a < b

theorem state_eligible {x : Bytes} (hx : StateKey x) : Eligible x := by
  rintro ⟨lo,hi,one⟩
  rcases hx with ⟨_,_,_,_,sz,_⟩ | adv | ⟨sz,_⟩
  · omega
  · rw [← List.head?_drop,adv] at one
    contradiction
  omega

theorem producer_mem {d : Digest} {i : ℕ} {x : Bytes}
    (h : producer t d = some (i,x)) : (x,d) ∈ t ∧ Eligible x := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    rw [producer] at h
    cases e : producer t d with
    | some z =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      exact ⟨List.mem_cons_of_mem _ (ih e).1,(ih e).2⟩
    | none =>
      rw [e] at h
      change (if _ then some _ else none) = _ at h
      split at h
      next good =>
        cases h
        exact ⟨by simp [good.1],good.2⟩
      contradiction

theorem fresh_prefix {a : Fin Q} {x d} (f : Fresh t a x d) :
    ∃ post, t = post ++ (x,d) :: beforeRead t a ∧ post.length = Q-(a.val+1) := by
  let n := Q-(a.val+1)
  have tail : t.drop n = (x,d) :: beforeRead t a := by
    have h : (t.drop n).head? = some (x,d) := f.1
    rw [beforeRead,show Q-a.val = n+1 by unfold n; omega,← List.drop_drop]
    generalize t.drop n = rest at h ⊢
    cases rest with
    | nil => contradiction
    | cons k rest =>
      simp only [List.head?_cons,Option.some.injEq] at h
      rw [h]; rfl
  refine ⟨t.take n,by rw [← tail,List.take_append_drop],?_⟩
  have bound := congrArg List.length tail
  rw [List.length_drop,List.length_cons] at bound
  rw [List.length_take,min_eq_left (by omega)]

theorem producer_prefix {d : Digest} {i : ℕ} {x : Bytes}
    (h : producer t d = some (i,x)) (post : Trace) :
    producer (post ++ t) d = some (i,x) := by
  induction post with
  | nil => exact h
  | cons a post ih => cases a; rw [List.cons_append,producer,ih]; rfl

theorem first_state (ord : OrderedStates t Q) {a b : Fin Q} {x d}
    (f : Fresh t a x d) (key : StateKey x) (lt : a < b) :
    producer (beforeRead t b) d = some (a.val,x) := by
  obtain ⟨post,eq,len⟩ := fresh_prefix f
  have empty : producer (beforeRead t a) d = none := by
    cases h : producer (beforeRead t a) d with
    | none => rfl
    | some z =>
      obtain ⟨i,y⟩ := z
      obtain ⟨mem,el⟩ := producer_mem h
      have same := ord.separate (d := d) (x := x) (by rw [eq]; simp) (by rw [eq]; simp [mem]) key el
      exact False.elim ((bne_iff_ne.mp (List.lookup_eq_none_iff.mp f.2 _ mem)) same)
  have base : producer ((x,d)::beforeRead t a) d = some (a.val,x) := by
    have sz : (beforeRead t a).length = a.val := by rw [beforeRead,List.length_drop,ord.size]; omega
    rw [producer,empty]
    change (if _ then some _ else none) = _
    rw [ite_eq_left ⟨rfl,state_eligible key⟩,sz]
  unfold beforeRead
  rw [eq,List.drop_append_of_le_length (by omega)]
  exact producer_prefix base _

#print axioms state_eligible
#print axioms producer_mem
#print axioms fresh_prefix
#print axioms producer_prefix
#print axioms first_state
end
end V2.Refine.OnlineProof
