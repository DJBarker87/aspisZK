import P10.Wire

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)

def tick (i : Test) (k : ℕ) := 10*i.ctorIdx+k+1

theorem earlier {i j : Test} {k n : ℕ} (hk : k < arity i) (hn : n < arity j)
    (le : tick j n < tick i k) : Sequential.prior i k j n := by
  have h (a : Test) : arity a ≤ 10 := by cases a <;> decide
  have := h i
  have eq : i.ctorIdx = j.ctorIdx → i = j := by cases i <;> cases j <;> decide
  unfold tick at le
  unfold Sequential.prior
  by_cases y : i.ctorIdx = j.ctorIdx
  · exact .inr ⟨(eq y).symm,by omega⟩
  exact .inl (by omega)

/-- A producer transition consumes the previous state. The clock
increases at each selected absorption and may stay put on advances. -/
inductive Steps : ℕ → List (Fin Q) → Prop where
  | nil : Steps 0 []
  | push {c d : ℕ} {l : List (Fin Q)} (a : Fin Q)
      (pre : Steps c l) (prod : producerAt e t a)
      (link : previousState (key t a) = l.head?.map (output t))
      (time : c ≤ d) (stamp : ∀ i k, k < arity i → label i k (key t a) →
        c < tick i k ∧ tick i k ≤ d) : Steps d (a::l)

variable {e t} {l : List (Fin Q)} {c : ℕ}
theorem schedule (h : Steps e t c l) :
    replay e t l ∧ l.Pairwise (descending t) ∧
    ∀ a ∈ l, ∀ i k, k < arity i → label i k (key t a) → tick i k ≤ c := by
  induction h with
  | nil => exact ⟨trivial,.nil,by simp⟩
  | push a _ prod link time stamp ih =>
    obtain ⟨pre,sort,bound⟩ := ih
    refine ⟨⟨prod,link,pre⟩,List.pairwise_cons.mpr ⟨?_,sort⟩,?_⟩
    · intro b hb i k j n hk hn ha ht
      exact earlier hk hn ((bound _ hb j n hn ht).trans_lt (stamp i k hk ha).1)
    intro b hb i k hk ha
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (stamp _ _ hk ha).2
    · exact (bound _ hb _ _ hk ha).trans time

variable (t)
/-- Select an original request and recover its path as the remaining
suffix of the producer log. -/
def findSlot (i : Test) (k : ℕ) : List (Fin Q) → Option (SlotRecord Q)
  | [] => none
  | a::l =>
    match key t a with
    | .ask j n data d r =>
      if i = j ∧ k = n ∧ data = input t a then some ⟨a,d,r,l⟩ else findSlot i k l
    | _ => findSlot i k l

theorem found (i : Test) (k : ℕ) {a : SlotRecord Q}
    (h : findSlot t i k l = some a) :
    key t a.pos = .ask i k (input t a.pos) a.prev a.root ∧
      ∃ pre, l = pre ++ a.pos :: a.path := by
  induction l with
  | nil => contradiction
  | cons z rest ih =>
    have tail (eq : findSlot t i k rest = some a) :
        key t a.pos = .ask i k (input t a.pos) a.prev a.root ∧
          ∃ pre, z::rest = pre ++ a.pos :: a.path := by
      obtain ⟨v,p,hp⟩ := ih eq
      exact ⟨v,z::p,by rw [hp]; rfl⟩
    rw [findSlot] at h
    split at h
    · rename_i j n data d r eq
      split at h
      · rename_i ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        obtain rfl := Option.some.inj h
        exact ⟨eq,[],rfl⟩
      exact tail h
    · exact tail h

structure Recorded (e : Fin orderF ≃ F) (l : List (Fin Q)) : Prop where
  clock : ∃ c, Steps e t c l
  capacity : l.length ≤ 246
  complete : ∀ i k, k < arity i → (findSlot t i k l).isSome

variable {t}
def script (h : Recorded t e l) : Script Q :=
  fun i k => (findSlot t i k l).getD ((findSlot t .copy 0 l).get (h.complete _ _ (by decide)))

theorem ledger (h : Recorded t e l) : Ledger e t (script h) l := by
  obtain ⟨_,clk⟩ := h.clock
  obtain ⟨a,b,_⟩ := schedule clk
  refine ⟨a,h.capacity,b,?_⟩
  intro i k hk
  have hit := h.complete i k hk
  apply found t i k
  unfold script
  cases hv : findSlot t i k l with
  | none => rw [hv] at hit; contradiction
  | some => rfl

#print axioms schedule
#print axioms found
#print axioms ledger
end V2.Sound.RO.Exchange.Strict.Run
