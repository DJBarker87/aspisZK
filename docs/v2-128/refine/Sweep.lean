import Drive
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def calls (d : Bool) (a b : Bytes) := if d then [a,b] else [a]

def up (H : Bytes → Block) (x : Cell) (a b : Bytes) : Cell :=
  ⟨parent x.key,value (H a),value (H b)⟩

def Alone (x : Cell) (xs : List Cell) :=
  ∀ y ys, xs = y::ys → parent y.key ≠ parent x.key

inductive Hop (nodes : Slots) (x : Cell) (k : ℕ) :
    List Cell → List Cell → ℕ → Bytes → Bytes → Prop where
  | both {y ys} (eq : parent y.key = parent x.key) :
      Hop nodes x k (y::ys) ys k (branch x.a y.a) (branch x.b y.b)
  | single {xs a b} (alone : Alone x xs) (enough : k+32 ≤ nodes.1.val.length)
      (left : bytes ((nodes.1.val.drop k).take 32) = octets a)
      (right : bytes ((nodes.2.val.drop k).take 32) = octets b) :
      Hop nodes x k xs xs (k+32) (sideKey x.key x.a a) (sideKey x.key x.b b)

abbrev Answer := Option (List Cell × ℕ)

def prepend (x : Cell) (r : Answer) : Answer := r.map fun (xs,k) => (x::xs,k)

/-- Keys in call order, including all completed parents on a short read. -/
inductive Sweep (H : Bytes → Block) (d : Bool) (nodes : Slots) :
    List Cell → ℕ → List Bytes → Answer → Prop where
  | finish {k} : Sweep H d nodes [] k [] (some ([],k))
  | short {x xs k} (alone : Alone x xs) (lt : nodes.1.val.length < k+32) :
      Sweep H d nodes (x::xs) k [] none
  | step {x xs ys k l a b keys r} (h : Hop nodes x k xs ys l a b)
      (rest : Sweep H d nodes ys l keys r) :
      Sweep H d nodes (x::xs) k (calls d a b ++ keys) (prepend (up H x a b) r)

theorem hop_order {nodes : Slots} {x : Cell} {xs ys : List Cell} {k l : ℕ} {a b : Bytes}
    (h : Hop nodes x k xs ys l a b) (ord : Sorted (x::xs)) :
    Sorted ys ∧ (∀ z ∈ ys, x.key.val/2 < z.key.val/2) ∧ ys.length ≤ xs.length := by
  rw [Sorted,List.pairwise_cons] at ord
  cases h with
  | @both y ys eq =>
    have e := paired_keys _ _ (ord.1 y (by simp)) eq
    obtain ⟨lt,r⟩ := List.pairwise_cons.mp ord.2
    refine ⟨r,fun z hz => ?_,by simp⟩
    have := lt z hz
    omega
  | @single xs a b alone =>
    refine ⟨ord.2,?_,le_rfl⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have ne : y.key.val/2 ≠ x.key.val/2 := by
        intro e
        apply alone y ys rfl
        exact UScalar.val_eq_imp _ _ (by rw [parent_val,parent_val,e])
      have lt := ord.1 y (by simp)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · omega
      · have := (List.pairwise_cons.mp ord.2).1 z hz
        omega

theorem sweep_order {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) →
      Sorted ys ∧ (∀ z ∈ ys, ∃ x ∈ xs, z.key.val = x.key.val/2) := by
  induction h with
  | finish => simp [Sorted]
  | short => simp
  | @step x xs tail k m a b ks r hop _ ih =>
    obtain ⟨order,lt,_⟩ := hop_order hop ord
    intro ys l e
    cases r with
    | none => contradiction
    | some q =>
      obtain ⟨us,u⟩ := q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨sorted,mem⟩ := ih order us u rfl
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_,sorted⟩
        obtain ⟨t,ht,eq⟩ := mem z hz
        rw [up,parent_val,eq]
        exact lt t ht
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨x,by simp,parent_val _⟩
      obtain ⟨t,ht,eq⟩ := mem z hz
      exact ⟨t,by cases hop <;> simp [ht],eq⟩

#print axioms hop_order
#print axioms sweep_order
end
end V2.Refine
