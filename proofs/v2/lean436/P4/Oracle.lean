import Sound.Sampler

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

def radix : ℕ := 2^256
instance : NeZero radix := ⟨by unfold radix; positivity⟩
abbrev Digest := Fin radix



/-- Typed inputs. The two distinguished fields of a challenge are the
predecessor and the newly absorbed root. Unused fields may be padded. -/
inductive Key (P : Type)
  | leaf (data : P)
  | parent (left right : Digest)
  | ask (stage : Test) (slot : ℕ) (payload : P) (prev root : Digest)
  | other (data : P)

variable {P X : Type}

def refs : Key P → Finset Digest
  | .parent l r | .ask _ _ _ l r => {l,r}
  | _ => ∅

theorem two (k : Key P) : (refs k).card ≤ 2 := by
  cases k <;> simp only [refs, card_empty] <;> first
    | exact Nat.zero_le _
    | exact (card_insert_le _ _).trans (by simp)

abbrev Answer (X : Type) := Digest × X
abbrev Entry (P X : Type) := Key P × Answer X
abbrev Log (P X : Type) := List (Entry P X)
abbrev Fault (P X : Type) := Log P X → Key P → X → Prop

def marked : Log P X → Finset Digest
  | [] => ∅
  | (k,d,_) :: l => insert d (refs k ∪ marked l)

theorem marked_size (l : Log P X) : (marked l).card ≤ 3*l.length := by
  induction l with
  | nil => simp [marked]
  | cons e l ih =>
    rcases e with ⟨k,d,x⟩
    rw [marked,List.length_cons]
    apply (card_insert_le _ _).trans
    have h := card_union_le (refs k) (marked l)
    have := two k
    omega

/-- Newest entry first. Repeated reads consume time and reuse the table. -/
def next (l : Log P X) (k : Key P) (a : Answer X) : Log P X :=
  if ∃ b, (k,b) ∈ l then l else (k,a) :: l

def Safe (l : Log P X) (k : Key P) (a : Answer X) :=
  a.1 ∉ refs k ∪ marked l

def Clean (bad : Fault P X) : Log P X → Prop
  | [] => True
  | (k,a) :: l => Clean bad l ∧ Safe l k a ∧ ¬bad l k a.2

abbrev Policy (P X : Type) := ℕ → Log P X → Key P

def run (policy : Policy P X) : (n : ℕ) → Log P X → (Fin n → Answer X) → Log P X
  | 0, l, _ => l
  | n+1, l, w => run policy n (next l (policy n l) (w 0)) (Fin.tail w)

def hashCost (i : ℕ) := ((i : ℚ) + 2*(i+1)) / 2^256

theorem increment (i : ℕ) : J (i+1) = J i + hashCost i := by
  rw [← hash_budget, ← hash_budget, sum_range_succ]
  rfl

variable [Fintype X] [Nonempty X] (bad : Fault P X) {ε : ℚ}

set_option linter.constructorNameAsVariable false in
theorem step (law : ∀ l k, prob (event (bad l k)) ≤ ε)
    {i : ℕ} (l : Log P X) (k : Key P) (size : l.length ≤ i) :
    prob (event fun a : Answer X => ¬Safe l k a ∨ bad l k a.2) ≤ ε + hashCost i := by
  let banned := refs k ∪ marked l
  have card : banned.card ≤ i + 2*(i+1) := by
    apply (card_union_le _ _).trans
    have := marked_size l
    have := two k
    omega
  have hd : prob banned ≤ hashCost i := by
    unfold prob hashCost
    rw [Fintype.card_fin,radix,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card
  have b := sections (Equiv.prodComm Digest X) (fun _ => event (bad l k)) (fun _ => law l k)
  have h := sections (Equiv.refl (Answer X)) (fun _ => banned) (fun _ => hd)
  apply le_trans _ (prob_join b h)
  apply prob_mono
  intro a ha
  simp only [occurs,Safe,not_not] at ha
  simp only [mem_union, occurs, Equiv.prodComm_apply, Equiv.refl_apply]
  exact ha.symm

attribute [-instance] Fintype.decidablePiFintype in
/-- At most n reads remain after i charged calls. The next input is a
function of the entire previous log and the clock, including on repeats. -/
theorem adaptive (law : ∀ l k, prob (event (bad l k)) ≤ ε) (policy : Policy P X)
    (n i : ℕ) (l : Log P X) (size : l.length ≤ i) (ok : Clean bad l) :
    prob (event fun w => ¬Clean bad (run policy n l w)) ≤ n*ε + J (i+n) - J i := by
  induction n generalizing i l with
  | zero => simp [run,ok,prob,event]
  | succ n ih =>
    let k := policy n l
    let fail := fun a : Answer X => ¬Safe l k a ∨ bad l k a.2
    let e : (Fin (n+1) → Answer X) ≃ Answer X × (Fin n → Answer X) :=
      (Fin.consEquiv (fun _ : Fin (n+1) => Answer X)).symm
    have start := sections e (fun _ => event fail) (fun _ => step bad law l k size)
    let later := fun a : Answer X => event fun w : Fin n → Answer X =>
      ¬fail a ∧ ¬Clean bad (run policy n (next l k a) w)
    have tail : ∀ a, prob (later a) ≤ n*ε + J (i+1+n) - J (i+1) := by
      intro a
      by_cases h : fail a
      · apply le_trans _ (ih (i+1) l (by omega) ok)
        apply prob_mono
        exact fun _ hw => ((occurs.mp hw).1 h).elim
      have good : Clean bad (next l k a) := by
        unfold next
        split
        · exact ok
        · exact ⟨ok,Classical.byContradiction (fun hn => h (.inl hn)),fun hb => h (.inr hb)⟩
      have len : (next l k a).length ≤ i+1 := by
        unfold next
        split
        · exact size.trans (Nat.le_succ _)
        · exact Nat.succ_le_succ size
      apply le_trans _ (ih (i+1) _ len good)
      exact prob_mono fun _ hw => occurs.mpr (occurs.mp hw).2
    have rest := sections (e.trans (Equiv.prodComm _ _)) later tail
    apply le_trans _ ((prob_join start rest).trans_eq ?_)
    · apply prob_mono
      intro w hw
      rw [mem_union]
      by_cases h : fail (w 0)
      · left
        rw [occurs,occurs]
        exact h
      · right
        rw [occurs]
        change Fin.tail w ∈ later (w 0)
        unfold later
        rw [occurs]
        rw [occurs,run] at hw
        exact ⟨h,hw⟩
    · rw [show i + (n+1) = i+1+n by omega, increment i]
      push_cast
      ring

theorem budget (law : ∀ l k, prob (event (bad l k)) ≤ ε) (policy : Policy P X) (Q : ℕ)
    (win : Log P X → Prop) (sound : ∀ l, Clean bad l → ¬win l) :
    prob (event fun w => win (run policy Q [] w)) ≤ Q*ε + J Q := by
  have h := adaptive bad law policy Q 0 [] (le_refl _) trivial
  rw [zero_add, show J 0 = 0 by rw [← hash_budget]; simp,sub_zero] at h
  apply le_trans _ h
  apply prob_mono
  intro w hw
  rw [occurs] at hw ⊢
  exact fun hc => sound _ hc hw

#print axioms two
#print axioms marked_size
#print axioms increment
#print axioms step
#print axioms adaptive
#print axioms budget
end V2.Sound.RO
