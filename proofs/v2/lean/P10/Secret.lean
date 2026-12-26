import P5.Session

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Secret
open PMF
open scoped Classical
set_option autoImplicit false

variable {K Z V : Type} {U m a q : ℕ} [NeZero U]

/-- An index names a hidden word and a way of reading it from a request.
Different counter values can use the same index. -/
structure Batch (K Z : Type) (U m : ℕ) [NeZero U] (I : Type) extends Program K U m where
  pin : I → Fin m
  field : I → K → Fin U
  covers : ∀ w i k, input i w = some k → ∃ j, w (pin j) = field j k
  separate : ∀ w, Function.Injective w → ∀ i j k, input i w = some k →
    input j w = some k → i = j
  emit : Labels m U → Z
  blind : Labels m U → Z
  hidden : ∀ j x y, (∀ l, l ≠ pin j → x l = y l) → blind x = blind y
  check : I → Fin m
  same : ∀ w, (∀ j, w (check j) ≠ 0) → emit w = blind w

/-- A deterministic suffix after fixing the future coins. The trace may
depend on the answers, including answers to repeated requests. -/
structure Tail (K Z V : Type) (U q : ℕ) where
  result : Z → (K → Fin U) → PMF V
  trace : Z → (K → Fin U) → Fin q → K
  localised : ∀ z f g, (∀ j, g (trace z f j) = f (trace z f j)) → result z g = result z f

variable {I : Type} (h : History K U a) (b : Batch K Z U m I)
  (r : Tail K Z V U q)

abbrev Risk (I : Type) (m a q : ℕ) :=
  (Fin m × Fin m) ⊕ I × (Unit ⊕ Fin a ⊕ Fin q)

def hit (e : Risk I m a q) (w : Labels m U) : Prop :=
  match e with
  | .inl (i,j) => i ≠ j ∧ w i = w j
  | .inr (i,.inl _) => w (b.check i) = 0
  | .inr (i,.inr (.inl j)) => w (b.pin i) = b.field i (h.prior j)
  | .inr (i,.inr (.inr j)) => w (b.pin i) = b.field i (r.trace (b.blind w) h.base j)

theorem small (e : Risk I m a q) :
    avg (uniformOfFintype (Labels m U)) (fun w => if hit h b r e w then 1 else 0) ≤
      1 / (U : ℝ) := by
  rcases e with ⟨i,j⟩|⟨i,j|j|j⟩
  · by_cases eq : i = j
    · simp [avg,hit,eq]
    exact guess i (fun w => w j) (fun _ _ he => he j (Ne.symm eq)) _ (fun _ hx => hx.2)
  · exact guess (b.check i) (fun _ => 0) (fun _ _ _ => rfl) _ (fun _ hx => hx)
  · exact guess (b.pin i) (fun _ => b.field i (h.prior j)) (fun _ _ _ => rfl) _ (fun _ hx => hx)
  · refine guess (b.pin i) (fun w => b.field i (r.trace (b.blind w) h.base j)) ?_ _
      (fun _ hx => hx)
    intro x y he
    rw [b.hidden i x y he]

def answers (w : Labels m U) := run h b.toProgram w m
def extended (w : Labels m U) (k : K) := ((answers h b w).2 k).getD (h.base k)

theorem agree (w : Labels m U) (ok : ∀ i, ¬hit h b r i w) :
    r.result (b.emit (answers h b w).1) (extended h b w) = r.result (b.emit w) h.base := by
  have fresh : Fresh h b.toProgram w := by
    constructor
    · exact b.separate w (fun i j eq => by_contra fun ne => ok (.inl (i,j)) ⟨ne,eq⟩)
    intro i j he
    obtain ⟨k,hk⟩ := b.covers w i _ he
    exact ok (.inr (k,.inr (.inl j))) hk
  obtain ⟨ans,cache⟩ := replay h b.toProgram w fresh
  rw [answers,ans]
  apply r.localised
  intro j
  rw [b.same w (fun i => ok (.inr (i,.inl ()))),extended,answers,congrFun cache]
  unfold lookup
  split
  · rename_i hx
    obtain ⟨i,hi⟩ := hx
    obtain ⟨k,hk⟩ := b.covers w i _ hi
    exact (ok (.inr (k,.inr (.inr j))) hk).elim
  rfl

def cost (m g t : ℕ) (U : ℕ) := (↑(m*m + g*(1+t) : ℕ) : ℝ) / U

theorem one [Fintype I] :
    Close (experiment fun w => r.result (b.emit (answers h b w).1) (extended h b w))
      (experiment fun w => r.result (b.emit w) h.base)
      (cost m (Fintype.card I) (a+q) U) := by
  have size : Fintype.card (Risk I m a q) = m*m + Fintype.card I*(1+(a+q)) := by
    simp only [Risk,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  unfold cost
  rw [← size]
  exact sites _ _ _ _ (agree h b r) (small h b r)

#print axioms small
#print axioms agree
#print axioms one
end V2.ZK.Hybrid.Lazy.Secret
