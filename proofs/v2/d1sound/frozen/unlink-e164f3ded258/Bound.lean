import unlink.Rows

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Chain.Stage Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {n : ℕ} {O : Type} {c : Reader n O} (a : Plan c)

/-- For fixed keys and permutation, evaluate the private rows in order.
Every random draw has a history, including draws with repeated endpoints. -/
theorem total (π : Oracle) (b : Key n) :
    ∃ v h, keys h = b ∧ real (campaign a) π v h := by
  have step (m : ℕ) : ∃ v h, keys h = b ∧ ∀ i, order i < m →
      π (call a v (c.play v π) h i) = answer v h i := by
    induction m with
    | zero => exact ⟨fun _ => 0,Sum.elim b (fun _ => 0),rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨v,h,k,r⟩ := ih
      let y := fun i => π (call a v (c.play v π) h i)
      let w := fun i => (recover i (y i)).2
      let g : Tape n := Sum.elim b (fun i => (recover i (y i)).1)
      have ok (i) : answer w g i = y i := by
        simp only [answer,w,g,Sum.elim_inr,recover]
        split <;> rfl
      refine ⟨w,g,rfl,?_⟩
      intro i hi
      rw [chronological a π w v g h i k.symm (fun j hj => (ok j).trans (r j (by omega))),ok]
  obtain ⟨v,h,k,r⟩ := step (5*n+1)
  refine ⟨v,h,k,?_⟩
  rintro ⟨i,s⟩
  apply r
  cases s <;> simp only [order] <;> omega

def cost {k : ℕ} (c : Reader n O) (o : O) (r : Work.Receipt k) :=
  Work.charge ((c.log o).map fun _ => Work.Call.permute (k := k) .outside) + r.total + 6*n

structure Budget (c : Reader n O) (t : ℕ) (k : ℕ) where
  extra : View n → Oracle → Work.Receipt k
  paid : ∀ v π, cost c (c.play v π) (extra v π) ≤ t
  regime : t < 2^128

variable [NeZero n] {k t : ℕ}

private theorem generated {A I K D V B P : Type} [Fintype A] [Fintype V]
    (G : Game A I K D V B P) (x) (hx : x ∈ transcripts G) :
    ∃ v π, (v,G.play v π) = x := by
  obtain ⟨⟨v,π⟩,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨v,π,rfl⟩

theorem checked (b : Budget c t k) :
    Controlled (campaign a) (exclusions (6*n) (t-6*n)) where
  regular x _ := sparse a x.1 x.2
  cap x hx := by
    obtain ⟨v,π,rfl⟩ := generated _ _ hx
    change exclusions (Fintype.card (Fin n × Chain.Stage)) (c.log (c.play v π)).length ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Chain.size,Nat.mul_comm n 6]
    have calcCost : cost c (c.play v π) (b.extra v π) =
        (c.log (c.play v π)).length + (b.extra v π).total + 6*n := by
      simp [cost,Work.charge,Work.price,List.map_const']
    have l : (c.log (c.play v π)).length ≤ t-6*n := by
      have h := b.paid v π
      rw [calcCost] at h
      omega
    unfold exclusions
    exact Nat.add_le_add (Nat.mul_le_mul_left _ l)
      (Nat.add_le_add (Nat.mul_le_mul_left _ l) le_rfl)

def loss (n t : ℕ) : ℝ := (exclusions (6*n) (t-6*n) : ℝ) / ((V2.Sound.p ^ 6 : ℕ) : ℝ)

def accept (a : Plan c) (E : View n → O → Prop) :=
  chance (observed (campaign a) E)

/-- Both worlds expose the same public computation on fresh replies.
They can choose different sources, owners, change values and first blocks. -/
theorem matching (d : Plan c) (b : Budget c t k) (E : View n → O → Prop) :
    |accept a E - accept d E| ≤ loss n t := by
  unfold loss
  rw [← limbs]
  exact gap (campaign a) (campaign d) E _ (checked a b) (checked d b)
    (scale (n := n)) (fun _ _ => Iff.rfl)

#print axioms total
#print axioms checked
#print axioms matching
end V2Model.FG.Unlink
