import Sound.Transcript

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
  (m : Finset E) [Nonempty (Outside m)] (z : E → K) (x : Nodes K)

local notation "game" => stage m z x

/-- A discrepancy disappears, a pair agrees at all three endpoints, or a false
initial sum reaches a correct final evaluation. Interpolation is tested separately. -/
def lost : (i : Test) → (game i).message → (game i).coins → Prop
  | .copy => both
  | .theta => cancel
  | .equality => erased id
  | .mu => cancel
  | .eta => cancel
  | .masked => falseSum
  | .ood => fun t => ambiguous t Subtype.val
  | .affineBatch => projected
  | .kappa => fun t w => cancel t (z w)
  | .fold₀ => fun t => cancel (K := K) (Fold.discrepancy t)
  | .fold₁ => fun t => cancel (K := K) (Fold.discrepancy t)
  | .queries => fun _ _ => False
  | .residual => fun t w => cancel t (z w)
  | .finalBatch => fun t w => cancel t (z w)
  | .finalRounds => erased z

theorem lost_bad (i : Test) (t : (game i).message) (w : (game i).coins) :
    lost m z x i t w → (game i).bad t w := by
  cases i
  all_goals first | exact fun h => h | exact locate _ _ | exact fun h => Or.inr h | exact False.elim

/-- Failure of joint interpolation on the common success set. The equations
specify the two tests and the algebra required of the changes of basis. -/
def miss (a : Batch K) (u : Fold Line₁ K) (v : Fold Line₂ K) (S : Finset Line₁)
    (g : Coeff K) (α β : K) (q : Finset Line₁) : Prop :=
  q ⊆ S ∧ ∃ (W : Circle → K) (U : Fin 29 → Circle → K) (B : Circle → K)
      (V : Line₁ → K) (f : K[X]),
    f.natDegree ≤ 63 ∧
    (∀ i, B i = W i + ∑ j, g j * U j i) ∧
    (∀ i, a.line i (rest i g) 1 = U i) ∧
    (∀ i, mix (a.line i (rest i g)) (g i) = B) ∧
    (∀ A, (∀ j, fits x.z 63 A (v.channels j)) → fits x.y 255 (A ×ˢ univ) V) ∧
    ((∀ j, fits x.y 255 S (u.channels j)) → fits x.x 1024 (S ×ˢ univ) B) ∧
    (∀ i ∈ S, mix u.channels α i = V i) ∧
    (∀ i ∈ S, mix v.channels β i.1 = f.eval (x.z i.1)) ∧
    ¬ joint x.x S W U

omit [Fintype K] in
theorem split_miss (a : Batch K) (u : Fold Line₁ K) (v : Fold Line₂ K) (S : Finset Line₁)
    (g : Coeff K) (α β : K) (q : Finset Line₁) (bad : miss x a u v S g α β q) :
    (S.card ≤ 25487 ∧ q ⊆ S) ∨ exceptional x a g ∨
      ¬ lifts x.y 255 25488 u.channels α ∨ ¬ lifts x.z 63 6372 v.channels β := by
  obtain ⟨sub,W,U,B,V,f,hf,eq,dir,at_g,line,circle,t₁,t₂,fail⟩ := bad
  by_cases hs : S.card ≤ 25487
  · exact Or.inl ⟨hs,sub⟩
  right
  by_contra! h
  obtain ⟨size,fit⟩ := backwards x.y x.z _ _ α β V f hf S (by omega) t₁ t₂
    h.2.1 h.2.2 line x.x B circle
  exact fail ⟨size, affine x.x _ size W U g B eq (fun i => a.line i (rest i g)) dir at_g
    (fun i => Classical.byContradiction fun hi => h.1 ⟨i,hi⟩) fit⟩

variable (p : Strategy (stage m z x))

def failure : Finset (Tape (stage m z x)) := event fun w : Tape game =>
  (∃ i, lost m z x i (play game p i w) (w i)) ∨
  miss x (play game p .affineBatch w) (play game p .fold₀ w) (play game p .fold₁ w)
    (play game p .queries w) (w .affineBatch) (w .fold₀) (w .fold₁)
    (Subtype.val (w .queries : Sample))

attribute [-instance] Fintype.decidablePiFintype in
theorem group_inclusion (s : Test → Stage) (strategy : Strategy s)
    (P : Tape s → Prop)
    (h : ∀ w, P w → ∃ i, (s i).bad (play s strategy i w) (w i)) :
    event P ⊆ groups (rowEvent s strategy) := by
  intro w hw
  obtain ⟨i,hi⟩ := h w (occurs.mp hw)
  exact mem_biUnion.mpr ⟨i,all_tests i,occurs.mpr hi⟩

theorem accounted : failure m z x p ⊆ groups (rowEvent game p) := by
  unfold failure
  refine group_inclusion game p _ ?_
  intro w hw
  rcases hw with ⟨i,h⟩|h
  · exact ⟨i,lost_bad m z x i _ _ h⟩
  rcases split_miss x _ _ _ _ _ _ _ _ h with h|h|h|h
  · exact ⟨.queries,h⟩
  · exact ⟨.affineBatch,Or.inl h⟩
  · exact ⟨.fold₀,Or.inl h⟩
  · exact ⟨.fold₁,Or.inl h⟩

theorem transcript (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z) :
    prob (failure m z x p) ≤ R ∧ R < unit133 :=
  ⟨(prob_mono (accounted m z x p)).trans
    (one_submission _ (transcript_rows m z x bch25_theorem_4_6 hf hg hm inj p)),
    (stark_terms .queries).2⟩

theorem with_binding {Ω : Type} [Fintype Ω] (D : Test → Finset Ω) (E : Finset Ω)
    (sha : ℕ → Finset Ω) (rows : ∀ i, prob (D i) ≤ cost i) (sub : E ⊆ groups D)
    (binding : ∀ i ∈ range 1369, prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob (E ∪ (range 1369).biUnion sha) ≤ submitLimit + J 1369 := by
  have inc : E ∪ (range 1369).biUnion sha ⊆
      (unionAll (fun _ : Fin 0 => groups D) ∪ unionAll (fun _ : Fin 1 => groups D)) ∪
      (range (0+1369*1)).biUnion sha := by
    rw [zero_add, mul_one]
    apply union_subset_union _ (Subset.refl _)
    intro w hw
    exact mem_union_right _ (mem_biUnion.mpr ⟨0,mem_univ _,sub hw⟩)
  have h := campaign 0 1 _ (fun _ => D) (fun _ => D) sha (fun _ _ => 0)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ => rows) (by simpa only [zero_add, mul_one] using binding) inc
  simpa only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, mul_one] using h

attribute [-instance] Fintype.decidablePiFintype in
/-- Add a binding error at any of the 1369 calls. In this specialisation
there are no external reads. The hash law remains conditional. -/
theorem single_campaign (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    (sha : ℕ → Finset (Tape game))
    (binding : ∀ i ∈ range 1369, prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob (failure m z x p ∪ (range 1369).biUnion sha) ≤ submitLimit + J 1369 := by
  have rows := transcript_rows m z x bch25_theorem_4_6 hf hg hm inj p
  have cover' := accounted m z x p
  exact with_binding (rowEvent game p) (failure m z x p) sha rows cover' binding

#print axioms single_campaign
#print axioms accounted
#print axioms transcript
end V2.Sound
