import P4.Erasure
import P4.Honest

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid
open PMF Honest V2.Sound.IOP

variable {M F A E V₀ P State View : Type} {U n a q : ℕ} [NeZero U]

omit [NeZero U] in
theorem post_rows (k : V₀ → PMF View) (d : PMF (Option F))
    (f : List (Option F) → PMF V₀) (r : ℕ) (xs : List (Option F)) :
    (rows d f r xs).bind k = rows d (fun l => (f l).bind k) r xs := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp only [rows,bind_bind,ih]

omit [NeZero U] in
theorem post_retry {R T : Type} (k : V₀ → PMF View) (p : PMF A) (g : A → R ⊕ T)
    (f : List R → Option T → PMF V₀) (r : ℕ) (xs : List R) :
    (retry p g f r xs).bind k = retry p g (fun l t => (f l t).bind k) r xs := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    rw [retry,bind_bind,retry]
    apply congrArg (PMF.bind p)
    funext i
    cases g i with
    | inl => exact ih _
    | inr => rfl

variable [Fintype V₀] (s : V₀ → Session U n a q P State View)

theorem hybrids (p : PMF V₀) :
    Close (p.bind fun v => experiment (full (s v)))
      (p.bind fun v => experiment (erased (s v))) (calls n a q / (U : ℝ) + tail U) ∧
    Close (p.bind fun v => experiment (erased (s v)))
      (p.bind fun v => experiment (programmed (s v))) (calls n a q / (U : ℝ)) := by
  have total : avg p (fun _ => calls n a q / (U : ℝ)) = calls n a q / (U : ℝ) := by
    rw [avg, ← Finset.sum_mul, mass, one_mul]
  constructor
  · apply (mixture p _ _ (fun _ => calls n a q / (U : ℝ)) (fun v => (compare (s v)).1)).mono
    rw [total]
    exact le_add_of_nonneg_right (by unfold tail; positivity)
  · exact (mixture p _ _ (fun _ => calls n a q / (U : ℝ))
      (fun v => (compare (s v)).2)).mono total.le

variable [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {m : Finset F} (draw : A → Honest.Tape M F m) (air : Relation M F)
  (c : Computation draw air)
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F V₀) (error : List Reason → Bool → PMF V₀)

theorem joint {f Q : ℕ} [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (live : ∃ i ∈ p.support, (draw i).ready)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (finish : ValidTrace air → List (Option F) → PMF V₀)
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (Honest.guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (v : ValidTrace air) (test : View → PMF Bool) :
    let real := (rows (twice decode U) (finish v) (8*3072) []).bind
      (fun z => experiment (full (s z)))
    let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
      (fun z => experiment (programmed (s z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  let k := fun z => experiment (erased (s z))
  let encode' : List Reason → A → Decode M F View :=
    fun rs i x y => (encode rs i x y).bind k
  let error' := fun rs b => (error rs b).bind k
  let real := fun w => (rows (twice decode U) (finish w) (8*3072) []).bind
    (fun z => experiment (full (s z)))
  let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
    (fun z => experiment (programmed (s z)))
  refine (privacy draw air c p other eta fail encode' error' hu hf hq decode live basis fresh
    L dirs real sim _ _ (count hn budget) (fun w l => (finish w l).bind k) ?_ ?_ ?_ v).2 test
  · intro w
    rw [← post_rows]
    exact (hybrids s _).1
  · intro w
    rw [← post_rows, uniform w, post_retry]
    apply congrArg (fun g => retry p (Honest.guard draw) g 8 [])
    funext rs t
    rcases t with _|(_|i)
    · rfl
    · rfl
    · simp only [actual,terminal,realTape,bind_bind,encode']
  · have h := (hybrids s (retry p (Honest.guard draw)
      (simulated (publicData draw) encode error) 8 [])).2
    apply Eq.mp _ h
    rw [post_retry k]
    have eq : (fun rs t => (simulated (publicData draw) encode error rs t).bind k) =
        simulated (publicData draw) encode' error' := by
      funext rs t
      rcases t with _|(_|i)
      · rfl
      · rfl
      · simp only [simulated,terminal,simTape,dummy,bind_bind,encode']
        apply congrArg (PMF.bind _)
        funext x
        simp only [dummy,bind_bind]
    rw [eq]

#print axioms post_rows
#print axioms post_retry
#print axioms hybrids
#print axioms joint
end V2.ZK.Hybrid
