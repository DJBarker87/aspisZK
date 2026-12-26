import P5.Rows
import P5.Session

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP
open scoped Classical

variable {U n m a q Q f : ℕ} [NeZero U] {K S View B Z : Type}
  [Fintype B] [Nonempty B] (h : History K U a)

def applyPublic (s : Z → Session K S View U n q) (z : Z) :=
  experiment (programmed h (s z))

/-- Compare directly on the same tape. The conflict and erasure
events may overlap, so each pair need only be charged once. -/
theorem coupled (c : Circuit K S View B Z U n m q) (d : ∀ b, Wiring c b) :
    Close (experiment (execute h c))
      (((uniformOfFintype B).map c.observe).bind (applyPublic h c.publicView))
      (cost n m a q / (U : ℝ)) := by
  rw [experiment,split c.split,bind_map]
  have total : avg (uniformOfFintype B) (fun _ => cost n m a q / (U : ℝ)) =
      cost n m a q / (U : ℝ) := by rw [avg, ← Finset.sum_mul, mass, one_mul]
  refine (mixture _ _ _ _ ?_).mono total.le
  intro b
  have card : Fintype.card (Risk n m a q) = cost n m a q := by simp [Risk,cost]
  rw [← card]
  apply sites _ _ _ (risk h c b (d b)) _ (rare h c b (d b))
  intro x ok
  obtain ⟨e₁,e₂,e₃⟩ := agreement h c b (d b) x ok
  exact e₁.trans (e₂.trans e₃)

theorem post {x y : PMF Z} {ε : ℝ} (ok : Close x y ε) (k : Z → PMF View) :
    Close (x.bind k) (y.bind k) ε := by
  intro test
  rw [bind_bind,bind_bind]
  exact ok _

theorem counts (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q + 1) :
    (cost n m a q : ℝ) + (↑(0 : ℕ) : ℝ) ≤ cap^2 + 2*cap*(Q+1) := by
  apply le_trans _ (count hm budget)
  have ub : cost n m a q ≤ calls m a q := by
    unfold cost calls
    rw [add_assoc,mul_add m m]
    exact Nat.add_le_add_right (Nat.mul_le_mul hn hn) _
  exact_mod_cast (Nat.add_le_add ub (Nat.zero_le _))

variable {M F A E : Type} [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {ex : Finset F} (draw : A → Honest.Tape M F ex) (air : Relation M F)
  (c : Computation draw air) (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F Z) (error : List Reason → Bool → PMF Z)

def simulator (s : Z → Session K S View U n q) :=
  (retry p (guard draw) (simulated (publicData draw) encode error) 8 []).bind (applyPublic h s)

theorem privacy [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (live : ∃ i ∈ p.support, (draw i).ready)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (s : Z → Session K S View U n q)
    (prover : ValidTrace air → Circuit K S View B Z U n m q)
    (shared : ∀ v, (prover v).publicView = s)
    (d : ∀ v b, Wiring (prover v) b) (failure : PMF Z)
    (blocks : ∀ v, Close ((uniformOfFintype B).map (prover v).observe)
      (rows (twice decode U) (supply (publicData draw) (data draw air c v)
        encode error p (guard draw) failure) reserve []) (tail U))
    (v : ValidTrace air) (test : View → PMF Bool) :
    |yes ((experiment (execute h (prover v))).bind test) -
      yes ((simulator h draw p encode error s).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  let k := applyPublic h s
  let encode' : List Reason → A → Decode M F View := fun rs i x y => (encode rs i x y).bind k
  let error' := fun rs b => (error rs b).bind k
  let finish := fun v => supply (publicData draw) (data draw air c v)
    encode error p (guard draw) failure
  refine (Honest.privacy draw air c p other eta fail encode' error' hu hf hq decode live
    basis fresh L dirs (fun w => experiment (execute h (prover w)))
    (simulator h draw p encode error s) _ _ (counts hn hm budget)
    (fun w l => (finish w l).bind k) ?_ ?_ ?_ v).2 test
  · intro w
    rw [← post_rows]
    have cmp := coupled h (prover w) (d w)
    rw [shared w] at cmp
    exact cmp.trans (post (blocks w) k)
  · intro w
    rw [← post_rows]
    have hu : rows (map some (uniformOfFintype F)) (finish w) (8 * 3072) [] =
        retry p (guard draw) (actual (publicData draw) (data draw air c w) encode error) 8 [] :=
      uniform (pub := publicData draw) (priv := data draw air c w) encode error p (guard draw) failure
    rw [hu,post_retry]
    apply congrArg (fun g => retry p (guard draw) g 8 [])
    funext rs t
    rcases t with _|(_|i)
    · rfl
    · rfl
    · simp only [actual,terminal,realTape,bind_bind,encode']
  · unfold simulator
    rw [post_retry]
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
    unfold k at eq
    rw [eq,Nat.cast_zero,zero_div]
    exact Close.same _

/-- The split, attempt law and observer may all depend on the history
of an adaptive preprocessing phase. -/
theorem histories {I : Type} [Fintype I] (law : PMF I) (real sim : I → PMF View)
    (test : View → PMF Bool)
    (bound : ∀ i, |yes ((real i).bind test) - yes ((sim i).bind test)| <
      (2 : ℝ) ^ (-130.9998 : ℝ)) :
    |yes ((law.bind real).bind test) - yes ((law.bind sim).bind test)| <
      (2 : ℝ) ^ (-130.9998 : ℝ) := by
  rw [bind_bind,bind_bind,yes_bind,yes_bind,avg,avg,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  let ε := (2 : ℝ) ^ (-130.9998 : ℝ)
  have eq : ∑ i, (law i).toReal * ε = ε := by rw [← Finset.sum_mul,mass,one_mul]
  refine lt_of_lt_of_eq ?_ eq
  simp only [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  apply Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (bound i).le
    ENNReal.toReal_nonneg)
  obtain ⟨i,hi⟩ := law.support_nonempty
  exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (bound i)
    (ENNReal.toReal_pos hi (law.apply_ne_top _))⟩

#print axioms coupled
#print axioms post
#print axioms counts
#print axioms privacy
#print axioms histories
end V2.ZK.Hybrid.Lazy
