import P4.Pencil
import ZK.Exceptional
import Sound.Extraction

noncomputable section
namespace V2.ZK.Honest
open PMF LinearMap Module V2.Sound.IOP
open scoped Classical

inductive Reason | circle | trace | joint

variable {M F A E View : Type} [Field M] [Field F]

/-- The full linear map includes the permutation and the dependent balance
entry. Both rank tests compare images before drawing the private coins. -/
structure Tape (M F : Type) [Field M] [Field F] (excluded : Finset F) where
  circle : Option (Fin 3 ↪ V2.Sound.Outside excluded)
  scan : Option V2.Sound.Sample
  full : Witness M →ₗ[M] Base M
  free : V M 8250 →ₗ[M] Witness M
  joint : Blocks F
  balance : V F 600 →ₗ[F] V F 3

variable {m : Finset F} (t : Tape M F m)

def Tape.pub : Public M F := ⟨t.full.comp t.free, t.joint, t.balance⟩

def Tape.ready : Prop :=
  t.circle ≠ none ∧ t.scan ≠ none ∧
  finrank M (range t.pub.trace) = finrank M (range t.full) ∧ t.joint.Pass

variable (draw : A → Tape M F m)

def guard (a : A) : Reason ⊕ Option A :=
  let u := draw a
  if u.circle = none then .inl .circle
  else if u.scan = none then .inr none
  else if finrank M (range u.pub.trace) ≠ finrank M (range u.full) then .inl .trace
  else if u.joint.Pass then .inr (some a) else .inl .joint

theorem publishes (a b : A) :
    guard draw a = .inr (some b) ↔ (draw a).ready ∧ a = b := by
  unfold guard Tape.ready
  dsimp only
  split_ifs <;> simp_all

variable (air : Relation M F)
abbrev ValidTrace := {w : Witness M // Valid air w}

/-- The semantic and helper computations receive a satisfying base trace.
The trace offset itself is computed from the same witness. -/
structure Computation where
  batch : ValidTrace air → ∀ _ : A, V M 8250 → V F 600
  linear : ValidTrace air → ∀ a : A, V M 8250 →
    (draw a).joint.balanced (draw a).balance →ₗ[F] V F 270
  constant : ValidTrace air → ∀ _ : A, V M 8250 → V F 270

variable (c : Computation draw air) (w : ValidTrace air)

def data (a : A) : Private (draw a).pub where
  offset := (draw a).full w.val
  batch := c.batch w a
  linear := c.linear w a
  constant := c.constant w a

/-- Given a helper basis, the offset has a balanced representative.
The columns of D preserve openings. In mask coordinates their semantic
images are the identity plus a perturbation linear in the fresh block. -/
structure Directions (a : A) (x : V M 8250) (z : F) (L : Module.End F (V F 270)) : Prop where
  representative : c.batch w a x ∈ range (draw a).joint.whole
  balanced : (draw a).balance (c.batch w a x) = 0
  variation : ∃ D : V F 270 →ₗ[F] (draw a).joint.balanced (draw a).balance,
    (∀ u, (draw a).joint.openings (draw a).balance (D u) = 0) ∧
    (c.linear w a x).comp D = z • L + LinearMap.id

variable [Fintype A] [Fintype M] [Fintype F]
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F View) (error : List Reason → Bool → PMF View)

def publicData (a : A) := (draw a).pub

/-- The same simulator works for all satisfying traces. The first
conjunct concerns the support of an actual attempt, including scan errors. -/
theorem privacy {U f Q : ℕ} [NeZero U] [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (decode : Fin f ≃ F)
    (live : ∃ a ∈ p.support, (draw a).ready)
    (basis : avg p (fun a => if fail a then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun a => if g (other a) = eta a then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x a, (draw a).ready → ¬fail a →
      Directions draw air c v a x (eta a) (L v x (other a)))
    (real : ValidTrace air → PMF View) (sim : PMF View) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (finish : ValidTrace air → List (Option F) → PMF View)
    (before : ∀ v, Close (real v) (rows (twice decode U) (finish v) (8*3072) [])
      (left / (U : ℝ) + tail U))
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (after : Close (retry p (guard draw) (simulated (publicData draw) encode error) 8 [])
      sim (right / (U : ℝ))) (v : ValidTrace air) :
    (∃ a ∈ p.support, guard draw a = .inr (some a)) ∧
    ∀ k : View → PMF Bool,
      |yes ((real v).bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  obtain ⟨a, ha, ok⟩ := live
  refine ⟨⟨a, ha, (publishes draw a a).mpr ⟨ok, rfl⟩⟩, ?_⟩
  intro k
  refine transcript (publicData draw) (data draw air c v) encode error hu hf hq decode p
    (guard draw) ?_ ?_ (real v) sim left right count (8*3072) (by norm_num) (finish v)
    (before v) (uniform v) after k
  · intro i j h
    obtain ⟨⟨_, _, rank, pass⟩, rfl⟩ := (publishes draw i j).mp h
    have sub : range (draw i).pub.trace ≤ range (draw i).full :=
      fun _ ⟨x, hx⟩ => ⟨(draw i).free x, hx⟩
    have eq := Submodule.eq_of_le_of_finrank_eq sub rank
    refine ⟨?_, pass⟩
    change (draw i).full v.val ∈ range (draw i).pub.trace
    rw [eq]
    exact ⟨_, rfl⟩
  · refine publication_bound p other eta fail _ _ _ basis fresh
      (fun x e => pencil (L v x e)) (fun x e => (pencil_spec _).1) ?_
    intro x i j h hf' bad
    obtain ⟨ready, rfl⟩ := (publishes draw i j).mp h
    obtain ⟨hb, hz, D, fixed, matrix⟩ := dirs v x i ready hf'
    have spec := (pencil_spec (L v x (other i))).2
    refine ⟨spec.1, Classical.byContradiction fun nz => bad ⟨hb,hz,D,fixed,?_⟩⟩
    change finrank F (range ((c.linear v i x).comp D)) = 270
    rw [matrix]
    exact spec.2 _ nz

#print axioms publishes
#print axioms privacy
end V2.ZK.Honest
