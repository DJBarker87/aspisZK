import ZK.Ranks
import ZK.Composition

noncomputable section
namespace V2.ZK
open PMF LinearMap Module
open scoped Classical

abbrev Base (M : Type) := Fin 27 → V M 119

/-- Public data for one fixed passing challenge tape. The decoder can
    choose a reference completion from the observed base values. -/
structure Public (M F : Type) [Field M] [Field F] where
  trace : V M 8250 →ₗ[M] Base M
  O : Blocks F
  B : V F 600 →ₗ[F] V F 3

/-- Differences from the public reference completion may depend on all
    the base coins, even after their 27 observation vectors are fixed. -/
structure Private {M F : Type} [Field M] [Field F] (P : Public M F) where
  offset : Base M
  batch : V M 8250 → V F 600
  linear : V M 8250 → P.O.balanced P.B →ₗ[F] V F 270
  constant : V M 8250 → V F 270

variable {M F View : Type} [Field M] [Field F] [Fintype M] [Fintype F]
  (P : Public M F) (W : Private P)

abbrev Decode (M F View : Type) := Base M → V F 600 × V F 270 → PMF View

def realTape (finish : Decode M F View) :=
  (uniformOfFintype (V M 8250)).bind fun x =>
    ((uniformOfFintype (P.O.balanced P.B)).map (fun y =>
      (P.O.openings P.B y + W.batch x, W.linear x y + W.constant x))).bind
        (finish (P.trace x + W.offset))

def dummy (finish : Decode M F View) (base : Base M) :=
  ((uniformOfFintype (P.O.balanced P.B)).bind fun y =>
    (uniformOfFintype (V F 270)).map (fun z => (P.O.openings P.B y, z))).bind (finish base)

def simTape (finish : Decode M F View) :=
  ((uniformOfFintype (V M 8250)).map P.trace).bind (dummy P finish)

/-- The guard on the base observations is an image condition. The first
    exception accounts for a missing helper basis. The second can depend
    on the base completion through the semantic matrix. -/
def Good (x : V M 8250) : Prop :=
  W.batch x ∈ range P.O.whole ∧ P.B (W.batch x) = 0 ∧
  ∃ D : V F 270 →ₗ[F] P.O.balanced P.B,
    (∀ u, P.O.openings P.B (D u) = 0) ∧ finrank F (range ((W.linear x).comp D)) = 270

def loss := avg (uniformOfFintype (V M 8250)) (fun x => if Good P W x then 0 else 1)

theorem tape_bound (finish : Decode M F View)
    (trace : W.offset ∈ range P.trace) (pass : P.O.Pass) :
    Close (realTape P W finish) (simTape P finish) (loss P W) := by
  have same : (uniformOfFintype (V M 8250)).map (fun x => P.trace x + W.offset) =
      (uniformOfFintype (V M 8250)).map P.trace := by
    simpa using shift P.trace W.offset 0 (by simpa using trace)
  unfold realTape simTape loss
  rw [← same, PMF.bind_map]
  apply mixture
  intro x
  dsimp only [Function.comp_apply]
  split
  · rename_i hx
    obtain ⟨hb, hz, D, fixed, rank⟩ := hx
    rw [passing_view P.O pass P.B _ hb hz _ _ D fixed rank]
    exact Close.same _
  · exact Close.one _ _

omit [Fintype F] in
theorem loss_nonneg : 0 ≤ loss P W := by
  unfold loss avg
  refine Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split <;> simp

variable {A R T : Type}
  (pub : T → Public M F) (priv : ∀ t, Private (pub t))
  (encode : List R → T → Decode M F View)
  (error : List R → Bool → PMF View)

/-- A scan error terminates the call immediately. The two error laws
    include the preceding rejection history in both experiments. -/
def terminal (publish : List R → T → PMF View) (rs : List R) :
    Option (Option T) → PMF View
  | none => error rs false
  | some none => error rs true
  | some (some t) => publish rs t

def actual := terminal error (fun rs t => realTape (pub t) (priv t) (encode rs t))
def simulated := terminal error (fun rs t => simTape (pub t) (encode rs t))

def publicationLoss (guard : A → R ⊕ Option T) (a : A) : ℝ :=
  match guard a with
  | .inr (some t) => loss (pub t) (priv t)
  | _ => 0

/-- The only rank exception charged here is joint with publication.
    The retry rate, scan probability and the three minor bounds are absent. -/
theorem transcript [Fintype A] {U f Q : ℕ} [NeZero U] [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (decode : Fin f ≃ F)
    (p : PMF A) (guard : A → R ⊕ Option T)
    (checks : ∀ a t, guard a = .inr (some t) →
      (priv t).offset ∈ range (pub t).trace ∧ (pub t).O.Pass)
    (exceptional : avg p (publicationLoss pub priv guard) ≤ 272 * atom U f)
    (real sim : PMF View) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (n : ℕ) (reserved : (n : ℝ) = 8 * 3072) (finish : List (Option F) → PMF View)
    (before : Close real (rows (twice decode U) finish n []) (left / (U : ℝ) + tail U))
    (uniform : rows ((uniformOfFintype F).map some) finish n [] =
      retry p guard (actual pub priv encode error) 8 [])
    (after : Close (retry p guard (simulated pub encode error) 8 []) sim (right / (U : ℝ)))
    (k : View → PMF Bool) :
    |yes (real.bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  apply single_proof _ hu hf (NeZero.pos _) hq
  refine compose decode real sim left right count n reserved finish before p guard
    (actual pub priv encode error) (simulated pub encode error) uniform
    (publicationLoss pub priv guard) ?_ exceptional (fun _ => rfl) ?_ after
  · intro a
    unfold publicationLoss
    split
    · exact loss_nonneg _ _
    · exact le_rfl
  · intro rs a result hr
    rw [publicationLoss, hr]
    cases result with
    | none => exact Close.same _
    | some t =>
      obtain ⟨trace, pass⟩ := checks a t hr
      exact tape_bound (pub t) (priv t) (encode rs t) trace pass

#print axioms tape_bound
#print axioms loss_nonneg
#print axioms transcript
end V2.ZK
