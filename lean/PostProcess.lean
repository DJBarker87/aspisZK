import TypedCall

/-! Public oracle post-processing for the existing PrivacyGame5 experiments.
This is a model reduction, with no concrete packer or program attachment.
Public inputs are fixed parameters of `post`; it has no witness/tape argument.

`G0` evaluates the prover and both observer phases with the SAME total H.
There is no private tape/cache oracle in G0. Its eager run cache completes to
H (`real_oracle_complete` below). `G1`, the lazy-sampling presentation, instead
exposes the run's cache completed by H. We use the actual G0 oracle, not G2's
fresh cache. `G4` gives the first phase H and the second phase
`programmed det pi H`: det(pi,a) when present, H(a) otherwise. Post-processing
uses exactly that second-phase oracle, including on intentional rereads.

The packed observer receives BOTH the original publication and the result.
`forget` embeds observers receiving only the result. An error remains visible;
no conditioning on successful packing is performed. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PostProcess
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {A B X Y Pi Packed R : Type*}

/-- Sequential composition, indexed in the order needed by Q2 + q.
Skip slots pad an algorithm making fewer than its allotted number of asks. -/
def append {m n : ℕ} : Tree A B X m → (X → Tree A B Y n) → Tree A B Y (n + m)
  | .done x, k => k x
  | .skip t, k => .skip (append t k)
  | .ask mode a next, k => .ask mode a (fun b => append (next b) k)

theorem real_append {m n : ℕ} (t : Tree A B X m) (k : X → Tree A B Y n)
    (h : A → B) : real (append t k) h = real (k (real t h)) h := by
  induction t with
  | done x => rfl
  | skip t ih => exact ih
  | ask mode a next ih => exact ih (h a)

/-- A public post-processor is Pi → Tree A B Packed q. Its only input is
publication; its oracle answers are charged to the observer, not the prover. -/
def reduce {Q1 Q2 q : ℕ} (post : Pi → Tree A B Packed q)
    (d : TwoPhase A B (Pi × Packed) R Q1 Q2) : TwoPhase A B Pi R Q1 (Q2 + q) where
  before := d.before
  after := fun pi r => append (post pi) (fun out => d.after (pi,out) r)

def forget {Q1 Q2 : ℕ} (d : TwoPhase A B Packed R Q1 Q2) :
    TwoPhase A B (Pi × Packed) R Q1 Q2 where
  before := d.before
  after := fun pair r => d.after pair.2 r

/-- This function also describes the witness-free public ideal view when h
is the ideal experiment's programmed oracle. -/
def packedView {q : ℕ} (post : Pi → Tree A B Packed q) (pi : Pi) (h : A → B) :
    Pi × Packed := (pi, real (post pi) h)

section Games
variable [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi]
variable {C OC : Type*} [Fintype C] [Fintype OC] {N Q1 Q2 q : ℕ}

theorem real_oracle_complete (p : Tree A B Pi N) (h : A → B) :
    complete (eager p (fun _ => none) h).2 h = h := by
  simpa only [complete_none] using eager_complete p (fun _ => none) h

/-- G0 with post evaluated before the second observer phase, using H. The
unused tape in Space remains unused, just as in G0. -/
def packedReal (p : C → Tree A B Pi N) (post : Pi → Tree A B Packed q)
    (d : TwoPhase A B (Pi × Packed) R Q1 Q2) (x : Space A B C N) : Bool :=
  real (d.after (packedView post (real (p x.2.1) x.1) x.1)
    (real d.before x.1)) x.1

/-- Public ideal: H is uniform, pi has public conditional law pub(context H),
and post reads programmed det pi H, the very oracle used by G4.after.
Neither this view nor idealW has a witness, prover, or private-tape input. -/
def publicIdealView (post : Pi → Tree A B Packed q)
    (det : Pi → A → Option B) (x : (A → B) × Pi) : Pi × Packed :=
  packedView post x.2 (programmed det x.2 x.1)

def publicIdealLaw (S : Finset A) (pub : (↥S → B) → Pi → ℚ)
    (post : Pi → Tree A B Packed q) (det : Pi → A → Option B)
    (out : Pi × Packed) : ℚ :=
  mass (idealW S pub) (fun x => publicIdealView post det x = out)

def packedIdeal (det : Pi → A → Option B) (post : Pi → Tree A B Packed q)
    (d : TwoPhase A B (Pi × Packed) R Q1 Q2) (x : (A → B) × Pi) : Bool :=
  real (d.after (publicIdealView post det x) (real d.before x.1))
    (programmed det x.2 x.1)

/-- Pointwise in ALL randomness: no independence or coupling premise. -/
theorem reduction_real (p : C → Tree A B Pi N) (post : Pi → Tree A B Packed q)
    (d : TwoPhase A B (Pi × Packed) R Q1 Q2) (x : Space A B C N) :
    packedReal p post d x = G0 p (reduce post d) x := by
  simp only [packedReal, packedView, G0, reduce, real_append]

theorem reduction_ideal (det : Pi → A → Option B) (post : Pi → Tree A B Packed q)
    (d : TwoPhase A B (Pi × Packed) R Q1 Q2) (x : (A → B) × Pi) :
    packedIdeal det post d x = G4 det (reduce post d) x := by
  simp only [packedIdeal, publicIdealView, packedView, G4, reduce, real_append]

/-- One and the same observer realizes both pointwise reductions. -/
theorem reduction (p : C → Tree A B Pi N) (det : Pi → A → Option B)
    (post : Pi → Tree A B Packed q) (d' : TwoPhase A B (Pi × Packed) R Q1 Q2) :
    ∃ d : TwoPhase A B Pi R Q1 (Q2 + q),
      (∀ x, packedReal p post d' x = G0 p d x) ∧
      (∀ x, packedIdeal det post d' x = G4 det d x) :=
  ⟨reduce post d', reduction_real p post d', reduction_ideal det post d'⟩

/-- Pointwise identities survive arbitrary independent finite observer coins.
For probabilities, ow is nonnegative and sums to one, as in spec_shape_bound;
the identities themselves need neither restriction. -/
theorem reduction_real_mass (ow : OC → ℚ) (p : C → Tree A B Pi N)
    (post : Pi → Tree A B Packed q)
    (d : OC → TwoPhase A B (Pi × Packed) R Q1 Q2) :
    mass (productWeight ow weight) (fun z => packedReal p post (d z.1) z.2 = true) =
      mass (productWeight ow weight) (fun z => G0 p (reduce post (d z.1)) z.2 = true) := by
  simp only [reduction_real]

theorem reduction_ideal_mass (ow : OC → ℚ) (S : Finset A)
    (pub : (↥S → B) → Pi → ℚ) (det : Pi → A → Option B)
    (post : Pi → Tree A B Packed q)
    (d : OC → TwoPhase A B (Pi × Packed) R Q1 Q2) :
    mass (productWeight ow (idealW S pub))
        (fun z => packedIdeal det post (d z.1) z.2 = true) =
      mass (productWeight ow (idealW S pub))
        (fun z => G4 det (reduce post (d z.1)) z.2 = true) := by
  simp only [reduction_ideal]

/-- An arbitrary base privacy bound transfers with the enlarged budget. -/
theorem transfer_bound (ow : OC → ℚ) (S : Finset A) (pub : (↥S → B) → Pi → ℚ)
    (p : C → Tree A B Pi N) (det : Pi → A → Option B)
    (post : Pi → Tree A B Packed q) (beta : ℕ → ℕ → ℚ)
    (base : ∀ d : OC → TwoPhase A B Pi R Q1 (Q2 + q),
      |mass (productWeight ow weight) (fun z => G0 p (d z.1) z.2 = true) -
        mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
          beta Q1 (Q2 + q))
    (d : OC → TwoPhase A B (Pi × Packed) R Q1 Q2) :
    |mass (productWeight ow weight) (fun z => packedReal p post (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub))
        (fun z => packedIdeal det post (d z.1) z.2 = true)| ≤ beta Q1 (Q2 + q) := by
  rw [reduction_real_mass, reduction_ideal_mass]
  exact base (fun o => reduce post (d o))

/-- Exactly the conclusion shape of TypedCall.Raw.spec_shape_bound, at
Publication O K. Supply that theorem's base conclusion at Q2 + q (including
its hypotheses for that enlarged budget); no new carrier hypotheses arise.
Its public callLaw can be supplied as pub without changing this statement. -/
theorem spec_shape_bound {O : Type*} [Fintype O] {K P M V : ℕ}
    (ow : OC → ℚ) (S : Finset A) (pub : (↥S → B) → PTOP.CallLaw.Publication O K → ℚ)
    (p : C → Tree A B (PTOP.CallLaw.Publication O K) N)
    (det : PTOP.CallLaw.Publication O K → A → Option B)
    (post : PTOP.CallLaw.Publication O K → Tree A B Packed q) (eps : ℚ)
    (base : ∀ d : OC → TwoPhase A B (PTOP.CallLaw.Publication O K) R Q1 (Q2 + q),
      |mass (productWeight ow weight) (fun z => G0 p (d z.1) z.2 = true) -
        mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
          (P : ℚ) / M + (Q1 : ℚ) * N / M + ((Q2 + q : ℕ) : ℚ) * N * V / M + K * eps)
    (d : OC → TwoPhase A B (PTOP.CallLaw.Publication O K × Packed) R Q1 Q2) :
    |mass (productWeight ow weight) (fun z => packedReal p post (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub))
        (fun z => packedIdeal det post (d z.1) z.2 = true)| ≤
          (P : ℚ) / M + (Q1 : ℚ) * N / M + ((Q2 + q : ℕ) : ℚ) * N * V / M + K * eps := by
  exact transfer_bound ow S pub p det post
    (fun a b => (P : ℚ) / M + (a : ℚ) * N / M + (b : ℚ) * N * V / M + K * eps) base d

#print axioms reduction_real_mass
#print axioms reduction_ideal_mass
#print axioms transfer_bound
#print axioms spec_shape_bound
#print axioms real_append
#print axioms real_oracle_complete
#print axioms reduction_real
#print axioms reduction_ideal
#print axioms reduction
end Games
/-- A padded return uses no actual oracle asks. -/
def idle (q : ℕ) (x : X) : Tree A B X q :=
  match q with
  | 0 => .done x
  | n+1 => .skip (idle n x)

theorem real_idle (q : ℕ) (x : X) (h : A → B) : real (idle q x) h = x := by
  induction q with
  | zero => rfl
  | succ n ih => exact ih

/-- A specification-facing post-processor including exhaustion. `none`
remains none (or the same visible failure), never silently resampled.
A successful call may pack or visibly fail via Option Packed. Refused/failed
attempts are not separate Publication constructors: call suppresses them;
exhaustion is none. The original publication is retained by packedView. -/
def callPost {O : Type*} {K q : ℕ}
    (success : Fin K → O → Tree A B (Option Packed) q) :
    PTOP.CallLaw.Publication O K → Tree A B (Option Packed) q
  | none => idle q none
  | some (i,o) => success i o

theorem callPost_none {O : Type*} {K q : ℕ}
    (success : Fin K → O → Tree A B (Option Packed) q) (h : A → B) :
    real (callPost success none) h = none := real_idle q none h

/- If post's asks were answered by the prover's private tape instead, its
output could expose a witness-dependent private value absent from the
observer's oracle; reduce could not reproduce that answer or its law.
The theorem makes no claim for that different experiment. -/

#print axioms real_idle
#print axioms callPost_none
end PTOP.PostProcess
