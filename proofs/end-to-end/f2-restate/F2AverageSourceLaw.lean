import F2AverageSourceCondition

/-! Keep the original input on both branches of the outer preparation.
The rejected branch has no compiled row. It can still expose any event
of the input and stopped execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Source
open Classical F2Night F2Morning Live Native HonestCall
open ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFinalM2 (tableLawExp)
open PTOP.R2L WitnessHardnessN1

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

abbrev Ready (avail : Nat → Fin 16 → Bool) (n : Nat) :=
  {x : Sample n // 0 < (schedule avail x).length}

def classify (x : Sample n) : Except (Sample n) (Ready avail n) :=
  if h : 0 < (schedule avail x).length then .ok ⟨x,h⟩ else .error x

def prepare (initial : Law (Sample n)) := push initial (classify avail)

def entries (x : Ready avail n) := schedule avail x.val

theorem pos (x : Ready avail n) : 0 < (entries avail x).length := x.property

theorem size (x : Ready avail n) : (entries avail x).length ≤ n :=
  length_le avail x.val

theorem success (x : Ready avail n) (j : Fin (entries avail x).length) :
    I3.CompileReturn32 (entries avail x)[j].payment (entries avail x)[j].compiled :=
  compiled avail x.val j

def plansOf (fb : Fin (2^20) → PreparedWalletPlan) (u : Fin (2^20)) (x : Ready avail n) :=
  rebound x.val.setup.H (entries avail x) (pos avail x) (tag (log avail x.val))
    (scheduleTraceKey (entries avail) (pos avail) x u) (fb u)

theorem restored (fb : Fin (2^20) → PreparedWalletPlan) :
    plansOf (n := n) avail fb = canonical (entries avail) (pos avail) := by
  funext u x
  exact rebound_eq _ _ _ _ _ _
    (walk x.val.setup.ctrl (proposal avail x.val.setup) n x.val.setup.hist
      (List.ofFn x.val.raw)).1 (paired (log avail x.val))

theorem admitted (initial : Law (Sample n)) :
    weight (prepare avail initial) =
      initial.mass (fun x => 0 < (schedule avail x).length) := by
  unfold weight prepare push Law.mass
  dsimp only
  induction initial.weights with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : 0 < (schedule avail y.1).length
    · simp only [List.map_cons,classify,dite_eq_left h,preparedWeights,List.sum_cons,ite_eq_left h]
      exact congrArg (y.2 + ·) ih
    · simp only [List.map_cons,classify,dite_eq_right h,preparedWeights,List.sum_cons,ite_eq_right h,zero_add]
      exact ih

theorem rejected (initial : Law (Sample n)) (abort : Sample n → Prop) :
    (prepare avail initial).mass (fun out => match out with
      | .error x => abort x
      | .ok _ => False) =
    initial.mass (fun x => (schedule avail x).length = 0 ∧ abort x) := by
  rw [prepare,mass_expectation,expectation_push,mass_expectation]
  apply congrArg (expectation initial)
  funext x
  by_cases h : 0 < (schedule avail x).length
  · simp [classify,h,Nat.ne_of_gt h]
  · have hz := Nat.eq_zero_of_not_pos h
    simp [classify,hz]

#print axioms pos
#print axioms size
#print axioms success
#print axioms restored
#print axioms admitted
#print axioms rejected
end AspisE2E.F2Average.Source
