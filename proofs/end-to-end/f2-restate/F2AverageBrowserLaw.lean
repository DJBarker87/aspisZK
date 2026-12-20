import F2AverageBrowserOrigin

/-! Keep the original input on both branches of the outer preparation.
The rejected branch has no compiled row. It can still expose any event
of the input and stopped execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Source (weight)
open Provider AspisRefine.G37
open Classical F2Night F2Morning Live Native HonestCall
open ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFinalM2 (tableLawExp)
open PTOP.R2L WitnessHardnessN1

section

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

variable (x : Scenario n) (j : Fin (schedule avail x).length)
local notation "item" => ((schedule avail x)[j]'j.isLt)
local notation "rr" => tag (log avail x) j

theorem found : ∃ call : Invocation (item).payment (item).compiled, original avail x item rr call :=
  (origin avail x item rr (paired _ j)).2.2.2.2

def bank : Provider.Record item :=
  ⟨Provider.replay x.H (some rr),fun _ => Classical.choose (found avail x j)⟩

theorem from_job (h : I3.CompileReturn32 (item).payment (item).compiled) :
    original avail x item rr ((bank avail x j).select h) :=
  Classical.choose_spec (found avail x j)

theorem compiled : I3.CompileReturn32 (item).payment (item).compiled :=
  (origin avail x item rr (paired _ j)).2.2.1

theorem config : ∃ q, (item).effects = Source.effects avail q := by
  obtain ⟨_,e,_,_,_,he,_⟩ := found avail x j
  exact ⟨e.job.q,he⟩

theorem no_fault : ¬ fault item (bank avail x j) := by
  have hm := paired (log avail x) j
  obtain ⟨hw,hf,_,ha,_⟩ := origin avail x item rr hm
  obtain ⟨_,hs,r,ct,body,heq,hout,hb⟩ := ha
  cases heq
  rintro (h|⟨h,hbad⟩)
  · exact h hw
  · exact hbad (replay_receipt x.H _ hw hs _ hf ct body hout hb)


#print axioms length_le
#print axioms found
#print axioms from_job
#print axioms compiled
#print axioms config
#print axioms no_fault
end

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

abbrev Ready (avail : Nat → Fin 16 → Bool) (n : Nat) :=
  {x : Scenario n // 0 < (schedule avail x).length}

def classify (x : Scenario n) : Except (Scenario n) (Ready avail n) :=
  if h : 0 < (schedule avail x).length then .ok ⟨x,h⟩ else .error x

def admission (initial : Law (Scenario n)) := push initial (classify avail)

def entries (x : Ready avail n) := schedule avail x.val

theorem pos (x : Ready avail n) : 0 < (entries avail x).length := x.property

theorem size (x : Ready avail n) : (entries avail x).length ≤ n :=
  length_le avail x.val

theorem success (x : Ready avail n) (j : Fin (entries avail x).length) :
    I3.CompileReturn32 (entries avail x)[j].payment (entries avail x)[j].compiled :=
  compiled avail x.val j

def plansOf (fb : Fin (2^20) → PreparedWalletPlan) (u : Fin (2^20)) (x : Ready avail n) :=
  Provider.forestPlan (entries avail x) (pos avail x) (bank avail x.val)
    (scheduleTraceKey (entries avail) (pos avail) x u) (fb u)

theorem restored (fb : Fin (2^20) → PreparedWalletPlan) :
    plansOf (n := n) avail fb = canonical (entries avail) (pos avail) := by
  funext u x
  exact Provider.forest_eq _ _ _ _ _ (success avail x) (fun j _ => no_fault avail x.val j)

theorem admitted (initial : Law (Scenario n)) :
    weight (admission avail initial) =
      initial.mass (fun x => 0 < (schedule avail x).length) := by
  unfold weight admission push Law.mass
  dsimp only
  induction initial.weights with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : 0 < (schedule avail y.1).length
    · simp only [List.map_cons,classify,dite_eq_left h,preparedWeights,List.sum_cons,ite_eq_left h]
      exact congrArg (y.2 + ·) ih
    · simp only [List.map_cons,classify,dite_eq_right h,preparedWeights,List.sum_cons,ite_eq_right h,zero_add]
      exact ih

theorem rejected (initial : Law (Scenario n)) (abort : Scenario n → Prop) :
    (admission avail initial).mass (fun out => match out with
      | .error x => abort x
      | .ok _ => False) =
    initial.mass (fun x => (schedule avail x).length = 0 ∧ abort x) := by
  rw [admission,mass_expectation,expectation_push,mass_expectation]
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
end AspisE2E.F2Average.Browser
