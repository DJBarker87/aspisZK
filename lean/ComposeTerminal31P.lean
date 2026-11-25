import ComposeCollision30P
/- Pass 36 pivot port of lean/ComposeTerminal31.lean (sha256 62c538a140c41eea): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Terminal-aware, per-proof composition. Environment terminals are functions
of the separate PC coordinate. Arithmetic terminals retain their individual
coverage obligations against the ORIGINAL diagonal stop event. The finite
laws below do not discharge those source obligations. No emitted file changes.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeTerminal31P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedAssemblyPivot
open CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeObligations26P ComposeSplit28P ComposeMemo29P ComposeCollision30P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [local irreducible] sample stream material

/-- Failure is distinct from a refused retry and a publication. Tags retain
more information than the single failure symbol; forgetting them is harmless. -/
abbrev Outcome31 (Pi : Type) := Terminal21 ⊕ Option Pi

def retry31 {Pi : Type} : Outcome31 Pi → Prop
  | .inr none => True
  | _ => False

def environment31 (coins : Coins) (available : Fin 16 → Bool)
    (store : Store) : Option Terminal21 :=
  match getSecrets coins available with
  | .error os => some (if os then .entropyOS else .entropyZero)
  | .ok s => if ∃ old ∈ store, old.2 = s.nonce then some .reservation else none

/-- The digest and every hash answer are absent from the reservation test. -/
theorem reservation_pc31 (digest digest' nonce : State) (store : Store) :
    (reserve digest nonce store).isSome = (reserve digest' nonce store).isSome := by
  unfold reserve
  split <;> rfl

theorem environment_error31 (coins : Coins) (available : Fin 16 → Bool)
    (store : Store) (os : Bool) (err : getSecrets coins available = .error os) :
    environment31 coins available store = some (if os then .entropyOS else .entropyZero) := by
  simp only [environment31,err]

def arithmeticClass31 : Terminal21 → Prop
  | .entropyOS | .entropyZero | .reservation => False
  | _ => True

/-- Per class, at the actual diagonal witness. This is not an assertion that
every native arithmetic/resource callback satisfies this implication. -/
def ClassCoverage31 {T C R : Type} (stop : T → C → Prop)
    (arith : T → C → R → Option Terminal21) (W : C → T) : Prop :=
  ∀ tag, arithmeticClass31 tag → ∀ c r, arith (W c) c r = some tag → stop (W c) c

section Attempt
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → Pi)

def publicAttempt31 (env : PC → Option Terminal21) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (t : JointTape22 TC J TR) : Outcome31 Pi :=
  (env pc).elim
    (jointAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
      (fun y r => .inr (some (publishOut y r))) (.inr none) (.inr none) W hW t)
    Sum.inl

def stoppedAttempt31 (env : PC → Option Terminal21) (pc : PC)
    (stop : Columns F n → C → Prop) (arith : Columns F n → C → (J × TR) → Option Terminal21)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (t : JointTape22 TC J TR) : Outcome31 Pi :=
  (env pc).elim
    (if (joint t.2.1).isSome then
      (arith (W (cOf t.1)) (cOf t.1) t.2).elim
        (if stop (W (cOf t.1)) (cOf t.1) then .inr none else
          publicAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc W hW t)
        Sum.inl
    else publicAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc W hW t)
    Sum.inl

def attemptLaw31 (env : PC → Option Terminal21) (pc : PC) (o : Outcome31 Pi) : ℚ :=
  (env pc).elim
    (jointAttemptLaw22 pivot base aSource bSource terminal bTyped issued cOf joint
      (fun y r => .inr (some (publishOut y r))) (.inr none) (.inr none) o)
    (fun tag => indicator (Sum.inl tag = o))

theorem attempt_public_law31
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (env : PC → Option Terminal21) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    push uniform (publicAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc W hW) =
      attemptLaw31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc := by
  unfold publicAttempt31 attemptLaw31
  cases he : env pc with
  | none =>
    exact
      (attempt_public_law22 pivot base aSource bSource terminal bTyped issued cOf joint
        (fun y r => (Sum.inr (some (publishOut y r)) : Outcome31 Pi)) (.inr none) (.inr none)
        aTyped degree balanced W hW valid)
  | some tag =>
    funext o
    simp only [Option.elim_some,push,mass_uniform_average]
    exact average_const _

theorem attempt_off_stop31 (env : PC → Option Terminal21) (pc : PC)
    (stop : Columns F n → C → Prop) (arith : Columns F n → C → (J × TR) → Option Terminal21)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (classes : ∀ c r tag, arith (W c) c r = some tag → arithmeticClass31 tag)
    (cover : ClassCoverage31 stop arith W)
    (t : JointTape22 TC J TR) (safe : ¬ stop (W (cOf t.1)) (cOf t.1)) :
    stoppedAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc stop arith W hW t =
      publicAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc W hW t := by
  have ha : arith (W (cOf t.1)) (cOf t.1) t.2 = none := by
    cases h : arith (W (cOf t.1)) (cOf t.1) t.2 with
    | none => rfl
    | some tag => exact False.elim (safe (cover tag (classes _ _ _ h) _ _ h))
  cases he : env pc <;> simp [stoppedAttempt31,publicAttempt31,he,ha,safe]

theorem attempt_near_public31
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (env : PC → Option Terminal21) (pc : PC)
    (stop : Columns F n → C → Prop) (arith : Columns F n → C → (J × TR) → Option Terminal21)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (classes : ∀ c r tag, arith (W c) c r = some tag → arithmeticClass31 tag)
    (cover : ClassCoverage31 stop arith W) (eps : ℚ)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (stoppedAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint
      publishOut env pc stop arith W hW))
      (attemptLaw31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc) eps := by
  rw [← attempt_public_law31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut
    aTyped degree balanced env pc W hW valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop (W (cOf t.1)) (cOf t.1))
  · exact attempt_off_stop31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut
      env pc stop arith W hW classes cover
  · rw [mass_uniform_average]
    change average (fun t : JointTape22 TC J TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod,average_const]
    unfold indicator
    rw [← mass_uniform_average]
    simpa only [push_event] using bound

/-- On the old zero-read witness the new attempt fails on EVERY model tape,
regardless of whether the old accepting atom exists. -/
theorem stopped_environment31 (env : PC → Option Terminal21) (pc : PC) (tag : Terminal21)
    (he : env pc = some tag) (stop : Columns F n → C → Prop)
    (arith : Columns F n → C → (J × TR) → Option Terminal21)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC J TR) :
    stoppedAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut env pc stop arith W hW t = .inl tag := by
  simp only [stoppedAttempt31,he,Option.elim_some]
end Attempt

/-- An indexed bounded call. PC remains fixed for the whole call; its
environment function may differ at each attempt. Only refused outcomes retry. -/
def call31 {X O : Type} (f : Nat → X → O) (retry : O → Prop) :
    (fuel k : Nat) → (Fin fuel → X) → CallLawPivot.Publication O fuel
  | 0,_,_ => none
  | n+1,k,t => if retry (f k (t 0)) then
      (call31 f retry n (k+1) (Fin.tail t)).map (fun z => (z.1.succ,z.2))
    else some (0,f k (t 0))

/-- The explicit public law, allowing PC-dependent, nonidentical attempts.
It is the recursion of probability kernels, including the terminal atoms. -/
def callLaw31 {O : Type} [Fintype O] (w : Nat → O → ℚ) (retry : O → Prop) :
    (fuel k : Nat) → CallLawPivot.Publication O fuel → ℚ
  | 0,_,none => 1
  | 0,_,some z => Fin.elim0 z.1
  | n+1,k,none => rho (w k) retry * callLaw31 w retry n (k+1) none
  | n+1,k,some (i,o) => Fin.cases (if retry o then 0 else w k o)
      (fun j => rho (w k) retry * callLaw31 w retry n (k+1) (some (j,o))) i

/-- A PC-only terminal stops immediately, rather than being retried. -/
theorem call_terminal31 {X Pi : Type} (f : Nat → X → Outcome31 Pi)
    (fuel k : Nat) (t : Fin (fuel+1) → X) (tag : Terminal21)
    (he : f k (t 0) = .inl tag) :
    call31 f retry31 (fuel+1) k t = some (0,.inl tag) := by
  simp only [call31,he,retry31,ite_false]

theorem call_product31 {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (r : O → Prop) (n k : ℕ) :
    push uniform (call31 f r n k) = callLaw31 (fun j => push uniform (f j)) r n k := by
  induction n generalizing k with
  | zero =>
    funext z; cases z with
    | none => simp [push, mass_uniform_average, call31, callLaw31, average_const]
    | some z => exact Fin.elim0 z.1
  | succ n ih =>
    funext z
    rw [push, mass_uniform_average, average_tape_succ]
    cases z with
    | none =>
      have htail : average (fun t : Fin n → X =>
          if call31 f r n (k+1) t = none then (1:ℚ) else 0) = callLaw31 (fun j => push uniform (f j)) r n (k+1) none := by
        have hi := congrFun (ih (k+1)) none
        simp only [push, mass_uniform_average] at hi
        convert hi using 1
        apply congrArg average
        funext t
        split_ifs <;> rfl
      simp only [call31, Fin.cons_zero, Fin.tail_cons]
      have he (x : X) : average (fun t : Fin n → X =>
          if (if r (f k x) then (call31 f r n (k+1) t).map (fun z => (z.1.succ,z.2))
            else some (0,f k x)) = none then (1:ℚ) else 0) =
          (if r (f k x) then 1 else 0) * callLaw31 (fun j => push uniform (f j)) r n (k+1) none := by
        by_cases hx : r (f k x) <;> simp [hx, htail, average_const]
      simp_rw [he]
      rw [show average (fun x : X => (if r (f k x) then (1:ℚ) else 0) *
          callLaw31 (fun j => push uniform (f j)) r n (k+1) none) =
          average (fun x : X => if r (f k x) then (1:ℚ) else 0) * callLaw31 (fun j => push uniform (f j)) r n (k+1) none by
            exact average_mul_right _ _]
      rw [← mass_uniform_average, ← push_event]
      simp [callLaw31, rho]
    | some z =>
      rcases z with ⟨i,o⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [call31, Fin.cons_zero, Fin.tail_cons]
        have he (x : X) : average (fun t : Fin n → X =>
            if (if r (f k x) then (call31 f r n (k+1) t).map (fun z => (z.1.succ,z.2))
              else some (0,f k x)) = some (0,o) then (1:ℚ) else 0) =
            if r o then 0 else if f k x = o then 1 else 0 := by
          by_cases hx : r (f k x)
          · have hn : f k x ≠ o ∨ r o := by
              by_cases h : f k x = o
              · exact Or.inr (h ▸ hx)
              · exact Or.inl h
            rcases hn with hn | hn <;>
              simp [hx, hn, Option.map_eq_some_iff, Fin.succ_ne_zero, average_const]
          · by_cases ho : f k x = o <;> simp_all [average_const]
        simp_rw [he]
        by_cases ho : r o <;> simp [ho, callLaw31, push, mass_uniform_average, average_const]
      · have htail : average (fun t : Fin n → X =>
            if call31 f r n (k+1) t = some (j,o) then (1:ℚ) else 0) =
            callLaw31 (fun j => push uniform (f j)) r n (k+1) (some (j,o)) := by
          have hi := congrFun (ih (k+1)) (some (j,o))
          simp only [push, mass_uniform_average] at hi
          convert hi using 1
          apply congrArg average
          funext t
          split_ifs <;> rfl
        simp only [call31, Fin.cons_zero, Fin.tail_cons]
        have he (x : X) : average (fun t : Fin n → X =>
            if (if r (f k x) then (call31 f r n (k+1) t).map (fun z => (z.1.succ,z.2))
              else some (0,f k x)) = some (j.succ,o) then (1:ℚ) else 0) =
            (if r (f k x) then 1 else 0) * callLaw31 (fun j => push uniform (f j)) r n (k+1) (some (j,o)) := by
          by_cases hx : r (f k x)
          · simpa [hx, Option.map_eq_some_iff, Prod.ext_iff] using htail
          · simp [hx, Ne.symm (Fin.succ_ne_zero _), average_const]
        simp_rw [he]
        rw [show average (fun x : X => (if r (f k x) then (1:ℚ) else 0) *
            callLaw31 (fun j => push uniform (f j)) r n (k+1) (some (j,o))) =
            average (fun x : X => if r (f k x) then (1:ℚ) else 0) *
              callLaw31 (fun j => push uniform (f j)) r n (k+1) (some (j,o)) by
                exact average_mul_right _ _]
        rw [← mass_uniform_average, ← push_event]
        by_cases ho : r o <;> simp [callLaw31, ho, rho]

theorem call_congr_off31 {X O : Type} (f g : Nat → X → O) (r : O → Prop)
    (bad : X → Prop) (off : ∀ k x, ¬ bad x → f k x = g k x)
    (n k : Nat) (t : Fin n → X) (safe : ¬ ∃ i, bad (t i)) :
    call31 f r n k t = call31 g r n k t := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h0 : ¬ bad (t 0) := fun h => safe ⟨0,h⟩
    have ht : ¬ ∃ i, bad (Fin.tail t i) := fun ⟨i,h⟩ => safe ⟨i.succ,h⟩
    simp only [call31,off k _ h0]
    rw [ih (k+1) (Fin.tail t) ht]

theorem call_coupling31 {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f g : Nat → X → O) (r : O → Prop) (bad : X → Prop)
    (off : ∀ k x, ¬ bad x → f k x = g k x) (eps : ℚ)
    (bound : mass uniform bad ≤ eps) (n k : Nat) :
    Near (push uniform (call31 f r n k))
      (callLaw31 (fun j => push uniform (g j)) r n k) (n*eps) := by
  rw [← call_product31 g r n k]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => ∃ i, bad (t i))
  · exact call_congr_off31 f g r bad off n k
  · calc
      _ ≤ ∑ i : Fin n, mass uniform (fun t : Fin n → X => bad (t i)) :=
        mass_exists_le uniform uniform_nonneg _
      _ ≤ ∑ _i : Fin n, eps := Finset.sum_le_sum (fun i _ => by
        rw [coordinate_mass]; exact bound)
      _ = n*eps := by simp

/-- Exact conditional call law for arbitrary call-level PC. The environment
kernel at attempt k may differ from that at attempt k+1. -/
theorem call_public_law31 {X O PC : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : PC → Nat → X → O) (w : PC → Nat → O → ℚ) (r : O → Prop)
    (law : ∀ pc k, push uniform (f pc k) = w pc k) (pc : PC) (n k : Nat) :
    push uniform (call31 (f pc) r n k) = callLaw31 (w pc) r n k := by
  rw [call_product31]
  congr 1
  funext j
  exact law pc j

/-- The public PC mixture has no witness parameter. This statement allows
correlations between all environment inputs across the attempts. -/
theorem call_mixture31 {X O PC : Type} [Fintype X] [Nonempty X]
    [Fintype O] [Fintype PC]
    (f : PC → Nat → X → O) (w : PC → Nat → O → ℚ) (r : O → Prop)
    (law : ∀ pc k, push uniform (f pc k) = w pc k) (n k : Nat)
    (o : CallLawPivot.Publication O n) :
    push uniform (fun z : PC × (Fin n → X) => call31 (f z.1) r n k z.2) o =
      average (fun pc => callLaw31 (w pc) r n k o) := by
  rw [push,mass_uniform_average,average_prod]
  apply congrArg average
  funext pc
  have h := congrFun (call_public_law31 f w r law pc n k) o
  simpa only [push,mass_uniform_average,indicator] using h

theorem average_mono31 {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem average_sub31 {X : Type} [Fintype X] (f g : X → ℚ) :
    average (fun x => f x - g x) = average f - average g := by
  simp [average,Finset.sum_sub_distrib,sub_div]

/-- Integrating over PC costs nothing: the same eps holds before and after
mixing. No conditioning on an environment-success event is performed. -/
theorem near_mixture31 {X O PC : Type} [Fintype X] [Fintype O]
    [Fintype PC] [Nonempty PC]
    (f : PC → X → O) (v : PC → O → ℚ) (eps : ℚ)
    (near : ∀ pc, Near (push uniform (f pc)) (v pc) eps) :
    Near (push uniform (fun z : PC × X => f z.1 z.2))
      (fun o => average (fun pc => v pc o)) eps := by
  intro e
  have lhs : mass (push uniform (fun z : PC × X => f z.1 z.2)) e =
      average (fun pc => mass (push uniform (f pc)) e) := by
    simp only [push_event,mass_uniform_average,average_prod]
  have rhs : mass (fun o => average (fun pc => v pc o)) e =
      average (fun pc => mass (v pc) e) := by
    unfold mass average
    simp only [Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    split_ifs <;> simp
  rw [lhs,rhs,← average_sub31]
  apply abs_le.mpr
  constructor
  · have h := average_mono31 (fun _ : PC => -eps)
        (fun pc => mass (push uniform (f pc)) e - mass (v pc) e)
        (fun pc => (abs_le.mp (near pc e)).1)
    simpa only [average_const] using h

  · have h := average_mono31
        (fun pc => mass (push uniform (f pc)) e - mass (v pc) e)
        (fun _ : PC => eps) (fun pc => (abs_le.mp (near pc e)).2)
    simpa only [average_const] using h

section TerminalCall
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- The original diagonal eps, with a separate obligation for each arithmetic
class and with source-dependent arithmetic outcomes retained in J×TR. The
PC-only prefix branch contributes no error. Late allocation reachability is
not discharged by this model theorem. -/
theorem call_near_public31
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (env : PC → Nat → Option Terminal21) (pc : PC)
    (stop : Columns F n → C → Prop) (arith : Columns F n → C → (J × TR) → Option Terminal21)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (classes : ∀ c r tag, arith (W c) c r = some tag → arithmeticClass31 tag)
    (cover : ClassCoverage31 stop arith W) (eps : ℚ)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) (fuel k : Nat) :
    Near (push uniform (call31 (fun j => stoppedAttempt31 pivot base aSource bSource terminal bTyped
      issued cOf joint publishOut (fun pc => env pc j) pc stop arith W hW) retry31 fuel k))
      (callLaw31 (fun j => attemptLaw31 pivot base aSource bSource terminal bTyped issued cOf joint
        publishOut (fun pc => env pc j) pc) retry31 fuel k) (fuel*eps) := by
  let f := fun j => stoppedAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint
    publishOut (fun pc => env pc j) pc stop arith W hW
  let g := fun j => publicAttempt31 pivot base aSource bSource terminal bTyped issued cOf joint
    publishOut (fun pc => env pc j) pc W hW
  have hb : mass uniform (fun t : JointTape22 TC J TR => stop (W (cOf t.1)) (cOf t.1)) ≤ eps := by
    rw [mass_uniform_average]
    change average (fun t : JointTape22 TC J TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod,average_const]
    unfold indicator
    rw [← mass_uniform_average]
    simpa only [push_event] using bound
  have h := call_coupling31 f g retry31 (fun t => stop (W (cOf t.1)) (cOf t.1))
    (fun j => attempt_off_stop31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut
      (fun pc => env pc j) pc stop arith W hW classes cover) eps hb fuel k
  have laws : (fun j => push uniform (g j)) = (fun j => attemptLaw31 pivot base aSource bSource terminal
      bTyped issued cOf joint publishOut (fun pc => env pc j) pc) := by
    funext j
    exact attempt_public_law31 pivot base aSource bSource terminal bTyped issued cOf joint publishOut
      aTyped degree balanced (fun pc => env pc j) pc W hW valid
  rw [laws] at h
  exact h
end TerminalCall

/-- Observable terminal tags have no attempt index. Publications retain the
successful index, while all refused attempts yield the exhausted symbol. -/
abbrev Observation31 (Pi : Type) := Terminal21 ⊕ CallLawPivot.Publication Pi K

def modelOutput31 {Pi : Type} : CallLawPivot.Publication (Outcome31 Pi) K → Observation31 Pi
  | none => .inr none
  | some (_, .inl tag) => .inl tag
  | some (_, .inr none) => .inr none
  | some (i, .inr (some p)) => .inr (some (i,p))

def sourceOutput31 {Pi : Type} (publish : PVSim.Causal.Publication → Pi)
    (r : CallResult21) : Observation31 Pi :=
  match r.outcome with
  | .terminal tag => .inl tag
  | .published k p => if h : k < K then .inr (some (⟨k,h⟩,publish p)) else .inr none
  | _ => .inr none

theorem constant_law31 {X Y O : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (o : O) :
    SameLaw (uniform : X → ℚ) (fun _ => o) (uniform : Y → ℚ) (fun _ => o) := by
  intro z
  simp only [mass_uniform_average,average_const]

/-- The no_factor30 witness now matches, with the whole terminal outcome
observed and with the source collision indicator jointly retained. -/
theorem matched_zero_read31 {Addr C D Pi X : Type} [Fintype Addr]
    [Fintype X] [Nonempty X]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C D) (store : Store)
    (publish : PVSim.Causal.Publication → Pi) (N : Nat) (sigma : ↥S → State)
    (kind : (Fin N → State) → Fin N → Option WholeKind30)
    (precheck : publicPrecheck21 s = true)
    (err : getSecrets (s.data 0).coins (s.data 0).available = .error true)
    (model : Nat → X → Outcome31 Pi) (he : ∀ x, model 0 x = .inl .entropyOS) :
    SameLaw (uniform : (Fin N → State) → ℚ)
      (kill30 (AnswerCollision30 S
        (observationTree29 encode (sourceOutput31 publish) (.inl .entropyOS) N
          (honestCallGuarded21 s store)) sigma kind)
        (fun u => (fresh S (observationTree29 encode (sourceOutput31 publish)
          (.inl .entropyOS) N (honestCallGuarded21 s store)) (fun _ => none) u sigma).output))
      (uniform : (Fin K → X) → ℚ)
      (fun t => some (modelOutput31 (call31 model retry31 K 0 t))) := by
  rw [guarded_error30 s store precheck true err]
  simp only [ite_true]
  have hsource : kill30 (AnswerCollision30 S
      (observationTree29 encode (sourceOutput31 publish) (.inl .entropyOS) N
        (.done ⟨store,.terminal .entropyOS,[⟨0,[],⟨store,.terminal .entropyOS⟩⟩]⟩)) sigma kind)
      (fun u => (fresh S (observationTree29 encode (sourceOutput31 publish) (.inl .entropyOS) N
        (.done ⟨store,.terminal .entropyOS,[⟨0,[],⟨store,.terminal .entropyOS⟩⟩]⟩))
        (fun _ => none) u sigma).output) = (fun _ => some (.inl .entropyOS : Observation31 Pi)) := by
    funext u
    simp only [kill30,pure_no_collision30,ite_false,pure_fresh30,sourceOutput31]
  rw [hsource]
  have hmodel : (fun t : Fin K → X => some (modelOutput31 (call31 model retry31 K 0 t))) =
      (fun _ => some (.inl .entropyOS : Observation31 Pi)) := by
    funext t
    have hc : call31 model retry31 K 0 t =
        some (⟨0,by change 0 < 8; omega⟩,.inl .entropyOS) := by
      unfold K at t ⊢
      exact call_terminal31 model 7 0 t .entropyOS (he (t 0))
    rw [hc]
    rfl
  rw [hmodel]
  exact constant_law31 _

/-! STOP audit: availability at a late site is PC-only, but whether that
site is reached is not. The following uses the ACTUAL serial sampler, with
one Boolean availability value fixed false. No witness or arithmetic callback
is read by this availability decision. It must not be moved before the sampler.
The native materialCode has 21375 required mask values; the symbolic lemmas
below retain that length rather than reducing its successful execution. -/

def rejectBlock31 : State := fun _ => 255
def rejectHash31 : Hash := fun _ => rejectBlock31
def zeroHash31 : Hash := fun _ => zero

theorem candidate_reject31 (i : Nat) : candidate rejectBlock31 i = modulus := by
  norm_num [candidate,littleWord,byteAt,rejectBlock31,modulus]

theorem candidate_zero31 (i : Nat) : candidate zero i = 0 := by
  simp [candidate,littleWord,byteAt,zero]

theorem reject_sample31 (source : Bool) (seed : State) (k : Nat) (s : Cursor)
    (block : s.block = rejectBlock31) :
    (sample rejectHash31 source seed k s).value = none := by
  rw [sample_exhausts]
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    simp only [AllRejected,next]
    split
    · exact ⟨by simp [answer,rejectHash31,candidate_reject31], ih _ rfl⟩
    · exact ⟨by simp [block,candidate_reject31], ih _ block⟩

theorem initial_reject_sample31 (source : Bool) (seed : State) :
    (sample rejectHash31 source seed 16 initial).value = none := by
  rw [sample]
  simp only [initial,next,ite_true,answer,rejectHash31]
  rw [candidate_reject31]
  simp only [lt_self_iff_false,ite_false]
  exact reject_sample31 source seed 15 _ rfl

theorem initial_reject_stream31 (source : Bool) (seed : State) (n : Nat) :
    (stream rejectHash31 source seed (n+1) initial).value = none := by
  simp only [stream,initial_reject_sample31]

/-- The real material program, at its actual count, exits before any tree,
semantic/helper, opening or allocation callback. -/
theorem material_reject31 (enc : Encoder480) (w : Witness) (ctx : Context)
    (sec : Secrets) (store : Store) :
    (eval rejectHash31 (materialCode enc w ctx sec store)).2.outcome = .Rejected .maskExhausted := by
  rw [materialCode_eval]
  have h := initial_reject_stream31 false (answer rejectHash31 (maskFrame ctx sec.root)) 21374
  change (stream rejectHash31 false (answer rejectHash31 (maskFrame ctx sec.root)) 21375 initial).value = none at h
  simp only [material,h,finiteResult,finiteOutcome]

theorem prelude_reject31 (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (sec : Secrets)
    (ok : getSecrets coins available = .ok sec) :
    (eval rejectHash31 (preludeCode st w coins enc available [])).2.outcome = .Rejected .maskExhausted := by
  rw [preludeCode_eval]
  simp only [prelude,ok,reserve,List.not_mem_nil,false_and,exists_false,ite_false]
  have h := initial_reject_stream31 false
    (answer rejectHash31 (maskFrame
      ⟨answer rejectHash31 (.statement st.pub.pubBytes),
        answer rejectHash31 (.precommit st.pub.pubBytes st.variant
          (answer rejectHash31 (.statement st.pub.pubBytes)) sec.nonce),sec.nonce⟩ sec.root)) 21374
  change (stream rejectHash31 false _ 21375 initial).value = none at h
  simp only [material,h,finiteResult,finiteOutcome]

/-- Native, consistent-Hash transport of an arbitrary rejected prelude into
the repaired 21 outcome. No allocation-success or publication assumption. -/
theorem attempt_prelude_rejected31 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (why : Rejection)
    (rejected : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store)
      s.publicInput)).2.outcome = .Rejected why) :
    (eval H (attemptCode21 s k store)).2.outcome = preludeFailure21 why := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hp : (prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum).1.outcome = .Rejected why := by
    rw [prefixRun7_identification9]
    simp only [prefixExecution9,eval_bind]
    have hr : (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins
      d.encoder d.available d.store)).2.outcome = .Rejected why := rejected
    rw [hr]
    simpa only [eval_done26] using hr
  rw [attempt_body26]
  change (finishAttempt21 s d pad body.1 body.2).outcome = _
  unfold finishAttempt21
  dsimp only
  rw [hp]

theorem actual_mask_refusal31 {C D : Type} (s : CallInputs21 C D) (k : Nat)
    (sec : Secrets) (ok : getSecrets (s.data k).coins (s.data k).available = .ok sec) :
    (eval rejectHash31 (attemptCode21 s k [])).2.outcome = .refused .maskExhausted := by
  apply attempt_prelude_rejected31 rejectHash31 s k [] .maskExhausted
  exact prelude_reject31 ⟨s.publicInput,s.variant⟩ (s.data k).witness (s.data k).coins
    (s.data k).encoder (s.data k).available sec ok

theorem zero_sample31 (source : Bool) (seed : State) (s : Cursor)
    (block : s.block = zero) :
    (sample zeroHash31 source seed 16 s).value = some 0 ∧
      (sample zeroHash31 source seed 16 s).cursor.block = zero := by
  rw [sample]
  simp only [next]
  split <;> simp [answer,zeroHash31,block,candidate_zero31,modulus]

theorem zero_stream31 (source : Bool) (seed : State) (n : Nat) (s : Cursor)
    (block : s.block = zero) :
    (stream zeroHash31 source seed n s).value = some (List.replicate n 0) := by
  induction n generalizing s with
  | zero => simp only [stream,List.replicate_zero]
  | succ n ih =>
    have h := zero_sample31 source seed s block
    simp only [stream,h.1]
    rw [ih _ h.2]
    rfl

/-- Exact ordering skeleton of materialCode's first sampler followed by a
fixed failed allocation. It is NOT asserted to be the whole 21 program. -/
def allocationGate31 (seed : State) (n : Nat) (available : Bool) :
    Program Bytes State (Outcome31 Unit) :=
  bind (streamCode false seed n initial) fun m =>
    match m.value with
    | none => .done (.inr none)
    | some _ => .done (if available then .inr (some ()) else .inl .weightsAllocation)

theorem gate_refuses31 (seed : State) (n : Nat) :
    (eval rejectHash31 (allocationGate31 seed (n+1) false)).2 = .inr none := by
  simp only [allocationGate31,eval_bind,streamCode_eval,initial_reject_stream31,eval]

theorem gate_terminal31 (seed : State) (n : Nat) :
    (eval zeroHash31 (allocationGate31 seed n false)).2 = .inl .weightsAllocation := by
  simp only [allocationGate31,eval_bind,streamCode_eval,zero_stream31 false seed n initial rfl,
    Bool.false_eq_true,ite_false,eval]

/-- No function of the SAME availability/PC input describes OCCURRENCE of
the late terminal. This already holds for one required value (16 rejections),
and symbolically for the actual 21375 required values. -/
theorem no_pc_occurrence31 (seed : State) (n : Nat) :
    ¬ ∃ terminalPC : Unit → Prop, ∀ H : Hash,
      ((eval H (allocationGate31 seed (n+1) false)).2 = .inl .weightsAllocation ↔ terminalPC ()) := by
  rintro ⟨pc,h⟩
  have yes := (h zeroHash31).mp (gate_terminal31 seed (n+1))
  have no := (h rejectHash31).mpr yes
  rw [gate_refuses31] at no
  cases no

/-- Constant allocator unavailability at the REAL opening-code site. Its
availability function does not read m, kappa, the witness or any answer. -/
def unavailableWeights31 {D : Type} (a : Arith521 D) : Arith521 D :=
  {a with weights := fun _ _ => none}

theorem opening_unavailable31 {D : Type} (a : Arith521 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) :
    (eval H (openingCode (liftArith521 (unavailableWeights31 a)) m x 2 state attempt ctx seed)).2.cut =
      .weightsAllocation := by
  rw [openingCode_eval]
  simp [closedOpening6,liftArith521,unavailableWeights31]

/-- The full source cannot have a PC-only terminal indicator whenever the
SAME fixed input has an early refusal atom AND a reached allocation atom.
The two support premises are exact native outcomes, not an oracle-uniformity
assumption. No complete successful native instance is claimed here. -/
theorem no_source_pc_occurrence31 {C D : Type} (s : CallInputs21 C D)
    (store : Store) (k : Nat) (H0 H1 : Hash)
    (early : (eval H0 (attemptCode21 s k store)).2.outcome = .refused .maskExhausted)
    (late : (eval H1 (attemptCode21 s k store)).2.outcome = .terminal .weightsAllocation) :
    ¬ ∃ terminalPC : Unit → Prop, ∀ H : Hash,
      ((eval H (attemptCode21 s k store)).2.outcome = .terminal .weightsAllocation ↔ terminalPC ()) := by
  rintro ⟨pc,h⟩
  have yes := (h H1).mp late
  have no := (h H0).mpr yes
  rw [early] at no
  cases no

/-- The early atom of the source obstruction is constructed at the REAL
mask count. Only one reached-allocation support condition remains explicit.
This is not an exhibited complete successful native arithmetic fixture. -/
theorem allocation_source_obstruction31 {C D : Type} (s : CallInputs21 C D) (k : Nat)
    (sec : Secrets) (ok : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (H : Hash) (reached : (eval H (attemptCode21 s k [])).2.outcome = .terminal .weightsAllocation) :
    ¬ ∃ terminalPC : Unit → Prop, ∀ H : Hash,
      ((eval H (attemptCode21 s k [])).2.outcome = .terminal .weightsAllocation ↔ terminalPC ()) :=
  no_source_pc_occurrence31 s [] k rejectHash31 H (actual_mask_refusal31 s k sec ok) reached

/-- The little control witness uses stream blocks only: they are excluded
from the whole-operand collision event of pass 30. This lemma is not a claim
that the all-constant Hash of the FULL source is collision-free. -/
theorem unmarked_no_collision31 {Addr Ans O : Type} [Fintype Addr] {N : Nat}
    (S : Finset Addr) (t : Tree Addr Ans O N) (sigma : ↥S → Ans) (u : Fin N → Ans) :
    ¬ AnswerCollision30 S t sigma (fun _ _ => none) u := by
  rintro ⟨i,j,a,b,ki,kj,_,_,_,_,hi,_⟩
  cases hi

/- The source stop is the distinction between PC-only AVAILABILITY and
PC-only OCCURRENCE. no_pc_occurrence31 refutes the latter for the actual
sampler/late-terminal ordering skeleton, including at n+1=21375.
actual_mask_refusal31 and opening_unavailable31 attach its two local sites;
allocation_source_obstruction31 states the exact remaining native support.
This does not refute a staged environment kernel, nor the privacy inequality.
No factor31/cOf31/issued31/records_value_instance31 is claimed. A source law
must retain the reached-site gate before the collision/global attachment.
-/

/-- Same numerical expression as pass 30. The theorem is parametric in the
output type and hence includes the new terminal atoms without a new charge.
The concrete killed law remains an obligation. -/
theorem compose_bound31 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (aliasE collision : X → Prop) (badI : Y → Prop)
    (preAny hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (kill30 (fun x => aliasE x ∨ collision x) f)
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) →
      (real x ↔ observe (f x)))
    (P M Q1 Q2 N V : Nat) (eps baseline : ℚ)
    (aliasBound : mass w aliasE ≤ (P:ℚ)/M)
    (collisionBound : mass w collision ≤ Coll30)
    (preAnyBound : mass w preAny ≤ (Q1:ℚ)*N/M)
    (hitBound : mass w hit ≤ (Q2:ℚ)*N*V/M)
    (approx : |mass v (fun y => observe (g y)) - baseline| ≤ K*eps) :
    |mass w real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps + Coll30 :=
  compose_bound30 w v hw hv f g aliasE collision badI preAny hit real observe law off
    P M Q1 Q2 N V eps baseline aliasBound collisionBound preAnyBound hitBound approx

end PTOP.ComposeTerminal31P

#print axioms PTOP.ComposeTerminal31P.Outcome31
#print axioms PTOP.ComposeTerminal31P.retry31
#print axioms PTOP.ComposeTerminal31P.environment31
#print axioms PTOP.ComposeTerminal31P.reservation_pc31
#print axioms PTOP.ComposeTerminal31P.environment_error31
#print axioms PTOP.ComposeTerminal31P.arithmeticClass31
#print axioms PTOP.ComposeTerminal31P.ClassCoverage31
#print axioms PTOP.ComposeTerminal31P.publicAttempt31
#print axioms PTOP.ComposeTerminal31P.stoppedAttempt31
#print axioms PTOP.ComposeTerminal31P.attemptLaw31
#print axioms PTOP.ComposeTerminal31P.attempt_public_law31
#print axioms PTOP.ComposeTerminal31P.attempt_off_stop31
#print axioms PTOP.ComposeTerminal31P.attempt_near_public31
#print axioms PTOP.ComposeTerminal31P.stopped_environment31
#print axioms PTOP.ComposeTerminal31P.call31
#print axioms PTOP.ComposeTerminal31P.callLaw31
#print axioms PTOP.ComposeTerminal31P.call_terminal31
#print axioms PTOP.ComposeTerminal31P.call_product31
#print axioms PTOP.ComposeTerminal31P.call_congr_off31
#print axioms PTOP.ComposeTerminal31P.call_coupling31
#print axioms PTOP.ComposeTerminal31P.call_public_law31
#print axioms PTOP.ComposeTerminal31P.call_mixture31
#print axioms PTOP.ComposeTerminal31P.average_mono31
#print axioms PTOP.ComposeTerminal31P.average_sub31
#print axioms PTOP.ComposeTerminal31P.near_mixture31
#print axioms PTOP.ComposeTerminal31P.call_near_public31
#print axioms PTOP.ComposeTerminal31P.Observation31
#print axioms PTOP.ComposeTerminal31P.modelOutput31
#print axioms PTOP.ComposeTerminal31P.sourceOutput31
#print axioms PTOP.ComposeTerminal31P.constant_law31
#print axioms PTOP.ComposeTerminal31P.matched_zero_read31
#print axioms PTOP.ComposeTerminal31P.rejectBlock31
#print axioms PTOP.ComposeTerminal31P.rejectHash31
#print axioms PTOP.ComposeTerminal31P.zeroHash31
#print axioms PTOP.ComposeTerminal31P.candidate_reject31
#print axioms PTOP.ComposeTerminal31P.candidate_zero31
#print axioms PTOP.ComposeTerminal31P.reject_sample31
#print axioms PTOP.ComposeTerminal31P.initial_reject_sample31
#print axioms PTOP.ComposeTerminal31P.initial_reject_stream31
#print axioms PTOP.ComposeTerminal31P.material_reject31
#print axioms PTOP.ComposeTerminal31P.prelude_reject31
#print axioms PTOP.ComposeTerminal31P.attempt_prelude_rejected31
#print axioms PTOP.ComposeTerminal31P.actual_mask_refusal31
#print axioms PTOP.ComposeTerminal31P.zero_sample31
#print axioms PTOP.ComposeTerminal31P.zero_stream31
#print axioms PTOP.ComposeTerminal31P.allocationGate31
#print axioms PTOP.ComposeTerminal31P.gate_refuses31
#print axioms PTOP.ComposeTerminal31P.gate_terminal31
#print axioms PTOP.ComposeTerminal31P.no_pc_occurrence31
#print axioms PTOP.ComposeTerminal31P.unavailableWeights31
#print axioms PTOP.ComposeTerminal31P.opening_unavailable31
#print axioms PTOP.ComposeTerminal31P.no_source_pc_occurrence31
#print axioms PTOP.ComposeTerminal31P.allocation_source_obstruction31
#print axioms PTOP.ComposeTerminal31P.unmarked_no_collision31
#print axioms PTOP.ComposeTerminal31P.compose_bound31
