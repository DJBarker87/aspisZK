import ComposeTerminal31P
/- Pass 36 pivot port of lean/ComposeStaged32.lean (sha256 4294dc526142ea6f): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Twentieth pass. Availability is read at its site, after the appropriate
sampler/public reach gates. The law below is a MODEL law, with class-specific
coverage by the original diagonal stop. Source-site attachment is separate.
The salt/domain sites missing from 21 require the explicitly named fallback;
the full actual-call factor is not inferred from these finite-law lemmas. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStaged32P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedAssemblyPivot
open CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeObligations26P ComposeArithmetic27P ComposeSplit28P
open ComposeMemo29P ComposeCollision30P ComposeTerminal31P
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
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Prefix errors are computed from getSecrets/reserve, as in environment31.
The late bits are availability, never occurrence predicates. -/
structure Environment32 (PC : Type) where
  prelude : PC → Option Terminal21
  weights : PC → Bool
  evaluation : PC → Bool

/-- Only public received challenges are read. helperPole and every arithmetic
check are deliberately absent: they belong to the original stop premise.
queryAccepted includes the scanner's received answers/counters, not merely its
successful query list. These coordinates have to be attached on failed runs too. -/
structure Gates32 (C : Type) where
  extraMask9 : C → Bool
  distinctCircles : C → Bool
  queryAccepted : C → Bool
  traceGuard : C → Bool
  guard4 : C → Bool

/-- Source order after the samplers and the arithmetic/pole gates: extra mask,
circle inequality, weights allocation, evaluation allocation, query scanner,
trace guard, guard4. The final publicCheck is obs20's specPassT pivot branch.
No unavailable late site changes an earlier refusal into a terminal. -/
def lateControl32 {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) : Option (Outcome31 Pi) :=
  if !g.extraMask9 c then some (.inr none) else
  if !g.distinctCircles c then some (.inr none) else
  if !e.weights pc then some (.inl .weightsAllocation) else
  if !e.evaluation pc then some (.inl .evaluationAllocation) else
  if !g.queryAccepted c then some (.inr none) else
  if !g.traceGuard c then some (.inr none) else
  if !g.guard4 c then some (.inr none) else none

/-- Outer none is SAMPLER exhaustion. Inner none is final public refusal.
They cannot be collapsed before the late-site reach test. -/
def render32 {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) : Outcome31 Pi :=
  (e.prelude pc).elim
    (sampled.elim (.inr none) (fun y =>
      (lateControl32 e g pc c).getD (y.elim (.inr none) (fun v => .inr (some (publish v r))))))
    Sum.inl

inductive ArithmeticCut32 where
  | helperPole
  | checked (tag : Terminal21)

def arithmeticOutput32 {Pi : Type} : ArithmeticCut32 → Outcome31 Pi
  | .helperPole => .inr none
  | .checked tag => .inl tag

/-- Native arithmetic ordering: helper/padding, ten boundary checks, final
terminal check, then the two data-reading allocation callbacks. -/
inductive ArithmeticSite32 where
  | semantic | boundaries | terminal | weights | evaluation

def atCut32 {Pi : Type} (a : ArithmeticSite32 → Option ArithmeticCut32)
    (site : ArithmeticSite32) (next : Outcome31 Pi) : Outcome31 Pi :=
  (a site).elim next arithmeticOutput32

/-- Explicit first-cut order, including arithmetic checks on the stop event.
The allocation bits remain at their source sites even on those tapes. -/
def afterSample32 {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) (a : ArithmeticSite32 → Option ArithmeticCut32)
    (final : Outcome31 Pi) : Outcome31 Pi :=
  atCut32 a .semantic (atCut32 a .boundaries (
    if !g.extraMask9 c then .inr none else atCut32 a .terminal (
    if !g.distinctCircles c then .inr none else
    if !e.weights pc then .inl .weightsAllocation else atCut32 a .weights (
    if !e.evaluation pc then .inl .evaluationAllocation else atCut32 a .evaluation (
    if !g.queryAccepted c then .inr none else
    if !g.traceGuard c then .inr none else
    if !g.guard4 c then .inr none else final)))))

/-- Each class is charged separately, at W c and the SAME original stop.
For checked tags the caller must also establish arithmeticClass31; a constant
late availability failure is not admitted as an arithmetic cut. -/
def ClassCoverage32 {T C R : Type} (stop : T → C → Prop)
    (arith : T → C → R → ArithmeticSite32 → Option ArithmeticCut32) (W : C → T) : Prop :=
  (∀ site c r, arith (W c) c r site = some .helperPole → stop (W c) c) ∧
  (∀ site tag c r, arith (W c) c r site = some (.checked tag) →
    arithmeticClass31 tag ∧ stop (W c) c)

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
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

local instance outputFinite32 : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- Fixed-c field law. Keeping c outside the observable also keeps it on the
public-refusal atom, which the older aggregate law erased. -/
theorem field_expect32
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (c : C)
    (f : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    average (fun p : A × B => f (obs20 pivot base aSource bSource terminal bTyped issued W hW c p.1 p.2)) =
      expect (publicLawT pivot base aSource bSource terminal bTyped issued
        (fun d => if d = c then 1 else 0)) f := by
  have h := field_expect20 pivot base aSource bSource terminal bTyped issued
    (fun d => if d = c then 1 else 0) aTyped degree W hW valid f
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

def publicStagedAttempt32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (t : JointTape22 TC J TR) : Outcome31 Pi :=
  render32 e g publish pc (cOf t.1) t.2.2
    ((joint t.2.1).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) p.1 p.2))

/-- Every arithmetic cut is consulted at its own source stage. The same
sampler and public gates therefore precede each availability decision. -/
def stagedAttempt32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (t : JointTape22 TC J TR) : Outcome31 Pi :=
  (e.prelude pc).elim
    ((joint t.2.1).elim (.inr none) (fun p =>
      afterSample32 e g pc (cOf t.1) (arith (W (cOf t.1)) (cOf t.1) t.2)
        ((obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) p.1 p.2).elim
          (.inr none) (fun y => .inr (some (publish y t.2.2)))))) Sum.inl

/-- Entirely witness-free, including late terminal and early refusal masses.
Sampler success is not conditioned on; its original none mass is retained. -/
def attemptLaw32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (o : Outcome31 Pi) : ℚ :=
  average (fun tc : TC => average (fun r : TR =>
    push uniform joint none * indicator (render32 e g publish pc (cOf tc) r none = o) +
    (1-push uniform joint none) * expect
      (publicLawT pivot base aSource bSource terminal bTyped issued
        (fun d => if d = cOf tc then 1 else 0))
      (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o))))

theorem attempt_public_law32
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    push uniform (publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc W hW) =
      attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc := by
  funext o
  rw [push,mass_uniform_average]
  simp only [publicStagedAttempt32,average_prod,attemptLaw32]
  apply congrArg average
  funext tc
  rw [average_comm]
  apply congrArg average
  funext r
  have hm := sampler_mean joint balanced
    (indicator (render32 e g publish pc (cOf tc) r none = o))
    (fun p : A × B => indicator (render32 e g publish pc (cOf tc) r
      (some (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o))
  have move (j : J) : indicator (render32 e g publish pc (cOf tc) r
      ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o) =
      (joint j).elim (indicator (render32 e g publish pc (cOf tc) r none = o))
        (fun p => indicator (render32 e g publish pc (cOf tc) r
          (some (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) := by
    cases joint j <;> rfl
  change average (fun j : J => indicator (render32 e g publish pc (cOf tc) r
      ((joint j).map (fun p => obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf tc) p.1 p.2)) = o)) = _
  simp_rw [move]
  rw [hm]
  congr 1
  congr 1
  exact field_expect32 pivot base aSource bSource terminal bTyped issued aTyped degree W hW valid (cOf tc)
    (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o))

theorem attempt_off_stop32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (stop : Columns F n → C → Prop)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (cover : ClassCoverage32 stop arith W) (t : JointTape22 TC J TR)
    (safe : ¬ stop (W (cOf t.1)) (cOf t.1)) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t =
      publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc W hW t := by
  have ha : arith (W (cOf t.1)) (cOf t.1) t.2 = fun _ => none := by
    funext site
    cases h : arith (W (cOf t.1)) (cOf t.1) t.2 site with
    | none => rfl
    | some cut =>
      cases cut with
      | helperPole => exact False.elim (safe (cover.1 site _ _ h))
      | checked tag => exact False.elim (safe (cover.2 site tag _ _ h).2)
  cases he : e.prelude pc <;> cases hj : joint t.2.1 <;>
    simp [stagedAttempt32,publicStagedAttempt32,render32,he,hj,ha,afterSample32,atCut32,lateControl32] <;>
    split_ifs <;> rfl

theorem diagonal_mass32 (stop : Columns F n → C → Prop) (W : C → Columns F n) :
    mass (uniform : JointTape22 TC J TR → ℚ) (fun t => stop (W (cOf t.1)) (cOf t.1)) =
      mass (push uniform cOf) (fun c => stop (W c) c) := by
  rw [push_event,mass_uniform_average,mass_uniform_average]
  change average (fun t : JointTape22 TC J TR => indicator (stop (W (cOf t.1)) (cOf t.1))) =
    average (fun t : TC => indicator (stop (W (cOf t)) (cOf t)))
  simp only [average_prod,average_const]

theorem attempt_near_public32
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (stop : Columns F n → C → Prop)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (cover : ClassCoverage32 stop arith W) (eps : ℚ)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW))
      (attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc) eps := by
  rw [← attempt_public_law32 pivot base aSource bSource terminal bTyped issued cOf joint publish
    aTyped degree balanced e g pc W hW valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop (W (cOf t.1)) (cOf t.1))
  · exact attempt_off_stop32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc stop arith W hW cover
  · rw [diagonal_mass32 cOf stop W]
    exact bound
/-- An exhausted mask/D decoder refuses even with unavailable late sites. -/
theorem staged_exhausted32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC J TR)
    (hp : e.prelude pc = none) (hj : joint t.2.1 = none) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t = .inr none := by
  simp only [stagedAttempt32,hp,hj,Option.elim_none]

/-- At a reached weights site, later query/public failures and later arithmetic
cuts cannot replace its terminal result. Only the three prior arithmetic sites
and two prior public gates are required to have passed. -/
theorem staged_weights32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base) (t : JointTape22 TC J TR) (p : A × B)
    (hp : e.prelude pc = none) (hj : joint t.2.1 = some p)
    (hs : arith (W (cOf t.1)) (cOf t.1) t.2 .semantic = none)
    (hb : arith (W (cOf t.1)) (cOf t.1) t.2 .boundaries = none)
    (ht : arith (W (cOf t.1)) (cOf t.1) t.2 .terminal = none)
    (hx : g.extraMask9 (cOf t.1) = true) (hz : g.distinctCircles (cOf t.1) = true)
    (hw : e.weights pc = false) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t =
      .inl .weightsAllocation := by
  simp only [stagedAttempt32,hp,hj,Option.elim_none,Option.elim_some,afterSample32,atCut32,
    hs,hb,ht,hx,hz,hw,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]

end Attempt

/-- Indexed attempts retain PC across the entire call. Only refusal retries. -/
def stagedCall32 {PC X Pi : Type} (f : PC → Nat → X → Outcome31 Pi)
    (pc : PC) (fuel k : Nat) := call31 (f pc) retry31 fuel k

theorem call_public_law32 {PC X Pi : Type} [Fintype X] [Nonempty X] [Fintype Pi]
    (f : PC → Nat → X → Outcome31 Pi) (v : PC → Nat → Outcome31 Pi → ℚ)
    (law : ∀ pc k, push uniform (f pc k) = v pc k) (pc : PC) (fuel k : Nat) :
    push uniform (stagedCall32 f pc fuel k) = callLaw31 (v pc) retry31 fuel k :=
  call_public_law31 f v retry31 law pc fuel k

theorem call_mixture32 {PC X Pi : Type} [Fintype X] [Nonempty X]
    [Fintype Pi] [Fintype PC]
    (f : PC → Nat → X → Outcome31 Pi) (v : PC → Nat → Outcome31 Pi → ℚ)
    (law : ∀ pc k, push uniform (f pc k) = v pc k) (fuel k : Nat)
    (o : CallLawPivot.Publication (Outcome31 Pi) fuel) :
    push uniform (fun z : PC × (Fin fuel → X) => stagedCall32 f z.1 fuel k z.2) o =
      average (fun pc => callLaw31 (v pc) retry31 fuel k o) :=
  call_mixture31 f v retry31 law fuel k o

section Call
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
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- The original eps is charged once per attempted slice. No terminal reach
probability is added. This is conditional on the gate/source attachment, not
a claim that an arbitrary native gate has the stated public form. -/
theorem call_near_public32
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (e : Nat → Environment32 PC) (g : Nat → Gates32 C) (pc : PC)
    (stop : Columns F n → C → Prop)
    (arith : Nat → Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (cover : ∀ k, ClassCoverage32 stop (arith k) W) (eps : ℚ)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) (fuel k : Nat) :
    Near (push uniform (stagedCall32
      (fun pc j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        (e j) (g j) pc (arith j) W hW) pc fuel k))
      (callLaw31 (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        (e j) (g j) pc) retry31 fuel k) (fuel*eps) := by
  let f := fun j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
    (e j) (g j) pc (arith j) W hW
  let h := fun j => publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
    (e j) (g j) pc W hW
  have hb : mass (uniform : JointTape22 TC J TR → ℚ)
      (fun t => stop (W (cOf t.1)) (cOf t.1)) ≤ eps := by
    rw [diagonal_mass32 cOf stop W]
    exact bound
  have hc := call_coupling31 f h retry31 (fun t => stop (W (cOf t.1)) (cOf t.1))
    (fun j => attempt_off_stop32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      (e j) (g j) pc stop (arith j) W hW (cover j)) eps hb fuel k
  have laws : (fun j => push uniform (h j)) =
      (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish (e j) (g j) pc) := by
    funext j
    exact attempt_public_law32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      aTyped degree balanced (e j) (g j) pc W hW valid
  rw [laws] at hc
  exact hc

/-- Mixture over the single call-level PC, with the same fuel*eps error. The
PC coordinate may correlate every availability bit and all attempt environments. -/
theorem call_near_mixture32 [Fintype PC] [Nonempty PC]
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (e : Nat → Environment32 PC) (g : Nat → Gates32 C)
    (stop : Columns F n → C → Prop)
    (arith : Nat → Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (cover : ∀ k, ClassCoverage32 stop (arith k) W) (eps : ℚ)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (bound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) (fuel k : Nat) :
    Near (push uniform (fun z : PC × (Fin fuel → JointTape22 TC J TR) =>
      stagedCall32 (fun pc j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        (e j) (g j) pc (arith j) W hW) z.1 fuel k z.2))
      (fun o => average (fun pc => callLaw31
        (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish (e j) (g j) pc)
        retry31 fuel k o)) (fuel*eps) := by
  exact near_mixture31
    (X := Fin fuel → JointTape22 TC J TR)
    (O := CallLawPivot.Publication (Outcome31 Pi) fuel) (PC := PC)
    (fun pc t => stagedCall32 (fun pc j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      (e j) (g j) pc (arith j) W hW) pc fuel k t)
    (fun pc o => callLaw31
      (fun j => attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish (e j) (g j) pc)
      retry31 fuel k o) (fuel*eps)
    (fun pc => call_near_public32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      aTyped degree balanced e g pc stop arith W hW cover eps valid bound fuel k)

/-- Old zero-read OS witness, on every staged tape. -/
theorem staged_environment32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (arith : Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (tag : Terminal21) (he : e.prelude pc = some tag) (t : JointTape22 TC J TR) :
    stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc arith W hW t = .inl tag := by
  simp only [stagedAttempt32,he,Option.elim_some]
/-- Exact zero-read no_factor30 repair, including the killed collision atom
and the whole call terminal observable. No accepting-support premise remains. -/
theorem matched_zero_read32 {Addr C0 D0 : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C0 D0) (store : Store)
    (publication : PVSim.Causal.Publication → Pi) (N : Nat) (sigma : ↥S → State)
    (kind : (Fin N → State) → Fin N → Option WholeKind30)
    (precheck : publicPrecheck21 s = true)
    (err : getSecrets (s.data 0).coins (s.data 0).available = .error true)
    (e : Nat → Environment32 PC) (g : Nat → Gates32 C) (pc : PC)
    (arith : Nat → Columns F n → C → (J × TR) → ArithmeticSite32 → Option ArithmeticCut32)
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (he : (e 0).prelude pc = some .entropyOS) :
    SameLaw (uniform : (Fin N → State) → ℚ)
      (kill30 (AnswerCollision30 S
        (observationTree29 encode (sourceOutput31 publication) (.inl .entropyOS) N
          (honestCallGuarded21 s store)) sigma kind)
        (fun u => (fresh S (observationTree29 encode (sourceOutput31 publication)
          (.inl .entropyOS) N (honestCallGuarded21 s store)) (fun _ => none) u sigma).output))
      (uniform : (Fin K → JointTape22 TC J TR) → ℚ)
      (fun t => some (modelOutput31 (stagedCall32
        (fun pc j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
          (e j) (g j) pc (arith j) W hW) pc K 0 t))) := by
  exact matched_zero_read31 S encode s store publication N sigma kind precheck err
    (fun j => stagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      (e j) (g j) pc (arith j) W hW)
    (fun t => staged_environment32 pivot base aSource bSource terminal bTyped issued cOf joint publish
      (e 0) (g 0) pc (arith 0) W hW .entropyOS he t)


end Call

/-- Local control facts retain the distinction the nineteenth pass found. -/
theorem render_exhausted32 {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (hp : e.prelude pc = none) :
    render32 e g publish pc c r none = .inr none := by
  simp only [render32,hp,Option.elim_none]

theorem render_weights32 {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (y : Option Y)
    (hp : e.prelude pc = none) (hx : g.extraMask9 c = true) (hz : g.distinctCircles c = true)
    (hw : e.weights pc = false) :
    render32 e g publish pc c r (some y) = .inl .weightsAllocation := by
  simp [render32,lateControl32,hp,hx,hz,hw]

theorem render_evaluation32 {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (y : Option Y)
    (hp : e.prelude pc = none) (hx : g.extraMask9 c = true) (hz : g.distinctCircles c = true)
    (hw : e.weights pc = true) (he : e.evaluation pc = false) :
    render32 e g publish pc c r (some y) = .inl .evaluationAllocation := by
  simp [render32,lateControl32,hp,hx,hz,hw,he]

/-- Both source atoms in allocation_source_obstruction31 now have matching
model atoms at the SAME unavailable PC. The reached native atom remains the
same explicit support premise as in 31; it is not manufactured here. -/
theorem allocation_pair32 {C0 D0 PC C Y R Pi : Type}
    (s : CallInputs21 C0 D0) (k : Nat) (sec : Secrets)
    (ok : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (H : Hash) (late : (eval H (attemptCode21 s k [])).2.outcome = .terminal .weightsAllocation)
    (e : Environment32 PC) (g : Gates32 C) (publish : Y → R → Pi)
    (pc : PC) (c : C) (r : R) (y : Option Y)
    (hp : e.prelude pc = none) (hx : g.extraMask9 c = true) (hz : g.distinctCircles c = true)
    (hw : e.weights pc = false) :
    ((eval rejectHash31 (attemptCode21 s k [])).2.outcome = .refused .maskExhausted ∧
      render32 e g publish pc c r none = .inr none) ∧
    ((eval H (attemptCode21 s k [])).2.outcome = .terminal .weightsAllocation ∧
      render32 e g publish pc c r (some y) = .inl .weightsAllocation) :=
  ⟨⟨actual_mask_refusal31 s k sec ok,render_exhausted32 e g publish pc c r hp⟩,
    ⟨late,render_weights32 e g publish pc c r y hp hx hz hw⟩⟩

/-- Literal native source kernel: the two represented availability bits are
consulted INSIDE the original callbacks, at openingCode/afterAlpha06, rather
than at attempt entry. getSecrets and reserve remain at their native sites. -/
def environmentInputs32 {C D : Type} (s : CallInputs21 C D) (weights evaluation : Bool) : CallInputs21 C D :=
  {s with arith5 := {s.arith5 with
    weights := fun m k => if weights then s.arith5.weights m k else none
    evaluate := fun q => if evaluation then s.arith5.evaluate q else none}}

def stagedSourceAttempt32 {C D : Type} (s : CallInputs21 C D) (weights evaluation : Bool)
    (k : Nat) (store : Store) : Program Bytes State AttemptResult21 :=
  attemptCode21 (environmentInputs32 s weights evaluation) k store

theorem environment_inputs_available32 {C D : Type} (s : CallInputs21 C D) :
    environmentInputs32 s true true = s := by
  cases s
  rfl

/-- Fallback attachment at the actual program, not a replacement evaluator. -/
theorem fallback_source32 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    stagedSourceAttempt32 s true true k store = attemptCode21 s k store := by
  rw [stagedSourceAttempt32,environment_inputs_available32]

/-- Indexed availability uses the attempt index of the native retry recursion.
All receipts and actual stores are threaded exactly as callCode21 does. -/
def sourceCall32 {C D : Type} (s : CallInputs21 C D) (weights evaluation : Nat → Bool) :
    Nat → Nat → Store → Program Bytes State CallResult21
  | 0,_,store => .done ⟨store,.exhausted,[]⟩
  | n+1,k,store => bind (record (stagedSourceAttempt32 s (weights k) (evaluation k) k store)) fun r =>
      match r.2.outcome with
      | .refused _ => bind (sourceCall32 s weights evaluation n (k+1) r.2.store) fun tail =>
          .done (prependAttempt21 k r.1 r.2 tail)
      | _ => .done (terminalCall21 k r.1 r.2)

def guardedSourceCall32 {C D : Type} (s : CallInputs21 C D)
    (weights evaluation : Nat → Bool) (store : Store) : Program Bytes State CallResult21 :=
  if publicPrecheck21 s then sourceCall32 s weights evaluation 8 0 store
  else .done ⟨store,precheckFailure21 s,[]⟩

theorem source_call_available32 {C D : Type} (s : CallInputs21 C D) (fuel k : Nat) (store : Store) :
    sourceCall32 s (fun _ => true) (fun _ => true) fuel k store = callCode21 s fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [sourceCall32,callCode21,fallback_source32,ih]
      rfl

/-- Fallback equality preserves the WHOLE native call, including every receipt,
all refusals and terminals, on every Hash. It is not the independent-role law. -/
theorem guarded_fallback32 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    guardedSourceCall32 s (fun _ => true) (fun _ => true) store = honestCallGuarded21 s store := by
  simp only [guardedSourceCall32,honestCallGuarded21,honestCall21,source_call_available32]

theorem staged_source_refusal32 {C D : Type} (s : CallInputs21 C D)
    (weights evaluation : Bool) (k : Nat) (sec : Secrets)
    (ok : getSecrets (s.data k).coins (s.data k).available = .ok sec) :
    (eval rejectHash31 (stagedSourceAttempt32 s weights evaluation k [])).2.outcome = .refused .maskExhausted :=
  actual_mask_refusal31 (environmentInputs32 s weights evaluation) k sec ok

/-- The reached source weights callback reads the PC-only bit at that site.
Neither the rejected stream nor any earlier gate is bypassed to get here. -/
theorem staged_opening_unavailable32 {D : Type} (a : Arith521 D) (evaluation : Bool)
    (m : Material5) (x : AspisRR.Public) (H : Hash) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) :
    (eval H (openingCode (liftArith521 {a with
      weights := fun _ _ => none
      evaluate := fun q => if evaluation then a.evaluate q else none})
      m x 2 state attempt ctx seed)).2.cut = .weightsAllocation := by
  rw [openingCode_eval]
  simp [closedOpening6,liftArith521]

/-- These sites have NO Option/availability branch in 21. Source pin:
prover.rs:321,324,412,456. They are not secretly represented by helperPublic.
The 21 audit names them as D5 debt, so unrestricted attachment is unavailable. -/
inductive MissingAllocation32 where
  | c1Salt | c2Salt | domain | foldedSalt
  deriving DecidableEq

/-- EXPLICIT fallback: late allocation failure outside the model. All six
late allocations are available. Prefix entropy/reservation remain unrestricted.
Data-reading arithmetic cuts still require their own ClassCoverage32 entries. -/
def LateAllocationFailureOutsideModel32 {PC : Type} (e : Environment32 PC)
    (missing : MissingAllocation32 → PC → Bool) : Prop :=
  (∀ pc, e.weights pc = true ∧ e.evaluation pc = true) ∧
    ∀ site pc, missing site pc = true

def fallbackEnvironment32 {PC : Type} (coins : PC → Coins)
    (available : PC → Fin 16 → Bool) (store : PC → Store) : Environment32 PC :=
  ⟨fun pc => environment31 (coins pc) (available pc) (store pc),fun _ => true,fun _ => true⟩

theorem fallback_exclusion32 {PC : Type} (coins : PC → Coins)
    (available : PC → Fin 16 → Bool) (store : PC → Store) :
    LateAllocationFailureOutsideModel32 (fallbackEnvironment32 coins available store)
      (fun _ _ => true) := by
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩

/-- No source postprocessor can create a missing terminal tag while preserving
all existing tags. This is a type-level obstruction at ONE reached allocation;
it says nothing about the frequency/reachability of a full successful native run.
A full environment interface needs these terminal cases before factor32. -/
def liftOutcome32 {Pi : Type} : Outcome31 Pi → (Terminal21 ⊕ MissingAllocation32) ⊕ Option Pi
  | .inl tag => .inl (.inl tag)
  | .inr p => .inr p

theorem missing_terminal32 {Pi : Type} (site : MissingAllocation32) (o : Outcome31 Pi) :
    liftOutcome32 o ≠ .inl (.inr site) := by
  cases o with
  | inl tag => intro h; cases h
  | inr p => intro h; cases h

/-- Counterfactual availability at an omitted source site has no input channel
in honestCallGuarded21. For one already-reached site it must distinguish
available continuation from terminal failure; the 21 projection cannot do so.
This records the exact scope of the fallback, not a new cryptographic loss. -/
theorem omitted_site_obstruction32 {X O : Type} (source : X → O)
    (x : X) (continued terminal : O) (different : continued ≠ terminal) :
    ¬ (∀ available : Bool, source x = if available then continued else terminal) := by
  intro h
  have ht := h true
  have hf := h false
  simp only [ite_true] at ht
  simp only [Bool.false_eq_true,ite_false] at hf
  exact different (ht.symm.trans hf)

/-- A failed scanner has a public status as well as any accepted prefix.
ReceivedPublic27 alone describes successful challenge coordinates; the extra
bit is retained here rather than inferred from a padded list of positions. -/
abbrev ControlChallenges32 := ReceivedPublic27 × Bool

def sourceGates32 {C D : Type} (s : CallInputs21 C D) : Gates32 ControlChallenges32 where
  extraMask9 c := s.arith4.extraMaskOk (unpack_public27 c.1).alpha
  distinctCircles c := decide (c.1.z0 ≠ c.1.z1)
  queryAccepted c := c.2
  traceGuard c := s.traceGuard (unpack_public27 c.1)
  guard4 c := s.guard4 (unpack_public27 c.1)

/-- Exact remaining killed-law TARGET. It is deliberately a definition, not
an assumption discharged by this file and not a theorem named factor32.
The native source has the indexed kernel inside the existing allocation sites.
To instantiate it, one still needs the source role assignment, its injectivity
outside AnswerCollision30, and the actual received TC/J/TR and gate joins.
The fallback with all bits true specializes the source to honestCallGuarded21
by guarded_fallback32; it does not supply that missing role law. -/
def FactorTarget32 {Addr PC C D TC J TR Pi : Type} [Fintype Addr]
    [Fintype TC] [Fintype J] [Fintype TR]
    (S : Finset Addr) (encode : Bytes → Addr) (N : Nat)
    (inputs : PC → CallInputs21 C D) (store : Store)
    (weights evaluation : PC → Nat → Bool)
    (publication : PVSim.Causal.Publication → Pi) (sigma : ↥S → State)
    (kind : PC → (Fin N → State) → Fin N → Option WholeKind30)
    (attempt : PC → Nat → JointTape22 TC J TR → Outcome31 Pi)
    (badIdeal : PC → (Fin K → JointTape22 TC J TR) → Prop) : Prop :=
  ∀ pc,
    let tree := observationTree29 encode (sourceOutput31 publication) (.inr none) N
      (guardedSourceCall32 (inputs pc) (weights pc) (evaluation pc) store)
    SameLaw (uniform : (Fin N → State) → ℚ)
      (kill30 (AnswerCollision30 S tree sigma (kind pc))
        (fun u => (fresh S tree (fun _ => none) u sigma).output))
      (uniform : (Fin K → JointTape22 TC J TR) → ℚ)
      (fun t => if badIdeal pc t then none else
        some (modelOutput31 (stagedCall32 attempt pc K 0 t)))

/- Attachment boundary.
* No gate above requires a new error charge in the MODEL theorem. The gates
  are functions of PC, joint-sampler success or received public challenges.
* ClassCoverage32 retains helperPole, helperPublic, padding, helperLength,
  helperSum, each boundary0--9, terminal, and data-reading allocations against
  the ORIGINAL diagonal stop. None is discharged as a native source fact here.
* Full source availability needs c1Salt/c2Salt/domain/foldedSalt at their own
  pre-semantic/post-evaluation sites. 21 has no such failure branches. The
  fallback LateAllocationFailureOutsideModel32 excludes these AND failures
  of weights/evaluation; prefix entropy/reservation remain staged and arbitrary.
* Even on that fallback, FactorTarget32 still needs actual global role and
  received-coordinate attachment. cached_reader29 and its address-indexed lazy
  law do not by themselves turn those addresses into independent attempt roles.
  No factor32/cOf32/issued32/records_value_instance32 is asserted. The native
  received-coordinate record theorem native_instance27 remains reusable by
  guarded_fallback32; it is not a record theorem at independent global coins.
-/

/-- The generic numerical consumer includes every terminal atom. A concrete
source killed law and the approximation to the staged public law are still
required; this theorem is not a native factor or records-value instance. -/
theorem compose_bound32 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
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
  compose_bound31 w v hw hv f g aliasE collision badI preAny hit real observe law off
    P M Q1 Q2 N V eps baseline aliasBound collisionBound preAnyBound hitBound approx

end PTOP.ComposeStaged32P

#print axioms PTOP.ComposeStaged32P.Environment32
#print axioms PTOP.ComposeStaged32P.Gates32
#print axioms PTOP.ComposeStaged32P.lateControl32
#print axioms PTOP.ComposeStaged32P.render32
#print axioms PTOP.ComposeStaged32P.ArithmeticCut32
#print axioms PTOP.ComposeStaged32P.arithmeticOutput32
#print axioms PTOP.ComposeStaged32P.ArithmeticSite32
#print axioms PTOP.ComposeStaged32P.atCut32
#print axioms PTOP.ComposeStaged32P.afterSample32
#print axioms PTOP.ComposeStaged32P.ClassCoverage32
#print axioms PTOP.ComposeStaged32P.field_expect32
#print axioms PTOP.ComposeStaged32P.publicStagedAttempt32
#print axioms PTOP.ComposeStaged32P.stagedAttempt32
#print axioms PTOP.ComposeStaged32P.attemptLaw32
#print axioms PTOP.ComposeStaged32P.attempt_public_law32
#print axioms PTOP.ComposeStaged32P.attempt_off_stop32
#print axioms PTOP.ComposeStaged32P.diagonal_mass32
#print axioms PTOP.ComposeStaged32P.attempt_near_public32
#print axioms PTOP.ComposeStaged32P.staged_exhausted32
#print axioms PTOP.ComposeStaged32P.staged_weights32
#print axioms PTOP.ComposeStaged32P.stagedCall32
#print axioms PTOP.ComposeStaged32P.call_public_law32
#print axioms PTOP.ComposeStaged32P.call_mixture32
#print axioms PTOP.ComposeStaged32P.call_near_public32
#print axioms PTOP.ComposeStaged32P.call_near_mixture32
#print axioms PTOP.ComposeStaged32P.staged_environment32
#print axioms PTOP.ComposeStaged32P.matched_zero_read32
#print axioms PTOP.ComposeStaged32P.render_exhausted32
#print axioms PTOP.ComposeStaged32P.render_weights32
#print axioms PTOP.ComposeStaged32P.render_evaluation32
#print axioms PTOP.ComposeStaged32P.allocation_pair32
#print axioms PTOP.ComposeStaged32P.environmentInputs32
#print axioms PTOP.ComposeStaged32P.stagedSourceAttempt32
#print axioms PTOP.ComposeStaged32P.environment_inputs_available32
#print axioms PTOP.ComposeStaged32P.fallback_source32
#print axioms PTOP.ComposeStaged32P.sourceCall32
#print axioms PTOP.ComposeStaged32P.guardedSourceCall32
#print axioms PTOP.ComposeStaged32P.source_call_available32
#print axioms PTOP.ComposeStaged32P.guarded_fallback32
#print axioms PTOP.ComposeStaged32P.staged_source_refusal32
#print axioms PTOP.ComposeStaged32P.staged_opening_unavailable32
#print axioms PTOP.ComposeStaged32P.MissingAllocation32
#print axioms PTOP.ComposeStaged32P.LateAllocationFailureOutsideModel32
#print axioms PTOP.ComposeStaged32P.fallbackEnvironment32
#print axioms PTOP.ComposeStaged32P.fallback_exclusion32
#print axioms PTOP.ComposeStaged32P.liftOutcome32
#print axioms PTOP.ComposeStaged32P.missing_terminal32
#print axioms PTOP.ComposeStaged32P.omitted_site_obstruction32
#print axioms PTOP.ComposeStaged32P.ControlChallenges32
#print axioms PTOP.ComposeStaged32P.sourceGates32
#print axioms PTOP.ComposeStaged32P.FactorTarget32
#print axioms PTOP.ComposeStaged32P.compose_bound32
