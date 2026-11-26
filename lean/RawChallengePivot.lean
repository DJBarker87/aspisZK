import SpecBoundPivot

/-! Finite conditional mathematics for one bounded prover call.
No concrete program instance or source attachment is asserted. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.RawChallengePivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.CallLawPivot PTOP.T1AssemblyPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

/-! Authored finite mathematics for one proof. Reindex the challenge by its
raw answer block; no injectivity or surjectivity of cOf is required. All seven
transport results below are corollaries, with no repeated coupling proof.
Passing, validity and degree are evaluated only at issued (cOf tc).
Failure/refusal markers and the retry rule are unchanged. -/

section Attempt
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq)
  (cOf : TC → C)

variable (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : TC × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)
local notation "lifted" => (fun tc => issued (cOf tc))
local notation "rawAttempt" => attempt pivot aSource bSource terminal lifted id aOf bOf publishOut failed refused
local notation "rawLaw" => attemptLaw pivot aSource bSource terminal lifted id aOf bOf publishOut failed refused
local notation "rawStopped" => stoppedAttempt pivot aSource bSource terminal lifted id aOf bOf publishOut failed refused
local notation "retry" => (fun o : O => o = failed ∨ o = refused)

/-- Explicit raw public law: uniform tc, conditional uniform field support pivot at
cOf tc, then independent uniform TR. publishOut can retain tc verbatim. -/
theorem raw_public_law (o : O) : rawLaw o =
    (1 - successMass aOf bOf) * (if failed = o then 1 else 0) +
    successMass aOf bOf * expect
      (publicLaw pivot aSource bSource terminal lifted (uniform : TC → ℚ))
      (fun x => average (fun r : TR =>
        if x.elim refused (fun y => publishOut y r) = o then 1 else 0)) := by
  have hi : push (uniform : TC → ℚ) id = uniform := by
    funext tc
    exact mass_atom uniform tc
  unfold attemptLaw
  rw [hi]

variable (degree : ∀ tc, terminalDegree terminal (issued (cOf tc)))
  (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
  (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
include degree aBalanced bBalanced

theorem attempt_public_law (T : Columns F n)
    (valid : specValid pivot aSource bSource terminal lifted T) :
    push uniform (rawAttempt T) = rawLaw := by
  exact PTOP.T1AssemblyPivot.attempt_public_law pivot aSource bSource terminal lifted id
    aOf bOf publishOut failed refused degree aBalanced bBalanced T valid

theorem attempt_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ eps)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal lifted T) :
    Near (push uniform (rawStopped (fun T tc => stop T (cOf tc)) T)) rawLaw eps := by
  apply PTOP.T1AssemblyPivot.attempt_near_public pivot aSource bSource terminal lifted id
    aOf bOf publishOut failed refused degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) eps _ T valid
  intro T ht
  simpa only [push_event, id_eq] using stopBound T ht

theorem call_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ eps)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal lifted T) (fuel : ℕ) :
    Near (push uniform (call (rawStopped (fun T tc => stop T (cOf tc)) T) retry fuel))
      (callLaw rawLaw retry fuel) (fuel * eps) := by
  apply PTOP.CallLawPivot.call_near_public pivot aSource bSource terminal lifted id
    aOf bOf publishOut failed refused degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) eps _ T valid fuel
  intro T ht
  simpa only [push_event, id_eq] using stopBound T ht

theorem call_public_law (stop : Columns F n → C → Prop)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ 0)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal lifted T) (fuel : ℕ) :
    push uniform (call (rawStopped (fun T tc => stop T (cOf tc)) T) retry fuel) =
      callLaw rawLaw retry fuel := by
  apply PTOP.CallLawPivot.call_public_law pivot aSource bSource terminal lifted id
    aOf bOf publishOut failed refused degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) _ T valid fuel
  intro T ht
  simpa only [push_event, id_eq] using stopBound T ht
end Attempt

theorem call_T1Approx
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
      mass (uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (attemptLaw pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  exact PTOP.CallLawPivot.call_T1Approx S pivot aSource bSource terminal
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T ht => by simpa only [push_event, id_eq] using stopBound sigma T ht)

theorem call_privacy_chain
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
      mass (uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (attemptLaw pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family T) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family T) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family T) det (d z.1) z.2) + K * eps := by
  exact PTOP.CallLawPivot.call_privacy_chain S pivot aSource bSource terminal
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T ht => by simpa only [push_event, id_eq] using stopBound sigma T ht) mark det b1 ow how total

theorem spec_shape_bound
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
      mass (uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1)
    (site : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a)
    (rest : ∀ T, Fin N → Space Addr Ans PC N → Rest)
    (carrier : ∀ T, Fin N → Space Addr Ans PC N → Car)
    (wr : ∀ T, Fin N → Rest → ℚ)
    (carrier_nonneg : ∀ T i r, 0 ≤ wr T i r)
    (carrier_total : ∀ T i, ∑ r, wr T i r = 1)
    (carrier_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (rest T i x, carrier T i x))
        (fun z : Rest × Car => wr T i z.1 / Fintype.card Car) id)
    (oracle : ∀ T, Fin N → Rest → Addr → Ans)
    (oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x))
    (enc : ∀ T, Fin N → Rest → Car → Addr)
    (carrier_injective : ∀ T i r, Function.Injective (enc T i r))
    (carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x))
    (ell : ∀ T, Fin N → Rest → Car → Leak)
    (publicView : ∀ T, Fin N → Rest → Leak → Publication Pi K × (Addr → Ans))
    (leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x)))
    (M V : ℕ) (positive : 0 < M) (carrier_size : M ≤ Fintype.card Car)
    (leakage_size : Fintype.card Leak ≤ V)
    (slot : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (earlier later : Fin L → Fin N) (ordered : ∀ l, earlier l < later l)
    (alias_coverage : ∀ T, valid T → ∀ x, Alias S (family T) x →
      ∃ l, slot T (earlier l) x = slot T (later l) x)
    (charge : Fin P → Fin L)
    (pair_discharge : ∀ T, valid T → ∀ l,
      (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l)
    (ar : ∀ T, Fin P → Space Addr Ans PC N → ARest)
    (ac : ∀ T, Fin P → Space Addr Ans PC N → ACar)
    (aw : ∀ T, Fin P → ARest → ℚ)
    (alias_nonneg : ∀ T i r, 0 ≤ aw T i r)
    (alias_total : ∀ T i, ∑ r, aw T i r = 1)
    (alias_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (ar T i x, ac T i x))
        (fun z : ARest × ACar => aw T i z.1 / Fintype.card ACar) id)
    (ae : ∀ T, Fin P → ARest → ACar → Addr)
    (aj : ∀ T, Fin P → ARest → Addr)
    (alias_injective : ∀ T i r, Function.Injective (ae T i r))
    (alias_addresses : ∀ T, valid T → ∀ i x,
      slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
      slot T (earlier (charge i)) x = aj T i (ar T i x))
    (alias_size : M ≤ Fintype.card ACar) :
    let pub := fun sigma => callLaw
      (attemptLaw pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  exact PTOP.SpecBoundPivot.spec_shape_bound S pivot aSource bSource terminal
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T ht => by simpa only [push_event, id_eq] using stopBound sigma T ht) mark det b1 ow how total
    site read_coverage rest carrier wr carrier_nonneg carrier_total carrier_product
    oracle oracle_rest enc carrier_injective carrier_address ell publicView leakage_factor
    M V positive carrier_size leakage_size slot earlier later ordered alias_coverage
    charge pair_discharge ar ac aw alias_nonneg alias_total alias_product ae aj
    alias_injective alias_addresses alias_size

/-- Unordered slot-pair capacity and worst allocation, with N explicit. -/
def numericBudget (N q : ℕ) : ℚ :=
  (((N * (N - 1) / 2 : ℕ) : ℚ) + (q : ℚ) * N * 9) / ((2 : ℚ)^256 - 1) +
    8 * (1088 * PTOP.SpecBoundPivot.aQ)

theorem spec_shape_numeric (N P V M K Q1 Q2 q : ℕ) (eps : ℚ)
    (pair_capacity : P ≤ N * (N - 1) / 2)
    (leakage : V = 9) (carrier_size : M = 2^256 - 1)
    (attempts : K = 8) (stop_mass : eps = 1088 * PTOP.SpecBoundPivot.aQ)
    (queries : Q1 + Q2 ≤ q) :
    (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps ≤
      numericBudget N q := by
  have hp : (P : ℚ) ≤ (N * (N - 1) / 2 : ℕ) := by exact_mod_cast pair_capacity
  have hq := PTOP.SpecBoundPivot.query_allocation Q1 Q2 q queries
  have hn : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℚ) < (2 : ℚ)^256 - 1 := by norm_num
  have hc : ((2^256 - 1 : ℕ) : ℚ) = (2 : ℚ)^256 - 1 := by norm_num
  rw [leakage, carrier_size, attempts, stop_mass, hc]
  unfold numericBudget
  have hh := mul_le_mul_of_nonneg_right hq hn
  have hnum : (P : ℚ) + Q1 * N + Q2 * N * 9 ≤
      ((N * (N - 1) / 2 : ℕ) : ℚ) + (q : ℚ) * N * 9 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum hd.le
  linarith

theorem capacity_numeric :
    28427056 = 8 * 3553382 ∧
    numericBudget 28427056 (2^127) < 1 / (2 : ℚ)^100 ∧
    (4770644605169422 : ℚ) / 10^16 < numericBudget 28427056 (2^127) * 2^100 ∧
    numericBudget 28427056 (2^127) * 2^100 < (4770644605169424 : ℚ) / 10^16 := by
  norm_num [numericBudget, PTOP.SpecBoundPivot.aQ]

theorem numericBudget_mono (N : ℕ) {q r : ℕ} (h : q ≤ r) :
    numericBudget N q ≤ numericBudget N r := by
  have hr : (q : ℚ) ≤ r := by exact_mod_cast h
  have hd : (0 : ℚ) < (2 : ℚ)^256 - 1 := by norm_num
  unfold numericBudget
  apply add_le_add _ (le_refl _)
  apply div_le_div_of_nonneg_right _ hd.le
  have hh := mul_le_mul_of_nonneg_right hr (show (0 : ℚ) ≤ N * 9 by positivity)
  nlinarith

theorem largest_power :
    numericBudget 28427056 (2^128) < 1 / (2 : ℚ)^100 ∧
    ∀ k : ℕ, 128 < k → ¬ numericBudget 28427056 (2^k) < 1 / (2 : ℚ)^100 := by
  refine ⟨by norm_num [numericBudget, PTOP.SpecBoundPivot.aQ], ?_⟩
  intro k hk hbad
  have hm := numericBudget_mono 28427056 (Nat.pow_le_pow_right (by omega : 0 < 2)
    (by omega : 129 ≤ k))
  have hf : 1 / (2 : ℚ)^100 ≤ numericBudget 28427056 (2^129) := by
    norm_num [numericBudget, PTOP.SpecBoundPivot.aQ]
  linarith

#print axioms raw_public_law
#print axioms attempt_public_law
#print axioms attempt_near_public
#print axioms call_public_law
#print axioms call_near_public
#print axioms call_T1Approx
#print axioms call_privacy_chain
#print axioms spec_shape_bound
#print axioms spec_shape_numeric
#print axioms capacity_numeric
#print axioms numericBudget_mono
#print axioms largest_power
end PTOP.RawChallengePivot
