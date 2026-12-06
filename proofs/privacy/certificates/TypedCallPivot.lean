import CallLawPivot
import SpecBoundPivot
import TypedAssemblyPivot

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.TypedCallPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.CallLawPivot PTOP.T1AssemblyPivot
open PTOP.TypedAssemblyPivot PTOP.TypedSpecPivot PTOP.SpecBoundPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section Specification
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

variable (cOf : TC → C) (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)
local notation "r" => (fun o : O => o = failed ∨ o = refused)
local notation "w" => attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
local notation "baseline" => attemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
local notation "stopped" => stoppedAttemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
variable
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})

include aTyped degree aBalanced bBalanced

/-- The geometric public call law pivot specializes directly to the public attempt law. -/
theorem call_public_baseline (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    push uniform (call (baseline T hT) r fuel) = callLaw w r fuel := by
  rw [call_product, attempt_public_lawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced T hT valid]

/-- The union of K private-stop cells costs at most K times the original
challenge mass. Refused attempts have no publication component. -/
theorem call_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ eps)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    Near (push uniform (call (stopped stop T hT) r fuel)) (callLaw w r fuel) (fuel * eps) := by
  rw [← attempt_public_lawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced T hT valid]
  apply call_coupling _ _ r (fun t => stop T (cOf t.1))
  · intro t ht; simp [stoppedAttemptT, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop T (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop T (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average, ← push_event]
    exact stopBound T hT valid

/-- Zero private-stop mass gives the exact call law, including exhaustion. -/
theorem call_public_law (stop : Columns F n → C → Prop)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ 0)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    push uniform (call (stopped stop T hT) r fuel) = callLaw w r fuel := by
  have h := call_near_public pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut
    failed refused aTyped degree aBalanced bBalanced stop 0 stopBound T hT valid fuel
  funext z
  have hz := h (fun x => x = z)
  rw [mass_atom, mass_atom] at hz
  have hz0 : |push uniform (call (stopped stop T hT) r fuel) z - callLaw w r fuel z| ≤ 0 := by
    simpa only [mul_zero] using hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz0)
theorem specification_callLaw_probability (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    (∀ z, 0 ≤ callLaw w r fuel z) ∧ (∑ z, callLaw w r fuel z = 1) := by
  have hp := attemptLawT_probability pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced T hT valid
  exact callLaw_probability w r hp.1 hp.2 fuel
end Specification

theorem call_T1Approx
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  intro T ht sigma e
  have h := call_near_public pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
    (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
    aTyped (degree sigma) (aBalanced sigma) (bBalanced sigma) (stop sigma) eps (stopBound sigma)
    T (validTyped T ht) (validSpec T ht sigma) K e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : Fin K → AttemptTape TC TA TB TR =>
        e (call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
            (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : Fin K → AttemptTape TC TA TB TR => if e
        (call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K t) then 1 else 0)
  rw [transport]
  exact h

theorem call_privacy_chain
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family T) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family T) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family T) det (d z.1) z.2) + K * eps := by
  dsimp only
  apply privacy_chain_approx S family valid _ mark det (K * eps) _ b1 ow how total
  exact call_T1Approx S pivot base aSource bSource terminal bTyped aTyped issued cOf aOf bOf publishOut failed refused
    stop family valid validTyped split factor degree aBalanced bBalanced validSpec eps stopBound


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
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps)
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
      (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  dsimp only
  intro T ht d
  have chain := call_privacy_chain S pivot base aSource bSource terminal bTyped aTyped issued cOf aOf bOf
    publishOut failed refused stop family valid validTyped split factor degree aBalanced bBalanced
    validSpec eps stopBound mark det b1 ow how total T ht d
  have ab := alias_bound S (family T) (slot T) earlier later ordered
    (alias_coverage T ht) charge (pair_discharge T ht) (ar T) (ac T) (aw T)
    (alias_nonneg T) (alias_total T) (alias_product T ht) (ae T) (aj T)
    (alias_injective T) (alias_addresses T ht) M positive alias_size
  have pb := pre_any_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T) (site T)
    (read_coverage T ht) (rest T) (carrier T) (wr T) (carrier_nonneg T)
    (carrier_total T) (carrier_product T ht) (oracle T) (oracle_rest T ht)
    (enc T) (carrier_injective T) (carrier_address T ht) M positive carrier_size
  have hidden_cover : ∀ x a, Hidden S det (freshRun S (family T) x).output
      (freshRun S (family T) x).cache a → ∃ i, site T i x = a := by
    intro x a ha
    apply read_coverage T ht x a
    have hh := fresh_cache_read S (family T x.2.1) (fun _ => none) x.2.2
      (sharedContext S x.1) a ha.1 ha.2.1
    exact hh.resolve_left (by simp)
  have hb := fresh_tape_hit_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T)
    mark det (b1 T ht) (site T) hidden_cover
    (fun i => rest T i.2) (fun i => carrier T i.2) (fun i => wr T i.2)
    (fun i => carrier_nonneg T i.2) (fun i => carrier_total T i.2)
    (fun i => carrier_product T ht i.2) (fun i => enc T i.2)
    (fun i => carrier_injective T i.2) (fun i x _ => carrier_address T ht i.2 x)
    (fun i => ell T i.2) (fun i => publicView T i.2)
    (fun i => leakage_factor T ht i.2) M V positive carrier_size leakage_size
  have mix {e : OC → Space Addr Ans PC N → Prop} {b : ℚ}
      (h : ∀ o, mass weight (e o) ≤ b) :
      mass (productWeight ow weight) (fun z => e z.1 z.2) ≤ b := by
    rw [mass_product]
    calc
      _ ≤ ∑ o, ow o * b := Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (how o))
      _ = b := by rw [← Finset.sum_mul, total, one_mul]
  have aa := mix (e := fun _ => Alias S (family T)) (fun _ => ab)
  have pp := mix (e := fun o => PreAny S (family T) (d o)) (fun o => pb (d o))
  have hh := mix (e := fun o => Hit S (family T) det (d o)) (fun o => hb (d o))
  exact chain.trans (by linarith)


namespace Raw
section Attempt
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)
  (cOf : TC → C)

variable (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : TC × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)
local notation "lifted" => (fun tc => issued (cOf tc))
local notation "rawAttempt" => attemptT pivot base aSource bSource terminal bTyped lifted id aOf bOf publishOut failed refused
local notation "rawLaw" => attemptLawT pivot base aSource bSource terminal bTyped lifted id aOf bOf publishOut failed refused
local notation "rawStopped" => stoppedAttemptT pivot base aSource bSource terminal bTyped lifted id aOf bOf publishOut failed refused
local notation "retry" => (fun o : O => o = failed ∨ o = refused)

/-- Explicit raw public law: uniform tc, conditional uniform field support pivot at
cOf tc, then independent uniform TR. publishOut can retain tc verbatim. -/
theorem raw_public_law (o : O) : rawLaw o =
    (1 - successMass aOf bOf) * (if failed = o then 1 else 0) +
    successMass aOf bOf * expect
      (publicLawT pivot base aSource bSource terminal bTyped lifted (uniform : TC → ℚ))
      (fun x => average (fun r : TR =>
        if x.elim refused (fun y => publishOut y r) = o then 1 else 0)) := by
  have hi : push (uniform : TC → ℚ) id = uniform := by
    funext tc
    exact mass_atom uniform tc
  unfold attemptLawT
  rw [hi]

variable (aTyped : ∀ a, aSource a ∈ typedColumns base)
  (degree : ∀ tc, terminalDegree terminal (issued (cOf tc)))
  (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
  (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
include aTyped degree aBalanced bBalanced

theorem attempt_public_law (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : specValid pivot aSource bSource terminal lifted T) :
    push uniform (rawAttempt T hT) = rawLaw := by
  exact PTOP.TypedAssemblyPivot.attempt_public_lawT pivot base aSource bSource terminal bTyped lifted id
    aOf bOf publishOut failed refused aTyped degree aBalanced bBalanced T hT valid

theorem attempt_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ eps)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal lifted T) :
    Near (push uniform (rawStopped (fun T tc => stop T (cOf tc)) T hT)) rawLaw eps := by
  apply PTOP.TypedAssemblyPivot.attempt_near_publicT pivot base aSource bSource terminal bTyped lifted id
    aOf bOf publishOut failed refused aTyped degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) eps _ T hT valid
  intro T hT ht
  simpa only [push_event, id_eq] using stopBound T hT ht

theorem call_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ eps)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal lifted T) (fuel : ℕ) :
    Near (push uniform (call (rawStopped (fun T tc => stop T (cOf tc)) T hT) retry fuel))
      (callLaw rawLaw retry fuel) (fuel * eps) := by
  apply PTOP.TypedCallPivot.call_near_public pivot base aSource bSource terminal bTyped lifted id
    aOf bOf publishOut failed refused aTyped degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) eps _ T hT valid fuel
  intro T hT ht
  simpa only [push_event, id_eq] using stopBound T hT ht

theorem call_public_law (stop : Columns F n → C → Prop)
    (stopBound : ∀ T, T ∈ typedColumns base → specValid pivot aSource bSource terminal lifted T →
      mass (uniform : TC → ℚ) (fun tc => stop T (cOf tc)) ≤ 0)
    (T : Columns F n) (hT : T ∈ typedColumns base) (valid : specValid pivot aSource bSource terminal lifted T) (fuel : ℕ) :
    push uniform (call (rawStopped (fun T tc => stop T (cOf tc)) T hT) retry fuel) =
      callLaw rawLaw retry fuel := by
  apply PTOP.TypedCallPivot.call_public_law pivot base aSource bSource terminal bTyped lifted id
    aOf bOf publishOut failed refused aTyped degree aBalanced bBalanced
    (fun T tc => stop T (cOf tc)) _ T hT valid fuel
  intro T hT ht
  simpa only [push_event, id_eq] using stopBound T hT ht
end Attempt

theorem call_T1Approx
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
      mass (uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (attemptLawT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  exact PTOP.TypedCallPivot.call_T1Approx S pivot base aSource bSource terminal bTyped aTyped
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid validTyped split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T hT ht => by simpa only [push_event, id_eq] using stopBound sigma T hT ht)

theorem call_privacy_chain
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
      mass (uniform : TC → ℚ) (fun tc => stop sigma T (cOf sigma tc)) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family T) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family T) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family T) det (d z.1) z.2) + K * eps := by
  exact PTOP.TypedCallPivot.call_privacy_chain S pivot base aSource bSource terminal bTyped aTyped
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid validTyped split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T hT ht => by simpa only [push_event, id_eq] using stopBound sigma T hT ht) mark det b1 ow how total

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
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (validTyped : ∀ T, valid T → T ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttemptT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) T (validTyped T ht)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, T ∈ typedColumns base → specValid pivot aSource bSource terminal (fun tc => issued sigma (cOf sigma tc)) T →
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
      (attemptLawT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  exact PTOP.TypedCallPivot.spec_shape_bound S pivot base aSource bSource terminal bTyped aTyped
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid validTyped split factor degree aBalanced bBalanced validSpec eps
    (fun sigma T hT ht => by simpa only [push_event, id_eq] using stopBound sigma T hT ht) mark det b1 ow how total
    site read_coverage rest carrier wr carrier_nonneg carrier_total carrier_product
    oracle oracle_rest enc carrier_injective carrier_address ell publicView leakage_factor
    M V positive carrier_size leakage_size slot earlier later ordered alias_coverage
    charge pair_discharge ar ac aw alias_nonneg alias_total alias_product ae aj
    alias_injective alias_addresses alias_size


end Raw

#print axioms call_public_baseline
#print axioms call_near_public
#print axioms call_public_law
#print axioms specification_callLaw_probability
#print axioms call_T1Approx
#print axioms call_privacy_chain
#print axioms spec_shape_bound
#print axioms Raw.raw_public_law
#print axioms Raw.attempt_public_law
#print axioms Raw.attempt_near_public
#print axioms Raw.call_near_public
#print axioms Raw.call_public_law
#print axioms Raw.call_T1Approx
#print axioms Raw.call_privacy_chain
#print axioms Raw.spec_shape_bound
end PTOP.TypedCallPivot
