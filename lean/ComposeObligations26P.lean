import ComposeArithmetic25P
/- Pass 36 pivot port of lean/ComposeObligations26.lean (sha256 39d6afbc2b27b9f1): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The consumer for the repaired one-transaction 21 program and ONE joint
received source tape. This is a conditional composition theorem, not a concrete
instance or a release result. Every field of the 20 statement block is retained
with the repaired call/receipt types; the shape-law premises are collected too.
Pair balance replaces the two marginal balance premises. The call chain uses
only the joint attempt law and the generic call coupling. Terminal handling,
tape factorization, carriers and source attachment remain explicit obligations.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeObligations26P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open SpecBoundPivot TypedAssemblyPivot TypedCallPivot CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P ComposeArithmetic25P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.concreteInstances false

abbrev AttemptTape26 (TC J TR : Type) := TC × J × TR

section Call
variable {F E A B Ch C TC J TR O : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O) (failed refused : O)
  (aTyped : ∀ a, aSource a ∈ typedColumns base)
  (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
  (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
include aTyped degree balanced
local notation "r" => (fun o : O => o = failed ∨ o = refused)

/-- Joint-tape version of call_near_public20, using its generic call coupling.
The proof needs the product of TC, J and TR, never separate source tapes. -/
theorem call_near_public26 (stop : Columns F n → C → Prop) (eps : ℚ)
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (fuel : ℕ)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop W hW) r fuel)) (callLaw (jointAttemptLaw22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused) r fuel) (fuel * eps) := by
  rw [← attempt_public_law22 pivot base aSource bSource terminal bTyped issued cOf joint
    publishOut failed refused aTyped degree balanced W hW valid]
  apply call_coupling _ _ r (fun t => stop (W (cOf t.1)) (cOf t.1))
  · intro t ht; simp [stoppedAttempt22, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape26 TC J TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop (W (cOf t)) (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average]
    simpa only [push_event] using stopBound

omit aTyped degree balanced in
/-- Witness equality also transports the dependent typing proof. -/
theorem stopped_witness_congr26 (stop : Columns F n → C → Prop)
    (W W' : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (hW' : ∀ c, W' c ∈ typedColumns base) (same : W = W') :
    stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
      publishOut failed refused stop W hW =
    stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
      publishOut failed refused stop W' hW' := by
  subst W'
  rfl

end Call

theorem call_T1Approx26
    {F E A B Ch C TC J TR Addr Ans PC Pi : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (joint : (↥S → Ans) → J → Option (A × B))
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape26 TC J TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (balanced : ∀ sigma p q, Nat.card {t // joint sigma t = some p} =
      Nat.card {t // joint sigma t = some q})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (jointAttemptLaw22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (joint sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  intro T ht sigma e
  have h := call_near_public26 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
    (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
    aTyped (degree sigma) (balanced sigma) (stop sigma) eps
    (W T sigma) (wTyped T ht sigma) (validSpec T ht sigma) K (stopBound T ht sigma) e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : Fin K → AttemptTape26 TC J TR =>
        e (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
            (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : Fin K → AttemptTape26 TC J TR => if e
        (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K t) then 1 else 0)
  rw [transport]
  exact h

theorem call_privacy_chain26
    {F E A B Ch C TC J TR Addr Ans PC Pi : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (joint : (↥S → Ans) → J → Option (A × B))
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape26 TC J TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (balanced : ∀ sigma p q, Nat.card {t // joint sigma t = some p} =
      Nat.card {t // joint sigma t = some q})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps)
    {R OC : Type} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (jointAttemptLaw22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (joint sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family T) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family T) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family T) det (d z.1) z.2) + K * eps := by
  dsimp only
  apply privacy_chain_approx S family valid _ mark det (K * eps) _ b1 ow how total
  exact call_T1Approx26 pivot S base aSource bSource terminal bTyped aTyped issued cOf joint publishOut failed refused
    stop family valid W wTyped split factor degree balanced validSpec eps stopBound


theorem spec_shape_bound26
    {F E A B Ch C TC J TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (joint : (↥S → Ans) → J → Option (A × B))
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape26 TC J TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (balanced : ∀ sigma p q, Nat.card {t // joint sigma t = some p} =
      Nat.card {t // joint sigma t = some q})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps)
    {R OC : Type} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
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
      (jointAttemptLaw22 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (joint sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  dsimp only
  intro T ht d
  have chain := call_privacy_chain26 pivot S base aSource bSource terminal bTyped aTyped issued cOf joint
    publishOut failed refused stop family valid W wTyped split factor degree balanced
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


theorem raw_shape_bound26
    {F E A B Ch C TC J TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (joint : (↥S → Ans) → J → Option (A × B))
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape26 TC J TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt22 pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
          (joint sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) (fun tc => W T sigma (cOf sigma tc))
          (fun tc => wTyped T ht sigma (cOf sigma tc))) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma (cOf sigma i)) bTyped →
      terminalDegree terminal (issued sigma (cOf sigma i)))
    (balanced : ∀ sigma p q, Nat.card {t // joint sigma t = some p} =
      Nat.card {t // joint sigma t = some q})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped
      (fun tc => issued sigma (cOf sigma tc)) (fun tc => W T sigma (cOf sigma tc)))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (uniform : TC → ℚ) (fun tc => stop sigma (W T sigma (cOf sigma tc)) (cOf sigma tc)) ≤ eps)
    {R OC : Type} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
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
      (jointAttemptLaw22 pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id (joint sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  exact spec_shape_bound26 pivot S base aSource bSource terminal bTyped aTyped
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) joint
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid (fun T sigma tc => W T sigma (cOf sigma tc))
    (fun T ht sigma tc => wTyped T ht sigma (cOf sigma tc)) split factor degree balanced validSpec eps
    (fun T ht sigma => by simpa only [push_event, id_eq] using stopBound T ht sigma) mark det b1 ow how total
    site read_coverage rest carrier wr carrier_nonneg carrier_total carrier_product
    oracle oracle_rest enc carrier_injective carrier_address ell publicView leakage_factor
    M V positive carrier_size leakage_size slot earlier later ordered alias_coverage
    charge pair_discharge ar ac aw alias_nonneg alias_total alias_product ae aj
    alias_injective alias_addresses alias_size
attribute [local irreducible] PTOP.PrivacyGame.Chain.weight PTOP.PrivacyGame.SameLaw

structure ComposeObligations26P
    {F E A B Ch C TC J TR PC Pi Early Late C0 D0 Rest Car Leak ARest ACar OC : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype PC] [Nonempty PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] [Fintype OC]
    {L P n m nq N : ℕ} (pivot : Fin n → Bool)
    (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
    (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : (↥S → State) → C → Public F E Ch n m nq)
    (cOf : (↥S → State) → TC → C)
    (joint : (↥S → State) → J → Option (A × B))
    (publishOut : (↥S → State) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → State) → Pi)
    (stop : (↥S → State) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree (↥D) State (PTOP.CallLawPivot.Publication Pi K) N)
    (inputs : Columns F n → PC → PVSim.Causal.CallInputs21 C0 D0)
    (store : PVSim.Prelude.Store) where
  /-- The observation and tree are attached to the 21 call, including its
  exact stopped outcomes. Observation coverage remains a separate obligation. -/
  observe : PVSim.Causal.CallResult21 → PTOP.CallLawPivot.Publication Pi K
  family_attachment : ∀ T pc, family T pc =
    ComposeP.toTree (ComposeP.recode D anchor) (fun _ => .renew) observe
      (observe (PVSim.Causal.CallResult21.mk store .exhausted [])) N
      (PVSim.Causal.honestCallGuarded21 (inputs T pc) store)
  capacity : PVSim.Causal.N_call ≤ N
  valid : Columns F n → Prop
  order : ChallengeOrder20 TC Early Late
  earlyOf : C → Early
  /-- Early raw answers may retain rejection bytes; the helper reads only
  their decoded lambda/chi, never later challenges or source masks. -/
  decodeEarly : Early → PVSim.Causal.Q4 × PVSim.Causal.Q4
  early_correct : ∀ sigma tc, earlyOf (cOf sigma tc) = (order.split tc).1
  extension : ∀ T0 : Columns F n, (↥S → State) → Extension20 T0 Early
  helperOnly : ∀ T0 sigma e e', decodeEarly e = decodeEarly e' →
    (extension T0 sigma).extend e = (extension T0 sigma).extend e'
  typed : ∀ T0, valid T0 → ∀ sigma e, (extension T0 sigma).extend e ∈ typedColumns base
  /-- Only passing publics need the all-mask boundary. -/
  validSpec : ∀ T0, valid T0 → ∀ sigma tc,
    specPassT pivot base aSource bSource (issued sigma (cOf sigma tc)) bTyped →
    boundaryValid pivot aSource bSource terminal (issued sigma (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma) tc)
  eps : ℚ
  stopBound : ∀ T0, valid T0 → ∀ sigma,
    mass (uniform : TC → ℚ) (fun tc => stop sigma
      (liftExtension20 order (extension T0 sigma) tc) (cOf sigma tc)) ≤ eps
  split : ∀ sigma : ↥S → State,
    _root_.Equiv (Tape State PC N) (Fin K → AttemptTape26 TC J TR)
  factor : ∀ T0 (ht : valid T0) sigma z,
    (fresh S (family T0 z.1) (fun _ => none) z.2 sigma).output =
    call (stoppedAttempt22 pivot base aSource bSource terminal bTyped
      (fun tc => issued sigma (cOf sigma tc)) id (joint sigma)
      (publishOut sigma) (failed sigma) (refused sigma)
      (fun T tc => stop sigma T (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma))
      (fun tc => typed T0 ht sigma (order.split tc).1))
      (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)
  challengeOf : PVSim.Causal.PublicChallenges7 → C
  early_attachment : ∀ c, decodeEarly (earlyOf (challengeOf c)) = (c.lambda,c.chi)
  pass_instance : ∀ T0 pc sigma c,
    (inputs T0 pc).publicCheck c =
      decide (specPassT pivot base aSource bSource (issued sigma (challengeOf c)) bTyped)
  decodeRecords : PVSim.Causal.Publication → URecord F nq × V F E n m nq
  records_value : ∀ T0 (ht : valid T0) sigma (z : Tape State PC N)
      (i : Fin K) (r : PVSim.Causal.AttemptReceipt21) (p : PVSim.Causal.Publication),
    (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult21.mk store .exhausted []) N
      (PVSim.Causal.honestCallGuarded21 (inputs T0 z.1) store)
      (fun _ => none) z.2 sigma).aliased = false →
    r ∈ (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult21.mk store .exhausted []) N
      (PVSim.Causal.honestCallGuarded21 (inputs T0 z.1) store)
      (fun _ => none) z.2 sigma).output.attempts →
    r.index = i.val → r.result.outcome = .published p →
    ∃ a b, joint sigma ((split sigma z i).2.1) = some (a,b) ∧
      let tc := (split sigma z i).1
      let y := valueT pivot base aSource bSource terminal (issued sigma (cOf sigma tc)) bTyped
        (liftExtension20 order (extension T0 sigma) tc)
        (typed T0 ht sigma (order.split tc).1) (a,b)
      decodeRecords p = (y.1.val,y.2)
  /-- Pair fibres, not separate marginal tapes. -/
  balanced : ∀ sigma p q, Nat.card {t // joint sigma t = some p} =
    Nat.card {t // joint sigma t = some q}
  aTyped : ∀ a, aSource a ∈ typedColumns base
  degree : ∀ sigma tc, specPassT pivot base aSource bSource (issued sigma (cOf sigma tc)) bTyped →
    terminalDegree terminal (issued sigma (cOf sigma tc))
  mark : Publication Pi K → (↥D) → Prop
  det : Publication Pi K → (↥D) → Option State
  b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det
  ow : OC → ℚ
  how : ∀ o, 0 ≤ ow o
  total : ∑ o, ow o = 1
  site : ∀ T, Fin N → Space (↥D) State PC N → (↥D)
  read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a
  rest : ∀ T, Fin N → Space (↥D) State PC N → Rest
  carrier : ∀ T, Fin N → Space (↥D) State PC N → Car
  wr : ∀ T, Fin N → Rest → ℚ
  carrier_nonneg : ∀ T i r, 0 ≤ wr T i r
  carrier_total : ∀ T i, ∑ r, wr T i r = 1
  carrier_product : ComposeP.ProductSplit valid rest carrier wr
  oracle : ∀ T, Fin N → Rest → (↥D) → State
  oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x)
  enc : ∀ T, Fin N → Rest → Car → (↥D)
  carrier_injective : ∀ T i r, Function.Injective (enc T i r)
  carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x)
  ell : ∀ T, Fin N → Rest → Car → Leak
  publicView : ∀ T, Fin N → Rest → Leak → Publication Pi K × ((↥D) → State)
  leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x))
  M : ℕ
  V : ℕ
  positive : 0 < M
  carrier_size : M ≤ Fintype.card Car
  leakage_size : Fintype.card Leak ≤ V
  slot : ∀ T, Fin N → Space (↥D) State PC N → (↥D)
  earlier : Fin L → Fin N
  later : Fin L → Fin N
  ordered : ∀ l, earlier l < later l
  alias_coverage : ∀ T, valid T → ∀ x, Alias S (family T) x →
      ∃ l, slot T (earlier l) x = slot T (later l) x
  charge : Fin P → Fin L
  pair_discharge : ∀ T, valid T → ∀ l,
      (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l
  ar : ∀ T, Fin P → Space (↥D) State PC N → ARest
  ac : ∀ T, Fin P → Space (↥D) State PC N → ACar
  aw : ∀ T, Fin P → ARest → ℚ
  alias_nonneg : ∀ T i r, 0 ≤ aw T i r
  alias_total : ∀ T i, ∑ r, aw T i r = 1
  alias_product : ComposeP.ProductSplit valid ar ac aw
  ae : ∀ T, Fin P → ARest → ACar → (↥D)
  aj : ∀ T, Fin P → ARest → (↥D)
  alias_injective : ∀ T i r, Function.Injective (ae T i r)
  alias_addresses : ∀ T, valid T → ∀ i x,
      slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
      slot T (earlier (charge i)) x = aj T i (ar T i x)
  alias_size : M ≤ Fintype.card ACar

/-- Organisation of retained obligations. records_value is deliberately not used
by this probability proof: the factor field already states whole-output equality.
Its eventual source proof may use records_value only off Alias; this theorem
retains the stronger all-tape factor premise and does not claim to construct it.
No records field, factor, carrier or alias premise is discharged by this wrapper. -/
theorem compose_bound26
    {F E A B Ch C TC J TR PC Pi Early Late C0 D0 Rest Car Leak ARest ACar OC : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype PC] [Nonempty PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] [Fintype OC]
    {L P n m nq N : ℕ} (pivot : Fin n → Bool)
    (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
    (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : (↥S → State) → C → Public F E Ch n m nq)
    (cOf : (↥S → State) → TC → C)
    (joint : (↥S → State) → J → Option (A × B))
    (publishOut : (↥S → State) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → State) → Pi)
    (stop : (↥S → State) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree (↥D) State (PTOP.CallLawPivot.Publication Pi K) N)
    (inputs : Columns F n → PC → PVSim.Causal.CallInputs21 C0 D0)
    (store : PVSim.Prelude.Store)
    (o : ComposeObligations26P pivot (Rest:=Rest) (Car:=Car) (Leak:=Leak) (ARest:=ARest)
      (ACar:=ACar) (OC:=OC) (L:=L) (P:=P) (Early:=Early) (Late:=Late)
      D anchor S base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop family inputs store)
    {R : Type} {Q1 Q2 : Nat} :
    let pub := fun sigma => callLaw
      (jointAttemptLaw22 pivot base aSource bSource terminal bTyped
        (fun tc => issued sigma (cOf sigma tc)) id (joint sigma)
        (publishOut sigma) (failed sigma) (refused sigma))
      (fun x => x = failed sigma ∨ x = refused sigma) K
    ComposeP.AdvantageBound (R:=R) (Q1:=Q1) (Q2:=Q2) S family o.valid o.det pub
      o.ow P o.M o.V o.eps := by
  have hext (T : Columns F n) (sigma : ↥S → State) :
      liftExtension20 o.order (o.extension T sigma) =
        (fun tc => (o.extension T sigma).extend (o.earlyOf (cOf sigma tc))) := by
    funext tc
    simp only [liftExtension20,o.early_correct]
  exact raw_shape_bound26 pivot (F:=F) (E:=E) (A:=A) (B:=B) (Ch:=Ch) (C:=C)
    (TC:=TC) (J:=J) (TR:=TR) (PC:=PC) (Pi:=Pi) (Rest:=Rest) (Car:=Car)
    (Leak:=Leak) (ARest:=ARest) (ACar:=ACar) (R:=R) (OC:=OC)
    (L:=L) (P:=P) (n:=n) (m:=m) (nq:=nq) (N:=N) (Q1:=Q1) (Q2:=Q2)
    (Addr:=↥D) (Ans:=State) S base aSource bSource terminal bTyped o.aTyped issued cOf joint
    publishOut failed refused stop family o.valid
    (fun T sigma c => (o.extension T sigma).extend (o.earlyOf c))
    (fun T ht sigma c => o.typed T ht sigma (o.earlyOf c))
    o.split (by
      intro T ht sigma z
      exact (o.factor T ht sigma z).trans
        (congrArg (fun f => call f (fun x => x = failed sigma ∨ x = refused sigma) K (o.split sigma z))
          (stopped_witness_congr26 pivot base aSource bSource terminal bTyped
            (fun tc => issued sigma (cOf sigma tc)) id (joint sigma)
            (publishOut sigma) (failed sigma) (refused sigma)
            (fun T tc => stop sigma T (cOf sigma tc)) _ _ _ _ (hext T sigma))))
    o.degree o.balanced
    (by
      intro T ht sigma tc hp
      simpa only [liftExtension20, o.early_correct] using o.validSpec T ht sigma tc hp)
    o.eps (by
      intro T ht sigma
      simpa only [liftExtension20, o.early_correct] using o.stopBound T ht sigma)
    o.mark o.det o.b1 o.ow o.how o.total o.site o.read_coverage
    o.rest o.carrier o.wr o.carrier_nonneg o.carrier_total o.carrier_product
    o.oracle o.oracle_rest o.enc o.carrier_injective o.carrier_address o.ell o.publicView o.leakage_factor
    o.M o.V o.positive o.carrier_size o.leakage_size o.slot o.earlier o.later o.ordered o.alias_coverage
    o.charge o.pair_discharge o.ar o.ac o.aw o.alias_nonneg o.alias_total o.alias_product
    o.ae o.aj o.alias_injective o.alias_addresses o.alias_size

/- No of_obligations20_26 is asserted. The 20 block has neither the reached
trace guard of CallInputs21 nor a joint split/balance law. legacy_guard_obstruction25
excludes unrestricted continuation transport. no_diagonal_split25 excludes
obtaining this split by reusing one nontrivial J in the two old coordinates.
A map with additional repaired-program and tape hypotheses would be new data,
not a consequence of the old statement block. -/



section ReceiptStages
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance

def preludeRun26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :=
  eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)

def semanticRun26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) (r : Ready) :=
  let p := preludeRun26 H s d
  let tr := (eval H (treeCode s.publicInput (input (nonceId d.coins.1) r) 18)).2
  eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins p.2.store r (lastState3 tr)
    (p.2.trace.map EEvent.read ++ tr.events.map (fun e => .structured (relocate p.2.trace.length e)))
    s.helper (Semantic.applyPadding s.padding) s.encodeC2 s.maskSum)

theorem eval_done26 {Z : Type} (H : Hash) (z : Z) :
    eval H (Program.done z) = ([],z) := rfl

/-- The repaired attempt selects padding from its own prelude, then evaluates
exactly the existing arithmetic body. The identity includes all reads. -/
theorem attempt_body26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  have fact : eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5) =
      eval H (bind (record (preludeProgram14m d s.publicInput)) fun r =>
        afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r) :=
    honestCode6_factor14m H b d pad
  dsimp only [b,d,pad] at fact
  dsimp only
  simp only [fact]
  simp only [attemptCode21,paddingAt14m,eval_bind,record_eval,List.append_nil]
  simpa only [eval_done26,List.append_nil,backbone21]


/-- Published 21 attempts expose the actual successful prelude and helper
execution. This uses the 21 finish rule directly, with no legacy guard transfer. -/
theorem published_prefix26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : PVSim.Causal.Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let fixed := {b with padding := pad}
    ∃ ready sem, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hp
  obtain ⟨ready,run,sem,sc,circ,op,c,ha,hv,hs,rest⟩ :=
    finish_published24 s d pad body.1 body.2 pub hp
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    exact ⟨actual,sem,rfl,by rw [he]; exact hs⟩

/-- Actual source stages and assembler for the same 21 attempt. -/
theorem published_stages26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : PVSim.Causal.Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let fixed := {b with padding := pad}
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    ∃ ready sem sc circ op c, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      body.2.priorResult.cut = .success ∧ body.2.priorResult.sumcheck = some sc ∧
      body.2.priorResult.circle = some circ ∧ body.2.opening = some op ∧
      op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      pub = assemble8 body.2 op c.queries := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hp
  obtain ⟨ready,run,sem,sc,circ,op,c,ha,hv,hs,rest⟩ :=
    finish_published24 s d pad body.1 body.2 pub hp
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    exact ⟨actual,sem,sc,circ,op,c,rfl,(by rw [he]; exact hs),rest⟩

/-- Receipt membership supplies the store for the same attempt, not a replay
from the call's initial store. -/
theorem call_prefix26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub) :
    ∃ usedStore,
      eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      let b := backbone21 s
      let d := attemptData7 b.data r.index usedStore
      let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
      ∃ ready sem, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
        (semanticRun26 H fixed d ready).2.outcome = .success sem := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H s store r member
  refine ⟨usedStore,actual,?_⟩
  apply published_prefix26 H s r.index usedStore pub
  rw [actual]
  exact published

/-- The context used by the prelude's material sampler. -/
def preludeContext26 (H : Hash) (st : PVSim.Prelude.Statement) (sec : Secrets) : Context :=
  let digest := answer H (ExtraFrame.statement st.pub.pubBytes)
  ⟨digest,answer H (ExtraFrame.precommit st.pub.pubBytes st.variant digest sec.nonce),sec.nonce⟩


/-- Finite salt retention leaves the three arithmetic-ready fields alone.
The salt-table size stays symbolic in this lemma. -/
theorem restrict_finite_ready26 (r : Ready) (n : Nat) :
    restrictReady21 (finiteReady r n) = restrictReady21 r := rfl

theorem finite_accepted26 (r : PVSim.Prelude.Result) (ready : Ready)
    (accepted : (finiteResult r).outcome = .Accepted ready) :
    ∃ raw, r.outcome = .Accepted raw ∧ restrictReady21 ready = restrictReady21 raw := by
  cases hr : r.outcome with
  | Rejected why => simp only [finiteResult,finiteOutcome,hr,reduceCtorEq] at accepted
  | Accepted raw =>
    have same : finiteReady raw (2^18) = ready := by
      simpa only [finiteResult,finiteOutcome,hr,Outcome.Accepted.injEq] using accepted
    exact ⟨raw,rfl,by rw [← same]; exact restrict_finite_ready26 raw _⟩

attribute [local irreducible] PVSim.Prelude.material

/-- Prelude acceptance supplies this material call and the same retained words.
There is no equality of salt functions or concrete salt-table expansion here. -/
theorem prelude_material26 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∃ (sec : Secrets) (nextStore : Store) (raw : Ready),
      getSecrets d.coins d.available = .ok sec ∧
      reserve (preludeContext26 H ⟨x,d.variant⟩ sec).digest sec.nonce d.store = some nextStore ∧
      (material H (eraseEncoder d.encoder) d.witness (preludeContext26 H ⟨x,d.variant⟩ sec)
        sec nextStore).outcome = .Accepted raw ∧
      restrictReady21 ready = restrictReady21 raw := by
  rw [preludeProgram14m,preludeCode_eval] at accepted
  obtain ⟨raw,ha,hr⟩ := finite_accepted26 _ ready accepted
  unfold prelude at ha
  cases hs : getSecrets d.coins d.available with
  | error os => simp only [hs] at ha; cases ha
  | ok sec =>
    simp only [hs] at ha
    cases hn : reserve (answer H (ExtraFrame.statement x.pubBytes)) sec.nonce d.store with
    | none => simp only [hn,reduceCtorEq] at ha
    | some ns =>
      simp only [hn] at ha
      exact ⟨sec,ns,raw,rfl,hn,ha,hr⟩
/-- Whole-prelude tape attachment: these are this attempt's actual stream
answers, with the unread suffix retained. No TapeReceipt hypothesis occurs. -/
theorem prelude_joint26 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    ∃ (sec : Secrets) (p : ConcreteSources.A base 10 × LinkModelPivot.BIndependent pivot g base (TraceModelP.elig pivot g)),
      getSecrets d.coins d.available = .ok sec ∧
      let ctx := preludeContext26 H ⟨x,d.variant⟩ sec
      let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
      let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower ms ds nMask nD
        (streamTape25 H false ms nMask,streamTape25 H true ds nD) = some p ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some p := by
  obtain ⟨sec,ns,raw,hs,hr,hmat,hready⟩ := prelude_material26 H d x ready accepted
  obtain ⟨p,hj,hp⟩ := material_joint25 pivot g base layout words tower H (eraseEncoder d.encoder)
    d.witness (preludeContext26 H ⟨x,d.variant⟩ sec) sec ns raw hmat nMask nD hm hd bm bd
  exact ⟨sec,p,hs,hj,by rw [hready]; exact hp⟩

/-- From a publishing receipt to its actual prelude, helper, joint sampler,
and same pair. This theorem assumes no TapeReceipt or sourceReceipt field.
It does not identify an arbitrary proposed split with these received answers. -/
theorem call_sources26 {F E C D : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (H : Hash) (s : CallInputs21 C D) (store : Store) (r : AttemptReceipt21)
    (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    ∃ (usedStore : Store) (ready : Ready) (sem : Semantic.Success) (sec : Secrets)
      (p : ConcreteSources.A base 10 × LinkModelPivot.BIndependent pivot g base (TraceModelP.elig pivot g)),
      eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      let b := backbone21 s
      let d := attemptData7 b.data r.index usedStore
      let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
      (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      getSecrets d.coins d.available = .ok sec ∧
      let ctx := preludeContext26 H ⟨s.publicInput,d.variant⟩ sec
      let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
      let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower ms ds nMask nD
        (streamTape25 H false ms nMask,streamTape25 H true ds nD) = some p ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some p := by
  obtain ⟨usedStore,actual,ready,sem,ha,hs⟩ := call_prefix26 H s store r pub member published
  let d := attemptData7 (backbone21 s).data r.index usedStore
  have hpre : (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready := ha
  obtain ⟨sec,p,hsec,hjoint,hready⟩ := prelude_joint26 pivot g base layout words tower
    H d s.publicInput ready hpre nMask nD hm hd bm bd
  exact ⟨usedStore,ready,sem,sec,p,actual,ha,hs,hsec,hjoint,hready⟩

/-- Both arithmetic boundaries recover the same successful prefix material.
No arithmetic output equation, tree payload or all-run success is assumed. -/
theorem prefix_materials26 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem) :
    let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    prefixMaterial4 d s.publicInput p3.1 s.helper s.padding s.encodeC2 s.maskSum = some m ∧
    prefixMaterial4 d s.publicInput p4.1 s.helper s.padding s.encodeC2 s.maskSum = some m := by
  dsimp only
  let c3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum
  let c4 := honestCode4 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  have sub3 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H c3).1 := by
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper s.padding s.encodeC2 s.maskSum]
    exact fun _ h => h
  have sub4 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H c4).1 := by
    intro av hav
    have h3 := sub3 av hav
    change av ∈ (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).1
    simp only [honestCode4,eval_bind,record_eval]
    exact List.mem_append_left _ h3
  have p3 := (prefix_recovery_in_trace10 d s.publicInput H c3
    s.helper s.padding s.encodeC2 s.maskSum sub3).2
  have p4 := (prefix_recovery_in_trace10 d s.publicInput H c4
    s.helper s.padding s.encodeC2 s.maskSum sub4).2
  have hp : (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).2 =
      ((preludeRun26 H s d).2,some (semanticRun26 H s d ready).2) := by
    have ha' := ha
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted ready at ha'
    simp only [prefixExecution9,eval_bind,ha',eval_done26]
    rfl
  have hm : materialOfPrefix10 d s.publicInput
      (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).2 =
      some (restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩) := by
    rw [hp]
    simp only [materialOfPrefix10,ha,hs]
  exact ⟨p3.trans hm,p4.trans hm⟩

/-- A successful helper evaluation supplies the actual two early answers,
padded helper and row sequence. All failure branches are retained in the code;
the success premise belongs only to this execution. -/
theorem semantic_data26 (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (st : State)
    (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.outcome =
      .success sem) :
    let z0 := Semantic.step x H st 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    ∃ raw hs, helper z0.value z1.value = .ok raw ∧ pad raw = .ok hs ∧
      hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero ∧
      let before := prior ++ z0.events ++ z1.events
      let d := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
      let root := Semantic.root x H d 18
      let rows := Semantic.rows x H (Semantic.payloads root (mask (restrictReady ready) hs)) 2 13 z1.state
      sem = ⟨z0.value,z1.value,rows.values,hs,root,rows.state,rows.nextRow⟩ ∧
      (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.events =
        before ++ (Semantic.tree x H d 18).map (fun e => .structured (relocate before.length e)) ++ rows.events := by
  rw [semanticCode_eval] at success ⊢
  dsimp only at success ⊢
  unfold semanticFrom3 at success ⊢
  dsimp only at success ⊢
  split at success
  · cases success
  · rename_i raw hh
    split at success
    · cases success
    · rename_i hs hp
      split at success
      · cases success
      · rename_i hl
        split at success
        · cases success
        · rename_i hsum
          have hlen : hs.length = 1024 := Classical.not_not.mp hl
          have hzero : Semantic.sum hs = Semantic.zero := Classical.not_not.mp hsum
          refine ⟨raw,hs,hh,hp,hlen,hzero,?_,?_⟩
          · exact (Semantic.Outcome.success.inj success).symm
          · simp only [hh,hp,hlen,hzero,ne_eq,not_true_eq_false,ite_false]

/-- The exact selector used by assemble8 for row14. -/
def row14Event26 : SEvent → Option PublishedRecord8
  | .ordinary (.query (.semantic _ r _ payload) _ _ _ _) =>
      if r = 14 then some ⟨r,payload⟩ else none
  | _ => none

def row14Extended26 : EEvent → Option PublishedRecord8
  | .read _ => none
  | .structured e => row14Event26 e

theorem row14_restore26 (n : Nat) (e : SEvent) :
    row14Event26 (PVSim.ConsumerBridge.restore n e) = row14Event26 e := by
  cases e <;> rfl

/-- Dropping prelude-only reads and restoring absolute node references cannot
alter row14's semantic payload. This is a symbolic list identity. -/
theorem projected_row14_26 (x : AspisRR.Public) (h : AspisRR.History) (H : Hash)
    (n : Nat) (v : Semantic.Run) :
    (call3 x h H n v).privateRun.events.filterMap row14Event26 =
      v.events.filterMap row14Extended26 := by
  simp only [call3,PVSim.ConsumerBridge.toCall,PVSim.ConsumerBridge.projected,List.filterMap_filterMap]
  apply congrArg (fun f => v.events.filterMap f)
  funext e
  cases e with
  | read f => rfl
  | structured e => exact row14_restore26 n e

/-- The inherited prefix's row14 selector is the actual successful semantic
run's selector. The oracle argument used for erased history is immaterial here. -/
theorem prefix_row14_26 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready) :
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)
    p3.2.privateRun.events.filterMap row14Event26 =
      (semanticRun26 H s d ready).2.events.filterMap row14Extended26 := by
  dsimp only
  have ha' := ha
  change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
    d.available d.store)).2.outcome = .Accepted ready at ha'
  simp only [honestCode3,eval_bind,record_eval,ha',eval_done26]
  exact projected_row14_26 _ _ _ _ _

theorem filter_none26 {X Y : Type} (f : X → Option Y) (xs : List X)
    (noneAt : ∀ x ∈ xs, f x = none) : xs.filterMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,noneAt x (by simp),Option.toList_none,List.nil_append]
    exact ih (fun z hz => noneAt z (by simp [hz]))

theorem closed_row14_26 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (height n : Nat) (root : State) :
    (PModel.closed x H d height root n).filterMap row14Event26 = [] := by
  apply filter_none26
  intro e he
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap] at he
  rcases he with ⟨i,hi,rfl⟩ | ⟨l,hl,i,hi,rfl⟩ <;> rfl

theorem c2_row14_26 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (Semantic.tree x H d height).filterMap row14Event26 = [] := by
  have hc : (row14Event26 ∘ Semantic.c2Event) = row14Event26 := by
    funext e; cases e <;> rfl
  rw [Semantic.tree_exact]
  simp only [Semantic.treeClosed,List.filterMap_append,List.filterMap_map,hc,
    List.filterMap_cons,List.filterMap_nil,row14Event26,Option.toList_none,List.nil_append,
    closed_row14_26,List.append_nil]

theorem c1_row14_26 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (eval H (treeCode x d height)).2.events.filterMap row14Event26 = [] := by
  rw [treeCode_eval]
  simp only [PModel.events_exact,List.filterMap_append,closed_row14_26,
    List.filterMap_cons,List.filterMap_nil,row14Event26,Option.toList_none,List.nil_append]

theorem row14_relocate26 (n : Nat) (e : SEvent) :
    row14Event26 (relocate n e) = row14Event26 e := by
  cases e <;> rfl

theorem step_row14_26 (x : AspisRR.Public) (H : Hash) (st : State)
    (row : Nat) (tag : Fin 256) (payload : Bytes) :
    (Semantic.step x H st row tag payload).events.filterMap row14Extended26 =
      if row = 14 then [⟨row,payload⟩] else [] := by
  simp only [Semantic.step,Semantic.query,List.filterMap_cons,List.filterMap_nil,
    row14Extended26,row14Event26]
  split_ifs <;> rfl

/-- A symbolic row interval selects row14 once, without evaluating a hash or
expanding any commitment tree. -/
theorem rows_row14_26 (x : AspisRR.Public) (H : Hash) (payload : Nat → Fin 256 × Bytes)
    (row n : Nat) (st : State) :
    (Semantic.rows x H payload row n st).events.filterMap row14Extended26 =
      if row ≤ 14 ∧ 14 < row+n then [⟨14,(payload 14).2⟩] else [] := by
  induction n generalizing row st with
  | zero =>
    have h : ¬ (row ≤ 14 ∧ 14 < row+0) := by omega
    simp only [Semantic.rows,List.filterMap_nil,h,ite_false]
  | succ n ih =>
    simp only [Semantic.rows,List.filterMap_append,step_row14_26,ih]
    by_cases he : row = 14
    · subst row
      simp only [ite_true]
      have htail : ¬ (14+1 ≤ 14 ∧ 14 < 14+1+n) := by omega
      have hall : 14 ≤ 14 ∧ 14 < 14+(n+1) := by omega
      simp [htail]
    · simp only [he,ite_false,List.nil_append]
      have hiff : (row+1 ≤ 14 ∧ 14 < row+1+n) ↔ (row ≤ 14 ∧ 14 < row+(n+1)) := by omega
      simp only [hiff]

theorem structured_row14_26 (n : Nat) (es : List SEvent) :
    (es.map (fun e => EEvent.structured (relocate n e))).filterMap row14Extended26 =
      es.filterMap row14Event26 := by
  simp only [List.filterMap_map]
  apply congrArg (fun f => es.filterMap f)
  funext e
  exact row14_relocate26 n e

theorem reads_row14_26 (fs : List ExtraFrame) :
    (fs.map EEvent.read).filterMap row14Extended26 = [] := by
  apply filter_none26
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  rfl

/-- Row14's actual successful semantic payload, with no byte/spec premise. -/
theorem semantic_row14_26 (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (st : State)
    (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (clear : prior.filterMap row14Extended26 = [])
    (success : (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.outcome =
      .success sem) :
    (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.events.filterMap row14Extended26 =
      [⟨14,Semantic.wide (mask (restrictReady ready) sem.helper)⟩] := by
  obtain ⟨raw,hs,hh,hp,hl,hzero,hsem,hevents⟩ :=
    semantic_data26 x H attempt coins store ready st prior helper pad enc mask sem success
  have hhelper : sem.helper = hs := congrArg Semantic.Success.helper hsem
  rw [hevents]
  simp only [List.filterMap_append,clear,step_row14_26,structured_row14_26,
    c2_row14_26,rows_row14_26]
  simp only [show (0:Nat) ≠ 14 from by decide,show (1:Nat) ≠ 14 from by decide,
    ite_false,List.nil_append]
  simpa only [show (2 ≤ 14 ∧ 14 < 2+13) from by omega,ite_true,Semantic.payloads,
    show (14:Nat) ≠ 2 from by decide,ite_false,ite_true,hhelper,true_and]

/-- Full prefix byte attachment for row14, from the actual successful helper.
Prelude and both commitment trees are excluded by symbolic selector lemmas. -/
theorem prefix14_bytes26 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem) :
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)
    p3.2.privateRun.events.filterMap row14Event26 =
      [⟨14,Semantic.wide (s.maskSum (restrictReady ready) sem.helper)⟩] := by
  dsimp only
  rw [prefix_row14_26 H s d ready ha]
  apply semantic_row14_26 _ _ _ _ _ _ _ _ _ _ _ _ sem _ hs
  simp only [List.filterMap_append,reads_row14_26,structured_row14_26,c1_row14_26,List.nil_append]

/-- Suffixes retain the same prefix record on every exit. -/
theorem suffix_priorCall26 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (p : AspisRR.Repaired.JointCall SRun) :
    (eval H (suffixCode4 a columns sem x p)).2.priorCall = p := by
  obtain ⟨sc,path,he⟩ := suffixCode4_eval a columns sem x H p
  cases hc : sc.cut <;>
    simpa only [hc,finishSum4,finishCircle4] using congrArg (fun q => q.2.priorCall) he

theorem four_priorCall26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.priorCall =
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)).2 := by
  simp only [honestCode4,eval_bind,record_eval]
  unfold afterPrefix4
  split
  · rfl
  · exact suffix_priorCall26 _ _ _ _ _ _

theorem six_priorCall26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.priorCall =
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)).2 := by
  rw [honestCode6_closed]
  unfold closedAfter6
  split <;> exact four_priorCall26 H s d

theorem six_row14_bytes26 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem) :
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.priorCall.privateRun.events.filterMap row14Event26 =
      [⟨14,Semantic.wide (s.maskSum (restrictReady ready) sem.helper)⟩] := by
  rw [six_priorCall26 H s d]
  exact prefix14_bytes26 H s d ready sem ha hs

theorem assembled_row14_26 (o : Result6) (op : OpeningResult6) (qs : List Nat) (payload : Bytes)
    (prefixRows : o.priorResult.priorCall.privateRun.events.filterMap row14Event26 = [⟨14,payload⟩]) :
    recordPayload23 (assemble8 o op qs) 14 = payload := by
  have hrecords : (assemble8 o op qs).records = [⟨14,payload⟩] ++
      (o.priorResult.rows.map (fun z => PublishedRecord8.mk z.row z.payload) ++
       (op.first.map (fun z => PublishedRecord8.mk z.row z.payload) ++
        op.second.toList.map (fun z => PublishedRecord8.mk z.row z.payload) ++
        op.queries.toList.map (fun z => PublishedRecord8.mk 31 z.payload))) := by
    simp only [assemble8,List.append_assoc]
    exact congrArg₂ List.append prefixRows rfl
  unfold recordPayload23
  rw [hrecords]
  rfl

/-- Row14 of every actual publishing 21 attempt is its own mask callback's
bytes. This is the source/assembly part, before the row14/valueT identity. -/
theorem attempt_row14_26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : PVSim.Causal.Publication)
    (published : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
    ∃ ready sem, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      recordPayload23 pub 14 = Semantic.wide (s.maskSum (restrictReady21 ready) sem.helper) := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let fixed := {b with padding := pad}
  obtain ⟨ready,sem,sc,circ,op,c,ha,hs,hcut,hsc,hcirc,hop,hoc,hchallenge,hpub⟩ :=
    published_stages26 H s k store pub published
  have hrow := six_row14_bytes26 H fixed d ready sem ha hs
  rw [hpub]
  refine ⟨ready,sem,ha,hs,?_⟩
  apply assembled_row14_26 _ op c.queries _
  exact hrow

/-- The same row14 source attachment for a receipt of the whole 21 call. -/
theorem call_row14_26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub) :
    ∃ usedStore,
      eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      let b := backbone21 s
      let d := attemptData7 b.data r.index usedStore
      let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
      ∃ ready sem, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
        (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
        recordPayload23 pub 14 = Semantic.wide (s.maskSum (restrictReady21 ready) sem.helper) := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H s store r member
  refine ⟨usedStore,actual,?_⟩
  apply attempt_row14_26 H s r.index usedStore pub
  rw [actual]
  exact published

/-- Actual received challenge blocks; no independently selected challenge
values, and no field/valueT identity, are stored in this receipt. -/
structure ChallengeReceipt26 (sem : Semantic.Success) (sc : SumResult4)
    (circ : CircleResult4) (op : OpeningResult6) (received : PublicChallenges7) where
  gammaBlock : Block5
  kappaBlock : Block5
  alpha0Block : Block5
  alpha1Block : Block5
  query : QueryReceipt5
  rhoBlock : Block5
  gamma_read : op.first[0]? = some gammaBlock
  kappa_read : op.first[1]? = some kappaBlock
  alpha0_read : op.first[2]? = some alpha0Block
  alpha1_read : op.second = some alpha1Block
  query_read : op.queries = some query
  rho_read : op.rho = some rhoBlock
  received_value : received = ⟨sem.lambda,sem.chi,sem.later,sc.cursor.alpha,circ.z0,circ.z1,
    gammaSample5 gammaBlock.squeezed,ordinarySample5 kappaBlock.squeezed,
    ordinarySample5 alpha0Block.squeezed,ordinarySample5 alpha1Block.squeezed,
    query.outcome.positions,Semantic.sample rhoBlock.squeezed⟩

theorem challenge_receipt26 (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) (received : PublicChallenges7)
    (actual : challenges7 sem sc circ op = some received) :
    Nonempty (ChallengeReceipt26 sem sc circ op received) := by
  obtain ⟨gb,kb,ab,bb,qr,rho,hg,hk,ha,hb,hq,hr,hvalue⟩ :=
    challenge_receipt24 sem sc circ op received actual
  exact ⟨⟨gb,kb,ab,bb,qr,rho,hg,hk,ha,hb,hq,hr,hvalue⟩⟩

/-- Same-attempt joint answers, actual challenge blocks and row14 source bytes
for every publishing receipt. This is strictly less than source_receipt26:
the remaining RecordBytes24 members are not included or assumed. -/
theorem received_receipt26 {F E C D : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (H : Hash) (s : CallInputs21 C D) (store : Store) (r : AttemptReceipt21)
    (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    ∃ usedStore, eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      let b := backbone21 s
      let d := attemptData7 b.data r.index usedStore
      let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
      ∃ (ready : Ready) (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
        (op : OpeningResult6) (received : PublicChallenges7) (sec : Secrets)
        (p : ConcreteSources.A base 10 × LinkModelPivot.BIndependent pivot g base (TraceModelP.elig pivot g)),
        (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
        (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
        op.cut = .success ∧ Nonempty (ChallengeReceipt26 sem sc circ op received) ∧
        getSecrets d.coins d.available = .ok sec ∧
        let ctx := preludeContext26 H ⟨s.publicInput,d.variant⟩ sec
        let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
        let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
        jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower ms ds nMask nD
          (streamTape25 H false ms nMask,streamTape25 H true ds nD) = some p ∧
        readySources23 pivot g base layout words tower (restrictReady21 ready) = some p ∧
        recordPayload23 pub 14 = Semantic.wide (s.maskSum (restrictReady21 ready) sem.helper) := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H s store r member
  have hp : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .published pub := by
    rw [actual]; exact published
  obtain ⟨ready,sem,sc,circ,op,received,ha,hs,hcut,hsc,hcirc,hop,hoc,hchallenge,hpub⟩ :=
    published_stages26 H s r.index usedStore pub hp
  let b := backbone21 s
  let d := attemptData7 b.data r.index usedStore
  let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
  have hpre : (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready := ha
  obtain ⟨sec,p,hsec,hjoint,hready⟩ := prelude_joint26 pivot g base layout words tower
    H d s.publicInput ready hpre nMask nD hm hd bm bd
  have hrow := six_row14_bytes26 H fixed d ready sem ha hs
  refine ⟨usedStore,actual,ready,sem,sc,circ,op,received,sec,p,ha,hs,hoc,
    challenge_receipt26 sem sc circ op received hchallenge,hsec,hjoint,hready,?_⟩
  rw [hpub]
  exact assembled_row14_26 _ op received.queries _ hrow

/-- A reached opening is exactly the existing opening program at the material
recovered by this execution. No supplied opening arithmetic identity occurs. -/
theorem body_opening26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (op : OpeningResult6)
    (has : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.opening = some op) :
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    ∃ (m : Material5) (ctx : Context) (seed st : State),
      openingMaterial6 d s.publicInput p4.1 s.helper s.padding s.encodeC2 s.maskSum p4.2 = some (m,ctx,seed,st) ∧
      op = (eval H (openingCode s.arith5 m s.publicInput d.variant st (nonceId d.coins.1) ctx seed)).2 := by
  dsimp only
  rw [honestCode6_closed] at has
  generalize hm : openingMaterial6 d s.publicInput
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).1
    s.helper s.padding s.encodeC2 s.maskSum
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2 = material at has ⊢
  cases material with
  | none => simp only [closedAfter6,hm,reduceCtorEq] at has
  | some material =>
    rcases material with ⟨m,ctx,seed,st⟩
    simp only [closedAfter6,hm,Option.some.injEq] at has
    refine ⟨m,ctx,seed,st,rfl,?_⟩
    rw [openingCode_eval]
    exact has.symm

/-- The public scanner table of every reached publishing 21 attempt has its
actual 22 positions and bounds. No independent query-shape premise is added. -/
theorem attempt_queries26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : PVSim.Causal.Publication)
    (published : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    pub.queries.length = 22 ∧
      List.ofFn (fun i : Fin 22 => pub.queries.getD i.val 0) = pub.queries ∧
      ∀ i : Fin 22, pub.queries.getD i.val 0 < 2^18 ∧ pub.queries.getD i.val 0 / 4 < 2^16 := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let fixed := {b with padding := paddingAt14m H b (padding21 s) d}
  obtain ⟨ready,sem,sc,circ,op,c,ha,hs,hcut,hsc,hcirc,hop,hoc,hchallenge,hpub⟩ :=
    published_stages26 H s k store pub published
  obtain ⟨m,ctx,seed,st,hmaterial,hopen⟩ := body_opening26 H fixed d op hop
  have hclosed : op = closedOpening6 fixed.arith5 m s.publicInput H d.variant st
      (nonceId d.coins.1) ctx seed := by
    rw [openingCode_eval] at hopen
    exact hopen
  have hsuccess : (closedOpening6 fixed.arith5 m s.publicInput H d.variant st
      (nonceId d.coins.1) ctx seed).cut = .success := by rw [← hclosed]; exact hoc
  have hactual : challenges7 sem sc circ
      (closedOpening6 fixed.arith5 m s.publicInput H d.variant st (nonceId d.coins.1) ctx seed) = some c := by
    rw [← hclosed]; exact hchallenge
  have htable := published_queries24 fixed.arith5 m s.publicInput H d.variant st
    (nonceId d.coins.1) ctx seed sem sc circ c hsuccess hactual
  rw [hpub]
  exact htable

theorem call_queries26 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub) :
    pub.queries.length = 22 ∧
      List.ofFn (fun i : Fin 22 => pub.queries.getD i.val 0) = pub.queries ∧
      ∀ i : Fin 22, pub.queries.getD i.val 0 < 2^18 ∧ pub.queries.getD i.val 0 / 4 < 2^16 := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H s store r member
  apply attempt_queries26 H s r.index usedStore pub
  rw [actual]
  exact published

theorem six_priorResult26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult =
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2 := by
  rw [honestCode6_closed]
  unfold closedAfter6
  split <;> rfl

/-- A successful arithmetic body supplies the actual sumcheck path and circle
program, not independently chosen round/circle records. -/
theorem body_sumcheck26 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (ready : Ready) (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem)
    (hcut : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.cut = .success)
    (hsc : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.sumcheck = some sc)
    (hcirc : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.circle = some circ) :
    let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
    let z := s.arith4.columns (restrictMaterial4 m)
    SumPath4 s.arith4 z sem s.publicInput H 10 0 (initialCursor4 s.arith4 z sem) sc ∧
      sc.cut = none ∧ circ = (eval H (circleCode s.arith4 z s.publicInput sc.cursor)).2 := by
  dsimp only
  have hm := (prefix_materials26 H s d ready sem ha hs).1
  have h4 := honestCode4_closed (fun _ : Unit => d) () s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  dsimp only at h4
  rw [hm] at h4
  obtain ⟨actual,path,he⟩ := h4
  rw [six_priorResult26,he] at hcut hsc hcirc
  cases hc : actual.cut with
  | some why => simp only [closedSuffix4,hc,finishSum4,reduceCtorEq] at hcut
  | none =>
    have same : actual = sc := by
      simpa only [closedSuffix4,hc,finishCircle4,Option.some.injEq] using hsc
    subst sc
    refine ⟨path,hc,?_⟩
    rw [circleCode_eval]
    have hcir := hcirc
    simp only [closedSuffix4,hc,finishCircle4] at hcir
    exact (Option.some.inj hcir).symm

end ReceiptStages
section FieldTransport
open PVSim PVSim.Causal PVSim.Prelude

/-- Exact 21/joint records field, transported from a consistent-Hash receipt
law on a matching native/fresh run. `nativeRecords` is NOT discharged here: its byte/source attachment and
alignment of split with actual received answers remain proof debts. The proof
below uses no records_value field of an already constructed consumer. -/
theorem records_value_field26
    {F E A B Ch C TC J TR PC Pi Early Late C0 D0 : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype J] [Fintype TR]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    [Fintype PC] [Fintype Pi] {n m nq N : Nat} (pivot : Fin n → Bool)
    (D : Finset Bytes) [Fintype (↥D)] (anchor : ↥D) (S : Finset (↥D))
    (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : (↥S → State) → C → Public F E Ch n m nq)
    (cOf : (↥S → State) → TC → C)
    (joint : (↥S → State) → J → Option (A × B))
    (inputs : Columns F n → PC → CallInputs21 C0 D0) (store : Store)
    (valid : Columns F n → Prop) (order : ChallengeOrder20 TC Early Late)
    (extension : ∀ T0 : Columns F n, (↥S → State) → Extension20 T0 Early)
    (typed : ∀ T0, valid T0 → ∀ sigma e, (extension T0 sigma).extend e ∈ typedColumns base)
    (split : ∀ sigma : ↥S → State, _root_.Equiv (Tape State PC N) (Fin K → AttemptTape26 TC J TR))
    (decodeRecords : PVSim.Causal.Publication → URecord F nq × V F E n m nq)
    (capacity : N_call ≤ N)
    (nativeRecords : ∀ T0 (ht : valid T0) sigma (z : Tape State PC N)
      (i : Fin K) (H : Hash) (r : AttemptReceipt21) (p : PVSim.Causal.Publication),
      (eval H (honestCallGuarded21 (inputs T0 z.1) store)).2 =
        (ComposeP.tapeEval S (ComposeP.recode D anchor) (fun _ => .renew) id
          (CallResult21.mk store .exhausted []) N (honestCallGuarded21 (inputs T0 z.1) store)
          (fun _ => none) z.2 sigma).output →
      r ∈ (eval H (honestCallGuarded21 (inputs T0 z.1) store)).2.attempts →
      r.index = i.val → r.result.outcome = .published p →
      ∃ a b, joint sigma ((split sigma z i).2.1) = some (a,b) ∧
        let tc := (split sigma z i).1
        let y := valueT pivot base aSource bSource terminal (issued sigma (cOf sigma tc)) bTyped
          (liftExtension20 order (extension T0 sigma) tc)
          (typed T0 ht sigma (order.split tc).1) (a,b)
        decodeRecords p = (y.1.val,y.2)) :
    ∀ T0 (ht : valid T0) sigma (z : Tape State PC N)
      (i : Fin K) (r : AttemptReceipt21) (p : PVSim.Causal.Publication),
      (ComposeP.tapeEval S (ComposeP.recode D anchor) (fun _ => .renew) id
        (CallResult21.mk store .exhausted []) N
        (honestCallGuarded21 (inputs T0 z.1) store)
        (fun _ => none) z.2 sigma).aliased = false →
      r ∈ (ComposeP.tapeEval S (ComposeP.recode D anchor) (fun _ => .renew) id
        (CallResult21.mk store .exhausted []) N
        (honestCallGuarded21 (inputs T0 z.1) store)
        (fun _ => none) z.2 sigma).output.attempts →
      r.index = i.val → r.result.outcome = .published p →
      ∃ a b, joint sigma ((split sigma z i).2.1) = some (a,b) ∧
        let tc := (split sigma z i).1
        let y := valueT pivot base aSource bSource terminal (issued sigma (cOf sigma tc)) bTyped
          (liftExtension20 order (extension T0 sigma) tc)
          (typed T0 ht sigma (order.split tc).1) (a,b)
        decodeRecords p = (y.1.val,y.2) := by
  intro T0 ht sigma z i r p safe member index published
  obtain ⟨H,he⟩ := fresh_call_receipts25 S (ComposeP.recode D anchor)
    (inputs T0 z.1) store N capacity z.2 sigma safe
  apply nativeRecords T0 ht sigma z i H r p he _ index published
  rw [he]
  exact member

/-- Call non-failure and the first publication use the repaired outcome law.
No legacy retry classification or guard transfer is used. -/
theorem repaired_published26 {C D : Type} (s : CallInputs21 C D) (H : Hash)
    (store : Store) (nonfailure : ¬ callFailure21 s H store) :
    ∃! k, k < 8 ∧ refusedPrefix21 H s 0 store k ∧
      ∃ pub, (candidate21 H s 0 store k).2.outcome = .published pub ∧
        (eval H (honestCallGuarded21 s store)).2.outcome = .published k pub :=
  published_attempt21 s H store nonfailure

/-- The safe flag used in records_value is exactly off Alias for the actual
translated 21 call. This is an event identity, not an Alias mass estimate. -/
theorem records_off_Alias26 {A C D : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (s : CallInputs21 C D)
    (store : Store) (n : Nat) (x : Space A State Unit n) :
    (¬ PrivacyGame.Chain.Alias S (fun _ : Unit => ComposeP.toTree encode (fun _ => .renew) id
      (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)) x) ↔
    (ComposeP.tapeEval S encode (fun _ => .renew) id
      (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)
      (fun _ => none) x.2.2 (sharedContext S x.1)).aliased = false := by
  have h := ComposeP.toTree_fresh S encode (fun _ => .renew) id
    (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)
    (fun _ => none) x.2.2 (sharedContext S x.1)
  unfold PrivacyGame.Chain.Alias freshRun
  rw [h]
  cases hb : (ComposeP.tapeEval S encode (fun _ => .renew) id
      (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)
      (fun _ => none) x.2.2 (sharedContext S x.1)).aliased <;> simp

end FieldTransport

/- Receipt attachment boundary, retained explicitly.
received_receipt26 constructs this call's actual ready pair, source tape and
challenge blocks; call_queries26 gets the 22 positions and bounds from its
successful opening scanner. call_row14_26 attaches the actual mask callback
bytes through assembly. body_sumcheck26/body_opening26 identify both reached
arithmetic programs, without success hypotheses on other runs.
These facts do not construct RecordBytes24 at the specification's sourceColumns pivot:
h14 still needs its callback/value join at the actual public, and hrounds,
h25/h26/h27/h28/h29/root/h30/h31/c1/c2/folded still need their complete byte joins.
No source_receipt26 is declared. records_value_field26 is the exact off-Alias
field TYPE, conditional on nativeRecords, not a completed instance field.
Identifying split sigma z i with the actual attempt's challenge/source answers
also remains explicit work; an arbitrary equivalence is not that attachment.
The bound does not invoke records_value: it assumes the stronger all-tape
factor equality and retains its original Alias charge. No factor proof is
obtained by using the off-Alias receipt theorem on aliased tapes.
The public charts/OwnDictionary, base/domain/weight facts, representation and
operation laws, witness/physical placement/helper transcriptions still have
their earlier source-attachment status. No real-client operand counterexample,
all-run success theorem, full native instance, packing round trip or numerical
security conclusion is asserted here.
-/

end PTOP.ComposeObligations26P

#print axioms PTOP.ComposeObligations26P.AttemptTape26
#print axioms PTOP.ComposeObligations26P.call_near_public26
#print axioms PTOP.ComposeObligations26P.stopped_witness_congr26
#print axioms PTOP.ComposeObligations26P.call_T1Approx26
#print axioms PTOP.ComposeObligations26P.call_privacy_chain26
#print axioms PTOP.ComposeObligations26P.spec_shape_bound26
#print axioms PTOP.ComposeObligations26P.raw_shape_bound26
#print axioms PTOP.ComposeObligations26P.ComposeObligations26P.mk
#print axioms PTOP.ComposeObligations26P.compose_bound26
#print axioms PTOP.ComposeObligations26P.preludeRun26
#print axioms PTOP.ComposeObligations26P.semanticRun26
#print axioms PTOP.ComposeObligations26P.eval_done26
#print axioms PTOP.ComposeObligations26P.attempt_body26
#print axioms PTOP.ComposeObligations26P.published_prefix26
#print axioms PTOP.ComposeObligations26P.published_stages26
#print axioms PTOP.ComposeObligations26P.call_prefix26
#print axioms PTOP.ComposeObligations26P.preludeContext26
#print axioms PTOP.ComposeObligations26P.restrict_finite_ready26
#print axioms PTOP.ComposeObligations26P.finite_accepted26
#print axioms PTOP.ComposeObligations26P.prelude_material26
#print axioms PTOP.ComposeObligations26P.prelude_joint26
#print axioms PTOP.ComposeObligations26P.call_sources26
#print axioms PTOP.ComposeObligations26P.prefix_materials26
#print axioms PTOP.ComposeObligations26P.semantic_data26
#print axioms PTOP.ComposeObligations26P.row14Event26
#print axioms PTOP.ComposeObligations26P.row14Extended26
#print axioms PTOP.ComposeObligations26P.row14_restore26
#print axioms PTOP.ComposeObligations26P.projected_row14_26
#print axioms PTOP.ComposeObligations26P.prefix_row14_26
#print axioms PTOP.ComposeObligations26P.filter_none26
#print axioms PTOP.ComposeObligations26P.closed_row14_26
#print axioms PTOP.ComposeObligations26P.c2_row14_26
#print axioms PTOP.ComposeObligations26P.c1_row14_26
#print axioms PTOP.ComposeObligations26P.row14_relocate26
#print axioms PTOP.ComposeObligations26P.step_row14_26
#print axioms PTOP.ComposeObligations26P.rows_row14_26
#print axioms PTOP.ComposeObligations26P.structured_row14_26
#print axioms PTOP.ComposeObligations26P.reads_row14_26
#print axioms PTOP.ComposeObligations26P.semantic_row14_26
#print axioms PTOP.ComposeObligations26P.prefix14_bytes26
#print axioms PTOP.ComposeObligations26P.suffix_priorCall26
#print axioms PTOP.ComposeObligations26P.four_priorCall26
#print axioms PTOP.ComposeObligations26P.six_priorCall26
#print axioms PTOP.ComposeObligations26P.six_row14_bytes26
#print axioms PTOP.ComposeObligations26P.assembled_row14_26
#print axioms PTOP.ComposeObligations26P.attempt_row14_26
#print axioms PTOP.ComposeObligations26P.call_row14_26
#print axioms PTOP.ComposeObligations26P.ChallengeReceipt26.mk
#print axioms PTOP.ComposeObligations26P.challenge_receipt26
#print axioms PTOP.ComposeObligations26P.received_receipt26
#print axioms PTOP.ComposeObligations26P.body_opening26
#print axioms PTOP.ComposeObligations26P.attempt_queries26
#print axioms PTOP.ComposeObligations26P.call_queries26
#print axioms PTOP.ComposeObligations26P.six_priorResult26
#print axioms PTOP.ComposeObligations26P.body_sumcheck26
#print axioms PTOP.ComposeObligations26P.records_value_field26
#print axioms PTOP.ComposeObligations26P.repaired_published26
#print axioms PTOP.ComposeObligations26P.records_off_Alias26
#check @PTOP.ComposeObligations26P.ComposeObligations26P.records_value
