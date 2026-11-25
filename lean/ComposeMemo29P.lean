import ComposeSplit28P
/- Pass 36 pivot port of lean/ComposeMemo29.lean (sha256 9244361c2e4fa50c): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Seventeenth pass: cache-mode translation. All asks use the consistent
cache; the generic privacy chain remains conditional on its original factor,
carrier and event fields. The role independence boundary is examined below.
No existing translation or emitted source is modified. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeMemo29P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot FoldCoset
open SpecBoundPivot TypedAssemblyPivot TypedCallPivot CausalWitness20P T1AssemblyPivot PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P ComposeArithmetic25P
open ComposeObligations26P ComposeArithmetic27P ComposeSplit28P
open PTOP.SpecAttempt (Public)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.concreteInstances false

/-- Every program ask, including intentional rereads, uses cache mode. -/
def mode29 : Bytes → Mode := fun _ => .cache

def observationTree29 {A O Z : Type} (encode : Bytes → A)
    (observe : O → Z) (cut : Z) (n : Nat) (p : Program Bytes State O) :=
  ComposeP.toTree encode mode29 observe cut n p

def tapeEval29 {A O Z : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : Program Bytes State O) (c : Cache A State)
    (u : Fin n → State) (sigma : ↥S → State) :=
  ComposeP.tapeEval S encode mode29 observe cut n p c u sigma

def programFamily29 {F PC Pi C D : Type} {n N : Nat} [Field F]
    {AD : Finset Bytes} (anchor : ↥AD)
    (inputs : Columns F n → PC → CallInputs21 C D) (store : Store)
    (observe : CallResult21 → Publication Pi K)
    (T : Columns F n) (pc : PC) : Tree (↥AD) State (Publication Pi K) N :=
  observationTree29 (ComposeP.recode AD anchor) observe
    (observe ⟨store,.exhausted,[]⟩) N (honestCallGuarded21 (inputs T pc) store)

theorem toTree_fresh29 {A O Z : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : Program Bytes State O) (c : Cache A State)
    (u : Fin n → State) (sigma : ↥S → State) :
    fresh S (observationTree29 encode observe cut n p) c u sigma =
      tapeEval29 S encode observe cut n p c u sigma :=
  ComposeP.toTree_fresh S encode mode29 observe cut n p c u sigma

/-- Alias requires renew; this holds for every cache and every tape. -/
theorem never_alias29 {A O Z : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : Program Bytes State O) (c : Cache A State)
    (u : Fin n → State) (sigma : ↥S → State) :
    (tapeEval29 S encode observe cut n p c u sigma).aliased = false := by
  unfold tapeEval29
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done o => exact ih (.done o) c (Fin.tail u)
    | ask a k =>
      simp only [ComposeP.tapeEval, mode29, show Mode.cache ≠ .renew from (by intro h; cases h), decide_false,
        Bool.and_false, Bool.false_and, Bool.false_or]
      exact ih _ _ (Fin.tail u)

/-- The named bad event is empty for the corrected program family. -/
theorem off_Alias29 {A O Z PC : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : PC → Program Bytes State O) (x : Space A State PC n) :
    ¬ PrivacyGame.Chain.Alias S (fun pc => observationTree29 encode observe cut n (p pc)) x := by
  unfold PrivacyGame.Chain.Alias freshRun
  rw [toTree_fresh29,never_alias29]
  exact Bool.noConfusion

/-- Constructed from first-touch values retained in the final cache. Unread
nonshared values use zero; shared values use sigma. Cache hits never overwrite
an earlier nonshared answer, by fresh_preserves25 and never_alias29. -/
def firstTouchHash29 {A O : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) : A → State :=
  PrivacyGame.Chain.complete (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache
    (fun a => if ha : a ∈ S then sigma ⟨a,ha⟩ else zero)

/-- Native output and all receipts on EVERY tape, using the constructed Hash.
The budget is the existing native all-Hash bound, not a fresh-branch premise. -/
theorem tapeEval_native29 {A O : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State)
    (bounded : ∀ H : A → State, (eval (fun a => H (encode a)) p).1.length ≤ n) :
    (eval (fun a => firstTouchHash29 S encode n p cut u sigma (encode a)) p).2 =
      (tapeEval29 S encode id cut n p (fun _ => none) u sigma).output := by
  let r := tapeEval29 S encode id cut n p (fun _ => none) u sigma
  have hc : SharedCache25 S sigma r.cache := by
    unfold r tapeEval29
    rw [← ComposeP.toTree_fresh]
    exact fresh_shared_cache25 S _ _ u sigma (by intro a ha b hb; cases hb)
  apply tapeEval_eval25 S encode mode29 n p cut u sigma
    (firstTouchHash29 S encode n p cut u sigma) _ _
    (never_alias29 S encode id cut n p (fun _ => none) u sigma)
    (bounded _)
  · intro a ha
    cases he : r.cache a with
    | none => simp [firstTouchHash29,PrivacyGame.Chain.complete,show
        (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a = none from he,ha]
    | some b =>
      simpa only [firstTouchHash29,PrivacyGame.Chain.complete,show
        (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a = some b from he,
        Option.getD_some] using hc a ha b he
  · intro a b hb
    change (r.cache a).getD _ = b
    change r.cache a = some b at hb
    rw [hb]
    rfl

theorem fresh_call29 {A C D : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (s : CallInputs21 C D)
    (store : Store) (n : Nat) (capacity : N_call ≤ n)
    (u : Fin n → State) (sigma : ↥S → State) :
    ∃ H : Hash, (eval H (honestCallGuarded21 s store)).2 =
      (tapeEval29 S encode id ⟨store,.exhausted,[]⟩ n
        (honestCallGuarded21 s store) (fun _ => none) u sigma).output := by
  exact ⟨_,tapeEval_native29 S encode n _ _ u sigma
    (fun H => (honestCallGuarded_slots21 (fun a => H (encode a)) s store).trans capacity)⟩

/-- Replacement for fresh_call_off_Alias25. The former off-Alias premise
is unnecessary; the equality holds on the entire game space. -/
theorem fresh_call_off_Alias29 {A C D : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (s : CallInputs21 C D)
    (store : Store) (n : Nat) (capacity : N_call ≤ n)
    (x : Space A State Unit n) :
    ∃ H : Hash, (eval H (honestCallGuarded21 s store)).2 =
      (tapeEval29 S encode id ⟨store,.exhausted,[]⟩ n
        (honestCallGuarded21 s store) (fun _ => none)
        x.2.2 (sharedContext S x.1)).output :=
  fresh_call29 S encode s store n capacity x.2.2 (sharedContext S x.1)

/- 26's block with cache mode in every mode-bearing field. The numeric chain
is polymorphic in the query tree and is reused unchanged. The records field is
still retained in its old off-Alias syntax; never_alias29 makes it all-tape.
No concrete factor or records instance is supplied by packaging these fields. -/
attribute [local irreducible] PTOP.PrivacyGame.Chain.weight PTOP.PrivacyGame.SameLaw

structure ComposeObligations29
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
    ComposeP.toTree (ComposeP.recode D anchor) (fun _ => .cache) observe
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
    (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .cache) id
      (PVSim.Causal.CallResult21.mk store .exhausted []) N
      (PVSim.Causal.honestCallGuarded21 (inputs T0 z.1) store)
      (fun _ => none) z.2 sigma).aliased = false →
    r ∈ (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .cache) id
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
theorem compose_bound29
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
    (o : ComposeObligations29 pivot (Rest:=Rest) (Car:=Car) (Leak:=Leak) (ARest:=ARest)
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


/-- Cache-only position sampling is exactly the consistent cached reader.
Every cache hit discards its chronological tape cell. -/
theorem cached_reader29 {A O Z : Type} [Fintype A]
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : Program Bytes State O) (c : Cache A State) (u : Fin n → State)
    (H : A → State) :
    cached (observationTree29 encode observe cut n p) c u H =
      let r := tapeEval29 (∅ : Finset A) encode observe cut n p c u (fun _ => zero)
      (r.output,r.cache) := by
  unfold observationTree29 tapeEval29
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done o => exact ih (.done o) c (Fin.tail u)
    | ask a k =>
      simp only [ComposeP.toTree,mode29,cached,ComposeP.tapeEval,
        Finset.notMem_empty,show Mode.cache ≠ .renew from (by intro h; cases h),
        show Mode.cache ≠ .base from (by intro h; cases h),
        ↓reduceIte,decide_false]
      exact ih _ _ (Fin.tail u)

/-- True lazy-sampling law, with the ADDRESS-indexed oracle as its roles.
It includes cache collisions and marginalizes unused chronological cells.
It makes no claim that address roles form independent received attempt slices. -/
theorem lazy_sampling_address_law29 {A O Z : Type} [Fintype A]
    (encode : Bytes → A) (observe : O → Z) (cut : Z) (n : Nat)
    (p : Program Bytes State O) (test : Z → ℚ) :
    average (fun u : Fin n → State => test
      (tapeEval29 (∅ : Finset A) encode observe cut n p
        (fun _ => none) u (fun _ => zero)).output) =
    average (fun H : A → State => test
      (real (observationTree29 encode observe cut n p) H)) := by
  have h := cached_expectation (observationTree29 encode observe cut n p)
    (fun _ => none) (fun z : Z × (A → State) => test z.1)
  simp only [complete_none,cachedView,cached_reader29,average_const] at h
  exact h.symm

/-- The algebraic product split from 28 remains valid; it does not establish
that its independent coordinates equal all the received attempt answers. -/
def role_split29 {Ans IC IJ IR : Type} :
    _root_.Equiv (Role28 IC IJ IR → Ans)
      (Fin 8 → AttemptTape26 (IC → Ans) (IJ → Ans) (IR → Ans)) := role_split28

section RoleBoundary

/-- The former two-renew witness now agrees with its first-touch reader. -/
def repeated29 {Ans : Type} : Tree Unit Ans (Ans × Ans) 2 :=
  .ask .cache () fun a => .ask .cache () fun b => .done (a,b)

theorem first_touch_alignment29 {Ans : Type} [Fintype Ans] [Nonempty Ans]
    (u : Fin 2 → Ans) :
    (fresh (∅ : Finset Unit) repeated29 (fun _ => none) u
      (fun _ => Classical.choice inferInstance)).output = (u 0,u 0) := by
  simp [repeated29,fresh]

/-- Receipt-level model of two seed/stream heads. Seed addresses are distinct;
expansion addresses are selected by their received seeds, as in nextCode.
There are four occurrence roles but only three first touches when seeds match.
The later stream role is unused in the cache-aware role reader. -/
def collidingSeeds29 : Tree (Fin 2 ⊕ Bool) Bool ((Bool × Bool) × (Bool × Bool)) 4 :=
  .ask .cache (.inl 0) fun s => .ask .cache (.inr s) fun a =>
    .ask .cache (.inl 1) fun t => .ask .cache (.inr t) fun b =>
      .done ((s,a),(t,b))

theorem colliding_seeds_no_alias29 (u : Fin 4 → Bool) :
    (fresh (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
      (fun _ => none) u (fun _ => false)).aliased = false := by
  simp [collidingSeeds29,fresh]

def cacheHeads29 (u : Fin 4 → Bool) :=
  (fresh (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
    (fun _ => none) u (fun _ => false)).output

def incompatible29 (r : (Bool × Bool) × (Bool × Bool)) : Prop :=
  r.1.1 = r.2.1 ∧ r.1.2 ≠ r.2.2

/-- This forbidden event has mass zero on every consistent cache reader. -/
theorem cache_heads_consistent29 (u : Fin 4 → Bool) :
    ¬ incompatible29 (cacheHeads29 u) := by
  simp only [cacheHeads29,collidingSeeds29,fresh]
  simp [incompatible29,Function.update_apply]
  intro h
  simp [h]

theorem cache_heads_mass29 :
    mass (uniform : (Fin 4 → Bool) → ℚ)
      (fun u => incompatible29 (cacheHeads29 u)) = 0 := by
  rw [mass_uniform_average]
  simp only [cache_heads_consistent29,ite_false]
  exact average_const 0

/-- Independent attempt slices do not check whether the expansion address was
already queried by an earlier attempt. Their event mass is positive. -/
theorem independent_heads_mass29 :
    mass (uniform : ((Bool × Bool) × (Bool × Bool)) → ℚ) incompatible29 = 1/4 := by
  rw [mass_uniform_average]
  simp only [incompatible29,average_prod]
  unfold average
  simp only [Fintype.sum_bool,Fintype.card_bool]
  norm_num

/-- Small collision obstruction to the receipt-preserving independent-role
factor. This does NOT refute a cache-aware role reader: that reader must ignore
the later stream coordinate on the equal-seed branch. -/
theorem independent_factor_false29 :
    ¬ SameLaw (uniform : (Fin 4 → Bool) → ℚ) cacheHeads29
      (uniform : ((Bool × Bool) × (Bool × Bool)) → ℚ) id := by
  intro law
  have h := law_event law incompatible29
  rw [cache_heads_mass29] at h
  change (0:ℚ) = mass uniform incompatible29 at h
  rw [independent_heads_mass29] at h
  norm_num at h

/-- The actual source sampler's first refill asks this exact expansion
address. There is no attempt identifier in it. -/
theorem nextCode_head29 (source : Bool) (seed : State) :
    ∃ k : State → Program Bytes State (Nat × Cursor × PVSim.Prelude.Trace),
      nextCode source seed initial =
        .ask (ExtraFrame.expand source seed 0).address k := by
  simp only [nextCode,initial,askAll,answerAt,List.getElem?_cons_zero,
    Option.getD_some]
  exact ⟨_,rfl⟩

/-- This is a source-address equality, even for different attempt/nonce
contexts. The seed and counter alone name the stream coordinate. -/
theorem expand_same_seed29 (source : Bool) (s t : State) (same : s = t) (j : Nat) :
    (ExtraFrame.expand source s j).address = (ExtraFrame.expand source t j).address := by
  rw [same]

/-- Exact failure of the proposed all-tape received-J alignment. Answers17 is
the existing attachment needed to apply received_fixed17 to each attempt.
With equal seeds two arbitrary independent stream slices cannot both be the
received oracle answers, even at counter zero. -/
theorem no_independent_stream_alignment29 (source : Bool) (seed : State)
    (n : Nat) (hn : 0 < n) (a b : Fin n → SerialSampler.Answer)
    (different : a ⟨0,hn⟩ ≠ b ⟨0,hn⟩) :
    ¬ ∃ H : Hash,
      ComposeArithmetic17P.Answers17 H source seed n a ∧
      ComposeArithmetic17P.Answers17 H source seed n b := by
  rintro ⟨H,ha,hb⟩
  exact different ((ha ⟨0,hn⟩).symm.trans (hb ⟨0,hn⟩))

/-- The conflicting role slices exist over the native 32-byte State carrier.
Only one counter per stream is needed. -/
theorem native_stream_witness29 (source : Bool) (seed : State) :
    ∃ a b : Fin 1 → SerialSampler.Answer, ¬ ∃ H : Hash,
      ComposeArithmetic17P.Answers17 H source seed 1 a ∧
      ComposeArithmetic17P.Answers17 H source seed 1 b := by
  let a : Fin 1 → SerialSampler.Answer := fun _ => fun _ => 0
  let b : Fin 1 → SerialSampler.Answer := fun _ => fun _ => 1
  refine ⟨a,b,no_independent_stream_alignment29 source seed 1 (by omega) a b ?_⟩
  intro h
  have hi := congrFun h (0 : Fin 32)
  have hv := congrArg Fin.val hi
  change (0 : Nat) = 1 at hv
  omega

/-- Smallest counterexample to direct stream-slice attachment: two actual
expansion reads, one shared seed and one counter. No native arithmetic or
successful publication is assumed. All-cache keeps the first answer and its
Alias flag stays false. -/
theorem expansion_cache_witness29 {A : Type} [Fintype A]
    (encode : Bytes → A) (source : Bool) (seed : State) (a b : State) :
    let addr := (ExtraFrame.expand source seed 0).address
    let u : Fin 2 → State := fun i => if i = 0 then a else b
    let r := tapeEval29 (∅ : Finset A) encode id (a,a) 2
      (repeatedRead25 addr) (fun _ => none) u (fun _ => zero)
    r.output = (a,a) ∧ r.aliased = false := by
  simp [tapeEval29,mode29,ComposeP.tapeEval,repeatedRead25,Fin.tail]

end RoleBoundary

/- Stop boundary: cache-only lazy sampling and all-tape native transport are
valid. Independent RECEIVED attempt tapes are a different assertion.
nextCode_head29 and no_independent_stream_alignment29 locate its failure in
actual expansion reads: equal seeds in different attempts address the same
stream. A cache-aware role reader assigns the second occurrence no first-touch
role and ignores its independent J coordinate. The existing stoppedAttempt22
instead applies joint to that J coordinate. Direct received-J identification
on all tapes therefore cannot be used to attach its factor/records fields.

The two-head source witness is minimal in reads for inconsistent received
answers; one read has no reuse constraint. The four-read Boolean witness also
samples the two seeds at DISTINCT seed addresses and gives a law obstruction:
the seed-equal/stream-unequal event has cache mass 0 and independent mass 1/4,
while Alias is false on every tape. No whole-call output-law impossibility
for every possible alternative decoder or interface is claimed.

This is a stop finding for the requested direct independent role/received
alignment, not a refutation of cache-aware first-touch reindexing. No concrete
source-role assignment or full Fin8 product-law attachment has been supplied.
No cOf29, issued29 or records_value_instance29 is declared. The 27 native law
at actual received coordinates remains available through fresh_call29, but
is not promoted to a law at independent global coordinates.

A repair must account for cross-role address reuse: either retain it in a
cache-aware dependent attempt law and establish its privacy approximation,
or charge a separate cross-role collision event while preserving intentional
reuse. The existing Alias event, now empty, does not supply that charge.
No source change, new entropy assumption, extra numeric loss, or weakening of
the requested bound is silently made here. All public, representation and
native-transcription premises from 27 remain unchanged.
-/

end PTOP.ComposeMemo29P

#print axioms PTOP.ComposeMemo29P.mode29
#print axioms PTOP.ComposeMemo29P.observationTree29
#print axioms PTOP.ComposeMemo29P.tapeEval29
#print axioms PTOP.ComposeMemo29P.programFamily29
#print axioms PTOP.ComposeMemo29P.toTree_fresh29
#print axioms PTOP.ComposeMemo29P.never_alias29
#print axioms PTOP.ComposeMemo29P.off_Alias29
#print axioms PTOP.ComposeMemo29P.firstTouchHash29
#print axioms PTOP.ComposeMemo29P.tapeEval_native29
#print axioms PTOP.ComposeMemo29P.fresh_call29
#print axioms PTOP.ComposeMemo29P.compose_bound29
#print axioms PTOP.ComposeMemo29P.cached_reader29
#print axioms PTOP.ComposeMemo29P.lazy_sampling_address_law29
#print axioms PTOP.ComposeMemo29P.role_split29
#print axioms PTOP.ComposeMemo29P.repeated29
#print axioms PTOP.ComposeMemo29P.first_touch_alignment29
#print axioms PTOP.ComposeMemo29P.collidingSeeds29
#print axioms PTOP.ComposeMemo29P.cacheHeads29
#print axioms PTOP.ComposeMemo29P.incompatible29
#print axioms PTOP.ComposeMemo29P.cache_heads_consistent29
#print axioms PTOP.ComposeMemo29P.cache_heads_mass29
#print axioms PTOP.ComposeMemo29P.independent_heads_mass29
#print axioms PTOP.ComposeMemo29P.independent_factor_false29
#print axioms PTOP.ComposeMemo29P.nextCode_head29
#print axioms PTOP.ComposeMemo29P.expand_same_seed29
#print axioms PTOP.ComposeMemo29P.no_independent_stream_alignment29
#print axioms PTOP.ComposeMemo29P.native_stream_witness29
#print axioms PTOP.ComposeMemo29P.expansion_cache_witness29
#print axioms PTOP.ComposeMemo29P.ComposeObligations29.mk

#print axioms PTOP.ComposeMemo29P.fresh_call_off_Alias29
#print axioms PTOP.ComposeMemo29P.colliding_seeds_no_alias29
