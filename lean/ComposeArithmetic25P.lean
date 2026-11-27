import ComposeArithmetic24P
import TracePhysFixtureP
/- Pass 36 pivot port of lean/ComposeArithmetic25.lean (sha256 218abe3f1cabadcb): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Receipt attachment audit for one transaction. Two charts are retained.
Stopped at the exact legacy consumer boundary; the whole byte receipt remains
open. No emitted source is edited. The nominal layout conversion below has inverse
laws; it does not assert equality of separately declared inductive types. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic25P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
local infix:25 " ≃ₑ " => _root_.Equiv

section Layout
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

/-- Verbatim fields give inverse conversions, not nominal type equality. -/
def layoutEquiv25 :
    TracePhysLayoutP.TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) ≃ₑ
    ComposeArithmetic23P.TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) where
  toFun x := ⟨x.phys,x.dependent,x.position,x.columnMajor,x.withinLane,x.paddingOrder,x.paddingIncreasing⟩
  invFun x := ⟨x.phys,x.dependent,x.position,x.columnMajor,x.withinLane,x.paddingOrder,x.paddingIncreasing⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual linking layout, with no free layout argument. -/
def layout25 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) :
    ComposeArithmetic23P.TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) :=
  layoutEquiv25 pivot c (TracePhysLayoutP.layout23 pivot c h hz hc)

theorem layout_phys25 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) : (layout25 pivot c h hz hc).phys = TracePhysP.physEquiv := rfl

/-- The dictionary chart hypothesis is supplied by its rowBits theorem. -/
theorem coefficient_ok25 (base : Subfield F)
    (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive) (hc : TraceReadsP.CountShape c)
    (words : CanonicalWords18 base) (tower : TowerBasis base) (raw : RawWords18)
    (d : TraceLinkP.RawOwn F base) (hd : TraceLinkP.OwnDictionary base c d)
    (l : Fin 10) (j : Fin 1024) :
    coefficient c.order (balancedAt pivot c.inactive (ConcreteSources.aSource base 10
      (sourceEquiv23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) base
        (layout25 pivot c h hz hc) words tower raw).1 (mLane l))) j =
    s2Conversion23 c base d (fun k => balancedAt pivot c.inactive (ConcreteSources.aSource base 10
      (sourceEquiv23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) base
        (layout25 pivot c h hz hc) words tower raw).1 (mLane l)) (TracePhysP.physEquiv k)) j := by
  exact coefficient_ok23 pivot c base (TraceModelP.elig pivot c) (TraceModelP.depR pivot c)
    (layout25 pivot c h hz hc) words tower raw d hd (TracePhysP.dictionary_phys c base d hd).symm l j

theorem layout_attached25 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) :
    (layoutEquiv25 pivot c).symm (layout25 pivot c h hz hc) = TracePhysLayoutP.layout23 pivot c h hz hc := rfl

/-- The physical coefficient index is the linking lane's S2 permutation. -/
theorem coefficient_index25 (base : Subfield F) (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base c d) (j : Fin 1024) :
    (TracePhysP.physEquiv.symm (c.order j)).val = TraceLinkP.s2Row j.val :=
  TracePhysP.dictionary_s2 c base d hd j

/-- One joint witness supplies every retained placement/selector premise.
ADDED premise `hpi : pivot ∈ R0P.copyInactiveRows.image physicalRow` (the fixture pivot is itself an
inactive row of the 810-row set; same premise as TracePhysFixtureP). Balancing-pivot (mask/padding) family. -/
theorem joint_fixture25 (hpi : pivot∈R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    TracePhysP.S2Chart (TracePhysFixtureP.pub pivot) ∧ TraceReadsP.CountShape (TracePhysFixtureP.pub pivot) ∧
    TraceReadsP.SelectedShape pivot (TracePhysFixtureP.pub pivot) ∧ TraceReadsP.TerminalShape pivot (TracePhysFixtureP.pub pivot) ∧
    pivot ∉ (TracePhysFixtureP.pub pivot).inactive := by
  have h := TracePhysFixtureP.public_satisfier pivot hpi
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
/-- The joint fixture inhabits the ORIGINAL composition layout type.
ADDED premise `hpi` (see joint_fixture25). -/
def fixture_layout25 (hpi : pivot∈R0P.copyInactiveRows.image TraceModelP.physicalRow) : ComposeArithmetic23P.TraceLayoutObligation23 pivot (TracePhysFixtureP.pub pivot)
    (TraceModelP.elig pivot (TracePhysFixtureP.pub pivot)) (TraceModelP.depR pivot (TracePhysFixtureP.pub pivot)) :=
  layoutEquiv25 pivot (TracePhysFixtureP.pub pivot) (TracePhysFixtureP.layout_instance23 pivot hpi)

end Layout

section Fresh
open PrivacyGame PrivacyGame.Chain

/-- Shared cache compatibility, needed only while proving the induction. -/
def SharedCache25 {A B : Type} (S : Finset A) (sigma : ↥S → B) (c : Cache A B) : Prop :=
  ∀ a (ha : a ∈ S) b, c a = some b → b = sigma ⟨a,ha⟩

theorem shared_cache_update25 {A B : Type}
    (S : Finset A) (sigma : ↥S → B) (c : Cache A B)
    (hc : SharedCache25 S sigma c) (a : A) (b : B)
    (hb : ∀ ha : a ∈ S, b = sigma ⟨a,ha⟩) :
    SharedCache25 S sigma (Function.update c a (some b)) := by
  intro x hx v hv
  by_cases he : x = a
  · subst x
    simp only [Function.update_self,Option.some.injEq] at hv
    subst v
    exact hb hx
  · exact hc x hx v (by simpa [he] using hv)

/-- Off Alias, no existing cache entry changes. Shared reads may repeat;
nonshared renew reads must find no previous entry. -/
theorem fresh_preserves25 {A B Z : Type} [Fintype A]
    (S : Finset A) {n : Nat} (p : PrivacyGame.Chain.Tree A B Z n)
    (c : Cache A B) (u : Fin n → B) (sigma : ↥S → B)
    (hc : SharedCache25 S sigma c)
    (safe : (fresh S p c u sigma).aliased = false) :
    ∀ a b, c a = some b → (fresh S p c u sigma).cache a = some b := by
  induction p generalizing c with
  | done z => exact fun _ _ h => h
  | skip t ih => exact ih c (Fin.tail u) hc safe
  | ask m a k ih =>
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else
      if m = .renew then u 0 else (c a).getD (u 0)
    let c' := Function.update c a (some b)
    have tailSafe : (fresh S (k b) c' (Fin.tail u) sigma).aliased = false :=
      (Bool.or_eq_false_iff.mp safe).2
    have hb : ∀ ha : a ∈ S, b = sigma ⟨a,ha⟩ := by intro ha; simp [b,ha]
    have ih' := ih b c' (Fin.tail u) (shared_cache_update25 S sigma c hc a b hb) tailSafe
    intro x v hv
    change (fresh S (k b) c' (Fin.tail u) sigma).cache x = some v
    apply ih'
    by_cases he : x = a
    · subst x
      have bv : b = v := by
        by_cases hs : a ∈ S
        · exact (hb hs).trans (hc a hs v hv).symm
        · by_cases hm : m = .renew
          · simp [fresh,hs,hm,hv] at safe
          · simp [b,hs,hm,hv]
      simp [c',bv]
    · simpa [c',he] using hv

/-- Shared entries remain compatible, including after repeated shared reads. -/
theorem fresh_shared_cache25 {A B Z : Type} [Fintype A]
    (S : Finset A) {n : Nat} (p : PrivacyGame.Chain.Tree A B Z n)
    (c : Cache A B) (u : Fin n → B) (sigma : ↥S → B)
    (hc : SharedCache25 S sigma c) :
    SharedCache25 S sigma (fresh S p c u sigma).cache := by
  induction p generalizing c with
  | done z => exact hc
  | skip t ih => exact ih c (Fin.tail u) hc
  | ask m a k ih =>
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else
      if m = .renew then u 0 else (c a).getD (u 0)
    exact ih b (Function.update c a (some b)) (Fin.tail u)
      (shared_cache_update25 S sigma c hc a b (by intro ha; simp [b,ha]))

/-- The same fresh answers admit a consistent oracle off Alias. Its values
on unread coordinates are free; the completed final cache fixes read values. -/
theorem fresh_real25 {A B Z : Type} [Fintype A]
    (S : Finset A) {n : Nat} (p : PrivacyGame.Chain.Tree A B Z n)
    (c : Cache A B) (u : Fin n → B) (sigma : ↥S → B) (H : A → B)
    (hc : SharedCache25 S sigma c)
    (shared : ∀ a (ha : a ∈ S), H a = sigma ⟨a,ha⟩)
    (agrees : ∀ a b, (fresh S p c u sigma).cache a = some b → H a = b)
    (safe : (fresh S p c u sigma).aliased = false) :
    real p H = (fresh S p c u sigma).output := by
  induction p generalizing c with
  | done z => rfl
  | skip t ih => exact ih c (Fin.tail u) hc agrees safe
  | ask m a k ih =>
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else
      if m = .renew then u 0 else (c a).getD (u 0)
    let c' := Function.update c a (some b)
    have tailSafe : (fresh S (k b) c' (Fin.tail u) sigma).aliased = false :=
      (Bool.or_eq_false_iff.mp safe).2
    have hb : ∀ ha : a ∈ S, b = sigma ⟨a,ha⟩ := by intro ha; simp [b,ha]
    have compat := shared_cache_update25 S sigma c hc a b hb
    have hab : H a = b := by
      apply agrees a b
      exact fresh_preserves25 S (k b) c' (Fin.tail u) sigma compat tailSafe a b
        (by simp [c'])
    change real (k (H a)) H = _
    rw [hab]
    exact ih b c' (Fin.tail u) compat agrees tailSafe

/-- Finite dictionary and read-budget transport to the existing evaluator.
The entire output is equal, including a call's attempt receipts and reads.
There is no equality claim on aliased renew branches. -/
theorem tapeEval_eval25 {A O : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (mode : Bytes → Mode)
    (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) (H : A → State)
    (shared : ∀ a (ha : a ∈ S), H a = sigma ⟨a,ha⟩)
    (agrees : ∀ a b,
      (ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma).cache a = some b → H a = b)
    (safe : (ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma).aliased = false)
    (bound : (eval (fun a => H (encode a)) p).1.length ≤ n) :
    (eval (fun a => H (encode a)) p).2 =
      (ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma).output := by
  change id (eval (fun a => H (encode a)) p).2 = _
  rw [← ComposeP.toTree_real encode mode id cut n p H bound]
  rw [← ComposeP.toTree_fresh] at agrees safe ⊢
  exact fresh_real25 S _ _ u sigma H (by intro a ha b hb; cases hb) shared agrees safe
/-- Construct the consistent oracle from the final cache. The only execution
bound is the existing all-Hash read bound; no fresh-branch bound is postulated. -/
theorem tapeEval_native25 {A O : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (mode : Bytes → Mode)
    (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State)
    (safe : (ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma).aliased = false)
    (bounded : ∀ H : A → State, (eval (fun a => H (encode a)) p).1.length ≤ n) :
    ∃ H : A → State,
      (eval (fun a => H (encode a)) p).2 =
        (ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma).output := by
  let r := ComposeP.tapeEval S encode mode id cut n p (fun _ => none) u sigma
  let baseline : A → State := fun a => if ha : a ∈ S then sigma ⟨a,ha⟩ else PVSim.Causal.zero
  let H : A → State := PrivacyGame.Chain.complete r.cache baseline
  have hc : SharedCache25 S sigma r.cache := by
    unfold r
    rw [← ComposeP.toTree_fresh]
    exact fresh_shared_cache25 S _ _ u sigma (by intro a ha b hb; cases hb)
  refine ⟨H,tapeEval_eval25 S encode mode n p cut u sigma H ?_ ?_ safe (bounded H)⟩
  · intro a ha
    cases he : r.cache a with
    | none => simp [H,PrivacyGame.Chain.complete,he,baseline,ha]
    | some b => simpa [H,PrivacyGame.Chain.complete,he] using hc a ha b he
  · intro a b hb
    change (r.cache a).getD (baseline a) = b
    change r.cache a = some b at hb
    rw [hb]
    rfl

/-- Receipt membership, result and index transport for the actual 21 call. -/
theorem fresh_call_receipts25 {A C D : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (s : CallInputs21 C D)
    (store : Store) (n : Nat) (capacity : N_call ≤ n)
    (u : Fin n → State) (sigma : ↥S → State)
    (safe : (ComposeP.tapeEval S encode (fun _ => .renew) id
      ⟨store,.exhausted,[]⟩ n (honestCallGuarded21 s store) (fun _ => none) u sigma).aliased = false) :
    ∃ H : Hash,
      (eval H (honestCallGuarded21 s store)).2 =
        (ComposeP.tapeEval S encode (fun _ => .renew) id
          ⟨store,.exhausted,[]⟩ n (honestCallGuarded21 s store) (fun _ => none) u sigma).output := by
  obtain ⟨H,he⟩ := tapeEval_native25 S encode (fun _ => .renew) n
    (honestCallGuarded21 s store) ⟨store,.exhausted,[]⟩ u sigma safe
    (fun H => (honestCallGuarded_slots21 (fun a => H (encode a)) s store).trans capacity)
  exact ⟨fun a => H (encode a),he⟩

/-- The previous receipt transport with the theory's named Alias event. -/
theorem fresh_call_off_Alias25 {A C D : Type} [Fintype A]
    (S : Finset A) (encode : Bytes → A) (s : CallInputs21 C D)
    (store : Store) (n : Nat) (capacity : N_call ≤ n)
    (x : Space A State Unit n)
    (off : ¬ PrivacyGame.Chain.Alias S (fun _ : Unit => ComposeP.toTree encode (fun _ => .renew) id
      (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)) x) :
    ∃ H : Hash, (eval H (honestCallGuarded21 s store)).2 =
      (ComposeP.tapeEval S encode (fun _ => .renew) id
        ⟨store,.exhausted,[]⟩ n (honestCallGuarded21 s store) (fun _ => none)
        x.2.2 (sharedContext S x.1)).output := by
  apply fresh_call_receipts25 S encode s store n capacity x.2.2 (sharedContext S x.1)
  have hf := ComposeP.toTree_fresh S encode (fun _ => .renew) id
    (CallResult21.mk store .exhausted []) n (honestCallGuarded21 s store)
    (fun _ => none) x.2.2 (sharedContext S x.1)
  unfold PrivacyGame.Chain.Alias freshRun at off
  rw [hf] at off
  cases he : (ComposeP.tapeEval S encode (fun _ => .renew) id
      ⟨store,.exhausted,[]⟩ n (honestCallGuarded21 s store) (fun _ => none)
      x.2.2 (sharedContext S x.1)).aliased with
  | false => rfl
  | true => exact False.elim (off he)

/-- Smallest repeated-address witness: renew answers need not be consistent. -/
def repeatedRead25 (a : Bytes) : Program Bytes State (State × State) :=
  .ask a (fun b => .ask a (fun b' => .done (b,b')))

theorem repeated_native25 (a : Bytes) (H : Hash) :
    (eval H (repeatedRead25 a)).2 = (H a,H a) := rfl

theorem repeated_fresh25 (a : Bytes) (b c : State) :
    let u : Fin 2 → State := fun i => if i = 0 then b else c
    let r := ComposeP.tapeEval (∅ : Finset Unit) (fun _ => ()) (fun _ => .renew) id (b,b)
      2 (repeatedRead25 a) (fun _ => none) u (fun _ => PVSim.Causal.zero)
    r.output = (b,c) ∧ r.aliased = true := by
  simp [ComposeP.tapeEval,repeatedRead25,Fin.tail]

theorem repeated_memo25 (a : Bytes) (b c : State) :
    let u : Fin 2 → State := fun i => if i = 0 then b else c
    let r := ComposeP.tapeEval (∅ : Finset Unit) (fun _ => ()) (fun _ => .cache) id (b,b)
      2 (repeatedRead25 a) (fun _ => none) u (fun _ => PVSim.Causal.zero)
    r.output = (b,b) ∧ r.aliased = false := by
  simp [ComposeP.tapeEval,repeatedRead25,Fin.tail]

theorem repeated_no_native25 (a : Bytes) (b c : State) (different : b ≠ c) :
    ¬ ∃ H : Hash, (eval H (repeatedRead25 a)).2 = (b,c) := by
  rintro ⟨H,he⟩
  exact different ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))

end Fresh

section Sampler
open ComposeArithmetic17P

/-- The complete fixed stream answers of THIS evaluator. This includes free
unread suffixes, and makes no independence or product-law assertion. -/
def streamTape25 (H : Hash) (source : Bool) (seed : State) (n : Nat) :
    Fin n → SerialSampler.Answer := fun j => block17 H source seed j.val

/-- Direct material acceptance attaches both retained lists to their streams. -/
theorem material_accepted25 (H : Hash) (enc : Encoder) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (r : Ready)
    (accepted : (material H enc w ctx sec store).outcome = .Accepted r) :
    (stream H false (maskSeedOf17 H ctx sec) 21375 initial).value = some r.maskWords ∧
    (stream H true (dSeedOf17 H ctx sec) 4096 initial).value = some r.dWords ∧
    r.payload = enc w ⟨r.maskWords⟩ r.dWords := by
  unfold material at accepted
  cases hm : (stream H false (maskSeedOf17 H ctx sec) 21375 initial).value with
  | none => simp only [maskSeedOf17] at hm; simp [hm] at accepted
  | some ms =>
    cases hd : (stream H true (dSeedOf17 H ctx sec) 4096 initial).value with
    | none =>
      simp only [maskSeedOf17] at hm
      simp only [dSeedOf17] at hd
      simp [hm,hd] at accepted
    | some ds =>
      have hm' := hm
      have hd' := hd
      simp only [maskSeedOf17] at hm'
      simp only [dSeedOf17] at hd'
      simp only [hm',hd'] at accepted
      cases accepted
      exact ⟨rfl,rfl,rfl⟩

/-- The sampler part of the receipt attachment, without TapeReceipt24.
Both a/b coordinates are decoded from this one actual pair of streams. -/
theorem material_joint25 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets)
    (store : Store) (r : Ready) (accepted : (material H enc w ctx sec store).outcome = .Accepted r)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    ∃ p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g),
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
        (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) nMask nD
        (streamTape25 H false (maskSeedOf17 H ctx sec) nMask,
          streamTape25 H true (dSeedOf17 H ctx sec) nD) = some p ∧
      readySources23 pivot g base layout words tower (restrictReady21 r) = some p := by
  obtain ⟨hmr,hdr,_⟩ := material_accepted25 H enc w ctx sec store r accepted
  have mask := received_fixed17 H false (maskSeedOf17 H ctx sec) 21375 nMask
    (streamTape25 H false (maskSeedOf17 H ctx sec) nMask) hm (fun _ => rfl)
  have ds := received_fixed17 H true (dSeedOf17 H ctx sec) 4096 nD
    (streamTape25 H true (dSeedOf17 H ctx sec) nD) hd (fun _ => rfl)
  rw [ComposeArithmetic15P.receivedSampler_eval15,hmr] at mask
  rw [ComposeArithmetic15P.receivedSampler_eval15,hdr] at ds
  cases hma : SerialSampler.answerOut 16 21375 nMask
      (streamTape25 H false (maskSeedOf17 H ctx sec) nMask) with
  | none => simp only [hma,Option.map_none,reduceCtorEq] at mask
  | some m =>
    cases hda : SerialSampler.answerOut 16 4096 nD
        (streamTape25 H true (dSeedOf17 H ctx sec) nD) with
    | none => simp only [hda,Option.map_none,reduceCtorEq] at ds
    | some d =>
      have hmw : r.maskWords = List.ofFn (fun i => (m i).val) := by simpa only [hma,Option.map_some,Option.some.injEq] using mask
      have hdw : r.dWords = List.ofFn (fun i => (d i).val) := by simpa only [hda,Option.map_some,Option.some.injEq] using ds
      let raw : RawWords18 := (m,d)
      have hr : receivedPair18 (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) nMask nD
          (streamTape25 H false (maskSeedOf17 H ctx sec) nMask,
            streamTape25 H true (dSeedOf17 H ctx sec) nD) = some raw := by
        rw [receivedPair_eq18 _ _ _ _ hm hd bm bd]
        simp [SerialSampler.pairSampler,hma,hda,raw]
      refine ⟨(jointEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower raw).1,?_,?_⟩
      · simp only [jointOf23,SerialSampler.forget,hr,Option.map_some]
      · change readySources23 pivot g base layout words tower ⟨r.payload,r.maskWords,r.dWords⟩ = _
        rw [hmw,hdw]
        exact ready_words23 pivot g base layout words tower raw r.payload
/-- Same material receipt with the linking layout installed, no layout
parameter or physical/coefficient equality premise. -/
theorem material_joint_layout25 {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (shape : TraceModelP.PublicShape pivot g) (zeroExcluded : pivot ∉ g.inactive)
    (count : TraceReadsP.CountShape g) (words : CanonicalWords18 base) (tower : TowerBasis base)
    (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets)
    (store : Store) (r : Ready) (accepted : (material H enc w ctx sec store).outcome = .Accepted r)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    ∃ p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g),
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (layout25 pivot g shape zeroExcluded count) words tower
        (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) nMask nD
        (streamTape25 H false (maskSeedOf17 H ctx sec) nMask,
          streamTape25 H true (dSeedOf17 H ctx sec) nD) = some p ∧
      readySources23 pivot g base (layout25 pivot g shape zeroExcluded count) words tower
        (restrictReady21 r) = some p :=
  material_joint25 pivot g base (layout25 pivot g shape zeroExcluded count) words tower
    H enc w ctx sec store r accepted nMask nD hm hd bm bd

end Sampler


section ExactConsumerBoundary

/-- The legacy adapter drops the two guards. This is an observable result
mismatch, already at a single reached post-query continuation. -/
theorem legacy_guard_obstruction25 {C D : Type} (s : CallInputs21 C D)
    (c : PublicChallenges7) (pub : Publication)
    (traceRefuses : s.traceGuard c = false) (publicPasses : s.publicCheck c = true) :
    legacyOutcome21 (postQuery21 s c pub) = .refused .publicGuard ∧
    (if (backbone21 s).pass c then AttemptOutcome7.published pub else .refused .publicGuard) = .published pub ∧
    legacyOutcome21 (postQuery21 s c pub) ≠
      (if (backbone21 s).pass c then AttemptOutcome7.published pub else .refused .publicGuard) := by
  simp [postQuery21,traceRefuses,legacyOutcome21,backbone21,publicPasses]

/-- A bijection onto two independent copies cannot feed them the SAME joint
tape. This is the exact obstruction to reusing the old separate-TA/TB split
as a diagonal split of the jointly received sampler. It does not rule out a
new, genuinely different factorization, which is not supplied here. -/
theorem no_diagonal_split25 {Z TC J TR : Type} [Nonempty TC] [Nonempty TR]
    (j0 j1 : J) (different : j0 ≠ j1)
    (split : Z ≃ₑ (Fin 8 → T1AssemblyPivot.AttemptTape TC J J TR)) :
    ¬ (∀ z i, (split z i).2.1 = (split z i).2.2.1) := by
  intro diagonal
  let target : Fin 8 → T1AssemblyPivot.AttemptTape TC J J TR :=
    fun _ => (Classical.choice inferInstance,j0,j1,Classical.choice inferInstance)
  obtain ⟨z,hz⟩ := split.surjective target
  have bad := diagonal z 0
  rw [hz] at bad
  exact different bad

/-- The actual old retry rule retries helper-public errors; the 21 program
terminates on the same error. This second adapter mismatch is independent of
oracle consistency, source charts and tape allocation. helper23 only emits
activePole, so it is not asserted as an instance23 reachable counterexample. -/
theorem legacy_helper_error25 :
    legacyOutcome21 (semanticFailure21 (.helper .publicError)) =
      .privateCheckFailed .missingData ∧
    semanticFailure7 (.helper .publicError) = .refused .helperPublic := by
  constructor <;> rfl

/-
STOP / exact field audit:
CausalWitness20P.ComposeObligations20.records_value (lines 868--886) quantifies
AttemptReceipt7 from honestCallGuarded14m and has inputs : CallInputs7. Its
split is onto Fin K → TC × TA × TB × TR, using DIFFERENT TA and TB coordinates.
instance23 has CallInputs21; it includes traceGuard and guard4; the honest call
returns AttemptReceipt21. backbone21 changes the call, as the guard witness
above demonstrates. guarded_call_transfer21 additionally requires
UnchangedCall21; it is not a theorem for every old receipt/fresh tape.
The original field also has no off-Alias premise. repeated_fresh25 and
repeated_no_native25 exclude extending the consistent-Hash transport to all
fresh answers. fresh_call_receipts25 proves precisely the off-Alias join.
This is not an impossibility theorem for a direct fresh arithmetic proof.
No source_receipt25, records_value25, or records_value_field25 is asserted:
material_joint25 discharges the sampler sub-attachment only. The remaining
RecordBytes24 fields have NOT been removed. A new 21/joint consumer field or
a separate proof about the legacy 14m call is needed before calling a theorem
at instance23 the exact ComposeObligations20.records_value field.
-/
/-
Premise inventory after this STOP (not a reduced records_value field):
* layout25 has only PublicShape g (last physical row inactive), pivot exclusion,
  and CountShape g (809 inactive rows). fixture_layout25 inhabits the original
  composition type. coefficient_ok25 has no layout or hphys parameter: rowBits
  in OwnDictionary supplies dictionary_phys. OwnDictionary itself is still a
  public-data transcription; its S2 consequence is coefficient_index25.
* TerminalShape/SelectedShape and S2 are jointly inhabited by joint_fixture25;
  all are public source facts, not constraints on draws. Arbitrary supplied
  public data can fail them; attachment to native issued data is still owed.
* geoBase, the query-fibre chart, and selected w26=0 remain public-domain/weight
  facts needed by the whole byte theorem. The layout fixture does not prove
  these additional facts for every issued public. Native domain, selector and
  weight transcriptions remain to attach.
* CanonicalWords18, TowerBasis, rep/ext, and baseLimb remain representation
  hypotheses; arbitrary bijections can fail operation/encoding attachment.
  The sampler subtheorem needs only the stated bijections, not field operations.
* material_joint_layout25 retains only actual material acceptance, the fixed
  capacities and counter bounds. Actual rejection exhaustion can occur; no run
  success or independence is universalized. It identifies THIS H's streams,
  not an equivalence splitting the global fresh tape into independent sources.
* RecordBytes24.h14/hrounds/h25/h26/h27/h28/h29/root/h30/h31/c1/c2/folded remain
  whole-attempt source attachments. Their names in pass24 are
  Semantic14Receipt24, SumcheckReceipt24, ClaimsReceipt24, Endpoint0Receipt24,
  Endpoint1Receipt24, InactiveReceipt24, Round0Receipt24, FoldedRootReceipt24,
  Round1Receipt24, FinalReceipt24, C1HistoryReceipt24, C2HistoryReceipt24,
  FoldedHistoryReceipt24. ChallengeReceipt24 and the full-call TapeReceipt24
  identification also remain. They are proof debts, not cryptographic premises.
  No native violation of these byte equations has been shown.
* member/index/published, typed witness and successful arithmetic/allocation
  branches are per-run conditions. They may fail for actual runs; the theorem
  must not turn them into an all-run success assertion.
* fresh_call_off_Alias25 has the exact off-Alias condition and the old all-Hash
  capacity bound (used via capacity). No fresh all-branch capacity axiom or
  address coverage is needed for this result: it returns a Hash pulled back
  through encode. Intentional nonshared renew rereads can flag Alias on native
  runs even when their answers agree. No alias bound is asserted.
* RoundTrip14m / PublishedBytesJoinResidual24 is untouched. The terminal and
  refusal inventories, factor/independence, carriers, leakage, publication
  coverage and numeric obligations remain as in the preceding reports.
-/
end ExactConsumerBoundary

end PTOP.ComposeArithmetic25P

#print axioms PTOP.ComposeArithmetic25P.layoutEquiv25
#print axioms PTOP.ComposeArithmetic25P.layout25
#print axioms PTOP.ComposeArithmetic25P.layout_phys25
#print axioms PTOP.ComposeArithmetic25P.coefficient_ok25
#print axioms PTOP.ComposeArithmetic25P.layout_attached25
#print axioms PTOP.ComposeArithmetic25P.coefficient_index25
#print axioms PTOP.ComposeArithmetic25P.joint_fixture25
#print axioms PTOP.ComposeArithmetic25P.SharedCache25
#print axioms PTOP.ComposeArithmetic25P.shared_cache_update25
#print axioms PTOP.ComposeArithmetic25P.fresh_preserves25
#print axioms PTOP.ComposeArithmetic25P.fresh_shared_cache25
#print axioms PTOP.ComposeArithmetic25P.fresh_real25
#print axioms PTOP.ComposeArithmetic25P.tapeEval_eval25
#print axioms PTOP.ComposeArithmetic25P.tapeEval_native25
#print axioms PTOP.ComposeArithmetic25P.fresh_call_receipts25
#print axioms PTOP.ComposeArithmetic25P.fresh_call_off_Alias25
#print axioms PTOP.ComposeArithmetic25P.repeatedRead25
#print axioms PTOP.ComposeArithmetic25P.repeated_native25
#print axioms PTOP.ComposeArithmetic25P.repeated_fresh25
#print axioms PTOP.ComposeArithmetic25P.repeated_memo25
#print axioms PTOP.ComposeArithmetic25P.repeated_no_native25
#print axioms PTOP.ComposeArithmetic25P.streamTape25
#print axioms PTOP.ComposeArithmetic25P.material_accepted25
#print axioms PTOP.ComposeArithmetic25P.material_joint25
#print axioms PTOP.ComposeArithmetic25P.legacy_guard_obstruction25
#print axioms PTOP.ComposeArithmetic25P.no_diagonal_split25
#print axioms PTOP.ComposeArithmetic25P.legacy_helper_error25
#check @PTOP.CausalWitness20P.ComposeObligations20.records_value
#print axioms PTOP.ComposeArithmetic25P.fixture_layout25
#print axioms PTOP.ComposeArithmetic25P.material_joint_layout25
