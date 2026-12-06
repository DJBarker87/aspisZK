import AspisPrivacyCertificate50P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate51.lean (sha256 2e77f2c160c23994): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 7 (suffix 51).

PART A (ruling (a), (b)): the PUBLISHED attempt's nonce is part of the extended observation, and the
published attempt's precommit read and attempt-binding read are REPLAY reads (public operands only), so
they are asked by the extended replay and are never Hidden.  Added oracle asks: exactly TWO
(precommit, attempt binding).  The statement read is NOT a third ask: it is the shared anchor read
(sourceShared35 = {anchor}); its answer `pv` enters the replay as the shared-context value.
Q_replay = 1,254 + 2 = 1,256.

PART B (ruling (c)): the premise KeysEntropy51 on the caller-supplied keys (ADDED premise, named) and the
corrected PreAny charge: uniform coordinates (tape, root fills, salt seeds) cost 1/|B| per cell, key
(nonce) coordinates of refused attempts cost 1/2^h per cell.

PART C (ruling (d)): the only way a refused attempt's nonce value reaches a published byte is the
boolean outcome of `reserve`; under pairwise distinct keys that boolean is `true` for every key value. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate51P
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### PART A: the head of the extended replay -/

/-- The published attempt's precommit frame: public operands only (statement bytes, variant, the shared
statement-anchor answer `pv`, and the published nonce). -/
def precommitFrame51 (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) : ExtraFrame :=
  .precommit pub.pubBytes variant pv nonce

/-- The attempt-binding frame: operands are the precommit answer, the anchor answer and the nonce. -/
def bindingFrame51 (H : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) : ExtraFrame :=
  .attemptBinding (PVSim.Prelude.answer H (precommitFrame51 pub variant pv nonce)) pv nonce

/-- The two added replay reads, with their answers. -/
def headReads51 (H : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) :
    List (Bytes × State) :=
  PVSim.Prelude.reads H [precommitFrame51 pub variant pv nonce, bindingFrame51 H pub variant pv nonce]

theorem headReads_eq51 (G : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) :
    headReads51 G pub variant pv nonce =
      [((precommitFrame51 pub variant pv nonce).address,
          G (precommitFrame51 pub variant pv nonce).address),
       ((bindingFrame51 G pub variant pv nonce).address,
          G (bindingFrame51 G pub variant pv nonce).address)] := rfl

theorem headReads_length51 (H : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) :
    (headReads51 H pub variant pv nonce).length = 2 := by
  rw [headReads_eq51]; rfl

/-- The head depends on the oracle only through its answers at the two head addresses. -/
theorem head_simulatable51 (H H' : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (hag : ∀ e ∈ headReads51 H pub variant pv nonce, H e.1 = H' e.1) :
    headReads51 H' pub variant pv nonce = headReads51 H pub variant pv nonce := by
  have h1 : H (precommitFrame51 pub variant pv nonce).address =
      H' (precommitFrame51 pub variant pv nonce).address := by
    exact hag ((precommitFrame51 pub variant pv nonce).address,
      H (precommitFrame51 pub variant pv nonce).address) (by rw [headReads_eq51]; simp)
  have hb : bindingFrame51 H' pub variant pv nonce = bindingFrame51 H pub variant pv nonce := by
    simp only [bindingFrame51, PVSim.Prelude.answer]
    rw [h1]
  have h2 : H (bindingFrame51 H pub variant pv nonce).address =
      H' (bindingFrame51 H pub variant pv nonce).address := by
    exact hag ((bindingFrame51 H pub variant pv nonce).address,
      H (bindingFrame51 H pub variant pv nonce).address) (by rw [headReads_eq51]; simp)
  rw [headReads_eq51 H', headReads_eq51 H, hb, ← h1, ← h2]

/-- The extended replay log: the two head reads of the published attempt, then the opened-path replay of
pass 3 (unchanged). -/
def replayLog51 (H : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (ps : List PubPath39) : List (Bytes × State) :=
  headReads51 H pub variant pv nonce ++ replayLog39 H pub ps

/-- Q_replay of the extended replay: the added asks are exactly two. -/
def qReplay51 (ps : List PubPath39) : Nat := 2 + qReplay39 ps

theorem replayLog_length51 (H : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (ps : List PubPath39) : (replayLog51 H pub variant pv nonce ps).length = qReplay51 ps := by
  simp only [replayLog51, qReplay51, List.length_append, headReads_length51, replayLog_length39]

/-- The real call's replay has 1,254 oracle asks (22 positions x 57); the extended replay has 1,256. -/
theorem qReplay_real51 (ps : List PubPath39) (h : qReplay39 ps = 1254) : qReplay51 ps = 1256 := by
  simp only [qReplay51, h]

/-- replay_simulatable39 re-proved for the extended replay: a function of the publication, the nonce, the
shared anchor answer and the oracle at replay addresses only. -/
theorem replay_simulatable51 (H H' : Hash) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (ps : List PubPath39)
    (hag : ∀ e ∈ replayLog51 H pub variant pv nonce ps, H e.1 = H' e.1) :
    replayLog51 H' pub variant pv nonce ps = replayLog51 H pub variant pv nonce ps := by
  simp only [replayLog51]
  rw [head_simulatable51 H H' pub variant pv nonce
        (fun e he => hag e (List.mem_append_left _ he)),
      replay_simulatable39 H H' pub ps
        (fun e he => hag e (List.mem_append_right _ he))]

/-- Extended observation: publication, the PUBLISHED attempt's nonce, replay log. -/
abbrev Obs51 : Type := (GamePublication × State) × List (Bytes × State)

def toObs48 (o : Obs51) : Obs48 := (o.1.1, o.2)

/-- The observation of a run: a function of (publication, nonce, anchor answer) and the oracle at replay
addresses (replay_simulatable51). -/
def obs51 (H : Hash) (g : GamePublication) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (ps : List PubPath39) : Obs51 :=
  ((g, nonce), replayLog51 H pub variant pv nonce ps)

theorem obs_simulatable51 (H H' : Hash) (g : GamePublication) (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (pv nonce : State) (ps : List PubPath39)
    (hag : ∀ e ∈ replayLog51 H pub variant pv nonce ps, H e.1 = H' e.1) :
    obs51 H' g pub variant pv nonce ps = obs51 H g pub variant pv nonce ps := by
  simp only [obs51, replay_simulatable51 H H' pub variant pv nonce ps hag]

/-- The canonical decoder over the extended observation: the pass-4 decoder on the observation with the
nonce forgotten (the nonce is public; it enters only through the head reads of the log). -/
def det51 (x : AspisRR.Public) (S : Bytes → Prop) : Option Obs51 → Bytes → Option State :=
  canonicalDetO39 S (fun o : Obs51 => wholeReads48 x (toObs48 o))

theorem hidden51_iff (x : AspisRR.Public) (S : Bytes → Prop) (o : Option Obs51)
    (c : Bytes → Option State) (i : Bytes) :
    AspisRR.Round139.Hidden S (det51 x S) o c i ↔
      ¬S i ∧ c i ≠ none ∧ (match o with | none => True | some pi => ∀ e ∈ wholeReads48 x (toObs48 pi), e.1 ≠ i) := by
  unfold det51
  rw [hidden_canonical_iff39]
  cases o <;> exact Iff.rfl

/-- Ruling (b) at the decoder: neither head address is Hidden (so neither is charged by Hit). -/
theorem head_not_hidden51 (x : AspisRR.Public) (S : Bytes → Prop) (g : GamePublication) (nonce : State)
    (log : List (Bytes × State)) (c : Bytes → Option State) (i : Bytes) (hi : i ∈ log.map Prod.fst) :
    ¬ AspisRR.Round139.Hidden S (det51 x S) (some ((g, nonce), log)) c i := by
  intro h
  have h' := (hidden51_iff x S (some ((g, nonce), log)) c i).mp h
  obtain ⟨_, _, h3⟩ := h'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  exact h3 e (by simp only [wholeReads48, toObs48]; exact List.mem_append_right _ he) rfl

/-! ### PART C (ruling (d)): reservation reveals only a boolean -/

theorem reserve_isSome51 (digest nonce : State) (store : Store) :
    (reserve digest nonce store).isSome = true ↔ ∀ old ∈ store, old.2 ≠ nonce := by
  unfold reserve
  by_cases h : ∃ old ∈ store, old.2 = nonce
  · rw [if_pos h]
    constructor
    · intro hh; simp at hh
    · intro hall; obtain ⟨old, ho, he⟩ := h; exact absurd he (hall old ho)
  · rw [if_neg h]
    constructor
    · intro _ old ho he; exact h ⟨old, ho, he⟩
    · intro _; rfl

/-- Under pairwise distinct keys the reservation boolean is true for every nonce value: the value of a
refused attempt's nonce does not reach a published byte through the store. -/
theorem reserve_fresh51 (digest nonce : State) (store : Store) (h : ∀ old ∈ store, old.2 ≠ nonce) :
    reserve digest nonce store = some (store ++ [(digest, nonce)]) := by
  unfold reserve
  rw [if_neg]
  push_neg
  exact h

/-! ### PART B: KeysEntropy51 and the corrected PreAny charge -/

section PreAnyKeys51
variable {A B C Pi R Cn : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype C]
  [Nonempty C] [Fintype Pi] [Fintype Cn]

/-- ADDED PREMISE (named): KeysEntropy51.  `mu` is the law of the coin carrier `C` (which holds the keys
as the nonce coordinates, `isKey`); it is used in place of the uniform coin law.  The table and the tape
stay uniform and independent of the coins (the product weight `weightK51`): the keys are drawn by the
caller from the operating system's generator before any oracle query, independently of the witness and
of the oracle.  `coinUniform`: every non-key coordinate (root fills, salt seeds) has a uniform marginal
(at most 1/|B| per value, equality for the uniform law).  `keyBound`: each key coordinate has min-entropy
at least `h`: every value has probability at most 2^-h.  Pairwise distinctness is not asserted here
(it is enforced by the wallet's retry/abort and only conditions the law by a factor
1/(1 - 28 * 2^-h); see INSTANCE-RESULT.md). -/
structure KeysEntropy51 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat) :
    Prop where
  nonneg : ∀ c, 0 ≤ mu c
  total : ∑ c, mu c = 1
  coinUniform : ∀ cn, ¬ isKey cn → ∀ t : B, mass mu (fun c => ec c cn = t) ≤ 1 / Fintype.card B
  keyBound : ∀ cn, isKey cn → ∀ t : B, mass mu (fun c => ec c cn = t) ≤ 1 / (2 ^ h : ℚ)

/-- The game space with the coin law `mu`: table and tape uniform, coins by `mu`. -/
def weightK51 {N : Nat} (mu : C → ℚ) : Space A B C N → ℚ :=
  productWeight (uniform : (A → B) → ℚ) (productWeight mu (uniform : (Fin N → B) → ℚ))

theorem massK51 {N : Nat} (mu : C → ℚ) (e : Space A B C N → Prop) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) e =
      ∑ h : A → B, (uniform : (A → B) → ℚ) h *
        ∑ c : C, mu c * mass (uniform : (Fin N → B) → ℚ) (fun u => e (h, c, u)) := by
  unfold weightK51
  rw [mass_product]
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  rw [mass_product]

theorem sum_uniform51 {X : Type} [Fintype X] [Nonempty X] : ∑ x : X, (uniform : X → ℚ) x = 1 := by
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem uniform_nonneg51 {X : Type} [Fintype X] (x : X) : 0 ≤ (uniform : X → ℚ) x := by
  unfold uniform; positivity

/-- A tape cell costs 1/|B|. -/
theorem cellTape51 {N : Nat} (mu : C → ℚ) (hmu : ∑ c, mu c = 1) (j : Fin N) (tgt : (A → B) → B) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => x.2.2 j = tgt x.1) =
      1 / Fintype.card B := by
  rw [massK51]
  have inner : ∀ h : A → B, mass (uniform : (Fin N → B) → ℚ) (fun u => u j = tgt h) =
      1 / Fintype.card B := by
    intro h
    rw [mass_uniform_average]
    convert coordinate_indicator50 j (tgt h) using 2
  simp only [inner]
  simp only [← Finset.sum_mul, hmu, one_mul, sum_uniform51]

/-- A coin cell costs at most the marginal bound of its coordinate. -/
theorem cellCoin51 {N : Nat} (ec : _root_.Equiv C (Cn → B)) (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c)
    (cn : Cn) (rho : ℚ) (hb : ∀ t : B, mass mu (fun c => ec c cn = t) ≤ rho) (tgt : (A → B) → B) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => ec x.2.1 cn = tgt x.1) ≤ rho := by
  rw [massK51]
  have inner : ∀ (h : A → B) (c : C), mass (uniform : (Fin N → B) → ℚ)
      (fun u => ec c cn = tgt h) = if ec c cn = tgt h then (1:ℚ) else 0 := by
    intro h c
    rw [mass_uniform_average]
    simp [average_const]
  simp only [inner]
  have step : ∀ h : A → B, ∑ c : C, mu c * (if ec c cn = tgt h then (1:ℚ) else 0) =
      mass mu (fun c => ec c cn = tgt h) := by
    intro h
    simp only [mass, mul_ite, mul_one, mul_zero]
  simp only [step]
  calc ∑ h : A → B, (uniform : (A → B) → ℚ) h * mass mu (fun c => ec c cn = tgt h)
      ≤ ∑ h : A → B, (uniform : (A → B) → ℚ) h * rho :=
        Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hb (tgt h)) (uniform_nonneg51 h))
    _ = rho := by rw [← Finset.sum_mul, sum_uniform51, one_mul]

/-- PreAny cells with two classes of charged coin coordinates: `NK` (uniform coordinates, 1/|B| per cell)
and `NR` (key coordinates of refused attempts, 2^-h per cell). -/
theorem preany_cells51 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop)
    (mu : C → ℚ) (h : Nat) (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (tgt : (A → B) → Fin Q1 → B)
    (cover : ∀ x : Space A B C N, PreAny S p d x →
      ∃ q : Fin Q1, (∃ i : Fin N, x.2.2 i = tgt x.1 q) ∨
        (∃ cn ∈ NK, ec x.2.1 cn = tgt x.1 q) ∨ (∃ cn ∈ NR, ec x.2.1 cn = tgt x.1 q)) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (PreAny S p d) ≤
      (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
  let cell : Fin Q1 × (Fin N ⊕ (↥NK ⊕ ↥NR)) → Space A B C N → Prop := fun z x =>
    match z.2 with
    | .inl i => x.2.2 i = tgt x.1 z.1
    | .inr (.inl cn) => ec x.2.1 cn.1 = tgt x.1 z.1
    | .inr (.inr cn) => ec x.2.1 cn.1 = tgt x.1 z.1
  have hc : ∀ x, PreAny S p d x → ∃ z, cell z x := by
    intro x hx
    obtain ⟨q, hq⟩ := cover x hx
    rcases hq with hq | ⟨cn, hcn, hq⟩ | ⟨cn, hcn, hq⟩
    · obtain ⟨i, hi⟩ := hq
      exact ⟨(q, .inl i), hi⟩
    · exact ⟨(q, .inr (.inl ⟨cn, hcn⟩)), hq⟩
    · exact ⟨(q, .inr (.inr ⟨cn, hcn⟩)), hq⟩
  let bnd : Fin Q1 × (Fin N ⊕ (↥NK ⊕ ↥NR)) → ℚ := fun z =>
    match z.2 with
    | .inl _ => 1 / Fintype.card B
    | .inr (.inl _) => 1 / Fintype.card B
    | .inr (.inr _) => 1 / (2 ^ h : ℚ)
  have cellMass : ∀ z, mass (weightK51 (A := A) (B := B) (N := N) mu) (cell z) ≤ bnd z := by
    rintro ⟨q, j | cn | cn⟩
    · simp only [cell, bnd]
      exact (cellTape51 mu ke.total j (fun h' => tgt h' q)).le
    · simp only [cell, bnd]
      exact cellCoin51 ec mu ke.nonneg cn.1 _ (ke.coinUniform cn.1 (hNK cn.1 cn.2)) (fun h' => tgt h' q)
    · simp only [cell, bnd]
      exact cellCoin51 ec mu ke.nonneg cn.1 _ (ke.keyBound cn.1 (hNR cn.1 cn.2)) (fun h' => tgt h' q)
  have wnn : ∀ x : Space A B C N, 0 ≤ weightK51 (A := A) (B := B) (N := N) mu x := by
    rintro ⟨hh, c, u⟩
    simp only [weightK51, productWeight]
    exact mul_nonneg (uniform_nonneg51 _) (mul_nonneg (ke.nonneg c) (uniform_nonneg51 _))
  calc mass (weightK51 (A := A) (B := B) (N := N) mu) (PreAny S p d)
      ≤ mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => ∃ z, cell z x) :=
        mass_mono _ wnn hc
    _ ≤ ∑ z, mass (weightK51 (A := A) (B := B) (N := N) mu) (cell z) := mass_exists_le _ wnn cell
    _ ≤ ∑ z, bnd z := Finset.sum_le_sum (fun z _ => cellMass z)
    _ = (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
      simp only [bnd, Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- The PreAny charge from per-read window covers, corrected for the key law (ruling (c)).
`win a` is the window of address `a` (at most one element).  The cover says every non-shared read of the
fresh run has a window element that is a tape coordinate, a coordinate in `NK` (root fill, salt seed), or
the key coordinate of a REFUSED attempt (`NR`; the published attempt's precommit and binding reads are
replay reads and are not in `freshRun.reads`' charged part). -/
theorem preany_reads51 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop)
    (mu : C → ℚ) (h : Nat) (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (win : A → List B) (winLen : ∀ a, (win a).length ≤ 1)
    (cover : ∀ x : Space A B C N, ∀ a ∈ (freshRun S p x).reads, ∃ w ∈ win a,
      (∃ i : Fin N, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w)) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (PreAny S p d) ≤
      (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
  let T : (A → B) → List B := fun h' => (firstSet d.before h').toList.flatMap win
  have Tlen : ∀ h', (T h').length ≤ Q1 := by
    intro h'
    have h1 : (T h').length ≤ (firstSet d.before h').toList.length * 1 :=
      flatMap_le_length48 (firstSet d.before h').toList win 1 winLen
    rw [Finset.length_toList] at h1
    have h2 := firstSet_card d.before h'
    omega
  let tgt : (A → B) → Fin Q1 → B := fun h' q => (T h').getD q.val (Classical.arbitrary B)
  apply preany_cells51 S p d ec isKey mu h ke NK NR hNK hNR tgt
  rintro x ⟨a, ha, hq⟩
  obtain ⟨w, hw, hc⟩ := cover x a ha
  have hmem : w ∈ T x.1 := by
    simp only [T, List.mem_flatMap, Finset.mem_toList]
    exact ⟨a, hq, hw⟩
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hmem
  have kq : k < Q1 := lt_of_lt_of_le hk (Tlen x.1)
  refine ⟨⟨k, kq⟩, ?_⟩
  have e : tgt x.1 ⟨k, kq⟩ = w := by
    simp only [tgt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkw]
  rw [e]
  exact hc

/-- Consistency: the uniform coin law satisfies KeysEntropy51 at h = 256 when B has 2^256 elements, so
pass 6's `preany_reads50` is the special case (all coordinates uniform). -/
theorem keysEntropy_uniform51 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (h : Nat)
    (hB : Fintype.card B = 2 ^ h) :
    KeysEntropy51 ec isKey (uniform : C → ℚ) h := by
  have marg : ∀ (cn : Cn) (t : B), mass (uniform : C → ℚ) (fun c => ec c cn = t) =
      1 / Fintype.card B := by
    intro cn t
    rw [mass_uniform_average]
    have := average_equiv ec (fun v : Cn → B => if v cn = t then (1:ℚ) else 0)
    rw [this]
    convert coordinate_indicator50 cn t using 2
  refine ⟨fun c => uniform_nonneg51 c, sum_uniform51, ?_, ?_⟩
  · intro cn _ t; exact (marg cn t).le
  · intro cn _ t
    rw [marg cn t, hB]
    push_cast
    exact le_refl _

/-- Weakening the entropy bound keeps the premise (so the premise is monotone in h and the uniform law
satisfies it for every h up to the alphabet size). -/
theorem keysEntropy_mono51 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ)
    {h h' : Nat} (hle : h' ≤ h) (ke : KeysEntropy51 ec isKey mu h) :
    KeysEntropy51 ec isKey mu h' := by
  refine ⟨ke.nonneg, ke.total, ke.coinUniform, ?_⟩
  intro cn hk t
  refine (ke.keyBound cn hk t).trans ?_
  have h2 : (2 : ℚ) ^ h' ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hle
  exact one_div_le_one_div_of_le (by positivity) h2

end PreAnyKeys51

/-! ### Exact numbers (real call) -/

/-- Corrected PreAny expression for the real call: N = 28,427,056 tape coordinates; 256 uniform coin
coordinates (8 attempts x (16 root fills + 16 salt seeds)); `k` charged key coordinates (k = 8 while the
published attempt's two reads are still counted, k = 7 when only refused attempts are charged); alphabet
2^256; key min-entropy h. -/
theorem preany_numbers51 (Q1 k h : Nat) :
    (Q1 : ℚ) * (((28423216 : Nat) : ℚ) + ((256 : Nat) : ℚ)) / (2 ^ 256 : ℚ) +
        (Q1 : ℚ) * (k : ℚ) / (2 ^ h : ℚ) =
      (Q1 : ℚ) * 28423472 / 2 ^ 256 + (Q1 : ℚ) * k / 2 ^ h := by
  norm_num

/-- With h = 256 the corrected expression collapses to one fraction: k = 7 gives 28,427,319 and k = 8
gives 28,427,320 (the pass-6 figure). -/
theorem preany_numbers_h256_51 (Q1 k : Nat) :
    (Q1 : ℚ) * (((28423216 : Nat) : ℚ) + ((256 : Nat) : ℚ)) / (2 ^ 256 : ℚ) +
        (Q1 : ℚ) * (k : ℚ) / (2 ^ 256 : ℚ) =
      (Q1 : ℚ) * (28423472 + k) / 2 ^ 256 := by
  norm_num
  ring

/-! ### PART D (item 2): operand provenance of the after-prelude rails

The 15 rail kinds (semantic and opening absorbs, squeeze, advance, final absorb) have the running
transcript state as their FIRST 32 address bytes; the two start kinds carry it last.  `winRail51 a` reads
those 32 bytes.  `ProvIn51` is the program-level provenance predicate (mirror of `Hoare35`): every ask has
a window element that is known (`K`) or an answer already received (`S`); `provIn_eval51` turns it into a
statement about the labelled read log, with "earlier" made explicit. -/

/-- The state encoded by the first 32 bytes of an address. -/
def ofBytes51 (a : Bytes) : State := fun j => a.getD j.val 0

theorem ofBytes_bytes51 (s : State) (r : Bytes) : ofBytes51 (bytes s ++ r) = s := by
  funext j
  fin_cases j <;> simp [bytes, ofBytes51]

/-- Window of a rail address: its leading state. -/
def winRail51 (a : Bytes) : List State := [ofBytes51 a]

theorem winRail_of_prefix51 (a : Bytes) (s : State) (h : ∃ r, a = bytes s ++ r) : winRail51 a = [s] := by
  obtain ⟨r, rfl⟩ := h
  simp [winRail51, ofBytes_bytes51]

theorem winRail_semantic51 (x : AspisRR.Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    winRail51 (AspisRR.Repaired.frameAddress x (.semantic s row tag p)) = [s] :=
  winRail_of_prefix51 _ s ⟨_, by
    simp only [AspisRR.Repaired.frameAddress, semanticAbsorbAddress,
      AspisR1.RawTranscriptFrameBytes.absorb, List.append_assoc]; rfl⟩

theorem winRail_challenge51 (x : AspisRR.Public) (s : State) :
    winRail51 (AspisRR.Repaired.frameAddress x (.challenge s)) = [s] :=
  winRail_of_prefix51 _ s ⟨[1], by simp only [AspisRR.Repaired.frameAddress, challengeInput]⟩

theorem winRail_advance51 (x : AspisRR.Public) (s : State) :
    winRail51 (AspisRR.Repaired.frameAddress x (.advance s)) = [s] :=
  winRail_of_prefix51 _ s ⟨[2], by simp only [AspisRR.Repaired.frameAddress, advanceInput]⟩

theorem winRail_oabsorb51 (s : State) (r : Nat) (p : Bytes) :
    winRail51 (OpeningFrame5.absorb s r p).address = [s] :=
  winRail_of_prefix51 _ s ⟨_, by simp only [OpeningFrame5.address, List.append_assoc]; rfl⟩

theorem winRail_osqueeze51 (s : State) : winRail51 (OpeningFrame5.squeeze s).address = [s] :=
  winRail_of_prefix51 _ s ⟨[1], by simp only [OpeningFrame5.address]⟩

theorem winRail_oadvance51 (s : State) : winRail51 (OpeningFrame5.advance s).address = [s] :=
  winRail_of_prefix51 _ s ⟨[2], by simp only [OpeningFrame5.address]⟩

section Prov51
variable {O Z : Type}

/-- Every ask has a window element that is known (`K`) or already received (`S`); `Q` is the return
predicate, evaluated at the final received set. -/
def ProvIn51 (win : Bytes → List State) (K : State → Prop) :
    (State → Prop) → ((State → Prop) → O → Prop) → Program Bytes State O → Prop
  | S, Q, .done o => Q S o
  | S, Q, .ask a k => (∃ w ∈ win a, K w ∨ S w) ∧
      ∀ v, ProvIn51 win K (fun s => s = v ∨ S s) Q (k v)

theorem provIn_bind51 (win : Bytes → List State) (K : State → Prop) (S : State → Prop)
    (Q : (State → Prop) → O → Prop) (R : (State → Prop) → Z → Prop)
    (p : Program Bytes State O) (f : O → Program Bytes State Z)
    (hp : ProvIn51 win K S Q p) (hf : ∀ S' o, Q S' o → ProvIn51 win K S' R (f o)) :
    ProvIn51 win K S R (bind p f) := by
  induction p generalizing S with
  | done o => exact hf S o hp
  | ask a k ih => exact ⟨hp.1, fun v => ih v _ (hp.2 v)⟩

/-- The read log of a provenance-checked program: each read has a window element that is known, was
received before the program started (`S`), or is the answer of a strictly earlier read of the log. -/
theorem provIn_eval51 (win : Bytes → List State) (K : State → Prop) (H : Hash)
    (Q : (State → Prop) → O → Prop) (p : Program Bytes State O) :
    ∀ S : State → Prop, ProvIn51 win K S Q p →
      Q (fun s => s ∈ (eval H p).1.map Prod.snd ∨ S s) (eval H p).2 ∧
      ∀ e ∈ (eval H p).1, ∃ l1 l2, (eval H p).1 = l1 ++ e :: l2 ∧
        ∃ w ∈ win e.1, K w ∨ S w ∨ w ∈ l1.map Prod.snd := by
  induction p with
  | done o =>
    intro S hp
    refine ⟨?_, by simp [eval]⟩
    have e : (fun s => s ∈ (eval H (Program.done o : Program Bytes State O)).1.map Prod.snd ∨ S s) = S := by
      funext s; apply propext; simp [eval]
    rw [e]; exact hp
  | ask a k ih =>
    intro S hp
    have h := ih (H a) (fun s => s = H a ∨ S s) (hp.2 (H a))
    constructor
    · have e : (fun s => s ∈ (eval H (Program.ask a k)).1.map Prod.snd ∨ S s) =
          (fun s => s ∈ (eval H (k (H a))).1.map Prod.snd ∨ (s = H a ∨ S s)) := by
        funext s; apply propext; simp only [eval, List.map_cons, List.mem_cons]; tauto
      rw [e]; exact h.1
    · intro e he
      have hl : (eval H (Program.ask a k)).1 = (a, H a) :: (eval H (k (H a))).1 := by simp [eval]
      rw [hl] at he ⊢
      rcases List.mem_cons.mp he with rfl | he'
      · obtain ⟨w, hw, hk⟩ := hp.1
        exact ⟨[], (eval H (k (H a))).1, rfl, w, hw, by simpa using hk⟩
      · obtain ⟨l1, l2, hlog, w, hw, hk⟩ := h.2 e he'
        refine ⟨(a, H a) :: l1, l2, by rw [hlog]; rfl, w, hw, ?_⟩
        rcases hk with hk | hk | hk
        · exact Or.inl hk
        · rcases hk with hk | hk
          · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl hk)))
          · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hk))

end Prov51

theorem stepCode3_prov51 (x : AspisRR.Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes)
    (S : State → Prop) (hs : S s) :
    ProvIn51 winRail51 (fun _ => False) S (fun S' z => S' z.state) (stepCode3 x s row tag p) := by
  refine ⟨⟨s, by rw [winRail_semantic51]; simp, Or.inr hs⟩, fun absorbed => ?_⟩
  refine ⟨⟨absorbed, by rw [winRail_challenge51]; simp, Or.inr (Or.inl rfl)⟩, fun squeezed => ?_⟩
  refine ⟨⟨absorbed, by rw [winRail_advance51]; simp, Or.inr (Or.inr (Or.inl rfl))⟩, fun advanced => ?_⟩
  exact Or.inl rfl

theorem rowsCode3_prov51 (x : AspisRR.Public) (payload : Nat → Fin 256 × Bytes) :
    ∀ (n row : Nat) (s : State) (S : State → Prop), S s →
      ProvIn51 winRail51 (fun _ => False) S (fun S' z => S' z.state) (rowsCode3 x payload row n s) := by
  intro n
  induction n with
  | zero => intro row s S hs; exact hs
  | succ n ih =>
    intro row s S hs
    refine provIn_bind51 winRail51 (fun _ => False) S _ _ _ _
      (stepCode3_prov51 x s row (payload row).1 (payload row).2 S hs) ?_
    intro S' z hz
    refine provIn_bind51 winRail51 (fun _ => False) S' _ _ _ _ (ih (row+1) z.state S' hz) ?_
    intro S'' tail ht
    exact ht

theorem blockCode5_prov51 (s : State) (r : Nat) (p : Bytes) (S : State → Prop) (hs : S s) :
    ProvIn51 winRail51 (fun _ => False) S (fun S' b => S' b.advanced) (blockCode5 s r p) := by
  refine ⟨⟨s, by rw [winRail_oabsorb51]; simp, Or.inr hs⟩, fun u => ?_⟩
  refine ⟨⟨u, by rw [winRail_osqueeze51]; simp, Or.inr (Or.inl rfl)⟩, fun v => ?_⟩
  refine ⟨⟨u, by rw [winRail_oadvance51]; simp, Or.inr (Or.inr (Or.inl rfl))⟩, fun w => ?_⟩
  exact Or.inl rfl

theorem pairsCode5_prov51 :
    ∀ (n : Nat) (s : State) (S : State → Prop), S s →
      ProvIn51 winRail51 (fun _ => False) S (fun _ _ => True) (pairsCode5 n s) := by
  intro n
  induction n with
  | zero => intro s S hs; trivial
  | succ n ih =>
    intro s S hs
    refine ⟨⟨s, by rw [winRail_osqueeze51]; simp, Or.inr hs⟩, fun u => ?_⟩
    refine ⟨⟨s, by rw [winRail_oadvance51]; simp, Or.inr (Or.inr hs)⟩, fun v => ?_⟩
    refine provIn_bind51 winRail51 (fun _ => False) _ _ (fun _ _ => True) _ _
      (ih v _ (Or.inl rfl)) ?_
    intro S' ps _
    trivial

theorem queryCode5_prov51 (s : State) (p : Bytes) (S : State → Prop) (hs : S s) :
    ProvIn51 winRail51 (fun _ => False) S (fun _ _ => True) (queryCode5 s p) := by
  refine ⟨⟨s, by rw [winRail_oabsorb51]; simp, Or.inr hs⟩, fun u => ?_⟩
  refine provIn_bind51 winRail51 (fun _ => False) _ _ (fun _ _ => True) _ _
    (pairsCode5_prov51 8 u _ (Or.inl rfl)) ?_
  intro S' ps _
  trivial

/-- The read log of `rowsCode3`: every read's rail operand is the starting state or the answer of a
strictly earlier read of the same log. -/
theorem rowsCode3_reads51 (x : AspisRR.Public) (payload : Nat → Fin 256 × Bytes) (H : Hash)
    (n row : Nat) (s : State) :
    ∀ e ∈ (eval H (rowsCode3 x payload row n s)).1, ∃ l1 l2,
      (eval H (rowsCode3 x payload row n s)).1 = l1 ++ e :: l2 ∧
        ∃ w ∈ winRail51 e.1, w = s ∨ w ∈ l1.map Prod.snd := by
  intro e he
  have h := (provIn_eval51 winRail51 (fun _ => False) H _ _ (fun s' => s' = s)
    (rowsCode3_prov51 x payload n row s (fun s' => s' = s) rfl)).2 e he
  obtain ⟨l1, l2, hl, w, hw, hk⟩ := h
  refine ⟨l1, l2, hl, w, hw, ?_⟩
  rcases hk with hk | hk | hk
  · exact hk.elim
  · exact Or.inl hk
  · exact Or.inr hk

end PTOP.AspisPrivacyCertificate51P

#print axioms PTOP.AspisPrivacyCertificate51P.head_simulatable51
#print axioms PTOP.AspisPrivacyCertificate51P.replay_simulatable51
#print axioms PTOP.AspisPrivacyCertificate51P.replayLog_length51
#print axioms PTOP.AspisPrivacyCertificate51P.obs_simulatable51
#print axioms PTOP.AspisPrivacyCertificate51P.hidden51_iff
#print axioms PTOP.AspisPrivacyCertificate51P.head_not_hidden51
#print axioms PTOP.AspisPrivacyCertificate51P.reserve_isSome51
#print axioms PTOP.AspisPrivacyCertificate51P.reserve_fresh51
#print axioms PTOP.AspisPrivacyCertificate51P.massK51
#print axioms PTOP.AspisPrivacyCertificate51P.cellTape51
#print axioms PTOP.AspisPrivacyCertificate51P.cellCoin51
#print axioms PTOP.AspisPrivacyCertificate51P.preany_cells51
#print axioms PTOP.AspisPrivacyCertificate51P.preany_reads51
#print axioms PTOP.AspisPrivacyCertificate51P.keysEntropy_uniform51
#print axioms PTOP.AspisPrivacyCertificate51P.keysEntropy_mono51
#print axioms PTOP.AspisPrivacyCertificate51P.preany_numbers51
#print axioms PTOP.AspisPrivacyCertificate51P.preany_numbers_h256_51
#print axioms PTOP.AspisPrivacyCertificate51P.ofBytes_bytes51
#print axioms PTOP.AspisPrivacyCertificate51P.winRail_semantic51
#print axioms PTOP.AspisPrivacyCertificate51P.winRail_oabsorb51
#print axioms PTOP.AspisPrivacyCertificate51P.provIn_bind51
#print axioms PTOP.AspisPrivacyCertificate51P.provIn_eval51
#print axioms PTOP.AspisPrivacyCertificate51P.stepCode3_prov51
#print axioms PTOP.AspisPrivacyCertificate51P.rowsCode3_prov51
#print axioms PTOP.AspisPrivacyCertificate51P.blockCode5_prov51
#print axioms PTOP.AspisPrivacyCertificate51P.pairsCode5_prov51
#print axioms PTOP.AspisPrivacyCertificate51P.queryCode5_prov51
#print axioms PTOP.AspisPrivacyCertificate51P.rowsCode3_reads51
