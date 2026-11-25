import ComposeFactor39P
/- Pass 36 pivot port of lean/ComposeChallenge40.lean (sha256 8f61b3be91724fa8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Challenge decoder, twenty-seventh pass.  NEW file; imports ComposeFactor39P only; no existing file edited.
PROVED (all axioms: propext, choice, Quot.sound; no sorry, native_decide or new axiom):
(1) decodeTC40 / decodeControl40 / decodeReceived40 / decodePublic40: the sampler decoder of the transcript-challenge
    (TC) answers (Semantic.sample for lambda, chi, 13 later rows, 10 alpha rows; circleSample4 for z0, z1;
    gammaSample5 / ordinarySample5 for the opening rows; the duplicate scanner scanPairs5 over the eight query pairs
    with its accepted flag; Semantic.sample for rho), TOTAL on TC (tcReader40: unreached or non-index
    coordinates read as zero).  decode_reads40 / decodePublic_reads40: the decoder depends only on the 49 listed
    positions (reads40).
(2) received_eq_decode40: on every published stage q of an attempt k of the global role run G (Glob38, off
    AnswerCollision30), q.received = decodePublic40 of the role coordinates rho (k, block, ordinal); the three
    blocks are prefix_decode40 (lambda, chi, later), arith_decode40 (alpha, z0, z1), opening_decode40 (gamma,
    kappa, alpha0, alpha1, query positions + accepted flag, rho).  Values come from first-touch role coordinates:
    tc_first40 / tc_slot_value40b (an off-collision squeeze/advance/absorb read is a first touch of a non-shared
    address, with unique site), slot positions from prefix_slots40 / arith_slots40 / opening_stage40, and the
    out-of-range prefix indices excluded by prefix_len_le40 / prefix_event_bound40.
(3) received_eq_decodeTC40: for rho = rhoT38 t (the role carrier of factor38), q.received equals decodePublic40 of
    tcReader40 applied to the TC component of attempt k's slice (reads40_cover: every decoder position is an event
    label, hence an index of the call; rhoT38_tc40, tcReader40_eq); unpack_decodeTC40: unpack_public27 of
    decodeTC40 (the ControlChallenges32 of the model) is the stage's received challenge; cOf40, issued40, issued_cOf40.
(4) (ii) of the lead's ruling: the consumer reads only reached rows is the statement of (2)/(3): the equality is
    stated at published stages only, where all 49 positions are reached; no value of an unreached row is used.
NOT proved here: staged_match40 (attemptF38 = stagedAttempt32 on refusal / arithmetic / environment / published
branches: no refusal-branch decoder, no identification of the published value with obs20 / valueT), and the
records_value field (ComposeObligations20.records_value) in the consumer's exact type; its joint satisfiability
with a Glob38 was not checked.  The decoder covers sampled-challenge values only; the gates (extraMask9,
distinctCircles, traceGuard, guard4) are functions of the decoded ControlChallenges32 through sourceGates32 but their
equality with the source branch decisions is not proved. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeChallenge40P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Decoder

/-- The two block offsets, kept opaque so that rewriting never evaluates a large numeral. -/
@[irreducible] def A40 : Nat := 2*2^18
@[irreducible] def B40 : Nat := 4*2^18
theorem A40_eq : A40 = 2*2^18 := by unfold A40; rfl
theorem B40_eq : B40 = 4*2^18 := by unfold B40; rfl

/-- A reader of the transcript-challenge coordinates of ONE attempt: block and ordinal to answer. -/
abbrev Reader40 := Block33 → Nat → State

/-- Ordinal (inside the prefix block) of the squeeze answer of semantic row r. -/
def sqPrefix40 (r : Nat) : Nat := if r < 2 then A40 + 3*r + 1 else B40 + 5 + 3*(r-2) + 1

def lambda40 (g : Reader40) : Semantic.Q := Semantic.sample (g .prefixTranscript (sqPrefix40 0))
def chi40 (g : Reader40) : Semantic.Q := Semantic.sample (g .prefixTranscript (sqPrefix40 1))
def later40 (g : Reader40) (j : Fin 13) : Semantic.Q := Semantic.sample (g .prefixTranscript (sqPrefix40 (2+j.val)))
def alpha40 (g : Reader40) (j : Fin 10) : Semantic.Q := Semantic.sample (g .arithmetic (3*j.val+1))
def z0v40 (g : Reader40) : Circle4 := circleSample4 false (g .arithmetic 31)
def z1v40 (g : Reader40) : Circle4 := circleSample4 true (g .arithmetic 34)
def gamma40 (g : Reader40) : E5 := gammaSample5 (g .opening 2)
def kappa40 (g : Reader40) : E5 := ordinarySample5 (g .opening 5)
def alpha0v40 (g : Reader40) : E5 := ordinarySample5 (g .opening 8)
def alpha1v40 (g : Reader40) : E5 := ordinarySample5 (g .opening (B40+10))

/-- The eight query pairs: squeeze and advance answers of the opening block. -/
def pairs40 (g : Reader40) : List Pair5 :=
  (List.range 8).map fun b => ⟨(fun _ => 0 : State), g .opening (B40+13+2*b), g .opening (B40+14+2*b)⟩

def queryOut40 (g : Reader40) : QueryOutcome5 := scanPairs5 (pairs40 g) [] (g .opening (B40+12))

def positions40 (g : Reader40) : List Nat :=
  match queryOut40 g with | .accepted ps _ => ps | .exhausted ps => ps

def accepted40 (g : Reader40) : Bool :=
  match queryOut40 g with | .accepted _ _ => true | .exhausted _ => false

def rho40 (g : Reader40) : Semantic.Q := Semantic.sample (g .opening (B40+30))

/-- The decoded public challenge in the list form of the stage. -/
def decodePublic40 (g : Reader40) : PublicChallenges7 :=
  ⟨lambda40 g, chi40 g, List.ofFn (later40 g), List.ofFn (alpha40 g), z0v40 g, z1v40 g, gamma40 g, kappa40 g, alpha0v40 g, alpha1v40 g, positions40 g, rho40 g⟩

/-- The finite received public from its coordinates; query positions are reduced modulo 2^18. -/
def mkRec40 (l c : Semantic.Q) (lt : Fin 13 → Semantic.Q) (al : Fin 10 → Semantic.Q) (z0 z1 : Circle4)
    (ga ka a0 a1 : E5) (ps : List Nat) (rh : Semantic.Q) : ReceivedPublic27 :=
  ⟨l, c, lt, al, z0, z1, ga, ka, a0, a1, fun i => ⟨ps.getD i.val 0 % 2^18, Nat.mod_lt _ (by positivity)⟩, rh⟩

/-- The decoded control challenge: the finite received public and the scanner status. -/
def decodeReceived40 (g : Reader40) : ReceivedPublic27 :=
  mkRec40 (lambda40 g) (chi40 g) (later40 g) (alpha40 g) (z0v40 g) (z1v40 g) (gamma40 g) (kappa40 g)
    (alpha0v40 g) (alpha1v40 g) (positions40 g) (rho40 g)

def decodeControl40 (g : Reader40) : ControlChallenges32 := (decodeReceived40 g, accepted40 g)

/-- The finite list of positions the decoder reads. -/
def reads40 : List (Block33 × Nat) :=
  (List.range 15).map (fun r => (Block33.prefixTranscript, sqPrefix40 r)) ++
  (List.range 12).map (fun j => (Block33.arithmetic, 3*j+1)) ++
  [(Block33.opening,2),(Block33.opening,5),(Block33.opening,8),(Block33.opening,B40+10),
   (Block33.opening,B40+12),(Block33.opening,B40+30)] ++
  (List.range 16).map (fun b => (Block33.opening,B40+13+b))

theorem t1_40 (g g' : Reader40) (r : Nat) (hr : r < 15)
    (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    g Block33.prefixTranscript (sqPrefix40 r) = g' Block33.prefixTranscript (sqPrefix40 r) := by
  apply h (Block33.prefixTranscript, sqPrefix40 r)
  unfold reads40
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩))

theorem t2_40 (g g' : Reader40) (j : Nat) (hj : j < 12)
    (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    g Block33.arithmetic (3*j+1) = g' Block33.arithmetic (3*j+1) := by
  apply h (Block33.arithmetic, 3*j+1)
  unfold reads40
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))

theorem t3_40 (g g' : Reader40) (q : Nat)
    (hq : q = 2 ∨ q = 5 ∨ q = 8 ∨ q = B40+10 ∨ q = B40+12 ∨ q = B40+30)
    (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    g Block33.opening q = g' Block33.opening q := by
  apply h (Block33.opening, q)
  unfold reads40
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, true_and]
  rcases hq with h | h | h | h | h | h <;> simp [h]

theorem t4_40 (g g' : Reader40) (b : Nat) (hb : b < 16)
    (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    g Block33.opening (B40+13+b) = g' Block33.opening (B40+13+b) := by
  apply h (Block33.opening, B40+13+b)
  unfold reads40
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨b, hb, rfl⟩

theorem decode_reads40 (g g' : Reader40) (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    decodeControl40 g = decodeControl40 g' := by
  have pairs : pairs40 g = pairs40 g' := by
    unfold pairs40
    apply List.map_congr_left
    intro b hb
    have hb8 : b < 8 := List.mem_range.mp hb
    have e1 := t4_40 g g' (2*b) (by omega) h
    have e2 := t4_40 g g' (2*b+1) (by omega) h
    have r1 : B40+14+2*b = B40+13+(2*b+1) := by omega
    rw [r1, e1, e2]
  have qo : queryOut40 g = queryOut40 g' := by
    unfold queryOut40
    rw [pairs, t3_40 g g' (B40+12) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h]
  have pos : positions40 g = positions40 g' := by unfold positions40; rw [qo]
  have acc : accepted40 g = accepted40 g' := by unfold accepted40; rw [qo]
  have l0 := t1_40 g g' 0 (by omega) h
  have l1 := t1_40 g g' 1 (by omega) h
  have lat : later40 g = later40 g' := by
    funext j; unfold later40; rw [t1_40 g g' (2+j.val) (by omega) h]
  have alp : alpha40 g = alpha40 g' := by
    funext j; unfold alpha40; rw [t2_40 g g' j.val (by omega) h]
  have h11 : g Block33.arithmetic 31 = g' Block33.arithmetic 31 := by simpa using t2_40 g g' 10 (by omega) h
  have h12 : g Block33.arithmetic 34 = g' Block33.arithmetic 34 := by simpa using t2_40 g g' 11 (by omega) h
  have o2 := t3_40 g g' 2 (by simp) h
  have o5 := t3_40 g g' 5 (by simp) h
  have o8 := t3_40 g g' 8 (by simp) h
  have o10 := t3_40 g g' (B40+10) (by simp) h
  have o30 := t3_40 g g' (B40+30) (by simp) h
  unfold decodeControl40 decodeReceived40 mkRec40 lambda40 chi40 z0v40 z1v40 gamma40 kappa40 alpha0v40 alpha1v40 rho40
  rw [l0, l1, lat, alp, h11, h12, o2, o5, o8, o10, o30, pos, acc]

/-- The role-coordinate reader of a TC slice: the answer at the (block, ordinal) coordinate, or zero when
that pair is not an index of the call (so the decoder is total on TC). -/
def tcReader40 {O : Type} (p : Code33 O) (x : TCIndex33 p → State) : Reader40 :=
  fun b i => if h : ∃ r : TCIndex33 p, r.val.val = (b,i) then x h.choose else (fun _ => 0)

/-- (decodeTC40) The sampler decoder, total on TC. -/
def decodeTC40 {O : Type} (p : Code33 O) (x : TCIndex33 p → State) : ControlChallenges32 :=
  decodeControl40 (tcReader40 p x)

theorem scan_congr40 : ∀ (l l' : List Pair5) (hl : l.length = l'.length),
    (∀ i (hi : i < l.length), (l[i]'hi).squeezed = (l'[i]'(by omega)).squeezed ∧
      (l[i]'hi).advanced = (l'[i]'(by omega)).advanced) →
    ∀ qs last, scanPairs5 l qs last = scanPairs5 l' qs last := by
  intro l
  induction l with
  | nil =>
    intro l' hl _ qs last
    cases l' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons p ps ih =>
    intro l' hl h qs last
    cases l' with
    | nil => simp at hl
    | cons p' ps' =>
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [scanPairs5, h0.1, h0.2]
      have hl' : ps.length = ps'.length := by simpa using hl
      have tail : ∀ qs last, scanPairs5 ps qs last = scanPairs5 ps' qs last := by
        apply ih _ hl'
        intro i hi
        have := h (i+1) (by simp; omega)
        simpa using this
      rw [tail]

theorem positions40_eq (g : Reader40) : positions40 g = (queryOut40 g).positions := by
  unfold positions40
  cases queryOut40 g <;> rfl

theorem decodePublic_reads40 (g g' : Reader40) (h : ∀ q ∈ reads40, g q.1 q.2 = g' q.1 q.2) :
    decodePublic40 g = decodePublic40 g' := by
  have pairs : pairs40 g = pairs40 g' := by
    unfold pairs40
    apply List.map_congr_left
    intro b hb
    have hb8 : b < 8 := List.mem_range.mp hb
    have e1 := t4_40 g g' (2*b) (by omega) h
    have e2 := t4_40 g g' (2*b+1) (by omega) h
    have r1 : B40+14+2*b = B40+13+(2*b+1) := by omega
    rw [r1, e1, e2]
  have qo : queryOut40 g = queryOut40 g' := by
    unfold queryOut40
    rw [pairs, t3_40 g g' (B40+12) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h]
  have pos : positions40 g = positions40 g' := by unfold positions40; rw [qo]
  have l0 := t1_40 g g' 0 (by omega) h
  have l1 := t1_40 g g' 1 (by omega) h
  have lat : later40 g = later40 g' := by
    funext j; unfold later40; rw [t1_40 g g' (2+j.val) (by omega) h]
  have alp : alpha40 g = alpha40 g' := by
    funext j; unfold alpha40; rw [t2_40 g g' j.val (by omega) h]
  have h11 : g Block33.arithmetic 31 = g' Block33.arithmetic 31 := by simpa using t2_40 g g' 10 (by omega) h
  have h12 : g Block33.arithmetic 34 = g' Block33.arithmetic 34 := by simpa using t2_40 g g' 11 (by omega) h
  have o2 := t3_40 g g' 2 (by simp) h
  have o5 := t3_40 g g' 5 (by simp) h
  have o8 := t3_40 g g' 8 (by simp) h
  have o10 := t3_40 g g' (B40+10) (by simp) h
  have o30 := t3_40 g g' (B40+30) (by simp) h
  unfold decodePublic40 lambda40 chi40 z0v40 z1v40 gamma40 kappa40 alpha0v40 alpha1v40 rho40
  rw [l0, l1, lat, alp, h11, h12, o2, o5, o8, o10, o30, pos]

theorem list_ofFn_eq40 {α : Type} {n : Nat} (l : List α) (f : Fin n → α) (hn : l.length = n)
    (hl : ∀ i : Fin n, l[i.val]? = some (f i)) : l = List.ofFn f := by
  apply List.ext_getElem?
  intro m
  rw [List.getElem?_ofFn]
  by_cases hm : m < n
  · rw [dif_pos hm]
    exact hl ⟨m, hm⟩
  · rw [dif_neg hm]
    exact List.getElem?_eq_none (by omega)

end Decoder

section Programs
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P

theorem app_slot40 {α : Type} (C R : List α) (off n : Nat) (h : C.length = off) :
    (C ++ R)[off + n]? = R[n]? := by
  rw [List.getElem?_append_right (by omega)]
  have e : off + n - C.length = n := by omega
  rw [e]

theorem step_reads40 (x : AspisRR.Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    ∃ a0 a1 a2, (eval H (stepCode3 x s row tag p)).1 = [(a0, H a0), (a1, H a1), (a2, H a2)] ∧
      (eval H (stepCode3 x s row tag p)).2.value = Semantic.sample (H a1) ∧
      (eval H (stepCode3 x s row tag p)).2.state = H a2 ∧ (∃ u, a1 = challengeInput u) := by
  refine ⟨AspisRR.Repaired.frameAddress x (AspisRR.Repaired.OwnFrame.semantic s row tag p),
    AspisRR.Repaired.frameAddress x (AspisRR.Repaired.OwnFrame.challenge (H (AspisRR.Repaired.frameAddress x (AspisRR.Repaired.OwnFrame.semantic s row tag p)))),
    AspisRR.Repaired.frameAddress x (AspisRR.Repaired.OwnFrame.advance (H (AspisRR.Repaired.frameAddress x (AspisRR.Repaired.OwnFrame.semantic s row tag p)))), ?_, ?_, ?_, ⟨_, rfl⟩⟩ <;>
    simp [stepCode3, eval]

theorem rows_slot40 (x : AspisRR.Public) (H : Hash) (p : Nat → Fin 256 × Bytes) :
    ∀ (n row : Nat) (s : State) (i : Nat), i < n →
      ∃ a v, (eval H (rowsCode3 x p row n s)).1[3*i+1]? = some (a, v) ∧
        (eval H (rowsCode3 x p row n s)).2.values[i]? = some (Semantic.sample v) ∧
        (∃ u, a = challengeInput u) := by
  intro n
  induction n with
  | zero => intro row s i hi; omega
  | succ n ih =>
    intro row s i hi
    obtain ⟨a0, a1, a2, hr, hv, hs, hsh⟩ := step_reads40 x H s row (p row).1 (p row).2
    cases i with
    | zero =>
      refine ⟨a1, H a1, ?_, ?_, hsh⟩
      · simp [rowsCode3, eval_bind, eval, hr]
      · simp [rowsCode3, eval_bind, eval, hv]
    | succ i =>
      obtain ⟨a, v, h1, h2, h3⟩ := ih (row+1) (eval H (stepCode3 x s row (p row).1 (p row).2)).2.state i (by omega)
      refine ⟨a, v, ?_, ?_, h3⟩
      · simp only [rowsCode3, eval_bind, eval, List.append_nil, hr]
        rw [show 3*(i+1)+1 = (3*i+1)+3 by omega]
        simpa [List.getElem?_append_right] using h1
      · simp only [rowsCode3, eval_bind, eval, List.append_nil]
        simpa using h2

def semSlot40 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (i : Nat) : Option (Bytes × State) :=
  (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1[i]?

theorem rows_len40 (x : AspisRR.Public) (H : Hash) (p : Nat → Fin 256 × Bytes) :
    ∀ (n row : Nat) (s : State), (eval H (rowsCode3 x p row n s)).2.values.length = n := by
  intro n
  induction n with
  | zero => intro row s; simp [rowsCode3, eval]
  | succ n ih =>
    intro row s
    simp only [rowsCode3, eval_bind, eval, List.length_cons]
    rw [ih]

theorem semantic_success40 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    (∃ a v, semSlot40 x H attempt coins store r state prior helper pad enc mask 1 = some (a, v) ∧
      sem.lambda = Semantic.sample v ∧ (∃ u, a = challengeInput u)) ∧
    (∃ a v, semSlot40 x H attempt coins store r state prior helper pad enc mask 4 = some (a, v) ∧
      sem.chi = Semantic.sample v ∧ (∃ u, a = challengeInput u)) ∧
    (∀ i, i < 13 → ∃ a v, semSlot40 x H attempt coins store r state prior helper pad enc mask
        (6 + PModel.offset 18 19 + (3*i+1)) = some (a, v) ∧ sem.later[i]? = some (Semantic.sample v) ∧
        (∃ u, a = challengeInput u)) ∧ sem.later.length = 13 := by
  unfold semSlot40
  obtain ⟨a0, a1, a2, hr0, hv0, hs0, hsh0⟩ := step_reads40 x H state 0 0 []
  obtain ⟨b0, b1, b2, hr1, hv1, hs1, hsh1⟩ := step_reads40 x H (eval H (stepCode3 x state 0 0 [])).2.state 1 0 []
  rw [hs0] at hr1 hv1 hs1
  simp only [semanticCode, eval_bind, hr0, hr1, hv0, hv1, hs0, hs1] at success ⊢
  generalize hH : helper (Semantic.sample (H a1)) (Semantic.sample (H b1)) = hres at success ⊢
  cases hres with
  | error why => simp [eval] at success
  | ok raw =>
    simp only at success ⊢
    generalize hP : pad raw = pres at success ⊢
    cases pres with
    | error e => simp [eval] at success
    | ok hs =>
      simp only at success ⊢
      by_cases hlen : hs.length ≠ 1024
      · simp [hlen, eval] at success
      · by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · simp [hlen, hsum, eval] at success
        · simp only [hlen, hsum, if_false, eval_bind, eval, List.append_nil] at success ⊢
          have hsem := Semantic.Outcome.success.inj success
          subst hsem
          let ti := Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))
          have cnt : (eval H (c2Code3 x ti 18)).1.length = PModel.offset 18 19 := native_tree_count36s x H ti .c2 18
          generalize PModel.offset 18 19 = off at cnt ⊢
          refine ⟨⟨a1, H a1, rfl, rfl, hsh0⟩, ⟨b1, H b1, rfl, rfl, hsh1⟩, ?_, rows_len40 _ _ _ _ _ _⟩
          intro i hi
          obtain ⟨a, v, h1, h2, h3⟩ := rows_slot40 x H
            (Semantic.payloads (eval H (c2Code3 x (Semantic.c2Input attempt r hs fun _ => enc (restrictReady r)) 18)).2.1
              (mask (restrictReady r) hs)) 13 2 (H b2) i hi
          refine ⟨a, v, ?_, h2, h3⟩
          have g3 : ∀ (ys : List (Bytes × State)) (n : Nat) (t0 t1 t2 : Bytes × State),
              ([t0, t1, t2] ++ ys)[3+n]? = ys[n]? := by
            intro ys n t0 t1 t2
            rw [show 3 + n = n + 3 by omega]
            simp
          have g4 : ∀ (C R : List (Bytes × State)) (n : Nat),
              C.length = off → (C ++ R)[off + n]? = R[n]? := by
            intro C R n h
            rw [List.getElem?_append_right (by omega)]
            have e : off + n - C.length = n := by omega
            rw [e]
          rw [show 6 + off + (3*i+1) = 3 + (3 + (off + (3*i+1))) by omega]
          rw [g3, g3, g4 _ _ _ cnt]
          exact h1

section Defeq
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) (ready : Ready)
theorem df1 : (attemptInput27 H s k st).publicInput = s.publicInput := rfl
theorem df2 : (attemptInput27 H s k st).helper = s.helper := rfl
theorem df3 : (attemptInput27 H s k st).padding = paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st) := rfl
theorem df4 : (preludeRun26 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)) =
    eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput) := rfl
theorem df5 : (attemptInput27 H s k st).encodeC2 = (backbone21 s).encodeC2 := rfl
theorem df6 : (attemptInput27 H s k st).maskSum = (backbone21 s).maskSum := rfl

theorem sem_run40 :
    semanticRun26 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) ready =
    eval H (semanticCode s.publicInput (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
      (attemptData7 (backbone21 s).data k st).coins
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.store ready
      (lastState3 (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.trace.map EEvent.read ++
        (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.trace.length e)))
      s.helper (Semantic.applyPadding (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st)))
      (backbone21 s).encodeC2 (backbone21 s).maskSum) := by
  simp only [semanticRun26, df1, df2, df3, df4, df5, df6]

end Defeq

theorem prefix_slots40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    (∃ a v, (sourceTranscript36s H s k st).1[A40+1]? = some (a, v) ∧ q.sem.lambda = Semantic.sample v ∧
      (∃ u, a = challengeInput u)) ∧
    (∃ a v, (sourceTranscript36s H s k st).1[A40+4]? = some (a, v) ∧ q.sem.chi = Semantic.sample v ∧
      (∃ u, a = challengeInput u)) ∧
    (∀ i, i < 13 → ∃ a v, (sourceTranscript36s H s k st).1[B40+5+3*i+1]? = some (a, v) ∧
      q.sem.later[i]? = some (Semantic.sample v) ∧ (∃ u, a = challengeInput u)) ∧ q.sem.later.length = 13 := by
  have accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome =
      .Accepted q.ready := q.accepted
  have semantic : (eval H (semanticCode s.publicInput (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
      (attemptData7 (backbone21 s).data k st).coins
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.store q.ready
      (lastState3 (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2)
      ((eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.trace.map EEvent.read ++
        (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.trace.length e)))
      s.helper (Semantic.applyPadding (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st)))
      (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success q.sem := by
    rw [← sem_run40]; exact q.semantic
  have h1 := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) q.ready accepted
  have h2 := semantic_success40 s.publicInput H (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
    (attemptData7 (backbone21 s).data k st).coins
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.store q.ready
    (lastState3 (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2)
    _ s.helper (Semantic.applyPadding (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st)))
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.sem semantic
  have cnt : (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  have hA := A40_eq
  have hB := B40_eq
  have ho := height18_count36s
  obtain ⟨⟨a, v, e1, l, sa⟩, ⟨a', v', e2, c, sa'⟩, h3, hlen⟩ := h2
  have T : (sourceTranscript36s H s k st).1 = _ := h1
  refine ⟨⟨a, v, ?_, l, sa⟩, ⟨a', v', ?_, c, sa'⟩, ?_, hlen⟩
  · rw [T, app_slot40 _ _ A40 1 cnt]; exact e1
  · rw [T, app_slot40 _ _ A40 4 cnt]; exact e2
  · intro i hi
    obtain ⟨a'', v'', e3, l3, s3⟩ := h3 i hi
    refine ⟨a'', v'', ?_, l3, s3⟩
    rw [T, show B40 + 5 + 3*i + 1 = A40 + (6 + PModel.offset 18 19 + (3*i+1)) by omega,
      app_slot40 _ _ A40 _ cnt]
    exact e3

theorem slot_event40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) (b : Block33)
    (hb : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening) (j : Nat) (e : Bytes × State)
    (slot : (nativeAfterBlock36s H s k target b)[j]? = some e) :
    (((k, b, j), e.1), e.2) ∈ (eval (nativeLabelHash36s H) (labelledAfter36s H s k target)).1 := by
  have ib := slot_bound36s _ j e slot
  rw [native_after_block_reads36s] at slot ib
  rw [labelled_after_native_program36s]
  dsimp only
  rw [labelled_after_reads36s]
  simp only [List.mem_append]
  rcases hb with rfl | rfl | rfl
  · simp only [afterBlockReads36s] at slot ib
    have get := mark_reads_get36s k .prefixTranscript 0 _ j ib
    have ee := Option.some.inj ((List.getElem?_eq_getElem ib).symm.trans slot)
    rw [ee, Nat.zero_add] at get
    exact Or.inl (Or.inl (List.mem_of_getElem? get))
  · simp only [afterBlockReads36s] at slot ib
    have get := mark_reads_get36s k .arithmetic 0 _ j ib
    have ee := Option.some.inj ((List.getElem?_eq_getElem ib).symm.trans slot)
    rw [ee, Nat.zero_add] at get
    exact Or.inl (Or.inr (List.mem_of_getElem? get))
  · simp only [afterBlockReads36s] at slot ib
    have get := mark_reads_get36s k .opening 0 _ j ib
    have ee := Option.some.inj ((List.getElem?_eq_getElem ib).symm.trans slot)
    rw [ee, Nat.zero_add] at get
    exact Or.inr (List.mem_of_getElem? get)

theorem df7 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) :
    (attemptInput27 H s k st).arith4 = (backbone21 s).arith4 := rfl

theorem arith_rows40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∃ rows : List Row4, (sourceArithmetic36s H s k st).1 = rows.flatMap (fun z => z.reads s.publicInput) ∧
      rows.length = 12 ∧
      (∀ j, j < 10 → ∃ z, rows[j]? = some z ∧ q.sc.cursor.alpha[j]? = some (Semantic.sample z.squeezed)) ∧
      (∃ z, rows[10]? = some z ∧ q.circ.z0 = circleSample4 false z.squeezed) ∧
      (∃ z, rows[11]? = some z ∧ q.circ.z1 = circleSample4 true z.squeezed) ∧
      q.sc.cursor.alpha.length = 10 := by
  have ss := stage_sumcheck27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub q
  obtain ⟨hsc, hcut, hcirc⟩ := ss
  have pm := (prefix_materials26 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) q.ready q.sem
    q.accepted q.semantic).1
  generalize hM : restrictMaterial4 ⟨(attemptInput27 H s k st).publicInput,
    (attemptData7 (backbone21 s).data k st).variant, (attemptData7 (backbone21 s).data k st).witness, q.ready, q.sem⟩ = M
    at hsc hcirc pm
  have hMs : M.semantic = q.sem := by rw [← hM]; rfl
  rw [← hMs] at hsc
  have entered : sourceMaterial335 H s k st = some M := by
    simp only [sourceMaterial335, sourcePrefix335]
    exact pm
  obtain ⟨o, path, ev⟩ := sumcheckCode_eval (attemptInput27 H s k st).arith4
    ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic
    (attemptInput27 H s k st).publicInput H 10 0
    (initialCursor4 (attemptInput27 H s k st).arith4
      ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic)
  have hsco : q.sc = o := hsc.trans (congrArg Prod.snd ev)
  rw [hsco] at hcut hcirc ⊢
  have cinfo : ∃ u v : Row4,
      (eval H (circleCode (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M))
        s.publicInput o.cursor)).2.rows = [u, v] ∧
      (eval H (circleCode (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M))
        s.publicInput o.cursor)).2.z0 = circleSample4 false u.squeezed ∧
      (eval H (circleCode (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M))
        s.publicInput o.cursor)).2.z1 = circleSample4 true v.squeezed := by
    rw [circleCode_eval]
    exact ⟨_, _, rfl, rfl, rfl⟩
  have hcirc' : q.circ = (eval H (circleCode (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M))
        s.publicInput o.cursor)).2 := hcirc
  obtain ⟨u, v, hr, hz0, hz1⟩ := cinfo
  have cnt := (sumcheck_count4 (attemptInput27 H s k st).arith4
    ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic
    (attemptInput27 H s k st).publicInput H 10 0
    (initialCursor4 (attemptInput27 H s k st).arith4
      ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic) o path).1
  have len10 : o.rows.length = 10 := by simpa only [hcut, sumCount4] using cnt
  have rb := sumcheck_readback4 (attemptInput27 H s k st).arith4
    ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic
    (attemptInput27 H s k st).publicInput H 10 0
    (initialCursor4 (attemptInput27 H s k st).arith4
      ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 M)) M.semantic) o path
  let q' : ArithmeticPrefix35 H s k st := ⟨M, entered, o, path⟩
  have hrows := source_arithmetic_rows36s H s k st q'
  simp only [arithmeticRows35, q', hcut] at hrows
  rw [hr] at hrows
  refine ⟨o.rows ++ [u, v], hrows, by simp [len10], ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < o.rows.length := by omega
    refine ⟨o.rows[j], ?_, ?_⟩
    · rw [List.getElem?_append_left hj']
      exact List.getElem?_eq_getElem hj'
    · rw [rb]
      simp [initialCursor4, hj']
  · refine ⟨u, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), len10]
      rfl
    · rw [hcirc', hz0]
  · refine ⟨v, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), len10]
      rfl
    · rw [hcirc', hz1]
  · rw [rb]
    simp [initialCursor4, len10]

theorem arith_slots40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    (∀ j, j < 10 → ∃ a v, (sourceArithmetic36s H s k st).1[3*j+1]? = some (a, v) ∧
      q.sc.cursor.alpha[j]? = some (Semantic.sample v) ∧ ∃ u, a = challengeInput u) ∧
    (∃ a v, (sourceArithmetic36s H s k st).1[31]? = some (a, v) ∧ q.circ.z0 = circleSample4 false v ∧
      ∃ u, a = challengeInput u) ∧
    (∃ a v, (sourceArithmetic36s H s k st).1[34]? = some (a, v) ∧ q.circ.z1 = circleSample4 true v ∧
      ∃ u, a = challengeInput u) ∧ q.sc.cursor.alpha.length = 10 := by
  obtain ⟨rows, hT, hlen, hal, ⟨z0, h0, c0⟩, ⟨z1, h1, c1⟩, hal10⟩ := arith_rows40 H s k st pub q
  have slot : ∀ j (hj : j < rows.length), (sourceArithmetic36s H s k st).1[3*j+1]? =
      some (challengeInput rows[j].absorbed, rows[j].squeezed) := by
    intro j hj
    rw [hT, flatmap_fixed_slot36s _ 3 (fun z => by rfl) rows j 1 hj (by omega)]
    rfl
  refine ⟨?_, ?_, ?_, hal10⟩
  · intro j hj
    obtain ⟨z, hz, ha⟩ := hal j hj
    have hj' : j < rows.length := by omega
    have e1 : rows[j] = z := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hz)
    refine ⟨challengeInput rows[j].absorbed, rows[j].squeezed, slot j hj', ?_, _, rfl⟩
    rw [ha, e1]
  · have hj' : 10 < rows.length := by omega
    have e1 : rows[10] = z0 := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans h0)
    refine ⟨challengeInput rows[10].absorbed, rows[10].squeezed, slot 10 hj', ?_, _, rfl⟩
    rw [c0, e1]
  · have hj' : 11 < rows.length := by omega
    have e1 : rows[11] = z1 := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans h1)
    refine ⟨challengeInput rows[11].absorbed, rows[11].squeezed, slot 11 hj', ?_, _, rfl⟩
    rw [c1, e1]

theorem semantic_len_le40 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1.length ≤
      6 + PModel.offset 18 19 + 39 := by
  rcases semantic_trace_cases36s x H attempt coins store r state prior helper pad enc mask with short | ⟨hs, _, long⟩
  · rw [short, two_rows_count36s]; omega
  · rw [long]
    simp only [List.length_append]
    let ti := Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))
    have c2 : (eval H (c2Code3 x ti 18)).1.length = PModel.offset 18 19 := native_tree_count36s x H ti .c2 18
    rw [two_rows_count36s, c2, rowsCode3_slots]

theorem prefix_len_le40 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) :
    (afterPrefixResult36s H d x h helper padding enc mask r).1.length ≤ B40 + 44 := by
  have hB := B40_eq
  have ho := height18_count36s
  cases hr : r.2.outcome with
  | Rejected why => rw [prefix_rejected_reads36s H d x h helper padding enc mask r why hr]; simp
  | Accepted ready =>
    rw [prefix_accepted_reads36s H d x h helper padding enc mask r ready hr, List.length_append,
      c1_full_count36s, height18_count36s]
    have := semantic_len_le40 x H (nonceId d.coins.1) d.coins r.2.store ready
      (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
      (r.2.trace.map EEvent.read ++ (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map
        (fun e => .structured (relocate r.2.trace.length e)))
      helper (Semantic.applyPadding padding) enc mask
    omega

theorem salt_len40 (H : Hash) (c : Context) (seed : State) (tag : Fin 256) :
    (reads H (saltTrace H c seed tag)).length = 2*2^18 := by
  have := salts_native_length36s H c seed tag
  rw [saltsCode_eval] at this
  simpa only [saltTrace] using this

theorem fold_tree_len40 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) :
    (sreads x (foldedEvents6 x H d 18)).length = PModel.offset 18 19 := by
  have this : (eval H (foldedTreeCode6 x d 18)).1.length = PModel.offset 18 19 := native_tree_count36s x H d .folded 18
  rw [foldedTreeCode6_eval] at this
  dsimp only at this
  exact this

theorem qr_pair_slot40 (qr : QueryReceipt5) (R : List (Bytes × State)) (b ph : Nat)
    (hb : b < qr.pairs.length) (hph : ph < 2) :
    (qr.reads ++ R)[1 + (2*b+ph)]? = (Pair5.reads qr.pairs[b])[ph]? := by
  have fl : (qr.pairs.flatMap Pair5.reads).length = 2 * qr.pairs.length := by
    rw [pairsReads5_length]
  have e := flatmap_fixed_slot36s Pair5.reads 2 (fun _ => rfl) qr.pairs b ph hb hph
  simp only [QueryReceipt5.reads, List.cons_append]
  rw [show 1 + (2*b+ph) = (2*b+ph) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by omega), e]

section OpeningShape
open ComposeArithmetic24P
variable {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash)
    (st : State) (attempt : Nat) (ctx : Context) (seed : State)

theorem opening_fields40 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success) :
    (closedOpening6 a m x H 2 st attempt ctx seed).start =
      [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ∧
    (closedOpening6 a m x H 2 st attempt ctx seed).saltReads.length = 2*2^18 ∧
    ∃ rb, (closedOpening6 a m x H 2 st attempt ctx seed).rho = some rb := by
  unfold closedOpening6 at hs ⊢
  simp only [ne_eq, not_true_eq_false, ite_false] at hs ⊢
  dsimp only [gBlock24, kBlock24, qVector24, a0Block24, q1Vector24, w1Vector24, a1Block24, finalVector24,
    queryReceipt24, foldedInput24] at hw he hs ⊢
  simp only [restrictMaterial5] at hw he hs ⊢
  simp only [hw, he] at hs ⊢
  generalize hqr : queryAnswers5 H _ _ = qr at hs ⊢
  cases hso : qr.outcome with
  | exhausted p =>
    exfalso
    first
      | (simp only [hso] at hs; done)
      | (simp only [hso] at hs; cases hs; done)
      | (simp [hso] at hs; done)
      | (cases hs; done)
      | contradiction
  | accepted p stt =>
    simp only [hso]
    refine ⟨?_, ?_, _, rfl⟩
    · first | rfl | trivial
    · exact salt_len40 H ctx seed 0x72

theorem opening_accepted40 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success) :
    ∃ ps stt, (queryReceipt24 a m x H st attempt ctx seed w word).outcome = .accepted ps stt := by
  unfold closedOpening6 at hs
  simp only [ne_eq, not_true_eq_false, ite_false] at hs
  dsimp only [gBlock24, kBlock24, qVector24, a0Block24, q1Vector24, w1Vector24, a1Block24, finalVector24,
    queryReceipt24, foldedInput24] at hw he hs ⊢
  simp only [restrictMaterial5] at hw he hs ⊢
  simp only [hw, he] at hs
  generalize hqr : queryAnswers5 H _ _ = qr at hs ⊢
  cases hso : qr.outcome with
  | exhausted p =>
    exfalso
    first
      | (simp only [hso] at hs; done)
      | (simp only [hso] at hs; cases hs; done)
      | (simp [hso] at hs; done)
      | (cases hs; done)
      | contradiction
  | accepted p stt => exact ⟨p, stt, rfl⟩

theorem opening_slots40 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success) :
    let T := (closedOpening6 a m x H 2 st attempt ctx seed).reads x
    (∃ a' v, T[2]? = some (a', v) ∧ v = (gBlock24 a m x H st).squeezed ∧ ∃ u, a' = challengeInput u) ∧
    (∃ a' v, T[5]? = some (a', v) ∧ v = (kBlock24 a m x H st).squeezed ∧ ∃ u, a' = challengeInput u) ∧
    (∃ a' v, T[8]? = some (a', v) ∧ v = (a0Block24 a m x H st w).squeezed ∧ ∃ u, a' = challengeInput u) := by
  intro T
  have hn := opening_normal24 a m x H st attempt ctx seed w word hw he
  dsimp only at hn
  rw [openingCode_eval] at hn
  dsimp only at hn
  obtain ⟨hf, hsec, hq, htree, _, _⟩ := hn
  obtain ⟨hstart, hsalt, rb, hrho⟩ := opening_fields40 a m x H st attempt ctx seed w word hw he hs
  have hT : T = [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ++
      ((gBlock24 a m x H st).reads ++ ((kBlock24 a m x H st).reads ++ (a0Block24 a m x H st w).reads)) ++
      (closedOpening6 a m x H 2 st attempt ctx seed).saltReads ++ sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree ++
      (a1Block24 a m x H st attempt ctx seed w word).reads ++
      (queryReceipt24 a m x H st attempt ctx seed w word).reads ++ rb.reads := by
    simp only [T, OpeningResult6.reads, hf, hsec, hq, hrho, hstart, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Option.map_some, Option.getD_some]
  refine ⟨⟨(OpeningFrame5.squeeze (gBlock24 a m x H st).absorbed).address, (gBlock24 a m x H st).squeezed,
    ?_, rfl, _, rfl⟩, ⟨(OpeningFrame5.squeeze (kBlock24 a m x H st).absorbed).address,
    (kBlock24 a m x H st).squeezed, ?_, rfl, _, rfl⟩,
    ⟨(OpeningFrame5.squeeze (a0Block24 a m x H st w).absorbed).address,
    (a0Block24 a m x H st w).squeezed, ?_, rfl, _, rfl⟩⟩
  · rw [hT]; simp [Block5.reads]
  · rw [hT]; simp [Block5.reads]
  · rw [hT]; simp [Block5.reads]

theorem drop_slot40 {α : Type} (C R : List α) (n : Nat) (h : C.length ≤ n) :
    (C ++ R)[n]? = R[n - C.length]? := List.getElem?_append_right h

theorem query_reads_len40 (H : Hash) (s : State) (p : Bytes) :
    (queryAnswers5 H s p).reads.length = 17 := by
  simp only [queryAnswers5, QueryReceipt5.reads, List.length_cons, pairsReads5_length, pairsAnswers5_length]

theorem opening_tail40 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success) :
    let T := (closedOpening6 a m x H 2 st attempt ctx seed).reads x
    (∃ a' v, T[B40+10]? = some (a', v) ∧ v = (a1Block24 a m x H st attempt ctx seed w word).squeezed ∧
      ∃ u, a' = challengeInput u) ∧
    (∃ (bf : State) (pl : Bytes), pl.length = 2048 ∧ T[B40+12]? = some ((OpeningFrame5.absorb bf 31 pl).address,
      (queryReceipt24 a m x H st attempt ctx seed w word).absorbed)) ∧
    (∀ b, b < 8 → ∃ a' v a'' v', T[B40+13+2*b]? = some (a', v) ∧ T[B40+14+2*b]? = some (a'', v') ∧
      v = ((queryReceipt24 a m x H st attempt ctx seed w word).pairs[b]?.map Pair5.squeezed).getD (fun _ => 0) ∧
      v' = ((queryReceipt24 a m x H st attempt ctx seed w word).pairs[b]?.map Pair5.advanced).getD (fun _ => 0) ∧
      (∃ u, a' = challengeInput u) ∧ (∃ u, a'' = advanceInput u)) ∧
    (∃ rb : Block5, (closedOpening6 a m x H 2 st attempt ctx seed).rho = some rb ∧
      ∃ a' v, T[B40+30]? = some (a', v) ∧ v = rb.squeezed ∧ ∃ u, a' = challengeInput u) := by
  intro T
  have hn := opening_normal24 a m x H st attempt ctx seed w word hw he
  dsimp only at hn
  rw [openingCode_eval] at hn
  dsimp only at hn
  obtain ⟨hf, hsec, hq, htree, _, _⟩ := hn
  obtain ⟨hstart, hsalt, rb, hrho⟩ := opening_fields40 a m x H st attempt ctx seed w word hw he hs
  have hT : T = [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ++
      ((gBlock24 a m x H st).reads ++ ((kBlock24 a m x H st).reads ++ (a0Block24 a m x H st w).reads)) ++
      (closedOpening6 a m x H 2 st attempt ctx seed).saltReads ++ sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree ++
      (a1Block24 a m x H st attempt ctx seed w word).reads ++
      (queryReceipt24 a m x H st attempt ctx seed w word).reads ++ rb.reads := by
    simp only [T, OpeningResult6.reads, hf, hsec, hq, hrho, hstart, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Option.map_some, Option.getD_some]
  have htl : (sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree).length = PModel.offset 18 19 := by
    rw [htree]
    exact fold_tree_len40 x H _
  have hql : (queryReceipt24 a m x H st attempt ctx seed w word).reads.length = 17 := by
    unfold queryReceipt24
    exact query_reads_len40 _ _ _
  have hB := B40_eq
  have hA := A40_eq
  have ho := height18_count36s
  let X : List (Bytes × State) :=
    [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ++
      ((gBlock24 a m x H st).reads ++ ((kBlock24 a m x H st).reads ++ (a0Block24 a m x H st w).reads)) ++
      (closedOpening6 a m x H 2 st attempt ctx seed).saltReads ++
      sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree
  have hXl : X.length = B40 + 9 := by
    simp only [X, List.length_append, List.length_cons, List.length_nil, Block5.reads, hsalt, htl]
    omega
  have hT2 : T = X ++ ((a1Block24 a m x H st attempt ctx seed w word).reads ++
      ((queryReceipt24 a m x H st attempt ctx seed w word).reads ++ rb.reads)) := by
    rw [hT]
    simp only [X, List.append_assoc]
  have slot : ∀ n, T[B40 + 9 + n]? = ((a1Block24 a m x H st attempt ctx seed w word).reads ++
      ((queryReceipt24 a m x H st attempt ctx seed w word).reads ++ rb.reads))[n]? := by
    intro n
    rw [hT2, ← hXl]
    exact app_slot40 _ _ X.length n rfl
  have hpl : (queryReceipt24 a m x H st attempt ctx seed w word).pairs.length = 8 := by
    unfold queryReceipt24
    simp only [queryAnswers5, pairsAnswers5_length]
  have hpay : (queryReceipt24 a m x H st attempt ctx seed w word).payload.length = 2048 := by
    unfold queryReceipt24
    simp only [queryAnswers5]
    exact (a.encode (finalVector24 a m x H st attempt ctx seed w word)).property
  generalize queryReceipt24 a m x H st attempt ctx seed w word = qr at slot hpl hql hpay ⊢
  generalize a1Block24 a m x H st attempt ctx seed w word = b1 at slot ⊢
  refine ⟨⟨(OpeningFrame5.squeeze b1.absorbed).address, b1.squeezed, ?_, rfl, b1.absorbed, rfl⟩, ?_, ?_,
    ⟨rb, hrho, (OpeningFrame5.squeeze rb.absorbed).address, rb.squeezed, ?_, rfl, rb.absorbed, rfl⟩⟩
  · rw [show B40 + 10 = B40 + 9 + 1 by omega, slot]
    simp [Block5.reads]
  · refine ⟨qr.before, qr.payload, hpay, ?_⟩
    rw [show B40 + 12 = B40 + 9 + 3 by omega, slot]
    simp [Block5.reads, QueryReceipt5.reads]
  · intro b hb
    have hb2 : 2*b+1 < qr.pairs.length * 2 := by omega
    have fl : (qr.pairs.flatMap Pair5.reads).length = 16 := by
      rw [pairsReads5_length]; omega
    have e1 := flatmap_fixed_slot36s Pair5.reads 2 (fun _ => rfl) qr.pairs b 0 (by omega) (by omega)
    have e2 := flatmap_fixed_slot36s Pair5.reads 2 (fun _ => rfl) qr.pairs b 1 (by omega) (by omega)
    have hbl : b < qr.pairs.length := by omega
    obtain ⟨pr, hpr⟩ : ∃ pr, qr.pairs[b]? = some pr := ⟨qr.pairs[b], List.getElem?_eq_getElem hbl⟩
    have hpr' : qr.pairs[b] = pr := Option.some.inj ((List.getElem?_eq_getElem hbl).symm.trans hpr)
    refine ⟨(OpeningFrame5.squeeze pr.before).address, pr.squeezed, (OpeningFrame5.advance pr.before).address,
      pr.advanced, ?_, ?_, ?_, ?_, ⟨pr.before, rfl⟩, ⟨pr.before, rfl⟩⟩
    · rw [show B40 + 13 + 2*b = B40 + 9 + (3 + (1 + (2*b+0))) by omega, slot,
        app_slot40 _ _ 3 _ (by simp [Block5.reads]), qr_pair_slot40 qr _ b 0 hbl (by omega), hpr']
      rfl
    · rw [show B40 + 14 + 2*b = B40 + 9 + (3 + (1 + (2*b+1))) by omega, slot,
        app_slot40 _ _ 3 _ (by simp [Block5.reads]), qr_pair_slot40 qr _ b 1 hbl (by omega), hpr']
      rfl
    · rw [hpr]; rfl
    · rw [hpr]; rfl
  · rw [show B40 + 30 = B40 + 9 + (3 + (17 + 1)) by omega, slot,
      app_slot40 _ _ 3 _ (by simp [Block5.reads]), app_slot40 _ _ 17 _ hql]
    simp [Block5.reads]

end OpeningShape

section OpeningStage
open ComposeArithmetic24P

theorem variant_two40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    s.variant = 2 := by
  obtain ⟨m, ctx, seed, st', hm, hop⟩ := body_opening26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.op q.opening
  have hcut : (closedOpening6 (backbone21 s).arith5 m s.publicInput H s.variant st'
      (nonceId (s.data k).coins.1) ctx seed).cut = .success := by
    have := q.op_cut
    rw [hop, openingCode_eval] at this
    exact this
  by_contra hne
  unfold closedOpening6 at hcut
  rw [if_pos hne] at hcut
  simp [emptyOpening6] at hcut

theorem opening_stage40 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∃ qr : QueryReceipt5, qr.pairs.length = 8 ∧ q.received.queries = qr.outcome.positions ∧
      (∃ ps stt, qr.outcome = .accepted ps stt) ∧
      (∃ a v, (sourceOpening36s H s k st).1[2]? = some (a, v) ∧ q.received.gamma = gammaSample5 v ∧
        ∃ u, a = challengeInput u) ∧
      (∃ a v, (sourceOpening36s H s k st).1[5]? = some (a, v) ∧ q.received.kappa = ordinarySample5 v ∧
        ∃ u, a = challengeInput u) ∧
      (∃ a v, (sourceOpening36s H s k st).1[8]? = some (a, v) ∧ q.received.alpha0 = ordinarySample5 v ∧
        ∃ u, a = challengeInput u) ∧
      (∃ a v, (sourceOpening36s H s k st).1[B40+10]? = some (a, v) ∧ q.received.alpha1 = ordinarySample5 v ∧
        ∃ u, a = challengeInput u) ∧
      (∃ (bf : State) (pl : Bytes), pl.length = 2048 ∧ (sourceOpening36s H s k st).1[B40+12]? =
        some ((OpeningFrame5.absorb bf 31 pl).address, qr.absorbed)) ∧
      (∀ b, b < 8 → ∃ a v a' v', (sourceOpening36s H s k st).1[B40+13+2*b]? = some (a, v) ∧
        (sourceOpening36s H s k st).1[B40+14+2*b]? = some (a', v') ∧
        v = (qr.pairs[b]?.map Pair5.squeezed).getD (fun _ => 0) ∧
        v' = (qr.pairs[b]?.map Pair5.advanced).getD (fun _ => 0) ∧
        (∃ u, a = challengeInput u) ∧ (∃ u, a' = advanceInput u)) ∧
      (∃ a v, (sourceOpening36s H s k st).1[B40+30]? = some (a, v) ∧ q.received.rho = Semantic.sample v ∧
        ∃ u, a = challengeInput u) := by
  obtain ⟨m, ctx, seed, st', hm, hop⟩ := body_opening26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.op q.opening
  have opened : sourceOpeningMaterial35 H s k st = some (m, ctx, seed, st') := hm
  have hread := source_opening_closed_reads36s H s k st
  rw [opened] at hread
  dsimp only at hread
  have hcut : (closedOpening6 (backbone21 s).arith5 m s.publicInput H s.variant st'
      (nonceId (s.data k).coins.1) ctx seed).cut = .success := by
    have := q.op_cut
    rw [hop, openingCode_eval] at this
    exact this
  have hv : s.variant = 2 := by
    by_contra hne
    unfold closedOpening6 at hcut
    rw [if_pos hne] at hcut
    simp [emptyOpening6] at hcut
  rw [hv] at hread hcut
  have hopc : q.op = closedOpening6 (backbone21 s).arith5 m s.publicInput H 2 st'
      (nonceId (s.data k).coins.1) ctx seed := by
    have e : q.op = closedOpening6 (backbone21 s).arith5 m s.publicInput H s.variant st'
        (nonceId (s.data k).coins.1) ctx seed := by
      rw [hop, openingCode_eval]
      rfl
    rw [hv] at e
    exact e
  obtain ⟨w, word, hw, he⟩ := opening_allocations27 (backbone21 s).arith5 m s.publicInput H st'
    (nonceId (s.data k).coins.1) ctx seed hcut
  have sl := opening_slots40 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed
    w word hw he hcut
  have tl := opening_tail40 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed
    w word hw he hcut
  have ac := opening_accepted40 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed
    w word hw he hcut
  have hn := opening_normal24 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed
    w word hw he
  dsimp only at hn sl tl
  rw [openingCode_eval] at hn
  dsimp only at hn
  obtain ⟨hf, hsec, hq, htree, _, _⟩ := hn
  obtain ⟨gb, kb, ab, bb, qr', rho', hg, hk, ha, hb, hq', hr, hrec⟩ :=
    challenge_receipt24 q.sem q.sc q.circ q.op q.received q.challenges
  rw [hopc, hf] at hg hk ha
  rw [hopc, hsec] at hb
  rw [hopc, hq] at hq'
  rw [hopc] at hr
  have e_g : gb = gBlock24 (backbone21 s).arith5 m s.publicInput H st' := (Option.some.inj hg).symm
  have e_k : kb = kBlock24 (backbone21 s).arith5 m s.publicInput H st' := (Option.some.inj hk).symm
  have e_a : ab = a0Block24 (backbone21 s).arith5 m s.publicInput H st' w := (Option.some.inj ha).symm
  have e_b : bb = a1Block24 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed w word :=
    (Option.some.inj hb).symm
  have e_q : qr' = queryReceipt24 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed w word :=
    (Option.some.inj hq').symm
  obtain ⟨hsl2, hsl5, hsl8⟩ := sl
  obtain ⟨hal1, habs, hpairs, rb, hrb, hrho⟩ := tl
  rw [hread]
  rw [hrb] at hr
  have e_r : rho' = rb := (Option.some.inj hr).symm
  subst e_g e_k e_a e_b e_q e_r
  have hpl : (queryReceipt24 (backbone21 s).arith5 m s.publicInput H st' (nonceId (s.data k).coins.1) ctx seed
      w word).pairs.length = 8 := by
    unfold queryReceipt24
    simp only [queryAnswers5, pairsAnswers5_length]
  obtain ⟨a2, v2, e2, h2, u2, hu2⟩ := hsl2
  obtain ⟨a5, v5, e5, h5, u5, hu5⟩ := hsl5
  obtain ⟨a8, v8, e8, h8, u8, hu8⟩ := hsl8
  obtain ⟨a1, v1, e1, h1, u1, hu1⟩ := hal1
  obtain ⟨bf, pl, hpl2, ea⟩ := habs
  obtain ⟨ar, vr, er, hr', ur, hur⟩ := hrho
  refine ⟨_, hpl, ?_, ac, ⟨a2, v2, e2, ?_, u2, hu2⟩, ⟨a5, v5, e5, ?_, u5, hu5⟩, ⟨a8, v8, e8, ?_, u8, hu8⟩,
    ⟨a1, v1, e1, ?_, u1, hu1⟩, ⟨bf, pl, hpl2, ea⟩, hpairs, ⟨ar, vr, er, ?_, ur, hur⟩⟩
  · rw [hrec]
  · rw [hrec, h2]
  · rw [hrec, h5]
  · rw [hrec, h8]
  · rw [hrec, h1]
  · rw [hrec, hr']

end OpeningStage

end Programs

section Sites

theorem site_prefix_row40 (b : Block33) (i r ph : Nat) (hr : r < 15) (h : site33 b i = .semantic r ph) :
    b = .prefixTranscript ∧ i = (if r < 2 then A40 + 3*r + ph else B40 + 5 + 3*(r-2) + ph) := by
  have hA := A40_eq
  have hB := B40_eq
  cases b <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> split_ifs <;> simp at h <;> omega)

def posPrefix40 (r ph : Nat) : Nat := if r < 2 then A40 + 3*r + ph else B40 + 5 + 3*(r-2) + ph

theorem site_prefix_pos40 (r ph : Nat) (hr : r < 15) (hph : ph < 3) :
    site33 .prefixTranscript (posPrefix40 r ph) = .semantic r ph := by
  have hA := A40_eq
  have hB := B40_eq
  unfold posPrefix40
  simp only [site33, prefixSite33]
  have npos : 0 < 2^18 := by positivity
  generalize (2^18 : Nat) = N at hA hB npos ⊢
  by_cases h2 : r < 2
  · rw [if_pos h2]
    have c1 : ¬ (A40 + 3*r + ph < 2*N-1) := by omega
    have c2 : ¬ (A40 + 3*r + ph = 2*N-1) := by omega
    have c3 : A40 + 3*r + ph < 2*N+6 := by omega
    have f1 : (A40 + 3*r + ph - 2*N)/3 = r := by omega
    have f2 : (A40 + 3*r + ph - 2*N)%3 = ph := by omega
    rw [if_neg c1, if_neg c2, if_pos c3, f1, f2]
  · rw [if_neg h2]
    have c1 : ¬ (B40 + 5 + 3*(r-2) + ph < 2*N-1) := by omega
    have c2 : ¬ (B40 + 5 + 3*(r-2) + ph = 2*N-1) := by omega
    have c3 : ¬ (B40 + 5 + 3*(r-2) + ph < 2*N+6) := by omega
    have c4 : ¬ (B40 + 5 + 3*(r-2) + ph < 4*N+5) := by omega
    have f1 : 2 + (B40 + 5 + 3*(r-2) + ph - (4*N+5))/3 = r := by omega
    have f2 : (B40 + 5 + 3*(r-2) + ph - (4*N+5))%3 = ph := by omega
    rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, f1, f2]

theorem site_arith_row40 (b : Block33) (i R ph : Nat) (hR : 15 ≤ R) (hph : ph < 3)
    (h : site33 b i = .semantic R ph) :
    (b = .arithmetic ∧ i = 3*(R-15)+ph) ∨ (b = .prefixTranscript ∧ i = B40 + 5 + 3*(R-2) + ph) := by
  have hA := A40_eq
  have hB := B40_eq
  cases b <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (left; refine ⟨rfl, ?_⟩; simp at h; omega)
    | (right; refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

theorem open_site_inj40 (i0 j : Nat) (hj : tcIndex33 (.opening, j)) (h : openingSite33 i0 = openingSite33 j) :
    i0 = j := by
  unfold tcIndex33 at hj
  simp only [site33] at hj
  unfold openingSite33 at hj h
  simp only [saltSite33, treeSite33] at hj h
  have npos : 0 < 2^18 := by positivity
  generalize (2^18 : Nat) = N at hj h npos
  split_ifs at hj h <;> simp_all <;> omega

theorem site_opening_block40 (b0 : Block33) (i0 j : Nat) (hj : tcIndex33 (.opening, j))
    (h : site33 b0 i0 = site33 .opening j) : b0 = .opening ∧ i0 = j := by
  cases b0
  case opening => exact ⟨rfl, open_site_inj40 i0 j hj (by simpa only [site33] using h)⟩
  all_goals
    exfalso
    unfold tcIndex33 at hj
    have ns1 : ∀ r ph, site33 .opening j ≠ .semantic r ph := by
      intro r ph hS'
      simp only [site33, openingSite33, saltSite33, treeSite33] at hS'
      split_ifs at hS' <;> simp at hS'
    have ns2 : site33 .opening j ≠ .semanticStart := by
      intro hS'
      simp only [site33, openingSite33, saltSite33, treeSite33] at hS'
      split_ifs at hS' <;> simp at hS'
    generalize site33 .opening j = S at hj h ns1 ns2
    simp only [site33, saltSite33, treeSite33, prefixSite33] at h
    (try split_ifs at h) <;> (cases S <;> simp_all)

theorem tc_not_stmt40 (b : Block33) (j : Nat) (hj : tcIndex33 (b, j)) :
    site33 b j ≠ .statement ∧ site33 b j ≠ .precommit := by
  unfold tcIndex33 at hj
  constructor <;> intro h <;> rw [h] at hj <;> simp at hj

theorem tc_open_pos40 (j : Nat)
    (hj : j = 2 ∨ j = 5 ∨ j = 8 ∨ j = B40+10 ∨ j = B40+12 ∨ (B40+13 ≤ j ∧ j < B40+29) ∨ j = B40+30) :
    tcIndex33 (.opening, j) := by
  have hB := B40_eq
  unfold tcIndex33
  simp only [site33]
  unfold openingSite33
  simp only [saltSite33, treeSite33]
  have npos : 0 < 2^18 := by positivity
  generalize (2^18 : Nat) = N at hB npos hj
  split_ifs <;> simp <;> omega

theorem tc_prefix_pos40 (r : Nat) (hr : r < 15) : tcIndex33 (.prefixTranscript, sqPrefix40 r) := by
  have site : site33 .prefixTranscript (sqPrefix40 r) = .semantic r 1 := by
    have := site_prefix_pos40 r 1 hr (by omega)
    unfold posPrefix40 at this
    unfold sqPrefix40
    by_cases h2 : r < 2
    · rw [if_pos h2] at this ⊢; exact this
    · rw [if_neg h2] at this ⊢; exact this
  unfold tcIndex33
  rw [site]
  trivial

theorem tc_arith_pos40 (j : Nat) : tcIndex33 (.arithmetic, 3*j+1) := by
  unfold tcIndex33
  simp only [site33]

end Sites

section GlobalEvents
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem event_in_evs40 (G : Glob38 s store sigma ρ) (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (b : Block33) (hb : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening) (j : Nat) (e : Bytes × State)
    (slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s a target b)[j]? = some e) :
    ∃ ev ∈ G.g.evs, ev.ra.1 = (a, b, j) ∧ ev.ra.2 = e.1 ∧ ev.val = e.2 := by
  have mem := slot_event40 _ s a target b hb j e slot
  have mem2 : (((a, b, j), e.1), e.2) ∈ (eval (nativeLabelHash36s
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) (attempt33 s a target)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_right _ mem
  have mem3 := reached_labelled39 _ s 8 0 store a target reached _ mem2
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos G.precheck]
  rw [← call, labelled38 s store sigma (DR ρ) G.g G.hg] at mem3
  obtain ⟨ev, hev, heq⟩ := List.mem_map.mp mem3
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  exact ⟨ev, hev, congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩

theorem tc_unshared40 (G : Glob38 s store sigma ρ) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs) (kd : Kind35)
    (shape : Shape35 s.publicInput.pubBytes.length kd e.ra.2) (kd_ne : kd ≠ .statement) :
    e.addr ∉ sourceShared35 s store := by
  intro hS
  have ad := evs_addr38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg e he
  have anchor : e.addr = sourceAnchor35 s store := Finset.mem_singleton.mp hS
  have pubmem : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  have bytes : e.ra.2 = s.publicInput.pubBytes :=
    enc_inj38 s store _ _ (cover38 s store sigma (DR ρ) G.g G.hg e he) pubmem
      (by rw [← ad, anchor, enc_pub38])
  exact kd_ne (shared_only_statement35 s.publicInput G.guard kd _ shape bytes)

theorem tc_first40 (G : Glob38 s store sigma ρ) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs) (kd : Kind35)
    (shape : Shape35 s.publicInput.pubBytes.length kd e.ra.2) (kd_ne : kd ≠ .statement)
    (nonStatement : site33 e.ra.1.2.1 e.ra.1.2.2 ≠ .statement)
    (nonPrecommit : site33 e.ra.1.2.1 e.ra.1.2.2 ≠ .precommit)
    (uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 e.ra.1.2.1 e.ra.1.2.2 →
      e0.ra.1.2 = e.ra.1.2) :
    e.first = true ∧ e.val = ρ e.ra.1 := by
  have first : e.first = true := by
    by_contra hf
    have hf' : e.first = false := by simpa using hf
    obtain ⟨pre, post, hev⟩ := List.append_of_mem he
    rcases first_false39 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg pre e post hev hf'
      with h1 | h1 | ⟨e0, he0, hea⟩
    · exact tc_unshared40 G e he kd shape kd_ne h1
    · exact h1 rfl
    · have he0' : e0 ∈ G.g.evs := by rw [hev]; exact List.mem_append_left _ he0
      have hint := hall38 s store sigma (DR ρ) G.g G.hg G.guard G.precheck G.c2width G.safe e0 e he0' he hea
      have nd := labels_nodup39 G
      rw [hev, List.map_append, List.map_cons] at nd
      obtain ⟨_, _, hd⟩ := List.nodup_append.mp nd
      unfold Intended36s IntendedSite36s callSite36s at hint
      rcases hint with h | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · have h' := Prod.mk.inj h
        have lab : e0.ra.1 = e.ra.1 := Prod.ext h'.1 (uniq e0 he0' h'.2)
        exact hd e0.ra.1 (List.mem_map.mpr ⟨e0, he0, rfl⟩) e.ra.1 List.mem_cons_self lab
      · exact nonStatement h2
      · exact nonPrecommit h2
  refine ⟨first, ?_⟩
  obtain ⟨j, hj⟩ := val_first39 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg e he first
  exact hj

theorem prefix_event_bound40 (G : Glob38 s store sigma ρ) (e0 : Ev38 (AdS38 s store)) (he : e0 ∈ G.g.evs)
    (hb : e0.ra.1.2.1 = .prefixTranscript) : e0.ra.1.2.2 < B40 + 44 := by
  have mem : (e0.ra, e0.val) ∈ (eval (nativeLabelHash36s
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma (DR ρ) G.g G.hg]
    exact List.mem_map.mpr ⟨e0, he, rfl⟩
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos G.precheck]
  rw [call] at mem
  obtain ⟨a, sa, ra, hxa⟩ := labelled_call_read_attempt36s _ s 8 0 store (e0.ra, e0.val) mem
  rw [labelled_attempt_reads36s, List.mem_append] at hxa
  rcases hxa with hx | hx
  · exfalso
    have all := eval_all33 _ _ (nativeLabelHash36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
      (by unfold labelledPrelude36s; exact (prelude_bounds33 _ _ _ _ _ _ _).1) _ hx
    have r8 := all.2.2
    simp only [hb, blockRank33] at r8
    omega
  · obtain ⟨i, lab, slot⟩ := labelled_after_prefix_ordinal36s _ s a sa (e0.ra, e0.val) hx hb
    have bound := slot_bound36s _ i _ slot
    have len := prefix_len_le40 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptData7 (backbone21 s).data a sa) s.publicInput s.history s.helper
      (paddingAt14m (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (backbone21 s) (padding21 s)
        (attemptData7 (backbone21 s).data a sa))
      (backbone21 s).encodeC2 (backbone21 s).maskSum
      (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (preludeProgram14m (attemptData7 (backbone21 s).data a sa) s.publicInput))
    have idx : e0.ra.1.2.2 = i := congrArg (fun r => r.2.2) lab
    rw [idx]
    exact lt_of_lt_of_le bound len

theorem event_cover40 (G : Glob38 s store sigma ρ) (ev : Ev38 (AdS38 s store)) (he : ev ∈ G.g.evs) :
    ev.ra.1.2 ∈ indexCover33 (guarded33 s store) := by
  have mem : (ev.ra, ev.val) ∈ (eval (nativeLabelHash36s
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma (DR ρ) G.g G.hg]
    exact List.mem_map.mpr ⟨ev, he, rfl⟩
  have all := eval_all33 (fun r => r ∈ roles33 (guarded33 s store)) (guarded33 s store)
    (nativeLabelHash36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) (roles_all33 _) _ mem
  exact index_mem33 _ _ all

theorem slot_cover40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (b : Block33) (hb : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening) (j : Nat) (e : Bytes × State)
    (slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st b)[j]? =
      some e) :
    (b, j) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨ev, hev, lab, _, _⟩ := event_in_evs40 G k st reached b hb j e slot
  have := event_cover40 G ev hev
  rw [lab] at this
  exact this

theorem tc_slot_value40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (b : Block33) (hb : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening) (j : Nat) (a : Bytes) (v : State)
    (slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st b)[j]? =
      some (a, v))
    (kd : Kind35) (shape : Shape35 s.publicInput.pubBytes.length kd a) (kd_ne : kd ≠ .statement)
    (h1 : site33 b j ≠ .statement) (h2 : site33 b j ≠ .precommit)
    (uniq : ∀ b0 i0, site33 b0 i0 = site33 b j → b0 = b ∧ i0 = j) :
    v = ρ (k, b, j) := by
  obtain ⟨ev, hev, lab, addr, val⟩ := event_in_evs40 G k st reached b hb j (a, v) slot
  have sh : Shape35 s.publicInput.pubBytes.length kd ev.ra.2 := by
    rw [addr]; exact shape
  have fv := (tc_first40 G ev hev kd sh kd_ne (by rw [lab]; exact h1) (by rw [lab]; exact h2)
    (fun e0 he0 hsite => by
      rw [lab] at hsite ⊢
      obtain ⟨c1, c2⟩ := uniq _ _ hsite
      exact Prod.ext c1 c2)).2
  rw [lab] at fv
  exact val.symm.trans fv

theorem tc_slot_value40b (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (b : Block33) (hb : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening) (j : Nat) (a : Bytes) (v : State)
    (slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st b)[j]? =
      some (a, v))
    (kd : Kind35) (shape : Shape35 s.publicInput.pubBytes.length kd a) (kd_ne : kd ≠ .statement)
    (h1 : site33 b j ≠ .statement) (h2 : site33 b j ≠ .precommit)
    (uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 b j → e0.ra.1.2 = (b, j)) :
    v = ρ (k, b, j) := by
  obtain ⟨ev, hev, lab, addr, val⟩ := event_in_evs40 G k st reached b hb j (a, v) slot
  have sh : Shape35 s.publicInput.pubBytes.length kd ev.ra.2 := by
    rw [addr]; exact shape
  have fv := (tc_first40 G ev hev kd sh kd_ne (by rw [lab]; exact h1) (by rw [lab]; exact h2)
    (fun e0 he0 hsite => by
      rw [lab] at hsite ⊢
      exact uniq e0 he0 hsite)).2
  rw [lab] at fv
  exact val.symm.trans fv

theorem arith_value40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (j : Nat) (hj : j < 12) (a : Bytes) (v : State)
    (slot : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[3*j+1]? =
      some (a, v))
    (u : State) (shape : a = challengeInput u) :
    v = ρ (k, .arithmetic, 3*j+1) := by
  have site : site33 .arithmetic (3*j+1) = .semantic (15+j) 1 := by
    simp only [site33]
    have e1 : (3*j+1)/3 = j := by omega
    have e2 : (3*j+1)%3 = 1 := by omega
    rw [e1, e2]
  refine tc_slot_value40b G k st reached .arithmetic (Or.inr (Or.inl rfl)) _ a v slot .squeeze (by rw [shape]; exact squeeze_shape35 _ _) (by decide)
    (by rw [site]; simp) (by rw [site]; simp) ?_
  intro e0 he0 h
  rw [site] at h
  rcases site_arith_row40 _ _ _ _ (by omega) (by omega) h with ⟨hb0, hi0⟩ | ⟨hb0, hi0⟩
  · exact Prod.ext hb0 (by rw [hi0]; omega)
  · exfalso
    have := prefix_event_bound40 G e0 he0 hb0
    have hB := B40_eq
    omega

theorem prefix_value40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Nat) (hr : r < 15) (j : Nat) (hj : j = posPrefix40 r 1) (a : Bytes) (v : State)
    (slot : (sourceTranscript36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? =
      some (a, v))
    (u : State) (shape : a = challengeInput u) :
    v = ρ (k, .prefixTranscript, j) := by
  subst hj
  have site := site_prefix_pos40 r 1 hr (by omega)
  refine tc_slot_value40 G k st reached .prefixTranscript (Or.inl rfl) _ a v slot .squeeze (by rw [shape]; exact squeeze_shape35 _ _) (by decide)
    (by rw [site]; simp) (by rw [site]; simp) ?_
  intro b0 i0 h
  rw [site] at h
  have := site_prefix_row40 b0 i0 r 1 hr h
  exact ⟨this.1, by rw [this.2]; rfl⟩

theorem prefix_decode40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.sem.lambda = lambda40 (fun b i => ρ (k, b, i)) ∧ q.sem.chi = chi40 (fun b i => ρ (k, b, i)) ∧
    (∀ i : Fin 13, q.sem.later[i.val]? = some (later40 (fun b i => ρ (k, b, i)) i)) ∧ q.sem.later.length = 13 := by
  obtain ⟨⟨a, v, e1, l, u, hu⟩, ⟨a', v', e2, c, u', hu'⟩, h3, hlen⟩ := prefix_slots40 _ s k st pub q
  have s0 : sqPrefix40 0 = A40 + 1 := by unfold sqPrefix40; simp
  have s1 : sqPrefix40 1 = A40 + 4 := by unfold sqPrefix40; simp
  have v1 := prefix_value40 G k st reached 0 (by omega) (A40+1) (by unfold posPrefix40; simp) a v e1 u hu
  have v2 := prefix_value40 G k st reached 1 (by omega) (A40+4) (by unfold posPrefix40; simp) a' v' e2 u' hu'
  refine ⟨?_, ?_, ?_, hlen⟩
  · rw [l, v1]; unfold lambda40; rw [s0]
  · rw [c, v2]; unfold chi40; rw [s1]
  · intro i
    obtain ⟨a'', v'', e3, l3, u'', hu''⟩ := h3 i.val i.isLt
    have s3 : sqPrefix40 (2 + i.val) = B40 + 5 + 3*i.val + 1 := by
      unfold sqPrefix40
      rw [if_neg (by omega)]
      omega
    have v3 := prefix_value40 G k st reached (2 + i.val) (by omega) (B40+5+3*i.val+1)
      (by unfold posPrefix40; rw [if_neg (by omega)]; omega) a'' v'' e3 u'' hu''
    rw [l3, v3]
    unfold later40
    rw [s3]

theorem arith_decode40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    (∀ j : Fin 10, q.sc.cursor.alpha[j.val]? = some (alpha40 (fun b i => ρ (k, b, i)) j)) ∧
    q.circ.z0 = z0v40 (fun b i => ρ (k, b, i)) ∧ q.circ.z1 = z1v40 (fun b i => ρ (k, b, i)) ∧
    q.sc.cursor.alpha.length = 10 := by
  obtain ⟨hal, ⟨a0, v0, e0, c0, u0, hu0⟩, ⟨a1, v1, e1, c1, u1, hu1⟩, hal10⟩ := arith_slots40 _ s k st pub q
  refine ⟨?_, ?_, ?_, hal10⟩
  · intro j
    obtain ⟨a, v, e, l, u, hu⟩ := hal j.val j.isLt
    have hv := arith_value40 G k st reached j.val (by omega) a v e u hu
    rw [l, hv]
    rfl
  · have hv := arith_value40 G k st reached 10 (by omega) a0 v0 (by simpa using e0) u0 hu0
    rw [c0, hv]
    rfl
  · have hv := arith_value40 G k st reached 11 (by omega) a1 v1 (by simpa using e1) u1 hu1
    rw [c1, hv]
    rfl

theorem opening_value40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (j : Nat) (hj : tcIndex33 (.opening, j)) (a : Bytes) (v : State)
    (slot : (sourceOpening36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? =
      some (a, v))
    (kd : Kind35) (shape : Shape35 s.publicInput.pubBytes.length kd a) (kd_ne : kd ≠ .statement) :
    v = ρ (k, .opening, j) := by
  obtain ⟨n1, n2⟩ := tc_not_stmt40 .opening j hj
  exact tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) j a v slot kd shape kd_ne n1 n2
    (fun e0 he0 h => by
      obtain ⟨hb, hi⟩ := site_opening_block40 _ _ j hj h
      exact Prod.ext hb hi)

theorem opening_decode40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.received.gamma = gamma40 (fun b i => ρ (k, b, i)) ∧ q.received.kappa = kappa40 (fun b i => ρ (k, b, i)) ∧
    q.received.alpha0 = alpha0v40 (fun b i => ρ (k, b, i)) ∧ q.received.alpha1 = alpha1v40 (fun b i => ρ (k, b, i)) ∧
    q.received.queries = positions40 (fun b i => ρ (k, b, i)) ∧ accepted40 (fun b i => ρ (k, b, i)) = true ∧
    q.received.rho = rho40 (fun b i => ρ (k, b, i)) := by
  obtain ⟨qr, hpl, hq, hacc, ⟨a2, v2, e2, h2, u2, hu2⟩, ⟨a5, v5, e5, h5, u5, hu5⟩, ⟨a8, v8, e8, h8, u8, hu8⟩,
    ⟨a1, v1, e1, h1, u1, hu1⟩, ⟨bf, pl, hpl2, eabs⟩, hpairs, ⟨ar, vr, er, hr, ur, hur⟩⟩ :=
    opening_stage40 _ s k st pub q
  have sq : ∀ (a : Bytes) (u : State), a = challengeInput u → Shape35 s.publicInput.pubBytes.length .squeeze a := by
    intro a u hu; rw [hu]; exact squeeze_shape35 _ _
  have adv : ∀ (a : Bytes) (u : State), a = advanceInput u → Shape35 s.publicInput.pubBytes.length .advance a := by
    intro a u hu; rw [hu]; exact advance_shape35 _ _
  have vg := opening_value40 G k st reached 2 (tc_open_pos40 2 (by omega)) a2 v2 e2 _ (sq _ _ hu2) (by decide)
  have vk := opening_value40 G k st reached 5 (tc_open_pos40 5 (by omega)) a5 v5 e5 _ (sq _ _ hu5) (by decide)
  have va := opening_value40 G k st reached 8 (tc_open_pos40 8 (by omega)) a8 v8 e8 _ (sq _ _ hu8) (by decide)
  have v1' := opening_value40 G k st reached (B40+10) (tc_open_pos40 _ (by omega)) a1 v1 e1 _ (sq _ _ hu1) (by decide)
  have vr' := opening_value40 G k st reached (B40+30) (tc_open_pos40 _ (by omega)) ar vr er _ (sq _ _ hur) (by decide)
  have vab := opening_value40 G k st reached (B40+12) (tc_open_pos40 _ (by omega)) _ qr.absorbed eabs
    (openingKind35 31) (source_opening_shape35 _ bf 31 pl (by omega) (by omega)
      (by simp [openingPayloadWidth35, hpl2])) (by decide)
  have hpair : ∀ b, b < 8 → (qr.pairs[b]?.map Pair5.squeezed).getD (fun _ => 0) = ρ (k, .opening, B40+13+2*b) ∧
      (qr.pairs[b]?.map Pair5.advanced).getD (fun _ => 0) = ρ (k, .opening, B40+14+2*b) := by
    intro b hb
    obtain ⟨pa, pv, pa', pv', es, ea, hsq, hav, ush, ash⟩ := hpairs b hb
    obtain ⟨u, hu⟩ := ush
    obtain ⟨u', hu'⟩ := ash
    have x1 := opening_value40 G k st reached (B40+13+2*b) (tc_open_pos40 _ (by omega)) pa pv es _ (sq _ _ hu) (by decide)
    have x2 := opening_value40 G k st reached (B40+14+2*b) (tc_open_pos40 _ (by omega)) pa' pv' ea _ (adv _ _ hu') (by decide)
    exact ⟨hsq.symm.trans x1, hav.symm.trans x2⟩
  have hout : queryOut40 (fun b i => ρ (k, b, i)) = qr.outcome := by
    unfold queryOut40
    dsimp only
    rw [← vab]
    show scanPairs5 _ [] qr.absorbed = scanPairs5 qr.pairs [] qr.absorbed
    have hlen : (pairs40 (fun b i => ρ (k, b, i))).length = qr.pairs.length := by
      simp [pairs40, hpl]
    refine scan_congr40 _ _ hlen ?_ _ _
    · intro i hi
      have hi8 : i < 8 := by simpa [pairs40] using hi
      have hpi := hpair i hi8
      have hip : i < qr.pairs.length := by omega
      have e1' : qr.pairs[i]? = some qr.pairs[i] := List.getElem?_eq_getElem hip
      rw [e1'] at hpi
      simp only [Option.map_some, Option.getD_some] at hpi
      simp only [pairs40, List.getElem_map, List.getElem_range]
      exact ⟨hpi.1.symm, hpi.2.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, vg]; rfl
  · rw [h5, vk]; rfl
  · rw [h8, va]; rfl
  · rw [h1, v1']; rfl
  · rw [hq, positions40_eq, hout]
  · obtain ⟨ps, stt, hps⟩ := hacc
    unfold accepted40
    rw [hout, hps]
  · rw [hr, vr']; rfl

theorem received_eq_decode40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.received = decodePublic40 (fun b i => ρ (k, b, i)) := by
  obtain ⟨hl, hc, hlat, hlen13⟩ := prefix_decode40 G k st reached pub q
  obtain ⟨hal, hz0, hz1, hal10⟩ := arith_decode40 G k st reached pub q
  obtain ⟨hga, hka, ha0, ha1, hqu, _, hrh⟩ := opening_decode40 G k st reached pub q
  have e := stage_received27 _ (attemptInput27 _ s k st) (attemptData7 (backbone21 s).data k st) pub q
  have el : q.received.lambda = q.sem.lambda := (congrArg PublicChallenges7.lambda e).symm
  have ec : q.received.chi = q.sem.chi := (congrArg PublicChallenges7.chi e).symm
  have eL : q.received.later = q.sem.later := (congrArg PublicChallenges7.later e).symm
  have eA : q.received.alpha = q.sc.cursor.alpha := (congrArg PublicChallenges7.alpha e).symm
  have e0 : q.received.z0 = q.circ.z0 := (congrArg PublicChallenges7.z0 e).symm
  have e1 : q.received.z1 = q.circ.z1 := (congrArg PublicChallenges7.z1 e).symm
  have hL : q.sem.later = List.ofFn (later40 (fun b i => ρ (k, b, i))) :=
    list_ofFn_eq40 _ _ hlen13 hlat
  have hA : q.sc.cursor.alpha = List.ofFn (alpha40 (fun b i => ρ (k, b, i))) :=
    list_ofFn_eq40 _ _ hal10 hal
  have full : q.received = ⟨q.received.lambda, q.received.chi, q.received.later, q.received.alpha, q.received.z0,
      q.received.z1, q.received.gamma, q.received.kappa, q.received.alpha0, q.received.alpha1,
      q.received.queries, q.received.rho⟩ := rfl
  rw [full, el, ec, eL, eA, e0, e1, hga, hka, ha0, ha1, hqu, hrh, hl, hc, hL, hA, hz0, hz1]
  rfl

theorem cover_prefix40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (r : Nat) (hr : r < 15) :
    (Block33.prefixTranscript, sqPrefix40 r) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨⟨a, v, e1, _⟩, ⟨a', v', e2, _⟩, h3, _⟩ := prefix_slots40 _ s k st pub q
  have sc := fun (j : Nat) (e : Bytes × State)
      (sl : (sourceTranscript36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? = some e) =>
    slot_cover40 G k st reached .prefixTranscript (Or.inl rfl) j e sl
  by_cases h0 : r = 0
  · subst h0
    have : sqPrefix40 0 = A40 + 1 := by unfold sqPrefix40; simp
    rw [this]; exact sc _ _ e1
  by_cases h1 : r = 1
  · subst h1
    have : sqPrefix40 1 = A40 + 4 := by unfold sqPrefix40; simp
    rw [this]; exact sc _ _ e2
  · obtain ⟨a'', v'', e3, _⟩ := h3 (r - 2) (by omega)
    have : sqPrefix40 r = B40 + 5 + 3*(r-2) + 1 := by
      unfold sqPrefix40; rw [if_neg (by omega)]
    rw [this]; exact sc _ _ e3

theorem cover_arith40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (j : Nat) (hj : j < 12) :
    (Block33.arithmetic, 3*j+1) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨hal, ⟨a0, v0, e0, _⟩, ⟨a1, v1, e1, _⟩, _⟩ := arith_slots40 _ s k st pub q
  have sc := fun (j : Nat) (e : Bytes × State)
      (sl : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? = some e) =>
    slot_cover40 G k st reached .arithmetic (Or.inr (Or.inl rfl)) j e sl
  by_cases h10 : j < 10
  · obtain ⟨a, v, e, _⟩ := hal j h10
    exact sc _ _ e
  by_cases h10' : j = 10
  · subst h10'
    exact sc _ _ (by simpa using e0)
  · have : j = 11 := by omega
    subst this
    exact sc _ _ (by simpa using e1)

theorem cover_open40 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (j : Nat)
    (hj : j = 2 ∨ j = 5 ∨ j = 8 ∨ j = B40+10 ∨ j = B40+12 ∨ j = B40+30 ∨ (B40+13 ≤ j ∧ j < B40+29)) :
    (Block33.opening, j) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨qr, hpl, hq, hacc, ⟨a2, v2, e2, _⟩, ⟨a5, v5, e5, _⟩, ⟨a8, v8, e8, _⟩, ⟨a1, v1, e1, _⟩,
    ⟨bf, pl, hpl2, eabs⟩, hpairs, ⟨ar, vr, er, _⟩⟩ := opening_stage40 _ s k st pub q
  have sc := fun (j : Nat) (e : Bytes × State)
      (sl : (sourceOpening36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? = some e) =>
    slot_cover40 G k st reached .opening (Or.inr (Or.inr rfl)) j e sl
  rcases hj with h | h | h | h | h | h | h
  · subst h; exact sc _ _ e2
  · subst h; exact sc _ _ e5
  · subst h; exact sc _ _ e8
  · subst h; exact sc _ _ e1
  · subst h; exact sc _ _ eabs
  · subst h; exact sc _ _ er
  · by_cases par : (j - (B40+13)) % 2 = 0
    · obtain ⟨pa, pv, pa', pv', es, ea, _⟩ := hpairs ((j - (B40+13))/2) (by omega)
      have : j = B40 + 13 + 2*((j - (B40+13))/2) := by omega
      rw [this]; exact sc _ _ es
    · obtain ⟨pa, pv, pa', pv', es, ea, _⟩ := hpairs ((j - (B40+13))/2) (by omega)
      have : j = B40 + 14 + 2*((j - (B40+13))/2) := by omega
      rw [this]; exact sc _ _ ea

theorem reads40_cover (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    ∀ q' ∈ reads40, q' ∈ indexCover33 (guarded33 s store) ∧ tcIndex33 q' := by
  intro q' hq
  unfold reads40 at hq
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((⟨r, hr, rfl⟩ | ⟨j, hj, rfl⟩) | h) | ⟨b, hb, rfl⟩
  · exact ⟨cover_prefix40 G k st reached pub q r hr, tc_prefix_pos40 r hr⟩
  · exact ⟨cover_arith40 G k st reached pub q j hj, tc_arith_pos40 j⟩
  · rcases h with h | h | h | h | h | h <;> subst h
    · exact ⟨cover_open40 G k st reached pub q 2 (by omega), tc_open_pos40 2 (by omega)⟩
    · exact ⟨cover_open40 G k st reached pub q 5 (by omega), tc_open_pos40 5 (by omega)⟩
    · exact ⟨cover_open40 G k st reached pub q 8 (by omega), tc_open_pos40 8 (by omega)⟩
    · exact ⟨cover_open40 G k st reached pub q (B40+10) (by omega), tc_open_pos40 _ (by omega)⟩
    · exact ⟨cover_open40 G k st reached pub q (B40+12) (by omega), tc_open_pos40 _ (by omega)⟩
    · exact ⟨cover_open40 G k st reached pub q (B40+30) (by omega), tc_open_pos40 _ (by omega)⟩
  · exact ⟨cover_open40 G k st reached pub q (B40+13+b) (by omega), tc_open_pos40 _ (by omega)⟩

theorem rhoT38_tc40 (t : Fin 8 → Slice38 s store) (k : Nat) (b : Block33) (j : Nat)
    (hr : (b, j) ∈ indexCover33 (guarded33 s store)) (ht : tcIndex33 (b, j)) :
    rhoT38 s store t (k, b, j) = (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 ⟨⟨(b, j), hr⟩, ht⟩ := by
  simp [rhoT38, role_split33, reindexFull33, role_split29, role_split28, fullEncode33, indexEncode33, hr,
    indexPartition33, ht]

theorem tcReader40_eq {O : Type} (p : Code33 O) (x : TCIndex33 p → State) (b : Block33) (j : Nat)
    (hr : (b, j) ∈ indexCover33 p) (ht : tcIndex33 (b, j)) :
    tcReader40 p x b j = x ⟨⟨(b, j), hr⟩, ht⟩ := by
  unfold tcReader40
  have ex : ∃ r : TCIndex33 p, r.val.val = (b, j) := ⟨⟨⟨(b, j), hr⟩, ht⟩, rfl⟩
  rw [dif_pos ex]
  congr 1
  exact Subtype.ext (Subtype.ext ex.choose_spec)

theorem received_eq_decodeTC40 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.received = decodePublic40 (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) := by
  rw [received_eq_decode40 G k st reached pub q]
  apply decodePublic_reads40
  intro q' hq
  obtain ⟨hc, htc⟩ := reads40_cover G k st reached pub q q' hq
  rw [rhoT38_tc40 t k q'.1 q'.2 hc htc, tcReader40_eq _ _ q'.1 q'.2 hc htc]

theorem unpack_decodeTC40 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1).1 = q.received := by
  have e := received_eq_decodeTC40 t G k st reached pub q
  have hv : (attemptData7 (backbone21 s).data k st).variant = 2 := variant_two40 _ s k st pub q
  obtain ⟨hlen, _, hb⟩ := stage_queries27 _ (attemptInput27 _ s k st) (attemptData7 (backbone21 s).data k st) pub q hv
  unfold decodeTC40
  generalize tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 = g at e ⊢
  rw [e] at hlen hb ⊢
  have hlen' : (positions40 g).length = 22 := hlen
  have hb' : ∀ i : Fin 22, (positions40 g).getD i.val 0 < 2^18 := hb
  have hq : List.ofFn (fun i : Fin 22 => ((positions40 g).getD i.val 0 % 2^18)) = positions40 g := by
    symm
    apply list_ofFn_eq40 _ _ hlen'
    intro i
    have hi : i.val < (positions40 g).length := by omega
    rw [List.getElem?_eq_getElem hi]
    have := hb' i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this ⊢
    simp only [Option.getD_some] at this ⊢
    rw [Nat.mod_eq_of_lt this]
  unfold decodeControl40 decodeReceived40 mkRec40 unpack_public27 decodePublic40
  simp only [hq]

/-- (cOf40) The model's challenge decoder on the TC role coordinates of one attempt slice. -/
def cOf40 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    (TCIndex33 (guarded33 s store) → State) → ControlChallenges32 :=
  decodeTC40 (guarded33 s store)

/-- (issued40) The public issue map applied to the decoded control challenge. -/
def issued40 {Pub : Type} (issue : PublicChallenges7 → Pub) (c : ControlChallenges32) : Pub :=
  issue (unpack_public27 c.1)

/-- On every published stage of the global role run, the issued public of the decoded TC slice of the
receipt's attempt is the issued public of the stage's actual received challenge. -/
theorem issued_cOf40 {Pub : Type} (issue : PublicChallenges7 → Pub)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    issued40 issue (cOf40 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) = issue q.received := by
  unfold issued40 cOf40
  rw [unpack_decodeTC40 t G k st reached pub q]

end GlobalEvents

#print axioms event_in_evs40
#print axioms tc_unshared40
#print axioms tc_first40
#print axioms prefix_event_bound40
#print axioms tc_slot_value40
#print axioms tc_slot_value40b
#print axioms arith_value40
#print axioms arith_decode40
#print axioms prefix_value40
#print axioms reads40_cover
#print axioms rhoT38_tc40
#print axioms tcReader40_eq
#print axioms received_eq_decodeTC40
#print axioms unpack_decodeTC40
#print axioms issued_cOf40
#print axioms decodePublic_reads40
#print axioms scan_congr40
#print axioms semantic_success40
#print axioms prefix_slots40
#print axioms arith_rows40
#print axioms arith_slots40
#print axioms opening_stage40
#print axioms opening_tail40
#print axioms opening_slots40
#print axioms opening_fields40
#print axioms opening_accepted40
#print axioms prefix_len_le40
#print axioms site_arith_row40
#print axioms site_opening_block40
#print axioms open_site_inj40
#print axioms cover_prefix40
#print axioms cover_arith40
#print axioms cover_open40
#print axioms variant_two40
#print axioms slot_cover40
#print axioms prefix_decode40
#print axioms opening_value40
#print axioms opening_decode40
#print axioms received_eq_decode40
#print axioms site_prefix_row40

#print axioms step_reads40
#print axioms rows_slot40

#print axioms decode_reads40
#print axioms decodeTC40

end PTOP.ComposeChallenge40P
