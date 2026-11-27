import AspisRR222Chain

/-! Round 222, item 1, part C: the terminal verifier's rows read a single chain.

For the R33 verifier `AspisR33.Decision.verifier D stored d pub pf`, the first part of the log is
the flattened read lists of rows 0 to 39 (`AspisR33.rows_eval`).  `verifier_rows_chained` states,
for a proof whose messages have the shape the decision requires (`RowShape`: row 0 `initial`, rows 1
to 39 `payload`), that every read of that part is either the step of a `ChainAt` chain that starts
at the initial frame `publicInit pub.pubBytes root`, with public data `pub`, or a squeeze (challenge
read) of a state such a chain reaches at a challenge phase.  The payload function is the framed
message bytes of each row.  Nothing is assumed about the oracle `H` or about the submitted proof
beyond `RowShape`; `AspisRR222Accept` shows an accepted run has this shape and that the shape cannot
be dropped. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round77

section Setup
variable (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
  (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)

/-- The prefix before row `i`. -/
abbrev TP (i : Nat) : LiteralTranscript.Prefix :=
  AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf i

/-- The message of row `i`. -/
abbrev MS (i : Nat) : LiteralTranscript.Message :=
  (AspisR33.pr D).msg stored pf i (TP D stored H pub pf i)

/-- The read list of row `i`. -/
def RL (i : Nat) : List (Bytes × State) :=
  (eval H (AspisR33.chainR33 (AspisR33.pr D) stored H pub pf i).toProgram).1

/-- The reads of the first `n` rows. -/
def VL (n : Nat) : List (Bytes × State) :=
  ((List.range n).map (RL D stored H pub pf)).flatten

/-- The state in force before row `i`. -/
def SS (i : Nat) : State :=
  UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix (TP D stored H pub pf i))

/-- The bytes absorbed by row `r`. -/
def PL (r : Nat) : Bytes :=
  match LiteralTranscript.erase (MS D stored H pub pf r) with
  | .payload m => m.val
  | .initial _ => []

/-- The shape of the messages the decision requires: row 0 is the initial message (carrying the
first root), rows 1 to 39 are payloads.  A condition on the submitted proof, not on the log. -/
def RowShape : Prop :=
  (∃ root, LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root) ∧
  ∀ i, 1 ≤ i → i < 40 → ∃ m, LiteralTranscript.erase (MS D stored H pub pf i) = .payload m

theorem VL_succ (n : Nat) : VL D stored H pub pf (n+1) = VL D stored H pub pf n ++ RL D stored H pub pf n := by
  simp [VL, List.range_succ]

theorem RL_eq_row (i : Nat) :
    RL D stored H pub pf i = (eval H (AspisRefine.Operations.row i (TP D stored H pub pf i)
      (MS D stored H pub pf i))).1 := by
  unfold RL AspisR33.chainR33
  rw [AspisRefine.Operations.row_eq]
  rfl

theorem SS_succ (i : Nat) :
    SS D stored H pub pf (i+1) = (eval H (AspisRefine.Operations.row i (TP D stored H pub pf i)
      (MS D stored H pub pf i))).2.2 := by
  unfold SS
  have e : TP D stored H pub pf (i+1) = (TP D stored H pub pf i).ext (MS D stored H pub pf i)
      (eval H (AspisRefine.Operations.row i (TP D stored H pub pf i) (MS D stored H pub pf i))).2 := by
    show AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf (i+1) = _
    simp only [AspisR33.transcriptR33]
    rw [AspisRefine.Operations.row_eq]
    rfl
  rw [e, LiteralTranscript.erasePrefix_ext]
  exact UnifiedSampler.stateOf_ext _ _ _ _

theorem TP_statement (i : Nat) : (TP D stored H pub pf i).statement = pub :=
  AspisR33.transcript_statement _ _ _ _ _ _

/-- The state a row leaves, as the prior phase of the next row. -/
def Prior (n : Nat) : Nat := if n ≤ 26 then 2*n else if n ≤ 31 then 2*n+1 else 2*n+8

def Ready (x : AspisRR.Public) (V : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes)
    (n : Nat) (s : State) : Prop :=
  n = 0 ∨ (n = 32 ∧ ∃ m, 65 ≤ m ∧ m ≤ 72 ∧ Reach x V c1 pl m s) ∨
    (1 ≤ n ∧ n ≠ 32 ∧ Reach x V c1 pl (Prior n) s)

theorem Ready.append {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {n : Nat} {s : State} (T : List (Bytes × State)) (h : Ready x V c1 pl n s) :
    Ready x (V ++ T) c1 pl n s := by
  rcases h with h | ⟨h1, m, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, m, h2, h3, h4.append T⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3.append T⟩)

/-- One ordinary row (not 0, 26, 31, 32), described by its absorb phase `a`. -/
theorem plain_row_inv (shape : RowShape D stored H pub pf) (root : State)
    (i a : Nat) (hi1 : 1 ≤ i) (hi : i < 40) (h26 : i ≠ 26) (h31 : i ≠ 31) (h32 : i + 1 ≠ 32) (h32' : i ≠ 32)
    (ha : 1 ≤ a) (hb : a + 1 ≤ 88) (hph : ChallengePhase a)
    (habs : ∀ s', producingInput pub root (PL D stored H pub pf) a s' =
      RawTranscriptFrameBytes.absorb s' i (PL D stored H pub pf i))
    (hadv : ∀ s', producingInput pub root (PL D stored H pub pf) (a+1) s' = Fixed.advanceInput s')
    (hprior : Prior i = a - 1) (hnext : Prior (i+1) = a + 1)
    (hC : Classified pub (VL D stored H pub pf i) root (PL D stored H pub pf))
    (hR : Ready pub (VL D stored H pub pf i) root (PL D stored H pub pf) i (SS D stored H pub pf i)) :
    Classified pub (VL D stored H pub pf (i+1)) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf (i+1)) root (PL D stored H pub pf) (i+1) (SS D stored H pub pf (i+1)) := by
  obtain ⟨m, hm⟩ := shape.2 i hi1 hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hpl : PL D stored H pub pf (j+1) = m.val := by simp [PL, hm]
  have hlog := (row_plain_log H j h26 h31 (TP D stored H pub pf (j+1)) (MS D stored H pub pf (j+1)) m hm)
  have hlog1 : RL D stored H pub pf (j+1) = plainSeg H (SS D stored H pub pf (j+1)) (j+1) m.val := by
    rw [RL_eq_row]; exact hlog.1
  have hend : SS D stored H pub pf (j+2) = plainEnd H (SS D stored H pub pf (j+1)) (j+1) m.val := by
    rw [SS_succ]; exact hlog.2
  have hprior' : Reach pub (VL D stored H pub pf (j+1)) root (PL D stored H pub pf) (a - 1)
      (SS D stored H pub pf (j+1)) := by
    rcases hR with h | ⟨h1, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · rwa [hprior] at h
  have hs := plain_step pub H root (PL D stored H pub pf) (VL D stored H pub pf (j+1)) hC a (j+1)
    (SS D stored H pub pf (j+1)) m.val hprior' ha hb hph (by rw [← hpl]; exact habs) hadv
  rw [VL_succ, hlog1, hend]
  refine ⟨hs.1, Or.inr (Or.inr ⟨by omega, h32, ?_⟩)⟩
  rw [hnext]
  exact hs.2

theorem zero_row_inv (root : State)
    (h0 : LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root) :
    Classified pub (VL D stored H pub pf 1) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf 1) root (PL D stored H pub pf) 1 (SS D stored H pub pf 1) := by
  have hlog := row_zero_log H (TP D stored H pub pf 0) (MS D stored H pub pf 0) root h0
  rw [TP_statement] at hlog
  have hlog1 : RL D stored H pub pf 0 = zeroSeg H pub.pubBytes root := by
    rw [RL_eq_row]; exact hlog.1
  have hend : SS D stored H pub pf 1 = zeroEnd H pub.pubBytes root := by
    rw [SS_succ]; exact hlog.2
  have hz := zero_step pub H root (PL D stored H pub pf)
  have hv : VL D stored H pub pf 1 = zeroSeg H pub.pubBytes root := by
    rw [VL_succ, hlog1]; simp [VL]
  rw [hv, hend]
  exact ⟨hz.1, Or.inr (Or.inr ⟨le_refl _, by omega, by simpa [Prior] using hz.2⟩)⟩

theorem reseed_row_inv (shape : RowShape D stored H pub pf) (root : State)
    (hC : Classified pub (VL D stored H pub pf 26) root (PL D stored H pub pf))
    (hR : Ready pub (VL D stored H pub pf 26) root (PL D stored H pub pf) 26 (SS D stored H pub pf 26)) :
    Classified pub (VL D stored H pub pf 27) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf 27) root (PL D stored H pub pf) 27 (SS D stored H pub pf 27) := by
  obtain ⟨m, hm⟩ := shape.2 26 (by omega) (by omega)
  have hpl : PL D stored H pub pf 26 = m.val := by simp [PL, hm]
  have hlog := row_reseed_log H (TP D stored H pub pf 26) (MS D stored H pub pf 26) m hm
  rw [TP_statement] at hlog
  have hlog1 : RL D stored H pub pf 26 = reseedSeg H pub.tag (SS D stored H pub pf 26) m.val := by
    rw [RL_eq_row]; exact hlog.1
  have hend : SS D stored H pub pf 27 = reseedEnd H pub.tag (SS D stored H pub pf 26) m.val := by
    rw [SS_succ]; exact hlog.2
  have hprior : Reach pub (VL D stored H pub pf 26) root (PL D stored H pub pf) 52
      (SS D stored H pub pf 26) := by
    rcases hR with h | ⟨h1, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · simpa [Prior] using h
  have hs := reseed_step pub H root (PL D stored H pub pf) (VL D stored H pub pf 26) hC
    (SS D stored H pub pf 26) hprior
  rw [hpl] at hs
  rw [VL_succ, hlog1, hend]
  exact ⟨hs.1, Or.inr (Or.inr ⟨by omega, by omega, by simpa [Prior] using hs.2⟩)⟩

theorem query_row_inv (shape : RowShape D stored H pub pf) (root : State)
    (hC : Classified pub (VL D stored H pub pf 31) root (PL D stored H pub pf))
    (hR : Ready pub (VL D stored H pub pf 31) root (PL D stored H pub pf) 31 (SS D stored H pub pf 31)) :
    Classified pub (VL D stored H pub pf 32) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf 32) root (PL D stored H pub pf) 32 (SS D stored H pub pf 32) := by
  obtain ⟨m, hm⟩ := shape.2 31 (by omega) (by omega)
  have hpl : PL D stored H pub pf 31 = m.val := by simp [PL, hm]
  have hlog := row_query_log H (TP D stored H pub pf 31) (MS D stored H pub pf 31) m hm
  obtain ⟨hlogA, t, ht, hlogB⟩ := hlog
  have hlog1 : RL D stored H pub pf 31 = querySeg H (SS D stored H pub pf 31) m.val := by
    rw [RL_eq_row]; exact hlogA
  have hprior : Reach pub (VL D stored H pub pf 31) root (PL D stored H pub pf) 63
      (SS D stored H pub pf 31) := by
    rcases hR with h | ⟨h1, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · simpa [Prior] using h
  have hs := query_step pub H root (PL D stored H pub pf) (VL D stored H pub pf 31) hC
    (SS D stored H pub pf 31) hprior
  rw [hpl] at hs
  have hend : SS D stored H pub pf 32 =
      pst H (H (RawTranscriptFrameBytes.absorb (SS D stored H pub pf 31) 31 m.val)) (t+1) := by
    rw [SS_succ]; exact hlogB
  rw [VL_succ, hlog1, hend]
  exact ⟨hs.1, Or.inr (Or.inl ⟨rfl, 65 + t, by omega, by omega, hs.2 t ht⟩)⟩

theorem row32_inv (shape : RowShape D stored H pub pf) (root : State)
    (hC : Classified pub (VL D stored H pub pf 32) root (PL D stored H pub pf))
    (hR : Ready pub (VL D stored H pub pf 32) root (PL D stored H pub pf) 32 (SS D stored H pub pf 32)) :
    Classified pub (VL D stored H pub pf 33) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf 33) root (PL D stored H pub pf) 33 (SS D stored H pub pf 33) := by
  obtain ⟨m, hm⟩ := shape.2 32 (by omega) (by omega)
  have hpl : PL D stored H pub pf 32 = m.val := by simp [PL, hm]
  have hlog := row_plain_log H 31 (by omega) (by omega) (TP D stored H pub pf 32) (MS D stored H pub pf 32) m hm
  have hlog1 : RL D stored H pub pf 32 = plainSeg H (SS D stored H pub pf 32) 32 m.val := by
    rw [RL_eq_row]; exact hlog.1
  have hend : SS D stored H pub pf 33 = plainEnd H (SS D stored H pub pf 32) 32 m.val := by
    rw [SS_succ]; exact hlog.2
  have hprior : ∃ n, 65 ≤ n ∧ n ≤ 72 ∧ Reach pub (VL D stored H pub pf 32) root (PL D stored H pub pf) n
      (SS D stored H pub pf 32) := by
    rcases hR with h | ⟨_, h⟩ | ⟨_, h, _⟩
    · omega
    · exact h
    · omega
  have hs := plain_step73 pub H root (PL D stored H pub pf) (VL D stored H pub pf 32) hC
    (SS D stored H pub pf 32) m.val hprior
    (by intro s'; have := producing_late_abs pub root (PL D stored H pub pf) s' 32 (by omega) (by omega)
        rw [hpl] at this; simpa using this)
    (by intro s'; have := producing_late_adv pub root (PL D stored H pub pf) s' 32 (by omega) (by omega)
        simpa using this)
  rw [VL_succ, hlog1, hend]
  exact ⟨hs.1, Or.inr (Or.inr ⟨by omega, by omega, by simpa [Prior] using hs.2⟩)⟩

theorem row_inv (shape : RowShape D stored H pub pf) (root : State)
    (h0 : LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root)
    (i : Nat) (hi : i < 40)
    (hC : Classified pub (VL D stored H pub pf i) root (PL D stored H pub pf))
    (hR : Ready pub (VL D stored H pub pf i) root (PL D stored H pub pf) i (SS D stored H pub pf i)) :
    Classified pub (VL D stored H pub pf (i+1)) root (PL D stored H pub pf) ∧
      Ready pub (VL D stored H pub pf (i+1)) root (PL D stored H pub pf) (i+1) (SS D stored H pub pf (i+1)) := by
  by_cases e0 : i = 0
  · subst e0; exact zero_row_inv D stored H pub pf root h0
  by_cases e26 : i = 26
  · subst e26; exact reseed_row_inv D stored H pub pf shape root hC hR
  by_cases e31 : i = 31
  · subst e31; exact query_row_inv D stored H pub pf shape root hC hR
  by_cases e32 : i = 32
  · subst e32; exact row32_inv D stored H pub pf shape root hC hR
  by_cases early : i ≤ 25
  · refine plain_row_inv D stored H pub pf shape root i (2*i+1) (by omega) hi e26 e31 (by omega) e32
      (by omega) (by omega) (by unfold ChallengePhase; omega)
      (fun s' => producing_early_abs pub root (PL D stored H pub pf) s' i (by omega) (by omega))
      (fun s' => by rw [show 2*i+1+1 = 2*i+2 by omega]; exact producing_early_adv pub root _ s' i (by omega))
      (by unfold Prior; split_ifs <;> omega) (by unfold Prior; split_ifs <;> omega) hC hR
  by_cases mid : i ≤ 30
  · refine plain_row_inv D stored H pub pf shape root i (2*i+2) (by omega) hi e26 e31 (by omega) e32
      (by omega) (by omega) (by unfold ChallengePhase; omega)
      (fun s' => producing_mid_abs pub root (PL D stored H pub pf) s' i (by omega) (by omega))
      (fun s' => by rw [show 2*i+2+1 = 2*i+3 by omega]; exact producing_mid_adv pub root _ s' i (by omega) (by omega))
      (by unfold Prior; split_ifs <;> omega) (by unfold Prior; split_ifs <;> omega) hC hR
  · refine plain_row_inv D stored H pub pf shape root i (2*i+9) (by omega) hi e26 e31 (by omega) e32
      (by omega) (by omega) (by unfold ChallengePhase; omega)
      (fun s' => producing_late_abs pub root (PL D stored H pub pf) s' i (by omega) (by omega))
      (fun s' => by rw [show 2*i+9+1 = 2*i+10 by omega]; exact producing_late_adv pub root _ s' i (by omega) (by omega))
      (by unfold Prior; split_ifs <;> omega) (by unfold Prior; split_ifs <;> omega) hC hR

theorem inv_all (shape : RowShape D stored H pub pf) (root : State)
    (h0 : LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root) :
    ∀ n, n ≤ 40 →
      Classified pub (VL D stored H pub pf n) root (PL D stored H pub pf) ∧
        Ready pub (VL D stored H pub pf n) root (PL D stored H pub pf) n (SS D stored H pub pf n) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, Or.inl rfl⟩
    intro i a u h
    simp [VL] at h
  | succ n ih =>
    intro hn
    obtain ⟨hC, hR⟩ := ih (by omega)
    exact row_inv D stored H pub pf shape root h0 n (by omega) hC hR

/-- The row part of the verifier's log is the flattened row logs. -/
theorem rows_log_eq :
    (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 = VL D stored H pub pf 40 := by
  have h := congrArg Prod.fst (AspisR33.rows_eval (AspisR33.pr D) stored H pub pf 40 0)
  change (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 = _ at h
  rw [h]
  simp only [VL, ← List.range_eq_range']
  rfl

theorem chain_read {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {n j : Nat} {s : State} (c : ChainAt x V c1 pl n j s) :
    ∃ s0, V[j]? = some (producingInput x c1 pl n s0, s) := by
  cases c with
  | start _ _ read => exact ⟨s, by simpa [producingInput] using read⟩
  | step _ _ _ s0 _ _ _ _ read => exact ⟨s0, read⟩
  | resume32 _ _ _ s0 _ _ _ _ read => exact ⟨s0, read⟩

/-- A classified log is transcript-chained in the sense of round 77: every squeeze read is the
squeeze of a state a chain reaches at a challenge phase, earlier in the log. -/
theorem classified_chained (x : AspisRR.Public) (V : List (Bytes × State)) (c1 : State)
    (pl : Nat → Bytes) (hV : Classified x V c1 pl) : LogTranscriptChained x V := by
  intro i s v h
  rcases hV i _ v h with ⟨n, hn, c⟩ | ⟨s', n, j, ha, hp, hj, c⟩
  · exfalso
    obtain ⟨s0, hr⟩ := chain_read c
    rw [h] at hr
    have := congrArg Prod.fst (Option.some.inj hr)
    exact producing_ne_challenge x c1 s0 s pl n this.symm
  · have e1 : bytes s' ++ [1] = bytes s ++ [1] := ha.symm
    have e2 : bytes s' = bytes s := List.append_cancel_right e1
    have e3 : s' = s := List.ofFn_injective e2
    subst e3
    exact ⟨c1, pl, n, j, hp, hj, c⟩

theorem chain_prepend (x : AspisRR.Public) (before log : List (Bytes × State))
    (c1 : State) (pl : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 pl n j s) :
    ChainAt x (before ++ log) c1 pl n (before.length + j) s := by
  induction chain with
  | start j s read =>
    exact .start _ s (by rw [List.getElem?_append_right (by omega)]; simpa using read)
  | step n j k s t prior earlier bound read ih =>
    exact .step n _ _ s t ih (by omega) bound
      (by rw [List.getElem?_append_right (by omega)]; simpa using read)
  | resume32 n j k s t prior selected earlier read ih =>
    exact .resume32 n _ _ s t ih selected (by omega)
      (by rw [List.getElem?_append_right (by omega)]; simpa using read)

theorem RowRead.prepend {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {i : Nat} {a : Bytes} {u : State} (before : List (Bytes × State)) (h : RowRead x V c1 pl i a u) :
    RowRead x (before ++ V) c1 pl (before.length + i) a u := by
  rcases h with ⟨n, hn, c⟩ | ⟨s, n, j, ha, hp, hj, c⟩
  · exact Or.inl ⟨n, hn, chain_prepend x before V c1 pl n i u c⟩
  · exact Or.inr ⟨s, n, before.length + j, ha, hp, by omega, chain_prepend x before V c1 pl n j s c⟩

section Top
variable (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
  (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)

/-- ITEM 1.  The rows of the terminal verifier read one chain.  Let `V` be the row part of the
verifier's log.  For a proof of the required message shape there is a first root `root` (the
message of row 0) such that, with the framed message bytes of each row as payloads and the public
data `pub`:
* every read of `V`, at its own index `i`, is the step of a chain `ChainAt pub V root payload n i u`
  at a phase `n <= 88` (public initialization, row absorbs, advances, the reseed and the Q22
  advances), or a squeeze of a state reached by a chain at a challenge phase earlier in `V`;
* some chain reaches phase 88;
* `V` is `LogTranscriptChained`. -/
theorem verifier_rows_chained (shape : RowShape D stored H pub pf) :
    ∃ root : State,
      LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root ∧
      (∀ i, i < 40 → ∀ m, LiteralTranscript.erase (MS D stored H pub pf i) = .payload m →
        PL D stored H pub pf i = m.val) ∧
      (∀ i a u, (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1[i]? = some (a,u) →
        RowRead pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 root
          (PL D stored H pub pf) i a u) ∧
      (∃ s, Reach pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 root
          (PL D stored H pub pf) 88 s) ∧
      LogTranscriptChained pub (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 := by
  obtain ⟨root, h0⟩ := shape.1
  obtain ⟨hC, hR⟩ := inv_all D stored H pub pf shape root h0 40 (le_refl _)
  rw [rows_log_eq]
  refine ⟨root, h0, ?_, hC, ?_, classified_chained pub _ root _ hC⟩
  · intro i hi m hm
    simp [PL, hm]
  · rcases hR with h | ⟨h1, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · exact ⟨_, by simpa [Prior] using h⟩

/-- The same, for the verifier's whole log (the row part followed by the terminal decision's reads)
and for the verifier run after any earlier log (honest calls, adversary reads). -/
theorem verifier_log_chained (d : OracleDecisionFeasibilityCore.Decision) (before : List (Bytes × State))
    (shape : RowShape D stored H pub pf) :
    ∃ root : State, ∃ T : List (Bytes × State),
      LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root ∧
      (eval H (AspisR33.Decision.verifier D stored d pub pf)).1 =
        (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 ++ T ∧
      ∀ i a u, i < (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1.length →
        (before ++ (eval H (AspisR33.Decision.verifier D stored d pub pf)).1)[before.length + i]? = some (a,u) →
        RowRead pub (before ++ (eval H (AspisR33.Decision.verifier D stored d pub pf)).1) root
          (PL D stored H pub pf) (before.length + i) a u := by
  obtain ⟨root, h0, _, hC, _⟩ := verifier_rows_chained D stored H pub pf shape
  have hV : (eval H (AspisR33.Decision.verifier D stored d pub pf)).1 =
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1 ++
        (eval H (d (LiteralTranscript.erasePrefix
          (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).2)
          (LiteralTranscript.erase (pf 40)))).1 := by
    unfold AspisR33.Decision.verifier
    rw [eval_bind]
  refine ⟨root, _, h0, hV, ?_⟩
  intro i a u hi h
  rw [hV] at h ⊢
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi] at h
  exact RowRead.prepend before (RowRead.append _ (hC i a u h))

#print axioms chain_prepend
#print axioms classified_chained
#print axioms verifier_rows_chained
#print axioms verifier_log_chained
end Top
#print axioms row_inv
#print axioms inv_all
#print axioms rows_log_eq
#print axioms plain_row_inv
#print axioms zero_row_inv
#print axioms reseed_row_inv
#print axioms query_row_inv
#print axioms row32_inv
end Setup

#print axioms VL_succ
#print axioms RL_eq_row
#print axioms SS_succ
#print axioms TP_statement
end AspisRR.Round222
end
