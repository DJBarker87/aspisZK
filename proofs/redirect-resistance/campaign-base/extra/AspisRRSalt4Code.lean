import AspisRRSalt3Coherence

/-! RR-SALT round 4, item 1: `genR2`, the real run in which a call whose eight attempts are all
rejected publishes nothing.

The pinned prover (`crates/aspis-r1-cost-probe/src/prover.rs` at 5ab5e512c1f, `retry_attempt`)
returns `Error::AttemptsExhausted` when the attempt index reaches the cap, and no proof is
published. Round 3's `genR` continued such a call with attempt 7. Here:

* The sampler is the round 3 sampler `sampleR` UNCHANGED: an exhausted call still reads the
  three families of all eight attempts (the oracle reads of the attempts are kept), and the
  tail read.
* The published code is `callCodeR2`: it publishes exactly when the attempt at which the
  sampler stopped is accepted, and otherwise returns the record of an empty run with reply
  `none` (`noPubCode`, the record the model already uses for a non-source input), reading
  nothing. The adversary's continuation then receives `none`, and the game appends `none` to
  the history's replies, as it does for any bottom reply.
* `exhaustedR` is the decision, recomputed from the table as `accIdx` is; `exhausted_iff`
  states it is exactly "every one of the eight attempts is rejected".

Everything else is as in round 3. The structural premises of the consumer (provider, law,
source budget, classification) are re-proved for the dispatching code by generic dispatch
lemmas (`provider_disp`, `budget_disp`, `classified_disp`, `law_of_rep`) from the round 3 facts for
the published branch and direct facts for the empty branch. No probability is bounded here;
nothing constrains the adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

/-! ### The decision -/

/-- Attempt `k` is accepted, from the table (as `accIdx` reads it). -/
def acceptedAt (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (h : History) (k : Nat) :
    Bool :=
  acc m k ((attemptInputs P m s k).map (fun a => (h.table a).getD 0))

theorem accIdx_eq (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (h : History) :
    accIdx P acc m s h = idxFrom (acceptedAt P acc m s h) 0 7 := rfl

/-- The call is exhausted: the attempt at which the loop stopped is rejected. -/
def exhaustedR (P : PubData) (acc : AccFn) (tape : RTape) (h : History) : Prop :=
  acceptedAt P acc h.replies.length (tape h.replies.length) h
    (accIdx P acc h.replies.length (tape h.replies.length) h) = false

theorem idxFrom_false (q : Nat → Bool) :
    ∀ (r k : Nat), q (idxFrom q k r) = false → ∀ i, k ≤ i → i ≤ k + r → q i = false := by
  intro r
  induction r with
  | zero =>
    intro k hq i h1 h2
    have : i = k := by omega
    subst this
    simpa only [idxFrom] using hq
  | succ r ih =>
    intro k hq i h1 h2
    cases hk : q k with
    | true => simp only [idxFrom, hk] at hq; exact absurd hq (by decide)
    | false =>
      simp only [idxFrom, hk] at hq
      by_cases hi : i = k
      · subst hi; exact hk
      · exact ih (k + 1) hq i (by omega) (by omega)

theorem idxFrom_true (q : Nat → Bool) :
    ∀ (r k : Nat) (i : Nat), k ≤ i → i ≤ k + r → q i = true → q (idxFrom q k r) = true := by
  intro r
  induction r with
  | zero =>
    intro k i h1 h2 hi
    have : i = k := by omega
    subst this
    simpa only [idxFrom] using hi
  | succ r ih =>
    intro k i h1 h2 hi
    cases hk : q k with
    | true => simp only [idxFrom, hk]
    | false =>
      simp only [idxFrom, hk]
      by_cases hik : i = k
      · subst hik; rw [hk] at hi; exact absurd hi (by simp)
      · exact ih (k + 1) i (by omega) (by omega) hi

/-- A call is exhausted exactly when every one of its eight attempts is rejected. -/
theorem exhausted_iff (P : PubData) (acc : AccFn) (tape : RTape) (h : History) :
    exhaustedR P acc tape h ↔
      ∀ k, k < 8 → acceptedAt P acc h.replies.length (tape h.replies.length) h k = false := by
  constructor
  · intro he k hk
    exact idxFrom_false _ 7 0 he k (by omega) (by omega)
  · intro hall
    unfold exhaustedR
    cases hq : acceptedAt P acc h.replies.length (tape h.replies.length) h
        (accIdx P acc h.replies.length (tape h.replies.length) h) with
    | false => rfl
    | true =>
      exfalso
      have hle := idxFrom_le (acceptedAt P acc h.replies.length (tape h.replies.length) h) 7 0
      have h7 := hall (accIdx P acc h.replies.length (tape h.replies.length) h)
        (by rw [accIdx_eq]; omega)
      rw [h7] at hq
      exact absurd hq (by simp)

/-! ### The code -/

/-- The code of a call that publishes nothing: no read, empty run, reply `none`. -/
def noPubCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h ⟨[], [], none⟩)

theorem noPub_reply (x : Public) (h : History) :
    (Round47.replay x h ⟨[], [], none⟩).reply = none := rfl

/-- Dispatch on a decision that depends on the history only. -/
def disp (e : History → Prop)
    (c2 c1 : Fin 1 → Public → History → Program Bytes State (JointCall SRun)) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun seed x h => if e h then c2 seed x h else c1 seed x h

/-- The published code of the real run with the exhausted call publishing nothing. -/
def callCodeR2 (P : PubData) (acc : AccFn) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  disp (exhaustedR P acc tape) noPubCode (callCodeR P acc tape)

theorem callCodeR2_pub (P : PubData) (acc : AccFn) (tape : RTape) (seed : Fin 1) (x : Public)
    (h : History) (he : ¬ exhaustedR P acc tape h) :
    callCodeR2 P acc tape seed x h = callCodeR P acc tape seed x h := by
  simp only [callCodeR2, disp, if_neg he]

theorem callCodeR2_nopub (P : PubData) (acc : AccFn) (tape : RTape) (seed : Fin 1) (x : Public)
    (h : History) (he : exhaustedR P acc tape h) :
    callCodeR2 P acc tape seed x h = .done (Round47.replay x h ⟨[], [], none⟩) := by
  simp only [callCodeR2, disp, if_pos he, noPubCode]

theorem callR2_eval_nopub (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (seed : Fin 1) (x : Public) (h : History) (he : exhaustedR P acc tape h) :
    eval H (callCodeR2 P acc tape seed x h) = ([], Round47.replay x h ⟨[], [], none⟩) := by
  rw [callCodeR2_nopub P acc tape seed x h he]; rfl

theorem callR2_reply_nopub (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (seed : Fin 1) (x : Public) (h : History) (he : exhaustedR P acc tape h) :
    (eval H (callCodeR2 P acc tape seed x h)).2.reply = none := by
  rw [callR2_eval_nopub P acc tape H seed x h he]; rfl

theorem callR2_reply_pub (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (seed : Fin 1) (h : History) (he : ¬ exhaustedR P acc tape h) :
    (eval H (callCodeR2 P acc tape seed Round155.fixedPublic h)).2.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round163Core.indexedValue (saltsR P acc tape h) (baseN h.replies.length) H 18 0)) := by
  rw [callCodeR2_pub P acc tape seed _ h he, callR_eval]
  rfl

/-- The decision of call `m` depends on the tape only through the seeds of call `m`. -/
theorem exhaustedR_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (h : History)
    (e : tape h.replies.length = tape' h.replies.length) :
    exhaustedR P acc tape h ↔ exhaustedR P acc tape' h := by
  unfold exhaustedR accIdx acceptedAt
  rw [e]

/-- The code of call `m`, run on a history with `m` earlier replies, reads the tape only at `m`. -/
theorem callCodeR2_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (H : Bytes → State)
    (seed : Fin 1) (hx : History) (h : tape hx.replies.length = tape' hx.replies.length) :
    eval H (callCodeR2 P acc tape seed Round155.fixedPublic hx) =
      eval H (callCodeR2 P acc tape' seed Round155.fixedPublic hx) := by
  by_cases he : exhaustedR P acc tape hx
  · have he' := (exhaustedR_congr P acc tape tape' hx h).mp he
    rw [callCodeR2_nopub P acc tape _ _ _ he, callCodeR2_nopub P acc tape' _ _ _ he']
  · have he' : ¬ exhaustedR P acc tape' hx := fun c => he ((exhaustedR_congr P acc tape tape' hx h).mpr c)
    rw [callCodeR2_pub P acc tape _ _ _ he, callCodeR2_pub P acc tape' _ _ _ he']
    exact callCodeR_congr P acc tape tape' H seed hx h

/-! ### The structural premises of the consumer, by dispatch -/

theorem provider_disp (e : History → Prop) (c : Nat)
    (c2 c1 : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (p2 : ChronologicalProviderFixed 1 c c2) (p1 : ChronologicalProviderFixed 1 c c1) :
    ChronologicalProviderFixed 1 c (disp e c2 c1) := by
  refine ⟨p1.1, fun t x h H => ?_⟩
  by_cases he : e h
  · have := p2.2 t x h H
    simp only [disp, if_pos he]; exact this
  · have := p1.2 t x h H
    simp only [disp, if_neg he]; exact this

theorem budget_disp (e : History → Prop)
    (c2 c1 : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (p2 : Round71.SourceOpeningBudget c2) (p1 : Round71.SourceOpeningBudget c1) :
    Round71.SourceOpeningBudget (disp e c2 c1) := by
  intro seed x h H
  by_cases he : e h
  · have := p2 seed x h H
    simp only [disp, if_pos he]; exact this
  · have := p1 seed x h H
    simp only [disp, if_neg he]; exact this

/-- The class of code whose output is always the replay of its private run. -/
def Replays (c : Fin 1 → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ x h H, (eval H (c 0 x h)).2 = Round47.replay x h (eval H (c 0 x h)).2.privateRun

theorem replays_disp (e : History → Prop)
    (c2 c1 : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (p2 : Replays c2) (p1 : Replays c1) : Replays (disp e c2 c1) := by
  intro x h H
  by_cases he : e h
  · have := p2 x h H
    simp only [disp, if_pos he]; exact this
  · have := p1 x h H
    simp only [disp, if_neg he]; exact this

theorem replays_noPub : Replays noPubCode := by
  intro x h H
  rfl

theorem replays_callCodeR (P : PubData) (acc : AccFn) (tape : RTape) :
    Replays (callCodeR P acc tape) := by
  intro x h H
  change (eval H (Round163Core.publishedCode (saltsR P acc tape h) (baseN h.replies.length)
      0 x h)).2 = Round47.replay x h
      (eval H (Round163Core.publishedCode (saltsR P acc tape h) (baseN h.replies.length)
        0 x h)).2.privateRun
  simp only [Round163Core.publishedCode, (Round163Core.published_eval (saltsR P acc tape h))]
  have old := (Round163Core.replay_output (saltsR P acc tape h)) (baseN h.replies.length) 18 x h H
  conv_lhs => rw [old]
  rw [(Round163Core.publish_replay (saltsR P acc tape h))]
  rfl

/-- The law premise for any code that replays its private run. -/
theorem law_of_rep (c : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (rep : Replays c) :
    ConditionalTableLawFixed
      (Round47.simulator (fun x h => Round155.runLaw (c 0 x h) h.table)) 1 c := by
  have same (x : Public) (h : History) :
      Round47.simulator (fun x h => Round155.runLaw (c 0 x h) h.table) x h =
        Round155.outputs (c 0 x h) h.table := by
    simp only [Round47.simulator, Round155.runLaw, List.map_map, Function.comp_def]
    conv_rhs => rw [← List.map_id (Round155.outputs (c 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H, _, eq⟩ := Round155.outputs_witness _ _ ow mem
    have r := rep x h H
    rw [eq] at r
    exact Prod.ext r.symm rfl
  refine ⟨by omega, ?_, ?_⟩
  · intro x h; rw [same]; exact Round155.outputs_isLaw _ _
  · intro x h f
    rw [same, Round155.outputs_score]
    simp only [AspisV8R19.OracleResampling.mean, Fin.sum_univ_one, Fintype.card_fin,
      Nat.cast_one, div_one]

theorem classified_disp (e : History → Prop)
    (c2 c1 : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (g2 : Round89.HonestRunsClassified c2) (g1 : Round89.HonestRunsClassified c1) :
    Round89.HonestRunsClassified (disp e c2 c1) := by
  have wf2 := (Round86.h2_corrected_iff c2).mp g2.1.1.1
  have wf1 := (Round86.h2_corrected_iff c1).mp g1.1.1.1
  have wf : Round50.HonestCodeWellFormed (disp e c2 c1) := by
    intro seed x h H
    by_cases he : e h
    · have := wf2 seed x h H
      simp only [disp, ite_true, he]; exact this
    · have := wf1 seed x h H
      simp only [disp, he, ite_false]; exact this
  refine ⟨⟨⟨(Round86.h2_corrected_iff (disp e c2 c1)).mpr wf, ?_⟩, ?_⟩, ?_⟩
  · intro seed x h H
    by_cases he : e h
    · have := g2.1.1.2 seed x h H
      simp only [disp, he, ite_true]; exact this
    · have := g1.1.1.2 seed x h H
      simp only [disp, he, ite_false]; exact this
  · intro seed x h H
    by_cases he : e h
    · have := g2.1.2 seed x h H
      simp only [disp, he, ite_true]; exact this
    · have := g1.1.2 seed x h H
      simp only [disp, he, ite_false]; exact this
  · intro seed x h H i a v
    by_cases he : e h
    · have := g2.2 seed x h H i a v
      simp only [disp, he, ite_true]; exact this
    · have := g1.2 seed x h H i a v
      simp only [disp, he, ite_false]; exact this

theorem provider_noPub : ChronologicalProviderFixed 1 (Round89.cellCount 18 + 75) noPubCode := by
  refine ⟨by omega, ?_⟩
  intro seed x h H
  simp only [noPubCode, eval, Round47.replay, PVSim.Round23.replay, SRun.erase, execute,
    List.flatMap_nil, List.foldl_nil, LazyContext.finalTable, List.length_nil,
    Nat.zero_le, and_self, true_and]

theorem budget_noPub : Round71.SourceOpeningBudget noPubCode := by
  intro seed x h H
  simp [noPubCode, eval, Round71.OpeningBudget, Round71.openings, Round47.replay, SRun.erase]

theorem classified_noPub : Round89.HonestRunsClassified noPubCode := by
  have wf : Round50.HonestCodeWellFormed noPubCode := by
    intro seed x h H
    simpa only [noPubCode, Round49.emptyCode, eval, Round47.replay] using
      (Round54.honest_satisfier.1 () x h H)
  refine ⟨⟨⟨(Round86.h2_corrected_iff noPubCode).mpr wf, ?_⟩, ?_⟩, ?_⟩
  · intro seed x h H
    simpa only [noPubCode, Round49.emptyCode, eval, Round47.replay] using
      (Round68.honest_satisfier.2 () x h H)
  · intro seed x h H
    intro i s v hit; simp [noPubCode, eval] at hit
  · intro seed x h H i a v
    dsimp only
    intro hit
    simp [noPubCode, eval] at hit

/-- The runs of the dispatching code. -/
def callRunsR2 (P : PubData) (acc : AccFn) (tape : RTape) (x : Public) (h : History) :
    Law SRun :=
  Round155.runLaw (callCodeR2 P acc tape 0 x h) h.table

theorem callR2_provider (P : PubData) (acc : AccFn) (tape : RTape) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18 + 75) (callCodeR2 P acc tape) :=
  provider_disp _ _ _ _ provider_noPub (callR_provider P acc tape)

theorem callR2_sourceBudget (P : PubData) (acc : AccFn) (tape : RTape) :
    Round71.SourceOpeningBudget (callCodeR2 P acc tape) :=
  budget_disp _ _ _ budget_noPub (callR_sourceBudget P acc tape)

theorem callR2_classified (P : PubData) (acc : AccFn) (tape : RTape) :
    Round89.HonestRunsClassified (callCodeR2 P acc tape) :=
  classified_disp _ _ _ classified_noPub (callR_classified P acc tape)

theorem callR2_law (P : PubData) (acc : AccFn) (tape : RTape) :
    ConditionalTableLawFixed (Round47.simulator (callRunsR2 P acc tape)) 1
      (callCodeR2 P acc tape) :=
  law_of_rep _ (replays_disp _ _ _ replays_noPub (replays_callCodeR P acc tape))

/-! ### The experiment -/

/-- The real run with exhausted calls publishing nothing. -/
def genR2 {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem genR2_ask_first {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (a : Bytes)
    (f : State → CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR2 P acc tape (.ask a f) D)).1).head? = some (a, H a) := by
  simp [genR2, CampN.toAdv, VisitTrace.game, VisitTrace.experiment, run, seq]

/-- The sampler-read census for ANY published code: the sampler segments are those of
`sampleR`, whatever the code. -/
theorem sampler_count_gen (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (cc : Fin 1 → Public → History → Program Bytes State (JointCall SRun)) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      n * (786432 + 1) ≤ ((run H (VisitTrace.game (sampleR P acc tape) cc
        Round155.tape Round155.tape (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ∧
      ((run H (VisitTrace.game (sampleR P acc tape) cc
        Round155.tape Round155.tape (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ≤ n * (8 * 786432 + 1) := by
  intro n C
  induction C with
  | submit P' =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart]
    rw [count_replicate_other _ _ (by intro h; cases h)]
    simp
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    rw [origins_hash]
    simp only [List.filter_cons]
    simpa using ih (H a) k j xs hs (q+1) _
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨c, r, xs', hs', h', e, _⟩ :=
      origins_prove_h (sampleR P acc tape) cc Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [e, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have i1 := ih r (k+1) (j+1) xs' hs' q h'
    rw [count_replicate_self, count_replicate_other _ _ (by intro h; cases h)]
    have l1 := sampleR_length_ge P acc tape H k (Round155.tape j)
    have l2 := sampleR_length_le P acc tape H k (Round155.tape j)
    rw [Nat.succ_mul, Nat.succ_mul]
    constructor <;> omega

theorem sampler_count_R2 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) :
    n * (786432 + 1) ≤ ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape)
        Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ∧
      ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape)
        Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length ≤ n * (8 * 786432 + 1) :=
  sampler_count_gen P acc tape H _ C 0 0 [] [] 0 _

#print axioms exhausted_iff
#print axioms callCodeR2_congr
#print axioms callR2_provider
#print axioms callR2_law
#print axioms callR2_sourceBudget
#print axioms callR2_classified
#print axioms callR2_reply_nopub
#print axioms callR2_reply_pub
#print axioms genR2_ask_first
#print axioms sampler_count_R2
end AspisRR.RoundSalt4
end
