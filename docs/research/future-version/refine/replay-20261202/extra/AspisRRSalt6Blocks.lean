import AspisRR196_193Classify
import AspisRRSalt4View

/-! RR-SALT round 6, item 2: the block decomposition of the real run `genR2`, the analogue of
round 193's `game_blocks` / `genN_blocks` and round 194's `canonBlocks` / `viewN` for `genN`.

For any published-code family `cc` (the real code is `callCodeR2 P acc`), the canonical block list
`canonG cc P acc tape H k C h` of a campaign `C` is defined by recursion on `C` from the step
functions of round 3 (`stepPR`, `hxR`, `cG`, `hnG`). Each log entry of the game lies in one of

* an adversary block (`Blk.adv`), one per read,
* one call's block (`Blk.call S CL v`): `S` is the whole sampler segment of the call, that is all the
  attempts that were read and the tail read, and `CL` is the code's own log,
* and, in the experiment, the verifier tail `V`.

`canonG_facts` is the game-level statement, `genG_blocks` and `genR2_blocks` the experiment-level
ones; `GoodG` records what each call block contains; `call_shapeR2` the two shapes of the real call
(exhausted: no published log and reply `none`; accepted: the published log of the accepted
attempt's salts). `viewB` is the view before call `m` read off the blocks, `viewB_eq` shows it is
round 4's `viewG`, so it is a function of the tape that is invariant under the seeds of call `m`
(`viewB_congr`, `viewB_update`). Nothing here bounds a probability, and nothing constrains what
the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt6
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3 AspisRR.RoundSalt4
attribute [local instance] Classical.propDecidable

/-- The published-code family type of the real run. -/
abbrev CodeFam : Type :=
  RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun)

/-- The canonical blocks of the game from the campaign `C`, the call index `k` and the history `h`. -/
def canonG (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → List Blk
  | _, _, .submit Q, _ => [Blk.adv (eval H Q).1]
  | _, k, .ask a f, h =>
      Blk.adv [(a, H a)] ::
        canonG cc P acc tape H k (f (H a)) ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
  | _, k, .call f, h =>
      Blk.call (stepPR P acc tape H k).1 (cG cc P acc tape H k h).1
        ⟨(stepPR P acc tape H k).2, hxR P acc tape H k h, (cG cc P acc tape H k h).2,
          (canonG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
            (hnG cc P acc tape H k h)).flatMap Blk.log⟩ ::
        canonG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
          (hnG cc P acc tape H k h)

/-- What each call block of the list asserts, with call numbers `k, k+1, ...`. -/
def GoodG (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    List Blk → Nat → Prop
  | [], _ => True
  | .adv _ :: bs, k => GoodG cc P acc tape H bs k
  | .call S CL v :: bs, k =>
      S = (stepPR P acc tape H k).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k ∧
      v.call = (stepCG cc tape H v.history).2 ∧
      CL = (stepCG cc tape H v.history).1 ∧
      v.after = bs.flatMap Blk.log ∧
      GoodG cc P acc tape H bs (k+1)

theorem goodG_call_cons (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape)
    (H : Bytes → State) (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk)
    (k : Nat) :
    GoodG cc P acc tape H (Blk.call S CL v :: bs) k =
      (S = (stepPR P acc tape H k).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k ∧
      v.call = (stepCG cc tape H v.history).2 ∧
      CL = (stepCG cc tape H v.history).1 ∧
      v.after = bs.flatMap Blk.log ∧
      GoodG cc P acc tape H bs (k+1)) := rfl

/-- The run of the game, abbreviated. -/
abbrev GRG (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :=
  run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape adv j xs hs q h)

/-- The block facts of a campaign and a block list. -/
def FactsG (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (bs : List Blk) : Prop :=
  (GRG cc P acc tape H (C.toAdv k) j xs hs q h).1 = bs.flatMap Blk.log ∧
  (GRG cc P acc tape H (C.toAdv k) j xs hs q h).2.2.1 = bs.flatMap Blk.orig ∧
  (GRG cc P acc tape H (C.toAdv k) j xs hs q h).2.2.2 = bs.flatMap Blk.vis ∧
  (bs.filter Blk.isCall).length = n ∧ GoodG cc P acc tape H bs k

theorem hnG_replies (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (k : Nat) (h : History) (hk : h.replies.length = k) :
    (hnG cc P acc tape H k h).replies.length = k + 1 := by
  unfold hnG; rw [stepH'_replies]; unfold hxR; rw [stepHx_replies, hk]

theorem hxG_replies (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (k : Nat) (h : History) (hk : h.replies.length = k) :
    (hxR P acc tape H k h).replies.length = k := by
  unfold hxR; rw [stepHx_replies]; exact hk

theorem canonG_call_eq (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (f : Reply → CampN n) (k : Nat) (h : History) :
    canonG cc P acc tape H k (CampN.call f) h =
      Blk.call (stepPR P acc tape H k).1 (cG cc P acc tape H k h).1
        ⟨(stepPR P acc tape H k).2, hxR P acc tape H k h, (cG cc P acc tape H k h).2,
          (canonG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
            (hnG cc P acc tape H k h)).flatMap Blk.log⟩ ::
        canonG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
          (hnG cc P acc tape H k h) := by
  simp only [canonG]

theorem cG_eq (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (k : Nat) (h : History) :
    cG cc P acc tape H k h = stepCG cc tape H (hxR P acc tape H k h) := rfl

/-- Introduction of `GoodG` for a call block, with the fields of the invocation as variables. -/
theorem goodG_call_intro (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape)
    (H : Bytes → State) (S CL : List (Bytes × State)) (pub : Public) (hx : History)
    (c : JointCall SRun) (aft : List (Bytes × State)) (bs : List Blk) (k : Nat)
    (h1 : S = (stepPR P acc tape H k).1) (h2 : pub = Round155.fixedPublic)
    (h3 : hx.replies.length = k) (h4 : c = (stepCG cc tape H hx).2)
    (h5 : CL = (stepCG cc tape H hx).1) (h6 : aft = bs.flatMap Blk.log)
    (h7 : GoodG cc P acc tape H bs (k+1)) :
    GoodG cc P acc tape H (Blk.call S CL ⟨pub, hx, c, aft⟩ :: bs) k :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem goodG_call_canon (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape)
    (H : Bytes → State) {n : Nat} (f : Reply → CampN n) (k : Nat) (h : History)
    (hk : h.replies.length = k)
    (g : GoodG cc P acc tape H (canonG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
            (hnG cc P acc tape H k h)) (k+1)) :
    GoodG cc P acc tape H (canonG cc P acc tape H k (CampN.call f) h) k := by
  rw [canonG_call_eq]
  exact goodG_call_intro cc P acc tape H _ _ _ _ _ _ _ k rfl
    (sampleR_public P acc tape H k 0) (hxG_replies P acc tape H k h hk)
    (congrArg Prod.snd (cG_eq cc P acc tape H k h))
    (congrArg Prod.fst (cG_eq cc P acc tape H k h)) rfl g

/-- The canonical blocks are a block decomposition of the game of the real run, for any code
family: the log, the origin list and the visit list are the flattened blocks, there are exactly `n`
call blocks, and each call block carries the data of its call. -/
theorem canonG_facts (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = k →
      FactsG cc P acc tape H C k j xs hs q h (canonG cc P acc tape H k C h) := by
  intro n C
  induction C with
  | submit Q =>
    intro k j xs hs q h hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [GRG, canonG, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.log]
    · simp only [GRG, canonG, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.orig]
    · simp only [GRG, canonG, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.vis]
    · simp [canonG, Blk.isCall]
    · simp [canonG, GoodG]
  | ask a f ih =>
    intro k j xs hs q h hk
    obtain ⟨l, o, v, cnt, g⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [CampN.toAdv]; rw [GRG, game_hash_named, l]; simp [canonG, Blk.log]
    · simp only [CampN.toAdv]; rw [GRG, game_hash_named, o]; simp [canonG, Blk.orig]
    · simp only [CampN.toAdv]; rw [GRG, game_hash_named, v]; simp [canonG, Blk.vis]
    · simpa [canonG, Blk.isCall] using cnt
    · simpa [canonG, GoodG] using g
  | call f ih =>
    intro k j xs hs q h hk
    have hn := hnG_replies cc P acc tape H k h hk
    obtain ⟨l, o, v, cnt, g⟩ := ih (cG cc P acc tape H k h).2.reply (k+1) (j+1)
      ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
      (hnG cc P acc tape H k h) hn
    have e := game_call_stepG cc P acc tape H f k j xs hs q h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [CampN.toAdv]; unfold GRG; rw [e]
      unfold GRG at l; rw [l]; simp [canonG, Blk.log]
    · simp only [CampN.toAdv]; unfold GRG; rw [e]
      unfold GRG at o; rw [o]; simp [canonG, Blk.orig]
    · simp only [CampN.toAdv]; unfold GRG; rw [e]
      unfold GRG at v l; rw [v, l]; simp [canonG, Blk.vis]
    · simp only [canonG, List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
    · exact goodG_call_canon cc P acc tape H f k h hk g

/-- The block form of the experiment on any code family: the canonical blocks, then the
verifier's tail `V`. -/
theorem genG_blocks (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) {n : Nat}
    (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let bs := canonG cc P acc tape H 0 C Round168.Fixed.initial
    let V := verLog D H (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
      Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).1 = bs.flatMap Blk.log ++ V ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.1 =
      bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.2 =
      (bs.flatMap Blk.vis).map (Round97.extendCall V) ∧
    (bs.filter Blk.isCall).length = n ∧ GoodG cc P acc tape H bs 0 := by
  intro bs V
  obtain ⟨l, o, v, cnt, g⟩ := canonG_facts cc P acc tape H C 0 0 [] [] 0
    Round168.Fixed.initial rfl
  obtain ⟨e1, e2, e3⟩ := run_experiment_full D H
    (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  unfold GRG at l o v
  refine ⟨?_, ?_, ?_, cnt, g⟩
  · rw [e1, l]
  · rw [e2, o]
  · rw [e3, v]

/-- The block form of `genR2`, the real run in which an exhausted call publishes nothing. -/
theorem genR2_blocks (P : PubData) (acc : AccFn) (tape : RTape) {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let bs := canonG (callCodeR2 P acc) P acc tape H 0 C Round168.Fixed.initial
    ∃ V : List (Bytes × State),
      (run H (genR2 P acc tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genR2 P acc tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (run H (genR2 P acc tape C D)).2.2.2 = (bs.flatMap Blk.vis).map (Round97.extendCall V) ∧
      (bs.filter Blk.isCall).length = n ∧ GoodG (callCodeR2 P acc) P acc tape H bs 0 := by
  intro bs
  obtain ⟨a, b, c, d, e⟩ := genG_blocks (callCodeR2 P acc) P acc tape C D H
  exact ⟨_, a, b, c, d, e⟩

/-! ### The m-th call block -/

/-- The `m`-th call block of a good list follows exactly `m` earlier call blocks and carries the
data of call `k + m`. -/
theorem call_blockG (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    ∀ (bs : List Blk) (k m : Nat), GoodG cc P acc tape H bs k → m < (bs.filter Blk.isCall).length →
      ∃ (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun),
        bs = pre ++ Blk.call S CL v :: post ∧ (pre.filter Blk.isCall).length = m ∧
        S = (stepPR P acc tape H (k+m)).1 ∧
        v.publicInput = Round155.fixedPublic ∧ v.history.replies.length = k + m ∧
        v.call = (stepCG cc tape H v.history).2 ∧
        CL = (stepCG cc tape H v.history).1 ∧
        v.after = post.flatMap Blk.log := by
  intro bs
  induction bs with
  | nil => intro k m _ lt; simp at lt
  | cons b bs ih =>
    intro k m g lt
    cases b with
    | adv L =>
      simp only [GoodG] at g
      simp only [List.filter_cons, Blk.isCall] at lt
      simp only [Bool.false_eq_true, ite_false] at lt
      obtain ⟨pre, post, S, CL, v, eq, cnt, rest⟩ := ih k m g lt
      refine ⟨Blk.adv L :: pre, post, S, CL, v, by rw [eq]; rfl, ?_, rest⟩
      simpa [List.filter_cons, Blk.isCall] using cnt
    | call S CL v =>
      obtain ⟨hS, hx, hr, hc, hCL, hafter, g'⟩ := g
      cases m with
      | zero =>
        refine ⟨[], bs, S, CL, v, rfl, rfl, ?_, hx, ?_, hc, hCL, hafter⟩
        · simpa using hS
        · simpa using hr
      | succ m =>
        simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons] at lt
        obtain ⟨pre, post, S', CL', v', eq, cnt, hS', hx', hr', hc', hCL', hafter'⟩ :=
          ih (k+1) m g' (by omega)
        have idx : k + 1 + m = k + (m + 1) := by omega
        refine ⟨Blk.call S CL v :: pre, post, S', CL', v', by rw [eq]; rfl, ?_, ?_, hx', ?_,
          hc', hCL', hafter'⟩
        · simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
        · rw [hS', idx]
        · rw [hr', idx]

/-! ### The shape of a real call block -/

/-- The two shapes of a call block of the real run, in the model's terms. An exhausted call has an
empty code log and reply `none`; its sampler segment (all its attempts) is nevertheless in the log.
An accepted call has the published log of its accepted attempt's salts and the call record of
round 3. In both cases the sampler segment is the attempt loop's log followed by the tail read. -/
def CallShapeR2 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat)
    (S CL : List (Bytes × State)) (v : Invocation SRun) : Prop :=
  S = loopLog P acc k (tape k) H 0 7 ++ [([], H [])] ∧
  786432 + 1 ≤ S.length ∧ S.length ≤ 8 * 786432 + 1 ∧
  (exhaustedR P acc tape v.history → CL = [] ∧ v.call.reply = none) ∧
  (¬ exhaustedR P acc tape v.history →
    CL = Round163Core.jointLog (saltsR P acc tape v.history) (baseN k) 18 H Round155.fixedPublic ∧
    v.call = callRecR P acc tape H v.history k)

theorem call_shapeR2 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (hS : S = (stepPR P acc tape H k).1) (hr : v.history.replies.length = k)
    (hc : v.call = (stepCG (callCodeR2 P acc) tape H v.history).2)
    (hCL : CL = (stepCG (callCodeR2 P acc) tape H v.history).1) :
    CallShapeR2 P acc tape H k S CL v := by
  have hSe : S = loopLog P acc k (tape k) H 0 7 ++ [([], H [])] := by
    rw [hS]; unfold stepPR; rw [sampleR_eval]
  refine ⟨hSe, ?_, ?_, ?_, ?_⟩
  · rw [hS]; exact sampleR_length_ge P acc tape H k 0
  · rw [hS]; exact sampleR_length_le P acc tape H k 0
  · intro he
    unfold stepCG at hc hCL
    rw [callR2_eval_nopub P acc tape H 0 _ v.history he] at hc hCL
    exact ⟨hCL, by rw [hc]; rfl⟩
  · intro he
    unfold stepCG at hc hCL
    rw [callCodeR2_pub P acc tape 0 _ v.history he, callR_eval, hr] at hc hCL
    exact ⟨hCL, by rw [hc]⟩

/-- The `m`-th call block of the real run (`m < n`) has the shape, and follows exactly `m` earlier
call blocks. -/
theorem call_block_shapeR2 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (bs : List Blk) (k m : Nat) (g : GoodG (callCodeR2 P acc) P acc tape H bs k)
    (lt : m < (bs.filter Blk.isCall).length) :
    ∃ (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun),
      bs = pre ++ Blk.call S CL v :: post ∧ (pre.filter Blk.isCall).length = m ∧
      v.publicInput = Round155.fixedPublic ∧ v.history.replies.length = k + m ∧
      v.after = post.flatMap Blk.log ∧ CallShapeR2 P acc tape H (k + m) S CL v := by
  obtain ⟨pre, post, S, CL, v, eq, cnt, hS, hp, hr, hc, hCL, ha⟩ :=
    call_blockG (callCodeR2 P acc) P acc tape H bs k m g lt
  exact ⟨pre, post, S, CL, v, eq, cnt, hp, hr, ha, call_shapeR2 P acc tape H (k + m) S CL v hS hr hc hCL⟩

/-- Every log entry of the game of the real run lies in an adversary block or in the block of one
call `m < n` (its sampler segment, all attempts, or its code log). -/
theorem entry_classification (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (e : Bytes × State)
    (hin : e ∈ (run H (genR2 P acc tape C D)).1) :
    ∃ V : List (Bytes × State), e ∈ V ∨
      (∃ L, Blk.adv L ∈ canonG (callCodeR2 P acc) P acc tape H 0 C Round168.Fixed.initial ∧
        e ∈ L) ∨
      (∃ S CL v, Blk.call S CL v ∈ canonG (callCodeR2 P acc) P acc tape H 0 C
          Round168.Fixed.initial ∧ (e ∈ S ∨ e ∈ CL)) := by
  obtain ⟨V, l, _, _, _, _⟩ := genR2_blocks P acc tape C D H
  refine ⟨V, ?_⟩
  rw [l] at hin
  rcases List.mem_append.mp hin with h | h
  · obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp h
    cases b with
    | adv L => exact Or.inr (Or.inl ⟨L, hb, he⟩)
    | call S CL v =>
      simp only [Blk.log, List.mem_append] at he
      exact Or.inr (Or.inr ⟨S, CL, v, hb, he⟩)
  · exact Or.inl h

/-! ### The view before call `m`, read off the blocks -/

/-- The log and origin list before the start of call `m`'s sampler segment. -/
def viewB (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) : List (Bytes × State) × List VisitTrace.Origin :=
  ((before m (canonG cc P acc tape H 0 C Round168.Fixed.initial)).flatMap Blk.log,
   (before m (canonG cc P acc tape H 0 C Round168.Fixed.initial)).flatMap Blk.orig)

theorem viewB_eq_aux (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History),
      ((before (m - k) (canonG cc P acc tape H k C h)).flatMap Blk.log,
       (before (m - k) (canonG cc P acc tape H k C h)).flatMap Blk.orig) =
        viewG cc P acc tape H k C h m := by
  intro n C
  induction C with
  | submit Q =>
    intro k h
    simp only [canonG, before, viewG, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Blk.log, Blk.orig]
  | ask a f ih =>
    intro k h
    simp only [canonG, before, viewG, List.flatMap_cons, Blk.log, Blk.orig, List.singleton_append,
      List.length_singleton, List.replicate_one]
    have := ih (H a) k ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
    rw [← this]
  | call f ih =>
    intro k h
    by_cases hmk : m ≤ k
    · have z : m - k = 0 := by omega
      rw [z]
      simp only [canonG, before, viewG, if_pos hmk, List.flatMap_nil]
    · have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx]
      have := ih (cG cc P acc tape H k h).2.reply (k+1) (hnG cc P acc tape H k h)
      simp only [canonG, before, viewG, if_neg hmk, List.flatMap_cons, Blk.log, Blk.orig]
      rw [← this]
      simp only [List.append_assoc]

/-- The view read off the blocks is round 4's `viewG`. -/
theorem viewB_eq (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) :
    viewB cc P acc tape H C m = viewG cc P acc tape H 0 C Round168.Fixed.initial m := by
  have := viewB_eq_aux cc P acc tape H m C 0 Round168.Fixed.initial
  rw [Nat.sub_zero] at this
  exact this

/-- The view before call `m` of the real run is a function of the tape through the seeds of calls
`j < m` only. -/
theorem viewB_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) (agree : ∀ j, j < m → tape j = tape' j) :
    viewB (callCodeR2 P acc) P acc tape H C m = viewB (callCodeR2 P acc) P acc tape' H C m := by
  rw [viewB_eq, viewB_eq]
  exact viewG_congr (callCodeR2 P acc)
    (fun tp tp' H' seed hx e => callCodeR2_congr P acc tp tp' H' seed hx e)
    P acc tape tape' H m agree C 0 Round168.Fixed.initial rfl

/-- The view before call `m` is invariant under the whole seed vector of call `m`. -/
theorem viewB_update (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) (s : CallSeeds) :
    viewB (callCodeR2 P acc) P acc (Function.update tape m s) H C m =
      viewB (callCodeR2 P acc) P acc tape H C m :=
  viewB_congr P acc _ _ H C m (fun j lt => by
    simp only [Function.update_apply, Nat.ne_of_lt lt, ite_false])

#print axioms canonG_facts
#print axioms genG_blocks
#print axioms genR2_blocks
#print axioms call_blockG
#print axioms call_shapeR2
#print axioms call_block_shapeR2
#print axioms entry_classification
#print axioms viewB_eq
#print axioms viewB_congr
#print axioms viewB_update
end AspisRR.RoundSalt6
end
