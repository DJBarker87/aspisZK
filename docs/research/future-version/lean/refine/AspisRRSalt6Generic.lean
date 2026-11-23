import AspisRR196_194Canon
import AspisRR196_191Run
import AspisRR196_193Classify

/-! RR-SALT round 6, item 3 (part 1): the block decomposition, the sampler census and the view
before call `m`, for ANY sampler family `smp` and published-code family `cd` (the sampler of call
`k` and the code of a call, as in `VisitTrace.game`). The experiment of `genN` is
`smp = sampleN tape`, `cd = callCodeN tape`; that of `genR2` is `smp = sampleR P acc tape`,
`cd = callCodeR2 P acc tape`. The only property of the sampler used is that its public output is
`Round155.fixedPublic` (`hpub`); the only property used for the census is a length bound; the only
property used for the view is the locality of the sampler and the code at the call index
(`hs`, `hc`). No probability is bounded and nothing constrains the adversary. -/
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
attribute [local instance] Classical.propDecidable

/-- A sampler family: the sampler of honest call `k`. -/
abbrev SampFam : Type := Nat → Fin 1 → Program Bytes State Public

/-- A published-code family. -/
abbrev CodeS : Type :=
  Fin 1 → Public → History → Program Bytes State (JointCall SRun)

/-- The history at the start of the code of call `k`. -/
def hxS (smp : SampFam) (H : Bytes → State) (k : Nat) (h : History) : History :=
  stepHx (eval H (smp k 0)) h

/-- The run of the code of call `k`. -/
def cS (smp : SampFam) (cd : CodeS) (H : Bytes → State) (k : Nat) (h : History) :
    List (Bytes × State) × JointCall SRun :=
  eval H (cd 0 Round155.fixedPublic (hxS smp H k h))

/-- The history after call `k`. -/
def hnS (smp : SampFam) (cd : CodeS) (H : Bytes → State) (k : Nat) (h : History) : History :=
  stepH' (hxS smp H k h) (cS smp cd H k h)

/-- The canonical blocks of the game from the campaign `C`, call index `k` and history `h`. -/
def canonS (smp : SampFam) (cd : CodeS) (H : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → List Blk
  | _, _, .submit Q, _ => [Blk.adv (eval H Q).1]
  | _, k, .ask a f, h =>
      Blk.adv [(a, H a)] ::
        canonS smp cd H k (f (H a)) ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
  | _, k, .call f, h =>
      Blk.call (eval H (smp k 0)).1 (cS smp cd H k h).1
        ⟨(eval H (smp k 0)).2, hxS smp H k h, (cS smp cd H k h).2,
          (canonS smp cd H (k+1) (f (cS smp cd H k h).2.reply) (hnS smp cd H k h)).flatMap
            Blk.log⟩ ::
        canonS smp cd H (k+1) (f (cS smp cd H k h).2.reply) (hnS smp cd H k h)

/-- What each call block of a list asserts, with call numbers `k, k+1, ...`. -/
def GoodS (smp : SampFam) (cd : CodeS) (H : Bytes → State) : List Blk → Nat → Prop
  | [], _ => True
  | .adv _ :: bs, k => GoodS smp cd H bs k
  | .call S CL v :: bs, k =>
      S = (eval H (smp k 0)).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k ∧
      v.call = (eval H (cd 0 Round155.fixedPublic v.history)).2 ∧
      CL = (eval H (cd 0 Round155.fixedPublic v.history)).1 ∧
      v.after = bs.flatMap Blk.log ∧
      GoodS smp cd H bs (k+1)

theorem goodS_call_intro (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    (S CL : List (Bytes × State)) (pub : Public) (hx : History) (c : JointCall SRun)
    (aft : List (Bytes × State)) (bs : List Blk) (k : Nat)
    (h1 : S = (eval H (smp k 0)).1) (h2 : pub = Round155.fixedPublic)
    (h3 : hx.replies.length = k) (h4 : c = (eval H (cd 0 Round155.fixedPublic hx)).2)
    (h5 : CL = (eval H (cd 0 Round155.fixedPublic hx)).1) (h6 : aft = bs.flatMap Blk.log)
    (h7 : GoodS smp cd H bs (k+1)) :
    GoodS smp cd H (Blk.call S CL ⟨pub, hx, c, aft⟩ :: bs) k :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

abbrev GRS (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :=
  run H (VisitTrace.game smp cd Round155.tape Round155.tape adv j xs hs q h)

def FactsS (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (bs : List Blk) : Prop :=
  (GRS smp cd H (C.toAdv k) j xs hs q h).1 = bs.flatMap Blk.log ∧
  (GRS smp cd H (C.toAdv k) j xs hs q h).2.2.1 = bs.flatMap Blk.orig ∧
  (GRS smp cd H (C.toAdv k) j xs hs q h).2.2.2 = bs.flatMap Blk.vis ∧
  (bs.filter Blk.isCall).length = n ∧ GoodS smp cd H bs k

theorem hnS_replies (smp : SampFam) (cd : CodeS) (H : Bytes → State) (k : Nat) (h : History)
    (hk : h.replies.length = k) : (hnS smp cd H k h).replies.length = k + 1 := by
  unfold hnS; rw [stepH'_replies]; unfold hxS; rw [stepHx_replies, hk]

theorem hxS_replies (smp : SampFam) (H : Bytes → State) (k : Nat) (h : History)
    (hk : h.replies.length = k) : (hxS smp H k h).replies.length = k := by
  unfold hxS; rw [stepHx_replies]; exact hk

/-- One honest call of the game, in the step functions. -/
theorem game_call_stepS (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    (hpub : ∀ k, (eval H (smp k 0)).2 = Round155.fixedPublic)
    {n : Nat} (f : Reply → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    GRS smp cd H ((CampN.call f).toAdv k) j xs hs q h =
    ((eval H (smp k 0)).1 ++ ((cS smp cd H k h).1 ++
      (GRS smp cd H ((f (cS smp cd H k h).2.reply).toAdv (k+1)) (j+1)
        ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q (hnS smp cd H k h)).1),
     (GRS smp cd H ((f (cS smp cd H k h).2.reply).toAdv (k+1)) (j+1)
        ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q (hnS smp cd H k h)).2.1,
     List.replicate (eval H (smp k 0)).1.length VisitTrace.Origin.sampler ++
      (List.replicate (cS smp cd H k h).1.length VisitTrace.Origin.simulator ++
        (GRS smp cd H ((f (cS smp cd H k h).2.reply).toAdv (k+1)) (j+1)
        ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q
          (hnS smp cd H k h)).2.2.1),
     ⟨(eval H (smp k 0)).2, hxS smp H k h, (cS smp cd H k h).2,
       (GRS smp cd H ((f (cS smp cd H k h).2.reply).toAdv (k+1)) (j+1)
        ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q
          (hnS smp cd H k h)).1⟩ ::
      (GRS smp cd H ((f (cS smp cd H k h).2.reply).toAdv (k+1)) (j+1)
        ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q
          (hnS smp cd H k h)).2.2.2) := by
  obtain ⟨P1, hx, c, h', hP, hhx, hc, hh', e⟩ :=
    game_call_named smp cd Round155.tape Round155.tape k
      (fun r => (f r).toAdv (k+1)) j xs hs q h H
  have hP' : P1 = eval H (smp k 0) := by
    rw [hP, Subsingleton.elim (Round155.tape j) 0]
  have hP2 : P1.2 = Round155.fixedPublic := by rw [hP']; exact hpub k
  have hhx' : hx = hxS smp H k h := by rw [hhx, hP']; rfl
  have hc' : c = cS smp cd H k h := by
    rw [hc]; unfold cS; rw [← hhx', hP2, Subsingleton.elim (Round155.tape j) 0]
  have hh'' : h' = hnS smp cd H k h := by
    rw [hh']; unfold hnS; rw [← hhx', ← hc']; rfl
  simp only [CampN.toAdv]
  unfold GRS
  rw [e, hP', hhx', hc', hh'']

theorem canonS_call_eq (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    {n : Nat} (f : Reply → CampN n) (k : Nat) (h : History) :
    canonS smp cd H k (CampN.call f) h =
      Blk.call (eval H (smp k 0)).1 (cS smp cd H k h).1
        ⟨(eval H (smp k 0)).2, hxS smp H k h, (cS smp cd H k h).2,
          (canonS smp cd H (k+1) (f (cS smp cd H k h).2.reply) (hnS smp cd H k h)).flatMap
            Blk.log⟩ ::
        canonS smp cd H (k+1) (f (cS smp cd H k h).2.reply) (hnS smp cd H k h) := by
  simp only [canonS]

/-- The canonical blocks are a block decomposition of the game, for any sampler and code. -/
theorem canonS_facts (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    (hpub : ∀ k, (eval H (smp k 0)).2 = Round155.fixedPublic) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = k →
      FactsS smp cd H C k j xs hs q h (canonS smp cd H k C h) := by
  intro n C
  induction C with
  | submit Q =>
    intro k j xs hs q h hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [GRS, canonS, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.log]
    · simp only [GRS, canonS, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.orig]
    · simp only [GRS, canonS, CampN.toAdv, Round188.game_advOf, Round188.run_advPart,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Blk.vis]
    · simp [canonS, Blk.isCall]
    · simp [canonS, GoodS]
  | ask a f ih =>
    intro k j xs hs q h hk
    obtain ⟨l, o, v, cnt, g⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [CampN.toAdv]; rw [GRS, game_hash_named, l]; simp [canonS, Blk.log]
    · simp only [CampN.toAdv]; rw [GRS, game_hash_named, o]; simp [canonS, Blk.orig]
    · simp only [CampN.toAdv]; rw [GRS, game_hash_named, v]; simp [canonS, Blk.vis]
    · simpa [canonS, Blk.isCall] using cnt
    · simpa [canonS, GoodS] using g
  | call f ih =>
    intro k j xs hs q h hk
    have hn := hnS_replies smp cd H k h hk
    obtain ⟨l, o, v, cnt, g⟩ := ih (cS smp cd H k h).2.reply (k+1) (j+1)
      ((eval H (smp k 0)).2 :: xs) ((eval H (smp k 0)).2 :: hs) q (hnS smp cd H k h) hn
    have e := game_call_stepS smp cd H hpub f k j xs hs q h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e, l]; simp [canonS, Blk.log]
    · rw [e, o]; simp [canonS, Blk.orig]
    · rw [e, v, l]; simp [canonS, Blk.vis]
    · simp only [canonS, List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
    · rw [canonS_call_eq]
      exact goodS_call_intro smp cd H _ _ _ _ _ _ _ k rfl (hpub k)
        (hxS_replies smp H k h hk) rfl rfl rfl g

/-- The block form of the experiment: the canonical blocks, then the verifier's tail. -/
theorem genS_blocks (smp : SampFam) (cd : CodeS) (H : Bytes → State)
    (hpub : ∀ k, (eval H (smp k 0)).2 = Round155.fixedPublic) {n : Nat}
    (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    let bs := canonS smp cd H 0 C Round168.Fixed.initial
    let V := verLog D H (run H (VisitTrace.game smp cd Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game smp cd Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).1 = bs.flatMap Blk.log ++ V ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game smp cd Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.1 =
      bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game smp cd Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.2 =
      (bs.flatMap Blk.vis).map (Round97.extendCall V) ∧
    (bs.filter Blk.isCall).length = n ∧ GoodS smp cd H bs 0 := by
  intro bs V
  obtain ⟨l, o, v, cnt, g⟩ := canonS_facts smp cd H hpub C 0 0 [] [] 0
    Round168.Fixed.initial rfl
  obtain ⟨e1, e2, e3⟩ := run_experiment_full D H
    (VisitTrace.game smp cd Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  unfold GRS at l o v
  refine ⟨?_, ?_, ?_, cnt, g⟩
  · rw [e1, l]
  · rw [e2, o]
  · rw [e3, v]

/-! ### The sampler census, as an upper bound -/

theorem sampler_count_blocks (smp : SampFam) (cd : CodeS) (H : Bytes → State) (L : Nat)
    (hlen : ∀ k, (eval H (smp k 0)).1.length ≤ L) :
    ∀ (bs : List Blk) (k : Nat), GoodS smp cd H bs k →
      ((bs.flatMap Blk.orig).filter (fun o => o = VisitTrace.Origin.sampler)).length ≤
        (bs.filter Blk.isCall).length * L := by
  intro bs
  induction bs with
  | nil => intro k _; simp
  | cons b bs ih =>
    intro k g
    cases b with
    | adv L' =>
      simp only [GoodS] at g
      have := ih k g
      simp only [List.flatMap_cons, Blk.orig, List.filter_append, List.length_append,
        List.filter_cons, Blk.isCall]
      rw [count_replicate_other _ _ (by intro h; cases h)]
      simpa using this
    | call S CL v =>
      obtain ⟨hS, _, _, _, _, _, g'⟩ := g
      have := ih (k+1) g'
      simp only [List.flatMap_cons, Blk.orig, List.filter_append, List.length_append,
        List.filter_cons, Blk.isCall, ite_true, List.length_cons]
      rw [count_replicate_self, count_replicate_other _ _ (by intro h; cases h)]
      have hl : S.length ≤ L := by rw [hS]; exact hlen k
      rw [Nat.succ_mul]
      omega

/-- The sampler reads of the experiment of any sampler and code with per-call sampler
segments of length at most `L`: at most `n * L`, for every campaign. -/
theorem samplerReads_le_gen (smp : SampFam) (cd : CodeS) (L : Nat)
    (hpub : ∀ H k, (eval H (smp k 0)).2 = Round155.fixedPublic)
    (hlen : ∀ H k, (eval H (smp k 0)).1.length ≤ L) {n : Nat}
    (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game smp cd Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)) ≤ n * L := by
  unfold Round75.samplerReads
  rw [Round188.samplerReads_origins]
  obtain ⟨_, o, _, cnt, g⟩ := genS_blocks smp cd H (hpub H) C D
  rw [o, List.filter_append]
  have := sampler_count_blocks smp cd H L (hlen H) _ 0 g
  rw [cnt] at this
  rw [List.length_append, count_replicate_other _ _ (by intro h; cases h)]
  omega

#print axioms canonS_facts
#print axioms genS_blocks
#print axioms samplerReads_le_gen
end AspisRR.RoundSalt6
end
