import AspisRR196_193Marginal

/-! Round 194, item 1 (first part): a canonical block function. For a campaign
`C : CampN n`, a call index `k` and a history `h`, `canonBlocks tape H k C h` is
defined by recursion on `C`: one adversary block per read, and one call block
per honest call whose sampler segment, simulator segment, history and call
record are computed by the named step functions `stepP`, `stepHx`, `stepC`,
`stepH'`. The view before call `m` is then a FUNCTION of the tape
(`viewN`), and:
* `canon_facts`: the canonical blocks satisfy `Round193.Facts` (they are a
  decomposition of the kind `game_blocks` gives);
* `canon_prefix`/`viewN_congr`: two tapes agreeing below `m` give the same
  view before call `m`, so the view is invariant under `Function.update tape m s`;
* `seed_fresh_given_view`: composed with `mean_split_coord`, for every oracle
  `H`, call `m` and every function `G` of the view and the seed, the mean of
  `G (view) (seed m)` over the uniform finite tape equals the mean over the tape
  of the mean over a fresh uniform seed. No probability bound on any event is
  derived here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The sampler run of honest call `k`. -/
def stepP (tape : Nat → State) (H : Bytes → State) (k : Nat) :
    List (Bytes × State) × Public :=
  eval H (sampleN tape k 0)

/-- The history at the call, after the sampler. -/
def stepHx (P : List (Bytes × State) × Public) (h : History) : History :=
  ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩

/-- The published code run on the history at the call. -/
def stepC (tape : Nat → State) (H : Bytes → State) (hx : History) :
    List (Bytes × State) × JointCall SRun :=
  eval H (callCodeN tape 0 Round155.fixedPublic hx)

/-- The history after the call. -/
def stepH' (hx : History) (c : List (Bytes × State) × JointCall SRun) : History :=
  ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
    hx.replies ++ [c.2.reply]⟩

theorem stepHx_replies (P : List (Bytes × State) × Public) (h : History) :
    (stepHx P h).replies = h.replies := rfl

theorem stepH'_replies (hx : History) (c : List (Bytes × State) × JointCall SRun) :
    (stepH' hx c).replies.length = hx.replies.length + 1 := by
  simp only [stepH', List.length_append, List.length_singleton]

theorem call_blk_agree (S CL : List (Bytes × State)) (pub : Public) (hx : History)
    (cc : JointCall SRun) (A A' : List (Bytes × State)) :
    BlkEq (Blk.call S CL ⟨pub, hx, cc, A⟩) (Blk.call S CL ⟨pub, hx, cc, A'⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The canonical blocks of the game from the campaign `C`, the call index `k`
and the history `h`. -/
def canonBlocks (tape : Nat → State) (H : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → List Blk
  | _, _, .submit P, _ => [Blk.adv (eval H P).1]
  | _, k, .ask a f, h =>
      Blk.adv [(a, H a)] ::
        canonBlocks tape H k (f (H a)) ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
  | _, k, .call f, h =>
      Blk.call (stepP tape H k).1 (stepC tape H (stepHx (stepP tape H k) h)).1
        ⟨(stepP tape H k).2, stepHx (stepP tape H k) h,
          (stepC tape H (stepHx (stepP tape H k) h)).2,
          (canonBlocks tape H (k+1) (f (stepC tape H (stepHx (stepP tape H k) h)).2.reply)
            (stepH' (stepHx (stepP tape H k) h)
              (stepC tape H (stepHx (stepP tape H k) h)))).flatMap Blk.log⟩ ::
        canonBlocks tape H (k+1) (f (stepC tape H (stepHx (stepP tape H k) h)).2.reply)
          (stepH' (stepHx (stepP tape H k) h) (stepC tape H (stepHx (stepP tape H k) h)))

theorem seed_unique (j : Nat) : (Round155.tape j : Fin 1) = 0 := Subsingleton.elim _ _

/-- The canonical blocks are a block decomposition of the game, with all the
facts of `game_blocks`. -/
theorem canon_facts (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = k →
      Facts tape H C k j xs hs q h (canonBlocks tape H k C h) := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h hk
    exact facts_submit tape H P k j xs hs q h
  | ask a f ih =>
    intro k j xs hs q h hk
    simp only [canonBlocks]
    exact facts_ask tape H a f k j xs hs q h _ (ih (H a) k j xs hs (q+1) _ hk)
  | call f ih =>
    intro k j xs hs q h hk
    obtain ⟨P, hx, c, h', dat⟩ := call_data tape H f k j xs hs q h
    have hP : P = stepP tape H k := by
      rw [dat.1, seed_unique]; rfl
    have hP2 : P.2 = Round155.fixedPublic := by
      rw [hP]; unfold stepP; rw [sampleN_eval_any]
    have hhx : hx = stepHx P h := dat.2.1
    have hc : c = stepC tape H hx := by
      rw [dat.2.2.1, seed_unique, hP2]; rfl
    have hh' : h' = stepH' hx c := dat.2.2.2.1
    have hxr : hx.replies.length = k := by rw [hhx]; exact hk
    have hh'r : h'.replies.length = k + 1 := by
      rw [hh', stepH'_replies, hxr]
    have F := facts_call tape H f k j xs hs q h hk P hx c h' dat _
      (ih c.2.reply (k+1) (j+1) (P.2 :: xs) (P.2 :: hs) q h' hh'r)
    simp only [canonBlocks]
    rw [← hP, ← hhx, ← hc, ← hh']
    exact F

/-! ### The view before call `m`, as a function of the tape. -/

/-- The log and origin list before the start of call `m`'s sampler segment. -/
def viewN (tape : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n) (m : Nat) :
    List (Bytes × State) × List VisitTrace.Origin :=
  ((before m (canonBlocks tape H 0 C Round168.Fixed.initial)).flatMap Blk.log,
   (before m (canonBlocks tape H 0 C Round168.Fixed.initial)).flatMap Blk.orig)

theorem canon_prefix (tape tape' : Nat → State) (H : Bytes → State) (m : Nat)
    (agree : ∀ j, j < m → tape j = tape' j) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      List.Forall₂ BlkEq (before (m - k) (canonBlocks tape H k C h))
        (before (m - k) (canonBlocks tape' H k C h)) := by
  intro n C
  induction C with
  | submit P =>
    intro k h hk km
    simp only [canonBlocks, before]
    exact List.Forall₂.cons (blkEq_refl_adv _) List.Forall₂.nil
  | ask a f ih =>
    intro k h hk km
    simp only [canonBlocks, before]
    exact List.Forall₂.cons (blkEq_refl_adv _) (ih (H a) k _ hk km)
  | call f ih =>
    intro k h hk km
    by_cases lt : k < m
    · have eP : stepP tape' H k = stepP tape H k :=
        sampleN_congr tape' tape k (agree k lt).symm H 0
      have hxr : (stepHx (stepP tape H k) h).replies.length = k := by
        rw [stepHx_replies]; exact hk
      have eC : stepC tape' H (stepHx (stepP tape H k) h) =
          stepC tape H (stepHx (stepP tape H k) h) :=
        callCodeN_congr tape' tape H 0 _ (by rw [hxr]; exact (agree k lt).symm)
      have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx]
      simp only [canonBlocks, before, eP, eC]
      have hr : (stepH' (stepHx (stepP tape H k) h)
          (stepC tape H (stepHx (stepP tape H k) h))).replies.length = k + 1 := by
        rw [stepH'_replies, hxr]
      exact List.Forall₂.cons (call_blk_agree _ _ _ _ _ _ _)
        (ih (stepC tape H (stepHx (stepP tape H k) h)).2.reply (k+1) _ hr (by omega))
    · have kk : m - k = 0 := by omega
      rw [kk]
      simp only [canonBlocks, before]
      exact List.Forall₂.nil

/-- Tapes agreeing below `m` give the same view before call `m`. -/
theorem viewN_congr (tape tape' : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (agree : ∀ j, j < m → tape j = tape' j) :
    viewN tape H C m = viewN tape' H C m := by
  have a := canon_prefix tape tape' H m agree C 0 Round168.Fixed.initial rfl (Nat.zero_le _)
  rw [Nat.sub_zero] at a
  obtain ⟨f1, f2⟩ := forall2_flat a
  unfold viewN
  rw [f1, f2]

theorem viewN_update (tape : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (s : State) :
    viewN (Function.update tape m s) H C m = viewN tape H C m :=
  viewN_congr _ _ H C m (fun j lt => by
    simp only [Function.update_apply, Nat.ne_of_lt lt, ite_false])

/-! ### Composition with the product law. -/

/-- A finite tape of `a` coordinates, read as an infinite tape. -/
def extTape {a : Nat} (t : Fin a → State) : Nat → State :=
  fun j => if h : j < a then t ⟨j, h⟩ else Classical.arbitrary State

theorem extTape_update {a : Nat} (t : Fin a → State) (m : Fin a) (s : State) (j : Nat)
    (lt : j < m.val) : extTape (Function.update t m s) j = extTape t j := by
  have ja : j < a := by omega
  simp only [extTape, dif_pos ja, Function.update_apply]
  rw [if_neg]
  intro e
  have := congrArg Fin.val e
  simp only at this
  omega

theorem extTape_at {a : Nat} (t : Fin a → State) (m : Fin a) : extTape t m.val = t m := by
  simp only [extTape, dif_pos m.isLt]

theorem view_inv {a : Nat} (H : Bytes → State) {n : Nat} (C : CampN n) (m : Fin a)
    (t : Fin a → State) (s : State) :
    viewN (extTape (Function.update t m s)) H C m.val = viewN (extTape t) H C m.val :=
  viewN_congr _ _ H C m.val (fun j lt => extTape_update t m s j lt)

/-- For every oracle, campaign and call `m < a`, and every function `G` of the
view before call `m` and of the seed: the mean over the uniform tape of
`G (view) (seed m)` is the mean over the tape of the mean over a fresh uniform
seed. The seed of call `m` is uniform and independent of the view (every oracle
answer and published output before call `m`'s sampler segment, with origins). -/
theorem seed_fresh_given_view {a : Nat} (H : Bytes → State) {n : Nat} (C : CampN n) (m : Fin a)
    (G : (List (Bytes × State) × List VisitTrace.Origin) → State → ℚ) :
    mean (fun t : Fin a → State => G (viewN (extTape t) H C m.val) (t m)) =
      mean (fun t : Fin a → State =>
        mean (fun s : State => G (viewN (extTape t) H C m.val) s)) :=
  mean_split_coord m (fun t => viewN (extTape t) H C m.val)
    (fun t s => view_inv H C m t s) G

#print axioms canon_facts
#print axioms canon_prefix
#print axioms viewN_congr
#print axioms viewN_update
#print axioms view_inv
#print axioms seed_fresh_given_view
end AspisRR.Round196
end
