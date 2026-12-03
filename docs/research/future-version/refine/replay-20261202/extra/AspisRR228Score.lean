import AspisRR228Class
import AspisRR227Charge

/-! Round 228, item 2 (charging part): the origin-weighted first-read score of the `genNK` log,
each address charged once to the first adversary read or verifier pass that reads it.

The charge of an entry is `wA` for origin `adversary`, `wV` for origin `verifier` and `0` for the
honest origins (`sampler`, `simulator`); `kScore` is round 227's `campCharge` of the log of
`genNK` with its origins. `wA` and `wV` are parameters (nonnegative); no numeric value is chosen
here.

* `kScore_le_blocks`: the score is at most the sum, over the blocks of the view
  (`genNK_blocks`), of each block's own score with nothing seen before it.
* `kScore_le`: the score is at most `wA` times the number of adversary-origin entries plus, for
  every submission, the isolated charge `passCharge` of the verifier pass on that submission's
  input (the pass is `eval H (verifier D dV inp)` whatever the history, `verifier_pass_log`).
* `genNK_charged_once`, `charged_once_blocks`, `later_block_not_charged`: an address is charged
  once in the whole run, and a block whose address occurs in an earlier block is charged nothing
  for it.

This is the charging layer only. It does NOT say that the FreshKS event of a submission is bounded
by this score, and it does not use the forged-start argument of rounds 223/224. Nothing here
constrains what is submitted or queried. No probability is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round228
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round227
attribute [local instance] Classical.propDecidable

abbrev Ent := (Bytes × State) × VisitTrace.Origin

def entAddr (e : Ent) : Bytes := e.1.1

/-- The origin-weighted charge. -/
def wK (wA wV : ℚ) (e : Ent) : ℚ :=
  match e.2 with
  | .adversary => wA
  | .verifier => wV
  | .sampler => 0
  | .simulator => 0

theorem wK_nonneg (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) (e : Ent) : 0 ≤ wK wA wV e := by
  unfold wK; cases e.2 <;> simp [hA, hV]

/-- The score of a log with its origins, each address charged at its first read. -/
def kScore (wA wV : ℚ) (r : List (Bytes × State) × List VisitTrace.Origin) : ℚ :=
  fscore entAddr (wK wA wV) [] (r.1.zip r.2)

theorem kScore_eq (wA wV : ℚ) (r : List (Bytes × State) × List VisitTrace.Origin) :
    kScore wA wV r = campCharge (wK wA wV) r := rfl

theorem fscore_le_len (addr : Ent → Bytes) (w : Ent → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hw0 : ∀ e, 0 ≤ w e) (L : List Ent) (hw : ∀ e ∈ L, w e ≤ c) :
    ∀ s : List Bytes, fscore addr w s L ≤ c * L.length := by
  induction L with
  | nil => intro s; simp [fscore]
  | cons e es ih =>
    intro s
    simp only [fscore, List.length_cons]
    have h1 := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (addr e :: s)
    have h2 := hw e (List.mem_cons_self)
    have h3 := hw0 e
    by_cases hm : addr e ∈ s
    · rw [if_pos hm]; push_cast; nlinarith
    · rw [if_neg hm]; push_cast; nlinarith

/-- The segment of a block, with its origins. -/
def blockSeg (b : KBlk) : List Ent := b.log.zip b.orig

theorem flat_zip (bs : List KBlk) :
    (bs.flatMap KBlk.log).zip (bs.flatMap KBlk.orig) = (bs.map blockSeg).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons]
    rw [List.zip_append (by rw [orig_length_blkK]), ih]
    rfl

/-- The isolated charge of a verifier pass. -/
def passOwn (wA wV : ℚ) (V : List (Bytes × State)) : ℚ :=
  kScore wA wV (V, List.replicate V.length VisitTrace.Origin.verifier)

/-- The isolated charge of the verifier pass on an input. -/
def passCharge (wA wV : ℚ) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (inp : Input) : ℚ :=
  passOwn wA wV (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1

/-- A block's own bound. -/
def ownB (wA wV : ℚ) : KBlk → ℚ
  | .adv L => wA * L.length
  | .call _ _ _ => 0
  | .sub L _ _ V => wA * L.length + passOwn wA wV V

theorem origin_of_mem_zip_replicate (L : List (Bytes × State)) (m : Nat) (o : VisitTrace.Origin)
    (e : Ent) (he : e ∈ L.zip (List.replicate m o)) : e.2 = o := by
  have := (List.of_mem_zip he).2
  exact List.eq_of_mem_replicate this

theorem block_own_le (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) (b : KBlk) :
    fscore entAddr (wK wA wV) [] (blockSeg b) ≤ ownB wA wV b := by
  cases b with
  | adv L =>
    have := fscore_le_len entAddr (wK wA wV) wA hA (wK_nonneg wA wV hA hV) (blockSeg (.adv L))
      (by
        intro e he
        have := origin_of_mem_zip_replicate L L.length _ e he
        unfold wK; rw [this])
      []
    simpa [blockSeg, KBlk.log, KBlk.orig, ownB] using this
  | call S CL v =>
    have := fscore_le_len entAddr (wK wA wV) 0 (le_refl _) (wK_nonneg wA wV hA hV)
      (blockSeg (.call S CL v))
      (by
        intro e he
        have h2 := (List.of_mem_zip he).2
        simp only [KBlk.orig, List.mem_append] at h2
        rcases h2 with h2 | h2
        · have := List.eq_of_mem_replicate h2
          unfold wK; rw [this]
        · have := List.eq_of_mem_replicate h2
          unfold wK; rw [this])
      []
    simpa [ownB] using this
  | sub L inp ok V =>
    have hz : blockSeg (.sub L inp ok V) =
        L.zip (List.replicate L.length VisitTrace.Origin.adversary) ++
        V.zip (List.replicate V.length VisitTrace.Origin.verifier) := by
      simp only [blockSeg, KBlk.log, KBlk.orig]
      rw [List.zip_append (by simp)]
    rw [hz, fscore_append]
    have h1 := fscore_le_len entAddr (wK wA wV) wA hA (wK_nonneg wA wV hA hV)
      (L.zip (List.replicate L.length VisitTrace.Origin.adversary))
      (by
        intro e he
        have := origin_of_mem_zip_replicate L L.length _ e he
        unfold wK; rw [this]) []
    have h2 := fscore_anti entAddr (wK wA wV) (wK_nonneg wA wV hA hV)
      (V.zip (List.replicate V.length VisitTrace.Origin.verifier)) []
      ((L.zip (List.replicate L.length VisitTrace.Origin.adversary)).reverse.map entAddr ++ [])
      (by simp)
    have hlen : (L.zip (List.replicate L.length VisitTrace.Origin.adversary)).length = L.length := by
      simp
    rw [hlen] at h1
    simp only [ownB, passOwn, kScore]
    linarith

theorem kScore_le_blocks (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) (bs : List KBlk) :
    kScore wA wV (bs.flatMap KBlk.log, bs.flatMap KBlk.orig) ≤ (bs.map (ownB wA wV)).sum := by
  unfold kScore
  simp only
  rw [flat_zip]
  refine le_trans (fscore_join_le entAddr (wK wA wV) (wK_nonneg wA wV hA hV) (bs.map blockSeg) []) ?_
  rw [List.map_map]
  apply List.sum_le_sum
  intro b _
  exact block_own_le wA wV hA hV b

/-- Sum of the pass charges of the submissions of a block list. -/
def passSum (wA wV : ℚ) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    List (Input × Bool) → ℚ
  | [] => 0
  | (inp, _) :: r => passCharge wA wV D H inp + passSum wA wV D H r

/-- The adversary-origin entries of a block. -/
def advCount : KBlk → Nat
  | .adv L => L.length
  | .call _ _ _ => 0
  | .sub L _ _ _ => L.length

theorem ownB_sum (wA wV : ℚ) (D : LiteralByteProtocol.Decoder) (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List KBlk) (j : Nat), GoodK tape D H bs j →
      (bs.map (ownB wA wV)).sum =
        wA * ((bs.map advCount).sum : Nat) + passSum wA wV D H (bs.filterMap KBlk.subRec) := by
  intro bs
  induction bs with
  | nil => intro j _; simp [passSum]
  | cons b bs ih =>
    intro j g
    cases b with
    | adv L =>
      have := ih j (by simpa [GoodK] using g)
      simp only [List.map_cons, List.sum_cons, ownB, advCount, fm_adv, this]
      push_cast; ring
    | call S CL v =>
      have := ih (j+1) g.2.2.2.2.2.2
      simp only [List.map_cons, List.sum_cons, ownB, advCount, fm_call, this]
      push_cast; ring
    | sub L inp ok V =>
      have := ih j g.2
      have hv : V = (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 := by
        have := g.1
        exact congrArg Prod.fst this
      simp only [List.map_cons, List.sum_cons, ownB, advCount, fm_sub, passSum, passCharge, this]
      rw [← hv]
      push_cast; ring

theorem count_adv_block (b : KBlk) :
    b.orig.count VisitTrace.Origin.adversary = advCount b := by
  cases b <;> simp [KBlk.orig, advCount, List.count_append, List.count_replicate]

theorem count_adv_flat (bs : List KBlk) :
    (bs.flatMap KBlk.orig).count VisitTrace.Origin.adversary = (bs.map advCount).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.count_append, count_adv_block, ih, List.map_cons,
      List.sum_cons]

/-- The advertised bound: the origin-weighted score of the `genNK` log is at most `wA` times the
number of adversary-origin entries plus the sum, over the submissions in order, of the isolated
charge of the verifier pass on the submitted input. -/
theorem kScore_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) :
    kScore wA wV ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ≤
      wA * (((run H (genNK tape C D)).2.2.1.count VisitTrace.Origin.adversary : Nat) : ℚ) +
        passSum wA wV D H (run H (genNK tape C D)).2.1.subs := by
  obtain ⟨bs, lg, og, _, sb, _, _, g⟩ := genNK_blocks tape C D H
  rw [lg, og, sb]
  have h1 := kScore_le_blocks wA wV hA hV bs
  rw [ownB_sum wA wV D tape H bs 0 g] at h1
  rw [count_adv_flat]
  exact h1

theorem fcount_append (addr : Ent → Bytes) (a : Bytes) (L1 L2 : List Ent) :
    ∀ s : List Bytes, fcount addr a s (L1 ++ L2) =
      fcount addr a s L1 + fcount addr a (L1.reverse.map addr ++ s) L2 := by
  induction L1 with
  | nil => intro s; simp [fcount]
  | cons e es ih =>
    intro s
    simp only [List.cons_append, fcount, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.nil_append]
    omega

/-- An address is charged at most once in the whole run. -/
theorem genNK_charged_once {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (a : Bytes) :
    fcount entAddr a [] ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1) ≤ 1 :=
  fcount_le_one entAddr a _ []

/-- The same, split at any block of the view: what is charged before the block, in the block and
after it adds up to at most one. -/
theorem charged_once_split (a : Bytes) (P B R : List Ent) :
    fcount entAddr a [] P + fcount entAddr a (P.reverse.map entAddr) B +
      fcount entAddr a ((P ++ B).reverse.map entAddr) R ≤ 1 := by
  have h := fcount_le_one entAddr a ((P ++ B) ++ R) []
  rw [fcount_append, fcount_append] at h
  simpa using h

/-- A block that reads an address an earlier part of the run already read is charged nothing for it. -/
theorem later_block_not_charged (a : Bytes) (P B : List Ent) (h : a ∈ P.map entAddr) :
    fcount entAddr a (P.reverse.map entAddr) B = 0 := by
  apply fcount_zero_of_seen
  simpa using h

/-- On the block view of `genNK`: for every split `bs = pre ++ b :: post`, an address is charged at
most once over the three parts, and not at all in `b` when an earlier block read it. -/
theorem genNK_once_blocks {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (a : Bytes) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre : List KBlk) (b : KBlk) (post : List KBlk), bs = pre ++ b :: post →
        (fcount entAddr a [] ((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)) +
          fcount entAddr a (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
            (blockSeg b) +
          fcount entAddr a ((((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)) ++ blockSeg b).reverse.map
            entAddr) ((post.flatMap KBlk.log).zip (post.flatMap KBlk.orig)) ≤ 1) ∧
        (a ∈ (pre.flatMap KBlk.log).map Prod.fst →
          fcount entAddr a (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
            (blockSeg b) = 0) := by
  obtain ⟨bs, lg, og, _, _, _, _, _⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, og, ?_⟩
  intro pre b post _
  refine ⟨charged_once_split a _ _ _, ?_⟩
  intro hmem
  apply later_block_not_charged
  have hl : ((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).map entAddr =
      (pre.flatMap KBlk.log).map Prod.fst := by
    have e : ∀ l : List Ent, l.map entAddr = (l.map Prod.fst).map Prod.fst := by
      intro l; simp [entAddr]
    rw [e, List.map_fst_zip (by rw [flat_orig_lengthK])]
  rw [hl]; exact hmem

#print axioms wK_nonneg
#print axioms block_own_le
#print axioms kScore_le_blocks
#print axioms ownB_sum
#print axioms kScore_le
#print axioms charged_once_split
#print axioms genNK_once_blocks
end AspisRR.Round228
end
