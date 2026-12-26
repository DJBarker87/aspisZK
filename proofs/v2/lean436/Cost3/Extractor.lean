import Cost3.Decode

/-!
# Extractor on the scaled, pinned-length wire layout (`Cost3/Extractor.lean`)

`Cost2/Extractor.lean` decoded the recovered Merkle leaves with the unscaled decoder
`decodeLeavesV2M` and proved output equality against `RO.Metered.recover v2Geometry v2Layout`.
The pinned verifier stores unscaled circle evaluations, so the layout that matches its wire
bytes is `GeomDec.v2ScaledLayout`, whose C1 and C2 decoders multiply every lane by
`dFactor u s = (1 + tNode (u, s)^2)^512`.  This module replaces the leaf stage by
`decodeLeavesV3M` (scaled, salts read at the pinned offsets `514 + k` and `162 + k`) and
proves:

1. `extractCampaignV3M_total_bound`: a campaign of `k` submissions against one shared trie
   costs at most `513 * l.length + 99,014,690,126 * k` operations;
2. `extractCampaignV3M_eq_scaled`: on a clean log, every output of the campaign extractor
   equals the dense extraction run on `scaledFill v2ScaledLayout` of the root-committed
   complete leaf table;
3. `scaledSame`: the fibre-indexed analogue of `RO.Metered.same`, so that every accepted
   submission yields a valid witness from that dense run;
4. `v2_costed_scaled_campaign_transform` (grouped random oracle) and
   `v2_costed_scaled_campaign_byteOracle` (byte-string random oracle, online acceptance
   predicate `scaledOnlineAccepted` of `GeomDec/ScaledLayout.lean`), both on `v2Geometry`
   with `v2Codes`, `v2ScaledLayout_paths` and `v2Geometry_realizes` discharged;
5. `extractFromTrieV3M_live_fields`: the output of the per-submission extractor depends only
   on the statement, the root digests, the final-polynomial slice of the proof bytes and the
   `62` squeeze digests.  The length and magic checks, the `4,368` opening-word reads and the
   `1,369` trie lookups that `replayTranscriptM` charges cannot change the output; they are
   charged as over-approximating work only.
-/

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Fibre-indexed analogue of `RO.Metered.same` -/

section ScaledSame

variable {P X : Type} (D : Geometry M F G)

/-- Dense extraction from the root-committed complete leaf table under a scaled layout. -/
noncomputable def scaledRecover (L : ScaledLayout M F G P) (scan : Scan) (u : Submission D P X) :
    Option (Witness M) :=
  (Dense.run (Dense.Metered.data D (scaledFill L u.messages (complete L.pathsLayout u.roots))
    u.w u.perm u.air) scan).1

/-- For every submission that is accepted on its authenticated leaves, the dense extraction
from the complete scaled leaf table returns a valid witness. -/
theorem scaledSame (L : ScaledLayout M F G P) (scan : Scan)
    (submit : Log P X → Submission D P X → Prop)
    (sample : Sampler (Game D Record.excluded) X)
    (book : Book (Game D Record.excluded) P X)
    (C : Codes D) (restore : ScaledRestoration D L submit sample book C)
    (l : Log P X) (ok : Clean (fault (Game D Record.excluded) sample book) l)
    (u : Submission D P X) (hs : submit l u)
    (hp : RO.Paths D Record.excluded u.w L.pathsLayout u.roots u.leaves l)
    (ha : Accept D u.A Record.excluded (scaledFill L u.messages u.leaves) u.w) :
    ∃ a, scaledRecover D L scan u = some a ∧ Valid u.air a := by
  obtain ⟨rows, reg⟩ := restore.recover l u hs hp (RO.unmarked ok)
  have accept := scaledReplace D u.A Record.excluded u.w L u.messages u.roots u.leaves ok hp ha
  have he := RO.explained D Record.excluded sample book l u.w u.A scan u.perm u.air C rows ok reg
  by_contra fail
  apply he
  refine ⟨accept, ?_⟩
  rintro ⟨v, a, hv, ea, _, ha'⟩
  obtain ⟨b, eb, valid, _⟩ := Dense.extract_solution u.A
    (Dense.Metered.agreement D _ u.w u.perm u.air) C rows scan hv
  exact fail ⟨b, eb, valid⟩

/-- Converting the opening predicate between the two claims of one attempt; they share the
script, coins and leaves.  Stated for an arbitrary scaled layout so that no concrete decoder
is unfolded. -/
theorem opened_scaledClaim {Q : ℕ} (L : ScaledLayout M F G Exchange.Bytes) (t : Exchange.Trace)
    (a : Exchange.Strict.Sequential.Attempt D Q)
    (h : Exchange.Strict.opened D L.pathsLayout t
      (Exchange.Strict.Sequential.claim D L.pathsLayout t a)) :
    Exchange.Strict.opened D L.pathsLayout t (scaledClaim D L t a) := h

end ScaledSame

/-! ### Per-submission and campaign extractors on the scaled layout -/

/-- Extract one submission against an already-built shared binary trie `t`:
`replayTranscriptM`, `recoverLeavesV2M`, `decodeLeavesV3M` (scaled, pinned salts),
`extractCoreM2`. -/
def extractFromTrieV3M (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub : WireSubmission) (scan : Scan) :
    CostM (Option (Witness M)) := do
  let rc ← replayTranscriptM t sub.wt
  let leaves ← recoverLeavesV2M t sub.wt.roots
  let dl ← decodeLeavesV3M tableA tableB leaves
  let inp : ConcreteInput := {
    baseWord   := dl.baseWord
    maskWord   := dl.maskWord
    helperWord := dl.helperWord
    Vword      := dl.Vword
    finalCoeff := rc.finalCoeff
    gCoeff     := rc.gCoeff
    alpha0     := rc.alpha0
    alpha1     := rc.alpha1
  }
  extractCoreM2 tableA tableB inp sub.s scan

/-- Per-acceptance cost with the scaled leaf stage. -/
def perAcceptanceCost3 : OpCost :=
  replayTranscriptCost + recoverLeavesV2Cost + decodeLeavesV2ScaledCost + coreCost2

theorem extractFromTrieV3M_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub : WireSubmission) (scan : Scan) :
    (extractFromTrieV3M tableA tableB t sub scan).cost ≤ perAcceptanceCost3 := by
  rw [extractFromTrieV3M, bind_cost, bind_cost, bind_cost]
  have h1 := replayTranscriptM_cost_le t sub.wt
  have h2 := recoverLeavesV2M_cost_le t sub.wt.roots
  have h3 : (decodeLeavesV3M tableA tableB (recoverLeavesV2M t sub.wt.roots).val).cost ≤
      decodeLeavesV2ScaledCost := by
    rw [decodeLeavesV3M_cost]; exact OpCost.le_refl _
  refine OpCost.le_trans
    (OpCost.add_le_add h1 (OpCost.add_le_add h2
      (OpCost.add_le_add h3 (extractCoreM2_cost_le _ _ _ _ _))))
    (OpCost.le_refl _ |>.trans_eq ?_)
  simp only [perAcceptanceCost3, OpCost.add_assoc]

theorem perAcceptanceCost3_exact :
    perAcceptanceCost3 =
      ⟨8013167078, 8361330724, 16779008, 26822764434, 29225187506, 26575461376⟩ ∧
    perAcceptanceCost3.fieldOps = 16391276810 ∧
    perAcceptanceCost3.total = 99014690126 :=
  ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCost3_lt_pow37 : perAcceptanceCost3.total < 2 ^ 37 := by
  rw [perAcceptanceCost3_exact.2.2]; decide

/-- Shared-trie `k`-submission campaign extractor on the scaled layout. -/
def extractCampaignV3M {X : Type} {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (subs : Fin k → WireSubmission) (scan : Scan) :
    CostM (Fin k → Option (Witness M)) := do
  let t ← buildLogTrieM l
  tabM fun i : Fin k => extractFromTrieV3M tableA tableB t (subs i) scan

theorem extractCampaignV3M_bound {X : Type} {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (subs : Fin k → WireSubmission) (scan : Scan) :
    (extractCampaignV3M tableA tableB l subs scan).cost ≤
      l.length • indexEntryCost + k • perAcceptanceCost3 := by
  rw [extractCampaignV3M, bind_cost, buildLogTrieM_cost, tabM_cost]
  exact OpCost.add_le_add (OpCost.le_refl _)
    (sumFin_le_const fun i => extractFromTrieV3M_cost_le tableA tableB _ (subs i) scan)

theorem extractCampaignV3M_total_bound {X : Type} {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (subs : Fin k → WireSubmission) (scan : Scan) :
    (extractCampaignV3M tableA tableB l subs scan).cost.total ≤
      513 * l.length + 99014690126 * k := by
  have h := OpCost.total_le_of_le (extractCampaignV3M_bound tableA tableB l subs scan)
  rw [OpCost.total_add, OpCost.total_smul, OpCost.total_smul,
    indexEntryCost_exact.2, perAcceptanceCost3_exact.2.2,
    Nat.mul_comm l.length, Nat.mul_comm k] at h
  exact h

/-! ### The discarded replay fields cannot change the output -/

private theorem replayTranscriptM_live (t : Trie (ℕ × Key Exchange.Bytes)) (wt : WireTranscript) :
    let rc := (replayTranscriptM t wt).val
    rc.finalCoeff = (decodeFinalM (Exchange.Strict.Sequential.slice wt.proofBytes 10392 2560)).val ∧
    rc.gCoeff = (sampleAffineBatchM wt.affineDigs).val ∧
    rc.alpha0 = (sampleG10M (wt.fold0Digs 0) (wt.fold0Digs 1)).val ∧
    rc.alpha1 = (sampleG10M (wt.fold1Digs 0) (wt.fold1Digs 1)).val := by
  simp only [replayTranscriptM, bind_val, mk_pure_val, tickCmp, tickRead, and_self]

/-- The value of `extractFromTrieV3M` is a function of the statement, the root digests, the
final-polynomial slice and the `58 + 2 + 2` squeeze digests only.  `pubBytes`,
`claimsBytes`, `replayDigs`, `replayCutoff` and every other byte of `proofBytes` (including
the magic header read by the format check) are charged by `replayTranscriptM` and cannot
change the output. -/
theorem extractFromTrieV3M_live_fields
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub₁ sub₂ : WireSubmission) (scan : Scan)
    (hs : sub₁.s = sub₂.s)
    (hroots : sub₁.wt.roots = sub₂.wt.roots)
    (haff : sub₁.wt.affineDigs = sub₂.wt.affineDigs)
    (hf0 : sub₁.wt.fold0Digs = sub₂.wt.fold0Digs)
    (hf1 : sub₁.wt.fold1Digs = sub₂.wt.fold1Digs)
    (hfin : Exchange.Strict.Sequential.slice sub₁.wt.proofBytes 10392 2560 =
            Exchange.Strict.Sequential.slice sub₂.wt.proofBytes 10392 2560) :
    (extractFromTrieV3M tableA tableB t sub₁ scan).val =
      (extractFromTrieV3M tableA tableB t sub₂ scan).val := by
  have h1 := replayTranscriptM_live t sub₁.wt
  have h2 := replayTranscriptM_live t sub₂.wt
  dsimp only at h1 h2
  rw [extractFromTrieV3M, extractFromTrieV3M, bind_val, bind_val, bind_val,
    bind_val, bind_val, bind_val]
  dsimp only
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    hs, hroots, haff, hf0, hf1, hfin]

/-! ### Output equality with the dense extraction on `scaledFill v2ScaledLayout` -/

/-- Only `zero`, `path` and `foldedPath` enter `complete`; they coincide for the two layouts. -/
theorem complete_scaled_eq_v2Layout {X : Type} (roots : Roots Exchange.Bytes X) :
    complete v2ScaledLayout.pathsLayout roots = complete v2Layout roots := rfl

theorem paths_v2Layout_of_scaled {X : Type} {w : Coins v2Geometry Record.excluded}
    {roots : Roots Exchange.Bytes X} {leaves : Leaves Exchange.Bytes}
    {l : Log Exchange.Bytes X}
    (h : RO.Paths v2Geometry Record.excluded w v2ScaledLayout.pathsLayout roots leaves l) :
    RO.Paths v2Geometry Record.excluded w v2Layout roots leaves l :=
  ⟨h.first, h.second, h.folded, h.paths⟩

private theorem extractFromTrieV3M_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub : WireSubmission) (scan : Scan) :
    (extractFromTrieV3M tableA tableB t sub scan).val =
      let rc := (replayTranscriptM t sub.wt).val
      let dl := (decodeLeavesV3M tableA tableB (recoverLeavesV2M t sub.wt.roots).val).val
      (extractCoreM2 tableA tableB
        { baseWord   := dl.baseWord
          maskWord   := dl.maskWord
          helperWord := dl.helperWord
          Vword      := dl.Vword
          finalCoeff := rc.finalCoeff
          gCoeff     := rc.gCoeff
          alpha0     := rc.alpha0
          alpha1     := rc.alpha1 } sub.s scan).val := by
  rw [extractFromTrieV3M, bind_val, bind_val, bind_val]

private theorem extractCampaignV3M_val_apply {X : Type} {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (subs : Fin k → WireSubmission) (scan : Scan) (i : Fin k) :
    (extractCampaignV3M tableA tableB l subs scan).val i =
      (extractFromTrieV3M tableA tableB (buildLogTrieM l).val (subs i) scan).val := by
  rw [extractCampaignV3M, bind_val, tabM_val]

private theorem extractFromTrieV3M_eq_dense_of
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry2 v2Geometry tableA tableB)
    (t : Trie (ℕ × Key Exchange.Bytes)) (sub : WireSubmission) (scan : Scan)
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (lv : Leaves Exchange.Bytes) (hlv : (recoverLeavesV2M t sub.wt.roots).val = lv)
    (dl : DecodedLeaves) (hdl : (decodeLeavesV3M tableA tableB lv).val = dl)
    (rc : ReplayedChallenges) (hrc : (replayTranscriptM t sub.wt).val = rc)
    (hI : MatchesInput v2Geometry T w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩) :
    (extractFromTrieV3M tableA tableB t sub scan).val =
      (Dense.run (Dense.Metered.data v2Geometry T w Payment.perm
        (Payment.relation sub.s v2Geometry)) scan).1 := by
  rw [extractFromTrieV3M_val]
  dsimp only
  rw [hlv, hdl, hrc]
  exact extractCoreM2_eq_dense_run hG hI sub.s scan

private theorem matchesInput_scaled
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (lv : Leaves Exchange.Bytes) (dl : DecodedLeaves) (rc : ReplayedChallenges)
    (hb : ∀ c j, dl.baseWord c j = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).1 j)
    (hm : ∀ c, (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).2)
    (hh : ∀ c j, (dl.helperWord c j).toF = v2ScaledLayout.c2 c.1 (lv.second c.1) c.2 j)
    (hv : ∀ u, (dl.Vword u).toG = v2ScaledLayout.fold u.1 (lv.folded u.1) u.2)
    (hf : ∀ t, (rc.finalCoeff t).toG = T.final t)
    (hg : ∀ j, (rc.gCoeff j).toG = (w .affineBatch : Coeff G) j)
    (ha0 : rc.alpha0.toG = (w .fold₀ : G))
    (ha1 : rc.alpha1.toG = (w .fold₁ : G)) :
    MatchesInput v2Geometry (scaledFill v2ScaledLayout T lv) w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ :=
  ⟨hb, hm, hh, hv, hf, hg, ha0, ha1⟩

/-- **Shared-trie output equality on the scaled layout.**  On a clean log, every output of
`extractCampaignV3M v2TableA v2TableB` equals `scaledRecover v2Geometry v2ScaledLayout`. -/
theorem extractCampaignV3M_eq_scaled {X : Type} {k : ℕ}
    {l : Log Exchange.Bytes X} {bad : Fault Exchange.Bytes X} (ok : Clean bad l)
    (subs : Fin k → WireSubmission)
    (u : Fin k → Submission v2Geometry Exchange.Bytes X)
    (hmatch : ∀ i : Fin k, WireMatchesSubmission (subs i) (u i))
    (hpaths : ∀ i : Fin k, RO.Paths v2Geometry Record.excluded (u i).w
      v2ScaledLayout.pathsLayout (u i).roots (u i).leaves l)
    (scan : Scan) (i : Fin k) :
    (extractCampaignV3M v2TableA v2TableB l subs scan).val i =
      scaledRecover v2Geometry v2ScaledLayout scan (u i) := by
  have hm := hmatch i
  have hp := paths_v2Layout_of_scaled (hpaths i)
  have hleaves : (recoverLeavesV2M (buildLogTrieM l).val (subs i).wt.roots).val =
      complete v2ScaledLayout.pathsLayout (u i).roots := by
    rw [hm.roots_eq, complete_scaled_eq_v2Layout]
    exact recoverLeavesV2M_eq_complete v2Geometry Record.excluded (u i).w (u i).roots ok hp
  obtain ⟨h1, h2, h3, h4⟩ :=
    decodeLeavesV3M_eq_v2ScaledLayout (complete v2ScaledLayout.pathsLayout (u i).roots)
  obtain ⟨hrc_fin, hrc_g, hrc_a0, hrc_a1⟩ := replayTranscriptM_live (buildLogTrieM l).val (subs i).wt
  have hI := matchesInput_scaled (u i).messages (u i).w
    (complete v2ScaledLayout.pathsLayout (u i).roots)
    (decodeLeavesV3M v2TableA v2TableB (complete v2ScaledLayout.pathsLayout (u i).roots)).val
    (replayTranscriptM (buildLogTrieM l).val (subs i).wt).val
    h1 h2 h3 h4
    (fun t => by rw [hrc_fin]; exact hm.final_eq t)
    (fun j => by rw [hrc_g]; exact hm.affine_eq j)
    (by rw [hrc_a0]; exact hm.fold0_eq)
    (by rw [hrc_a1]; exact hm.fold1_eq)
  rw [extractCampaignV3M_val_apply,
    extractFromTrieV3M_eq_dense_of v2TableA v2TableB v2Geometry_realizes
      (buildLogTrieM l).val (subs i) scan
      (scaledFill v2ScaledLayout (u i).messages (complete v2ScaledLayout.pathsLayout (u i).roots))
      (u i).w (complete v2ScaledLayout.pathsLayout (u i).roots) hleaves _ rfl _ rfl hI]
  unfold scaledRecover
  rw [hm.perm_eq, hm.air_eq]

/-! ### Headline theorem 1: grouped random oracle, scaled layout -/

/-- Grouped-RO campaign failure event for `extractCampaignV3M` on `v2ScaledLayout`. -/
def v2ScaledCampaignWin {X : Type} (k : ℕ) (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (l : Log Exchange.Bytes X) : Prop :=
  ∃ (subs : Fin k → WireSubmission) (u : Fin k → Submission v2Geometry Exchange.Bytes X),
    (∀ i, submit l (u i) ∧ WireMatchesSubmission (subs i) (u i) ∧
      RO.Paths v2Geometry Record.excluded (u i).w v2ScaledLayout.pathsLayout
        (u i).roots (u i).leaves l ∧
      Accept v2Geometry (u i).A Record.excluded
        (scaledFill v2ScaledLayout (u i).messages (u i).leaves) (u i).w) ∧
    let r := extractCampaignV3M v2TableA v2TableB l subs scan
    ¬ ((∀ i, ∃ a, r.val i = some a ∧ Valid (u i).air a) ∧
       r.cost.total ≤ 513 * l.length + 99014690126 * k)

theorem v2_costed_scaled_campaign_excluded {X : Type} (k : ℕ) (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) X)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes X)
    (restore : ScaledRestoration v2Geometry v2ScaledLayout submit sample book v2Codes)
    (l : Log Exchange.Bytes X)
    (ok : Clean (fault (Game v2Geometry Record.excluded) sample book) l) :
    ¬ v2ScaledCampaignWin k scan submit l := by
  rintro ⟨subs, u, hall, hfail⟩
  have hmatch : ∀ i, WireMatchesSubmission (subs i) (u i) := fun i => (hall i).2.1
  have hpaths : ∀ i, RO.Paths v2Geometry Record.excluded (u i).w v2ScaledLayout.pathsLayout
      (u i).roots (u i).leaves l := fun i => (hall i).2.2.1
  have hex : ∀ i, ∃ a,
      (extractCampaignV3M v2TableA v2TableB l subs scan).val i = some a ∧ Valid (u i).air a := by
    intro i
    obtain ⟨hs, _, hp, ha⟩ := hall i
    obtain ⟨a, hrec, hval⟩ :=
      scaledSame v2Geometry v2ScaledLayout scan submit sample book v2Codes restore l ok (u i) hs hp ha
    exact ⟨a, (extractCampaignV3M_eq_scaled ok subs u hmatch hpaths scan i).trans hrec, hval⟩
  exact hfail ⟨hex, extractCampaignV3M_total_bound v2TableA v2TableB l subs scan⟩

/-- **Headline theorem 1 (grouped RO, scaled layout, shared trie, `v2Geometry`).** -/
theorem v2_costed_scaled_campaign_transform {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) X)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes X)
    (restore : ScaledRestoration v2Geometry v2ScaledLayout submit sample book v2Codes)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes X) (Q : ℕ) :
    prob (event fun w => v2ScaledCampaignWin k scan submit (RO.run policy Q [] w)) ≤
      Q * ε + J Q :=
  RO.budget _ (local_error _ sample book b nonneg density (per_stage v2Geometry bch) cap)
    policy Q (v2ScaledCampaignWin k scan submit)
    (v2_costed_scaled_campaign_excluded k scan submit sample book restore)

/-! ### Headline theorem 2: byte-string random oracle, scaled layout -/

private theorem wireSubmissionOfOnline_matches3 {u : Exchange.User} {Q : ℕ}
    (z : Exchange.Trace) {l : List (Fin Q)}
    (log : Exchange.Strict.Run.Recorded z v2EquivF_comp l)
    (succ : ∀ i, (Exchange.Strict.Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp
      z log i).isSome)
    (leaves : Leaves Exchange.Bytes)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (d : Digest)
    (hd : Exchange.Strict.Sequential.parseProof z (Exchange.Strict.Run.script log) x claims stops
      (Exchange.Strict.Run.publicBytes p env) = some d)
    {glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))}
    (v : Exchange.Lift v2EquivF_comp u Q z glog) :
    let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
      z log succ leaves
    let sub := Exchange.Strict.submission v2Geometry
      (scaledClaim v2Geometry v2ScaledLayout z a) v p.toStatement
    WireMatchesSubmission
      (wireSubmissionOfOnline z log p env x claims (RootDigests.ofRoots sub.roots)) sub := by
  dsimp only
  let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  let sub := Exchange.Strict.submission v2Geometry
    (scaledClaim v2Geometry v2ScaledLayout z a) v p.toStatement
  let exec := Exchange.Strict.Run.Online.execution v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [decodeFinalM_toG]
    have hbody := Exchange.Strict.Sequential.boundBody z (Exchange.Strict.Run.script log)
      x claims stops (Exchange.Strict.Run.publicBytes p env) d hd 34 [] 2560
      (by decide) rfl (by decide)
    change Exchange.Strict.Sequential.bodies z (Exchange.Strict.Run.script log) .queries 0 =
      Exchange.Strict.Sequential.pieces x claims 34 2560 at hbody
    change Exchange.Payload.decode (Exchange.Strict.Sequential.pieces x claims 34 2560) t =
      Exchange.Payload.decode
        (Exchange.Strict.Sequential.bodies z (Exchange.Strict.Run.script log) .queries 0) t
    rw [hbody]
  · intro j
    rw [sampleAffineBatchM_toG]
    have hgrp := exec.groups .affineBatch (by decide) (by decide)
    have hfun : (fun k : Fin 58 => RO.reduce v2EquivF_comp
        ((wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.affineDigs k)) =
        (v2Packing_comp .affineBatch).symm (a.w .affineBatch) := by
      funext k
      obtain ⟨y, hy, hred⟩ := hgrp k
      have hget : (wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.affineDigs k = y := by
        change (Exchange.Strict.Run.probe v2EquivF_comp z
          (a.script .affineBatch 0).pos .affineBatch k (0 : Fin 1)).getD 0 = y
        rw [hy]; rfl
      rw [hget]
      exact hred
    exact (congrFun (congrArg (v2Packing_comp .affineBatch) hfun) j).trans
      (congrFun (Equiv.apply_symm_apply (v2Packing_comp .affineBatch) (a.w .affineBatch)) j)
  · rw [sampleG10M_toG_fold0
      (wireSubmissionOfOnline z log p env x claims (RootDigests.ofRoots sub.roots)).wt.fold0Digs]
    have hgrp := exec.groups .fold₀ (by decide) (by decide)
    have hfun : (fun k : Fin 2 => RO.reduce v2EquivF_comp
        ((wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.fold0Digs k)) =
        (v2Packing_comp .fold₀).symm (a.w .fold₀) := by
      funext k
      obtain ⟨y, hy, hred⟩ := hgrp k
      have hget : (wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.fold0Digs k = y := by
        change (Exchange.Strict.Run.probe v2EquivF_comp z
          (a.script .fold₀ 0).pos .fold₀ k (0 : Fin 1)).getD 0 = y
        rw [hy]; rfl
      rw [hget]
      exact hred
    exact (congrArg (v2Packing_comp .fold₀) hfun).trans
      (Equiv.apply_symm_apply (v2Packing_comp .fold₀) (a.w .fold₀))
  · rw [sampleG10M_toG_fold1
      (wireSubmissionOfOnline z log p env x claims (RootDigests.ofRoots sub.roots)).wt.fold1Digs]
    have hgrp := exec.groups .fold₁ (by decide) (by decide)
    have hfun : (fun k : Fin 2 => RO.reduce v2EquivF_comp
        ((wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.fold1Digs k)) =
        (v2Packing_comp .fold₁).symm (a.w .fold₁) := by
      funext k
      obtain ⟨y, hy, hred⟩ := hgrp k
      have hget : (wireSubmissionOfOnline z log p env x claims
          (RootDigests.ofRoots sub.roots)).wt.fold1Digs k = y := by
        change (Exchange.Strict.Run.probe v2EquivF_comp z
          (a.script .fold₁ 0).pos .fold₁ k (0 : Fin 1)).getD 0 = y
        rw [hy]; rfl
      rw [hget]
      exact hred
    exact (congrArg (v2Packing_comp .fold₁) hfun).trans
      (Equiv.apply_symm_apply (v2Packing_comp .fold₁) (a.w .fold₁))

/-- Byte-string-RO `k`-submission failure event on the scaled layout: `k` proofs accepted by
the online scaled acceptance predicate on the same byte trace `z` and one statement `p`, but
no grouped log lifting `z` on which `extractCampaignV3M` returns `k` valid witnesses
satisfying `SpendHolds` within `513 * Q + 99,014,690,126 * k` operations. -/
def v2CostedScaledCampaignWireFailure (u : Exchange.User) {k : ℕ}
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : Fin k → List (Fin Q))
    (log : ∀ i : Fin k, Exchange.Strict.Run.Recorded z v2EquivF_comp (l i))
    (succ : ∀ i : Fin k, ∀ t,
      (Exchange.Strict.Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp
        z (log i) t).isSome)
    (leaves : Fin k → Leaves Exchange.Bytes)
    (x claims : Fin k → Exchange.Bytes)
    (stops : Fin k → Exchange.Strict.Sequential.Stops),
    (∀ i : Fin k,
      scaledOnlineAccepted v2Geometry v2EquivF_comp v2Packing_comp v2ScaledLayout
        z (log i) (succ i) (leaves i) p (env i) (x i) (claims i) (stops i)) ∧
    ¬ ∃ (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp)))
        (v : Exchange.Lift v2EquivF_comp u Q z glog)
        (ys : Fin k → Witness M),
      let a : Fin k → Exchange.Strict.Sequential.Attempt v2Geometry Q := fun i =>
        Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
          z (log i) (succ i) (leaves i)
      let sub : Fin k → Submission v2Geometry Exchange.Bytes (Raw (RO.v2 v2EquivF_comp)) :=
        fun i => Exchange.Strict.submission v2Geometry
          (scaledClaim v2Geometry v2ScaledLayout z (a i)) v p.toStatement
      let wsubs : Fin k → WireSubmission := fun i =>
        wireSubmissionOfOnline z (log i) p (env i) (x i) (claims i)
          (RootDigests.ofRoots (sub i).roots)
      let r := extractCampaignV3M v2TableA v2TableB glog wsubs scan
      (∀ i : Fin k, r.val i = some (ys i) ∧
        Valid (Payment.relation p.toStatement v2Geometry) (ys i) ∧ SpendHolds p (ys i)) ∧
      r.cost.total ≤ 513 * Q + 99014690126 * k

/-- **Headline theorem 2 (byte-string RO, scaled layout, shared trie, `v2Geometry`).** -/
theorem v2_costed_scaled_campaign_byteOracle (u : Exchange.User) (k : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => v2CostedScaledCampaignWireFailure u p env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let pack := Exchange.Strict.Run.inRounds v2EquivF_comp v2Geometry v2Packing_comp
  let sample := grouped (RO.v2 v2EquivF_comp) (Game v2Geometry Record.excluded) pack
  let reader := scaledReadPrefix v2Geometry v2ScaledLayout sample Exchange.Payload.decode
    (scaledAux v2Geometry v2EquivF_comp v2ScaledLayout p.toStatement v2Codes pack)
  let bk := Exchange.book v2Geometry v2Codes reader
  refine ⟨le_trans (prob_mono ?_) (Exchange.reduction v2EquivF_comp u v2Geometry pack bk bch Q),
    factor_small, factor_read⟩
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨glog, ⟨v⟩, ok⟩
  obtain ⟨hval, l, log, succ, leaves, x, claims, stops, hacc_all, hmiss⟩ := hy
  let z := Exchange.byteRun u Q [] y
  let a : Fin k → Exchange.Strict.Sequential.Attempt v2Geometry Q := fun i =>
    Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
      z (log i) (succ i) (leaves i)
  let sub : Fin k → Submission v2Geometry Exchange.Bytes (Raw (RO.v2 v2EquivF_comp)) := fun i =>
    Exchange.Strict.submission v2Geometry (scaledClaim v2Geometry v2ScaledLayout z (a i))
      v p.toStatement
  let wsubs : Fin k → WireSubmission := fun i =>
    wireSubmissionOfOnline z (log i) p (env i) (x i) (claims i)
      (RootDigests.ofRoots (sub i).roots)
  have hparse : ∀ i : Fin k, ∃ d,
      Exchange.Strict.Sequential.parseProof z
        (Exchange.Strict.Run.script (log i)) (x i) (claims i) (stops i)
        (Exchange.Strict.Run.publicBytes p (env i)) = some d :=
    fun i => Option.ne_none_iff_exists'.mp (hacc_all i).1
  have hmatch : ∀ i : Fin k, WireMatchesSubmission (wsubs i) (sub i) := fun i => by
    obtain ⟨d, hd⟩ := hparse i
    exact wireSubmissionOfOnline_matches3 z (log i) (succ i) (leaves i)
      p (env i) (x i) (claims i) (stops i) d hd v
  have hread : ∀ i : Fin k,
      Exchange.Strict.Sequential.readsProof v2EquivF_comp v2Geometry
        v2ScaledLayout.pathsLayout pack z (a i) := fun i => by
    obtain ⟨d, hd⟩ := hparse i
    exact Exchange.Strict.Run.read v2EquivF_comp v2Geometry pack v2ScaledLayout.pathsLayout _ (a i)
      (Exchange.Strict.Run.orderSpec v2EquivF_comp v2Geometry v2Packing_comp)
      (Exchange.Strict.Run.Online.execution v2EquivF_comp v2Geometry v2Packing_comp
        _ (log i) (succ i) (leaves i))
      (x i) (claims i) _ (stops i) d hd
  have hsread : ∀ i : Fin k,
      scaledReadsProof v2Geometry v2EquivF_comp v2ScaledLayout pack z (a i) := fun i =>
    ⟨(read_scaledClaim_iff v2Geometry v2EquivF_comp v2ScaledLayout pack z (a i)).mpr (hread i).1,
     (hread i).2⟩
  have hpaths : ∀ i : Fin k,
      RO.Paths v2Geometry Record.excluded (sub i).w v2ScaledLayout.pathsLayout
        (sub i).roots (sub i).leaves glog := fun i => by
    obtain ⟨_, ⟨perm, c₁, c₂, vf, hnodes⟩, _, _, _⟩ := hacc_all i
    have hop := opened_scaledClaim v2Geometry v2ScaledLayout z (a i)
      (Exchange.Strict.Run.openings v2Geometry v2ScaledLayout.pathsLayout _ (a i)
        v2ScaledLayout_paths hnodes)
    exact Exchange.Strict.paths v2Geometry pack v2ScaledLayout.pathsLayout p
      (scaledClaim v2Geometry v2ScaledLayout z (a i)) v (hsread i).1 hop
  have hrest := scaledRestore v2Geometry u v2EquivF_comp v2ScaledLayout pack p v2Codes Q
  have hex : ∀ i : Fin k, ∃ w,
      (extractCampaignV3M v2TableA v2TableB glog wsubs scan).val i = some w ∧
      Valid (Payment.relation p.toStatement v2Geometry) w ∧ SpendHolds p w := fun i => by
    have hsub : scaledSubmissions v2Geometry u v2EquivF_comp v2ScaledLayout pack p Q glog (sub i) :=
      ⟨z, v, a i, hsread i, rfl⟩
    obtain ⟨w, hrec, hvalid⟩ :=
      scaledSame v2Geometry v2ScaledLayout scan _ sample bk v2Codes hrest glog ok (sub i) hsub
        (hpaths i) (hacc_all i).2.2.2.2
    have heq := extractCampaignV3M_eq_scaled ok wsubs sub hmatch hpaths scan i
    have hspend : SpendHolds p w := Payment.spend v2Geometry w p hval hvalid
    exact ⟨w, heq.trans hrec, hvalid, hspend⟩
  choose ys hys using hex
  have hlen : glog.length ≤ Q := by
    rw [← v.groupedLog]
    exact Exchange.size _ v.calls Q
  have hcost : (extractCampaignV3M v2TableA v2TableB glog wsubs scan).cost.total ≤
      513 * Q + 99014690126 * k :=
    (extractCampaignV3M_total_bound v2TableA v2TableB glog wsubs scan).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hlen) _)
  exact hmiss ⟨glog, v, ys, hys, hcost⟩

#print axioms scaledSame
#print axioms extractFromTrieV3M_cost_le
#print axioms perAcceptanceCost3_exact
#print axioms perAcceptanceCost3_lt_pow37
#print axioms extractCampaignV3M_bound
#print axioms extractCampaignV3M_total_bound
#print axioms extractFromTrieV3M_live_fields
#print axioms complete_scaled_eq_v2Layout
#print axioms paths_v2Layout_of_scaled
#print axioms extractCampaignV3M_eq_scaled
#print axioms v2_costed_scaled_campaign_excluded
#print axioms v2_costed_scaled_campaign_transform
#print axioms v2_costed_scaled_campaign_byteOracle

end V2.Cost3
