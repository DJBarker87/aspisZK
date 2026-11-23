import AspisRRSalt8Shape3

/-! RR-SALT round 8, item 2 (part 1): `saved_exact` and the fresh-salt inventory, stated once for
every `CampaignShape2` (and so for every `CampaignShape3`).

* `canonS_call_hist`: every call block of `canonS smp cd H k C h` carries the sampler segment and
  the history of one call index `k'` in `[k, k + n)`, and the code's call (round 7's
  `canonG_call_hist`, for any sampler family and code).
* `shape2_saved_exact`: every honest save of every visit of the experiment `S.gen t C D` of a
  `CampaignShape2` is a leaf of a call `m < n`, at a position below `262144`, in tree `C1`, with the
  instance of call `m`, whose salt is the oracle answer at the derivation address of position `p`
  of the attempt `stop` at which the sampler stopped, and that address with its answer is in the
  log. It uses only the fields `cd_pub`, `cd_nopub`, `callRec_events`, `salt_stop`, `smp_mem` of the
  shape; a call that does not publish contributes no save (`cd_nopub`).
* `shape2_inventory`: `ShapeInventory S.toCampaignShape` for every `CampaignShape2` (round 7's
  `shapeR2_inventory` for any shape, and `genN_inventory`'s statement for `shapeN2`), with the flat
  address map `(m, stop * 262144 + p) |-> derive t m (stop * 262144 + p)`.
* `shape3_published_tree`: the log of the tree that the published code builds after the sampler
  segment of call `m` (`Round163Core.indexedLog` at the shape's salt rule) is the tree log
  `treeLog t H m (stop t H m) 0` of family 0 at the stopping attempt, when the family-0 payload is
  the model's zero payload.

Nothing here bounds a probability; nothing constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt8
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7
attribute [local instance] Classical.propDecidable

theorem canonS_call_hist (smp : SampFam) (cd : CodeS) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k →
      ∀ (S CL : List (Bytes × State)) (v : Invocation SRun),
        Blk.call S CL v ∈ canonS smp cd H k C h →
        ∃ (k' : Nat) (h0 : History), k ≤ k' ∧ k' < k + n ∧ h0.replies.length = k' ∧
          S = (eval H (smp k' 0)).1 ∧ v.history = hxS smp H k' h0 ∧
          v.call = (eval H (cd 0 Round155.fixedPublic v.history)).2 := by
  intro n C
  induction C with
  | submit Q =>
    intro k h hk S CL v mem
    simp only [canonS, List.mem_singleton] at mem
    exact Blk.noConfusion mem
  | ask a f ih =>
    intro k h hk S CL v mem
    simp only [canonS, List.mem_cons] at mem
    rcases mem with e | mem
    · cases e
    · obtain ⟨k', h0, a1, a2, a3, a4, a5, a6⟩ :=
        ih (H a) k ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk S CL v mem
      exact ⟨k', h0, a1, by omega, a3, a4, a5, a6⟩
  | call f ih =>
    intro k h hk S CL v mem
    rw [canonS_call_eq] at mem
    simp only [List.mem_cons] at mem
    rcases mem with e | mem
    · obtain ⟨pub, hx, c, aft⟩ := v
      injection e with e1 e2 e3
      injection e3 with f1 f2 f3 f4
      refine ⟨k, h, le_refl _, ?_, hk, ?_, ?_, ?_⟩
      · omega
      · exact e1
      · exact f2
      · dsimp only
        rw [f3, f2]
        rfl
    · have hn := hnS_replies smp cd H k h hk
      obtain ⟨k', h0, a1, a2, a3, a4, a5, a6⟩ :=
        ih (cS smp cd H k h).2.reply (k + 1) (hnS smp cd H k h) hn S CL v mem
      exact ⟨k', h0, by omega, by omega, a3, a4, a5, a6⟩

theorem shape2_saved_exact {n : Nat} (S : CampaignShape2 n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (tr : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (S.gen t C D)).2.2.2 tr l) :
    ∃ (m : Nat) (hp : l.position < 262144), m < n ∧ tr = Tree.C1 ∧
      l.instanceId = (baseN m).instanceId ∧
      l.salt = H (S.derive t m (S.stop t H m * 262144 + l.position)) ∧
      (S.derive t m (S.stop t H m * 262144 + l.position),
        H (S.derive t m (S.stop t H m * 262144 + l.position))) ∈ (run H (S.gen t C D)).1 := by
  obtain ⟨lg, og, vis, cnt, g⟩ := shape_blocks S.toCampaignShape t C D H
  obtain ⟨v, mem, sv⟩ := saved
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, Sg, CL, eq⟩ := mem_vis_split _ v0 mem0
  have mc : Blk.call Sg CL v0 ∈
      canonS (S.smp t) (S.cd t) H 0 C Round168.Fixed.initial := by
    rw [eq]; simp
  obtain ⟨m, h0, _, hlt, hr0, hS, hh, hc⟩ :=
    canonS_call_hist (S.smp t) (S.cd t) H C 0 Round168.Fixed.initial rfl Sg CL v0 mc
  have hrep : v0.history.replies.length = m := by
    rw [hh]; exact hxS_replies _ H m h0 hr0
  have sv0 : Round49.Saved v0.call.privateRun tr l := sv
  by_cases he : S.pub t v0.history
  · have hc' : v0.call = S.callRec t H v0.history m := by
      rw [hc, S.cd_pub t H _ he, hrep]
    rw [hc'] at sv0
    have sv' : Round49.Saved (Round163Core.jointRun (S.salts t v0.history) (baseN m) 18 H
        Round155.fixedPublic) tr l := by
      obtain ⟨a, b, c, d, e⟩ := sv0
      refine ⟨a, b, c, d, ?_⟩
      rw [← S.callRec_events t H v0.history m]
      exact e
    obtain ⟨ht, hinst, hsalt, hpos⟩ :=
      Round163Core.joint_saved_meta (S.salts t v0.history) (baseN m) H 18
        Round155.fixedPublic tr l sv'
    have lpos : l.position < 262144 := by norm_num at hpos; exact hpos
    refine ⟨m, lpos, by omega, ht, hinst, ?_, ?_⟩
    · rw [hsalt, hh]
      exact S.salt_stop t H m h0 l.position lpos
    · rw [lg, eq]
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨Blk.call Sg CL v0, by simp, ?_⟩
      simp only [Blk.log, List.mem_append]
      left
      rw [hS]
      exact S.smp_mem t H m l.position lpos
  · exfalso
    rw [S.cd_nopub t H _ he] at hc
    rw [hc] at sv0
    obtain ⟨_, _, _, _, mem'⟩ := sv0
    simp [Round47.replay] at mem'

/-- The fresh-salt inventory of the experiment of any `CampaignShape2`. -/
theorem shape2_inventory {n : Nat} (S : CampaignShape2 n) : ShapeInventory S.toCampaignShape := by
  intro t g C D
  refine ⟨shape_address_inj S.toCampaignShape t g, ?_⟩
  intro K tr l saved
  obtain ⟨m, hp, lt, htr, hinst, hsalt, hmem⟩ := shape2_saved_exact S t C D K tr l saved
  have hst := S.stop_lt t K m
  have hlt : S.stop t K m * 262144 + l.position < S.nAddr := idx_lt_nAddr S _ _ hst hp
  let i : Fin (n * S.toCampaignShape.nAddr) :=
    finProdFinEquiv (⟨m, lt⟩, ⟨S.stop t K m * 262144 + l.position, hlt⟩)
  have hsy : finProdFinEquiv.symm i = (⟨m, lt⟩, ⟨S.stop t K m * 262144 + l.position, hlt⟩) :=
    Equiv.symm_apply_apply _ _
  have hadd : S.toCampaignShape.flatAddr t i =
      S.derive t m (S.stop t K m * 262144 + l.position) := by
    unfold CampaignShape.flatAddr
    rw [hsy]
  refine ⟨i, ?_, ?_, ?_⟩
  · unfold CampaignShape.flatCoord
    rw [hsy]
    show Round67.coordinate tr l = S.coord m (S.stop t K m * 262144 + l.position)
    rw [S.coord_eq m _ hlt, (S.layout _ hlt).1]
    have h3 : (S.stop t K m * 262144 + l.position) % 262144 = l.position := by omega
    simp only [Round67.coordinate, h3, htr, hinst]
  · rw [hadd]; exact hsalt
  · rw [hadd]; exact hmem

theorem shapeN2_inventory (n : Nat) : ShapeInventory (shapeN2 n).toCampaignShape :=
  shape2_inventory _

theorem shapeR2'_inventory (P : PubData) (acc : AccFn) (n : Nat) :
    ShapeInventory (shapeR2' P acc n).toCampaignShape :=
  shape2_inventory _

/-! ### The published tree is the family-0 tree at the stopping attempt -/

theorem shape3_published_tree {n : Nat} (S : CampaignShape3 n) (t : S.Tape) (H : Bytes → State)
    (m : Nat)
    (hz : ∀ u, S.pay t H m 0 u = List.replicate 480 0) (h : History) :
    Round163Core.indexedLog (S.salts t (hxS (S.smp t) H m h)) (baseN m) H 18 0 =
      S.treeLog t H m (S.stop t H m) 0 := by
  rw [(famLog_zero_eq _ _ _ _ _).1]
  unfold CampaignShape3.treeLog
  have hp : S.pay t H m 0 = fun _ => List.replicate 480 0 := funext hz
  rw [hp]
  apply (famLog_congr _ _ _ _ _ 18 0 _).1
  intro u _ hu
  have hu' : u < 262144 := by norm_num at hu; omega
  rw [S.salt_stop t H m h u hu']
  unfold CampaignShape3.salt
  rw [if_pos hu', S.deriveF_zero t m _ u (S.stop_lt t H m) hu']

#print axioms canonS_call_hist
#print axioms shape2_saved_exact
#print axioms shape2_inventory
#print axioms shapeN2_inventory
#print axioms shapeR2'_inventory
#print axioms shape3_published_tree
end AspisRR.RoundSalt8
end
