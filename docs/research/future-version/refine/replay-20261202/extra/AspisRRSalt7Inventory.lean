import AspisRRSalt6ShapeR2
import AspisRRSalt4Consumers
import AspisRRSalt6Blocks

/-! RR-SALT round 7, item 1: `ShapeInventory (shapeR2 P acc n)`, the fresh-salt inventory of the
real run `genR2`.

For every good tape (a seed vector in which two attempts carrying the same seed are the same
attempt of the same call), every campaign and every decoder, `Round160.FreshSaltInventory` holds
for the experiment of `shapeR2`, with the flat address map `(call m, attempt k, position p) |->
addrR P m (tapeOf t m) k 0 p` of the eight attempts and the coordinate `(instanceId of call m, C1,
p)`.

* `canonG_call_hist`: every call block of the canonical blocks of any published-code family has
  the sampler segment `stepPR k'` and the history `hxR k' h0` of a call index `k'` with
  `k <= k' < k + n`, and carries the code's call record (a statement about the blocks, not about
  the salts).
* `saved_exactR2`: every honest save of every visit of `genR2` is a leaf of call `m < n`, at a
  position below `262144`, in tree `C1`, with the instance of call `m`, whose salt is the oracle
  answer at the family-0 address of the attempt `stopIdx` (the attempt at which the sampler
  stopped, at most 7) and position `p`, and that address with its answer is in the log. An
  exhausted call publishes no leaf: its call record is the empty run (`callR2_eval_nopub`), so
  it contributes no save; a rejected attempt saves nothing (the published code reads only the
  accepted attempt's salts, `saltsR_stop`).
* `shapeR2_inventory : ShapeInventory (shapeR2 P acc n)`.

Nothing here bounds a probability. Nothing constrains what the adversary submits or queries. The
attempts' addresses of the rejected attempts are in the address map (the inventory is an
existence statement; the accepted attempt is chosen by the experiment). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt7
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable

/-- Every call block of the canonical blocks carries the data of one call index `k'` in the
range of the campaign. -/
theorem canonG_call_hist (cc : CodeFam) (P : PubData) (acc : AccFn) (tape : RTape)
    (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k →
      ∀ (S CL : List (Bytes × State)) (v : Invocation SRun),
        Blk.call S CL v ∈ canonG cc P acc tape H k C h →
        ∃ (k' : Nat) (h0 : History), k ≤ k' ∧ k' < k + n ∧ h0.replies.length = k' ∧
          S = (stepPR P acc tape H k').1 ∧ v.history = hxR P acc tape H k' h0 ∧
          v.call = (stepCG cc tape H v.history).2 := by
  intro n C
  induction C with
  | submit Q =>
    intro k h hk S CL v mem
    simp only [canonG, List.mem_singleton] at mem
    exact Blk.noConfusion mem
  | ask a f ih =>
    intro k h hk S CL v mem
    simp only [canonG, List.mem_cons] at mem
    rcases mem with e | mem
    · cases e
    · obtain ⟨k', h0, a1, a2, a3, a4, a5, a6⟩ :=
        ih (H a) k ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk S CL v mem
      exact ⟨k', h0, a1, by omega, a3, a4, a5, a6⟩
  | call f ih =>
    intro k h hk S CL v mem
    rw [canonG_call_eq] at mem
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
        exact congrArg Prod.snd (cG_eq cc P acc tape H k h)
    · have hn := hnG_replies cc P acc tape H k h hk
      obtain ⟨k', h0, a1, a2, a3, a4, a5, a6⟩ :=
        ih (cG cc P acc tape H k h).2.reply (k + 1) (hnG cc P acc tape H k h) hn S CL v mem
      exact ⟨k', h0, by omega, by omega, a3, a4, a5, a6⟩

/-- Every honest save of a visit of the real run is a leaf of call `m < n` whose salt is the
oracle answer at the family-0 address of the attempt at which the sampler stopped, and that
address is in the log. -/
theorem saved_exactR2 (P : PubData) (acc : AccFn) (tape : RTape) {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (genR2 P acc tape C D)).2.2.2 t l) :
    ∃ (m : Nat) (hp : l.position < 262144), m < n ∧ t = Tree.C1 ∧
      l.instanceId = (baseN m).instanceId ∧
      stopIdx P acc m (tape m) H ≤ 7 ∧
      l.salt = H (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 ⟨l.position, hp⟩) ∧
      (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 ⟨l.position, hp⟩,
        H (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 ⟨l.position, hp⟩)) ∈
        (run H (genR2 P acc tape C D)).1 := by
  obtain ⟨V, lg, og, vis, cnt, g⟩ := genR2_blocks P acc tape C D H
  obtain ⟨v, mem, sv⟩ := saved
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, S, CL, eq⟩ := mem_vis_split _ v0 mem0
  have mc : Blk.call S CL v0 ∈
      canonG (callCodeR2 P acc) P acc tape H 0 C Round168.Fixed.initial := by
    rw [eq]; simp
  obtain ⟨m, h0, _, hlt, hr0, hS, hh, hc⟩ :=
    canonG_call_hist (callCodeR2 P acc) P acc tape H C 0 Round168.Fixed.initial rfl S CL v0 mc
  have hrep : v0.history.replies.length = m := by
    rw [hh]; exact hxG_replies P acc tape H m h0 hr0
  have sv0 : Round49.Saved v0.call.privateRun t l := sv
  by_cases he : exhaustedR P acc tape v0.history
  · exfalso
    unfold stepCG at hc
    rw [callR2_eval_nopub P acc tape H 0 _ v0.history he] at hc
    rw [hc] at sv0
    obtain ⟨_, _, _, _, mem'⟩ := sv0
    simp [Round47.replay] at mem'
  · unfold stepCG at hc
    rw [callCodeR2_pub P acc tape 0 _ _ he, callR_eval, hrep] at hc
    have sv' : Round49.Saved (Round163Core.jointRun (saltsR P acc tape v0.history) (baseN m) 18 H
        Round155.fixedPublic) t l := by
      rw [hc] at sv0
      exact sv0
    obtain ⟨ht, hinst, hsalt, hpos⟩ :=
      Round163Core.joint_saved_meta (saltsR P acc tape v0.history) (baseN m) H 18
        Round155.fixedPublic t l sv'
    have lpos : l.position < 262144 := by norm_num at hpos; exact hpos
    have hstop : stopIdx P acc m (tape m) H ≤ 7 := by
      have := idxFrom_le (fun k => acc m k ((attemptInputs P m (tape m) k).map H)) 7 0
      unfold stopIdx
      omega
    refine ⟨m, lpos, by omega, ht, hinst, hstop, ?_, ?_⟩
    · rw [hsalt, hh]
      exact saltsR_stop P acc tape H m h0 ⟨l.position, lpos⟩
    · rw [lg, eq]
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨Blk.call S CL v0, by simp, ?_⟩
      simp only [Blk.log, List.mem_append]
      left
      rw [hS]
      unfold stepPR
      rw [sampleR_eval]
      simp only [List.mem_append]
      left
      exact loopLog_cover P acc m (tape m) H 7 0 (stopIdx P acc m (tape m) H) (Nat.zero_le _)
        le_rfl _ (mem_attemptInputs P m (tape m) _ 0 ⟨l.position, lpos⟩)

/-- The fresh-salt inventory of the real run: for every good tape, campaign and decoder. -/
theorem shapeR2_inventory (P : PubData) (acc : AccFn) (n : Nat) :
    ShapeInventory (shapeR2 P acc n) := by
  intro t g C D
  have e0 : (shapeR2 P acc n).gen t C D = genR2 P acc (tapeOf t) C D := shapeR2_gen P acc t C D
  rw [e0]
  refine ⟨shape_address_inj (shapeR2 P acc n) t g, ?_⟩
  intro K tr l saved
  obtain ⟨m, hp, lt, htr, hinst, hstop, hsalt, hmem⟩ :=
    saved_exactR2 P acc (tapeOf t) C D K tr l saved
  generalize hk : stopIdx P acc m (tapeOf t m) K = k at hstop hsalt hmem
  have hlt : k * 262144 + l.position < (shapeR2 P acc n).nAddr := by
    show _ < 8 * 262144
    omega
  let i : Fin (n * (shapeR2 P acc n).nAddr) :=
    finProdFinEquiv (⟨m, lt⟩, ⟨k * 262144 + l.position, hlt⟩)
  have h1 : (k * 262144 + l.position) / 262144 = k := by omega
  have h2 : finPos (k * 262144 + l.position) = ⟨l.position, hp⟩ :=
    Fin.ext (by simp only [finPos]; omega)
  have h3 : (k * 262144 + l.position) % 262144 = l.position := by omega
  have hsy : finProdFinEquiv.symm i = (⟨m, lt⟩, ⟨k * 262144 + l.position, hlt⟩) :=
    Equiv.symm_apply_apply _ _
  have hadd : (shapeR2 P acc n).flatAddr t i = addrR P m (tapeOf t m) k 0 ⟨l.position, hp⟩ := by
    unfold CampaignShape.flatAddr
    rw [hsy]
    show addrR P m (tapeOf t m) ((k * 262144 + l.position) / 262144) 0
      (finPos (k * 262144 + l.position)) = _
    rw [h1, h2]
  refine ⟨i, ?_, ?_, ?_⟩
  · unfold CampaignShape.flatCoord
    rw [hsy]
    show Round67.coordinate tr l =
      ((baseN m).instanceId, Tree.C1, (k * 262144 + l.position) % 262144)
    simp only [Round67.coordinate, h3, htr, hinst]
  · rw [hadd]; exact hsalt
  · rw [hadd]; exact hmem

#print axioms canonG_call_hist
#print axioms saved_exactR2
#print axioms shapeR2_inventory
end AspisRR.RoundSalt7
end
