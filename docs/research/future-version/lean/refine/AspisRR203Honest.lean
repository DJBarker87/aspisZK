import AspisRR203Budget

/-! Round 203, item 1 (honest-run classification): the premise `honest` of round 196's
`RR_end_collision_partition_N_average`, discharged for the `N`-call experiment for every
campaign, tape, oracle and decoder.

`Round95.HonestRunsClassified code calls` is `Round89.HonestRunsClassified code`
(round 191's `callN_classified`, for every tape) together with `InstancePerCall calls` (distinct
visits carry distinct attempt components). The second clause is proved from the canonical
blocks: the visit at index `i` has `i` earlier replies (`call_index`) and every instance id
carried by its private run has attempt `i` (`joint_ids`, `baseN i` has instance `(i, 0)`).
Nothing constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round203
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

theorem call_index (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k →
      ∀ (i : Nat) (v : Invocation SRun), (bs.flatMap Blk.vis)[i]? = some v →
        v.history.replies.length = k + i ∧
        ∀ id : CommitmentId, Round95.Carries v.call.privateRun id → id.attempt = k + i := by
  intro bs
  induction bs with
  | nil => intro k _ i v h; simp at h
  | cons b bs ih =>
    intro k g i v h
    cases b with
    | adv L =>
      simp only [List.flatMap_cons, Blk.vis, List.nil_append] at h
      exact ih k g i v h
    | call S CL v0 =>
      obtain ⟨_, _, hrep, hcall, _, _, g'⟩ := g
      simp only [List.flatMap_cons, Blk.vis, List.singleton_append] at h
      cases i with
      | zero =>
        have e : v0 = v := Option.some.inj (by simpa using h)
        subst e
        refine ⟨by simpa using hrep, ?_⟩
        intro id carried
        rw [hcall] at carried
        have := Round163Core.joint_ids (saltsN tape v0.history) (baseN k) H 18 Round155.fixedPublic id
          carried
        rw [this]
        simp [baseN]
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have := ih (k+1) g' i v h
        constructor
        · rw [this.1]; omega
        · intro id c
          rw [this.2 id c]; omega

theorem honest_runsN {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified (callCodeN tape) (run H (genN tape C D)).2.2.2 := by
  refine ⟨callN_classified tape, ?_⟩
  obtain ⟨bs, V, _, _, vis, _, g⟩ := genN_blocks tape C D H
  rw [vis]
  intro i j v w id other hv hw ca cb ne
  rw [List.getElem?_map] at hv hw
  obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.mp hw
  have a := (call_index tape H bs 0 g i v0 hv0).2 id ca
  have b := (call_index tape H bs 0 g j w0 hw0).2 other cb
  simp only [Nat.zero_add] at a b
  rw [a, b]
  exact ne

#print axioms call_index
#print axioms honest_runsN
end AspisRR.Round203
end
