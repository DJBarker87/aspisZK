import AspisRR196_193Blocks

/-! Round 193, item 1 (continued): from the block decomposition of the game to
the `N`-call experiment `genN` and the visited-call classification: every
saved leaf of every visit is a leaf of call `m < n` computed from that call's own
history; every sampler or simulator log entry lies inside the block of one call;
the `m`-th call block follows exactly `m` earlier call blocks. No probability is
bounded. -/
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

/-- The terminal verifier's log. -/
def verLog (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (o : Outcome) :
    List (Bytes × State) :=
  (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)).1

theorem run_experiment_full (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (P : Trace SRun Outcome) :
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 P)).1 =
      (run H P).1 ++ verLog D H (run H P).2.1 ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 P)).2.2.1 =
      (run H P).2.2.1 ++ List.replicate (verLog D H (run H P).2.1).length
        VisitTrace.Origin.verifier ∧
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 P)).2.2.2 =
      (run H P).2.2.2.map (Round97.extendCall (verLog D H (run H P).2.1)) := by
  simp only [VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run, verLog,
    List.append_nil, List.map_nil, and_self]

/-- The block form of the `N`-call experiment. -/
theorem genN_blocks {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (bs : List Blk) (V : List (Bytes × State)),
      (run H (genN tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genN tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (run H (genN tape C D)).2.2.2 = (bs.flatMap Blk.vis).map (Round97.extendCall V) ∧
      (bs.filter Blk.isCall).length = n ∧ Good tape H bs 0 := by
  obtain ⟨bs, l, o, v, cnt, g⟩ := game_blocks tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  obtain ⟨e1, e2, e3⟩ := run_experiment_full D H
    (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  refine ⟨bs, verLog D H (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1, ?_, ?_, ?_, cnt, g⟩
  · unfold genN; rw [e1, l]
  · unfold genN; rw [e2, o]
  · unfold genN; rw [e3, v]

/-- The `m`-th call block (`m < n`) follows exactly `m` earlier call blocks and
carries the data of call `k + m`. -/
theorem call_block (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List Blk) (k m : Nat), Good tape H bs k → m < (bs.filter Blk.isCall).length →
      ∃ (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun),
        bs = pre ++ Blk.call S CL v :: post ∧ (pre.filter Blk.isCall).length = m ∧
        S = (eval H (sampleN tape (k+m) 0)).1 ∧
        v.publicInput = Round155.fixedPublic ∧ v.history.replies.length = k + m ∧
        v.call = callRecN tape H v.history (k+m) ∧
        CL = Round163Core.jointLog (saltsN tape v.history) (baseN (k+m)) 18 H Round155.fixedPublic ∧
        v.after = post.flatMap Blk.log := by
  intro bs
  induction bs with
  | nil => intro k m _ lt; simp at lt
  | cons b bs ih =>
    intro k m g lt
    cases b with
    | adv L =>
      simp only [Good] at g
      simp only [List.filter_cons, Blk.isCall] at lt
      simp only [Bool.false_eq_true, ite_false] at lt
      obtain ⟨pre, post, S, CL, v, eq, cnt, rest⟩ := ih k m g lt
      refine ⟨Blk.adv L :: pre, post, S, CL, v, by rw [eq]; rfl, ?_, rest⟩
      simpa [List.filter_cons, Blk.isCall] using cnt
    | call S CL v =>
      obtain ⟨hS, hx, hr, hc, hCL, hafter, g'⟩ := g
      cases m with
      | zero =>
        refine ⟨[], bs, S, CL, v, rfl, rfl, ?_, hx, ?_, ?_, ?_, hafter⟩
        · simpa using hS
        · simpa using hr
        · simpa using hc
        · simpa using hCL
      | succ m =>
        simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons] at lt
        obtain ⟨pre, post, S', CL', v', eq, cnt, hS', hx', hr', hc', hCL', hafter'⟩ :=
          ih (k+1) m g' (by omega)
        have idx : k + 1 + m = k + (m + 1) := by omega
        refine ⟨Blk.call S CL v :: pre, post, S', CL', v', by rw [eq]; rfl, ?_, ?_, hx', ?_, ?_, ?_, hafter'⟩
        · simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
        · rw [hS', idx]
        · rw [hr', idx]
        · rw [hc', idx]
        · rw [hCL', idx]

#print axioms run_experiment_full
#print axioms genN_blocks
#print axioms call_block
end AspisRR.Round196
end
