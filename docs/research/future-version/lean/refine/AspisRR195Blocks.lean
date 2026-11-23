import AspisRR192Shape
import AspisRR195Congr

/-! Round 195, item 2 (structural part, first half): canonical block form of the
`N`-call experiment and the call block of a saved leaf. For every campaign, tape,
oracle and decoder: the run of `genN` is the canonical block list `canonBlocks`
followed by the verifier tail; every history at an honest call holds the oracle's
answer at every derivation address of that call; every saved leaf of a visit is
the leaf of the block of one call `m`, computed from that block's history, whose
salts are the oracle's answers at the derivation addresses of call `m`. No
probability is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

/-- The canonical blocks of the whole experiment. -/
abbrev cb {n : Nat} (tape : Nat → State) (K : Bytes → State) (C : CampN n) : List Blk :=
  canonBlocks tape K 0 C Round168.Fixed.initial

theorem foldl_put_val (K : Bytes → State) : ∀ (L : List (Bytes × State)) (t : Table Bytes State),
    (∀ e ∈ L, e.2 = K e.1) → ∀ x, (L.foldl (fun tab av => put tab av.1 av.2) t) x =
      if x ∈ L.map Prod.fst then some (K x) else t x := by
  intro L
  induction L with
  | nil => intro t _ x; simp
  | cons e L ih =>
    intro t hc x
    simp only [List.foldl_cons]
    rw [ih (put t e.1 e.2) (fun e' he' => hc e' (List.mem_cons_of_mem _ he')) x]
    by_cases hx : x ∈ L.map Prod.fst
    · simp [hx]
    · by_cases hx2 : x = e.1
      · subst hx2
        have := hc e (List.mem_cons_self ..)
        simp [hx, put, this]
      · simp [hx, hx2, put]

theorem canon_table (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History) (S CL : List (Bytes × State))
      (v : Invocation SRun), Blk.call S CL v ∈ canonBlocks tape K k C h →
      ∀ x ∈ S.map Prod.fst, v.history.table x = some (K x) := by
  intro n C
  induction C with
  | submit P =>
    intro k h S CL v mem
    simp only [canonBlocks, List.mem_singleton] at mem
    exact Blk.noConfusion mem
  | ask a f ih =>
    intro k h S CL v mem
    simp only [canonBlocks, List.mem_cons] at mem
    rcases mem with e | mem
    · cases e
    · exact ih (K a) k _ S CL v mem
  | call f ih =>
    intro k h S CL v mem
    simp only [canonBlocks, List.mem_cons] at mem
    rcases mem with e | mem
    · injection e with e1 e2 e3
      intro x hx
      rw [e1] at hx
      rw [e3]
      show (stepHx (stepP tape K k) h).table x = some (K x)
      simp only [stepHx]
      rw [foldl_put_val K (stepP tape K k).1 h.table
        (fun e he => Round102.eval_entry K (sampleN tape k 0) e he) x, if_pos hx]
    · exact ih _ _ _ S CL v mem

theorem genN_canon {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ∃ V : List (Bytes × State),
      (run K (genN tape C D)).1 = (cb tape K C).flatMap Blk.log ++ V ∧
      (run K (genN tape C D)).2.2.1 =
        (cb tape K C).flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (run K (genN tape C D)).2.2.2 =
        ((cb tape K C).flatMap Blk.vis).map (Round97.extendCall V) ∧
      ((cb tape K C).filter Blk.isCall).length = n ∧ Good tape K (cb tape K C) 0 := by
  obtain ⟨l, o, v, cnt, g⟩ := canon_facts tape K C 0 0 [] [] 0 Round168.Fixed.initial rfl
  obtain ⟨e1, e2, e3⟩ := run_experiment_full D K
    (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  refine ⟨verLog D K (run K (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1, ?_, ?_, ?_, cnt, g⟩
  · unfold genN; rw [e1]; unfold GR at l; rw [l]
  · unfold genN; rw [e2]; unfold GR at o; rw [o]
  · unfold genN; rw [e3]; unfold GR at v; rw [v]

#print axioms foldl_put_val
#print axioms canon_table
#print axioms genN_canon
end AspisRR.Round195
end
