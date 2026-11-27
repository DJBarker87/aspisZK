import AspisRR209Chain

/-! Round 209, item 1 (fourth part): `lazyH_root`.

The lazy chain with the freshness indicator, in round 201's form (programs `midY`, `addrY`,
update `updY`, final stage `finY`), equals the lazy chain whose run state keeps only the root
of every finished call (`midRY`, `addrY`, `updRY`, `finR`), from every state whose tree view is
an evaluation of the honest tree (`Gen`), for every installed table, value `bad`, number of
stages, current cache, log and final score. By induction on the stage count, each stage by
`mid_norm`, the update by `norm_upd` and `gen_upd`, the final stage by `run_norm`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round209
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
attribute [local instance] Classical.propDecidable

theorem lazyH_root (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (F : View Bytes State (Outcome × Bool) → ℚ) (installed : Table Bytes State) (bad : ℚ) :
    ∀ (k : Nat) (z : St) (lg : List (Bytes × State)) (cur : Table Bytes State), Gen tape z →
      lazyH TT installed bad (midY tape) (addrY tape) updY k (z, lg) cur (finY tape D F) =
      lazyH TT installed bad (midRY tape) (addrY tape) updRY k (normS z, lg) cur (finR tape D F) := by
  intro k
  induction k with
  | zero =>
    intro z lg cur g
    show finY tape D F (z, lg) cur = finR tape D F (normS z, lg) cur
    unfold finY finR
    refine Round179.cached_eval_transport _ _ cur _ _ (fun H => ?_)
    show _ = _
    simp only [run_norm tape D z g]
  | succ k ih =>
    intro z lg cur g
    simp only [lazyH]
    refine Round179.cached_eval_transport _ _ cur _ _ (fun H => ?_)
    have hK := mid_norm tape z g (complete cur H)
    have hna : NotAfter (eval (complete cur H) (midS tape z)).2 := mid_not_after tape z (complete cur H)
    simp only [midY, midRY, addrY]
    simp only [hK]
    obtain ⟨m, hm⟩ : ∃ m, eval (complete cur H) (midS tape z) = m := ⟨_, rfl⟩
    simp only [hm] at hna ⊢
    refine Round102.lazyMean_eval_congr _ _ _ _ (fun H' => ?_)
    have hg := gen_upd tape m.2 hna (complete (Round167.cacheWrites m.1 cur) H')
    have hn := norm_upd m.2 hna
      (eval (complete (Round167.cacheWrites m.1 cur) H') (Round176.HashTree.program (addrS tape m.2) TT))
    obtain ⟨l, hl⟩ : ∃ l, eval (complete (Round167.cacheWrites m.1 cur) H')
      (Round176.HashTree.program (addrS tape m.2) TT) = l := ⟨_, rfl⟩
    simp only [hl] at hg hn ⊢
    by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
    · simp only [if_pos fr]
      have := ih (updS m.2 l) (lg ++ m.1 ++ l.1)
        (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) hg
      rw [hn] at this
      exact this
    · simp only [if_neg fr]

#print axioms lazyH_root
end AspisRR.Round209
end
