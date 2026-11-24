import AspisRRSalt66Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt67
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- An extensional one-call replay transports through arbitrary adaptive submissions. -/
theorem game_replay {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (a b : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (K : Bytes → State)
    (same : ∀ s x h, eval K (a s x h) = eval K (b s x h))
    (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    eval K (witnessFreeGame sample a nc pc adv j xs hs q h) =
      eval K (witnessFreeGame sample b nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash addr next ih => simp only [witnessFreeGame, eval, ih]
  | prove x w next ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [witnessFreeGame, Prove, if_pos rel, eval_bind, track_eval, same, ih]
    · simp only [witnessFreeGame, Prove, if_neg rel, eval_bind, track_eval, eval,
        List.nil_append, ih]
  | prove_h i next ih =>
    simp only [witnessFreeGame, eval_bind, track_eval, same, ih]

#print axioms game_replay
end AspisRR.RoundSalt67
end
