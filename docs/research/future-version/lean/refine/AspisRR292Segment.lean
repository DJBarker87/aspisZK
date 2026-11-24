import AspisRR285Replay
import AspisRR228View

/-! Ordered replay through the ask and honest-call constructors. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round292
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round226 AspisRR.Round228

/-- Replaying the ask occurrence leaves the continuation's complete run. -/
theorem ask_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (a : Bytes) (f : State → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let rest := gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc
    eval H (Round285.replay [(a,H a)]
      (erase (gameNK sample code nc pc D (.ask a f) j xs hs q h acc))) =
      ((run H rest).1, (run H rest).2.1) := by
  intro rest
  have e := gameNK_ask_data sample code nc pc D a f j xs hs q h acc H
  have p := run_projection H (gameNK sample code nc pc D (.ask a f) j xs hs q h acc)
  have hp : [(a,H a)] ++ (run H rest).1 =
      (eval H (erase (gameNK sample code nc pc D (.ask a f) j xs hs q h acc))).1 := by
    rw [← p, e]; rfl
  have r := Round285.replay_prefix H (erase (gameNK sample code nc pc D (.ask a f) j xs hs q h acc))
    [(a,H a)] (run H rest).1 hp
  rw [← p, e] at r
  exact r

/-- Replaying the sampler and call reads leaves the honest-call continuation. -/
theorem call_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2::xs) (P.2::hs) q h' acc
    eval H (Round285.replay (P.1 ++ c.1)
      (erase (gameNK sample code nc pc D (.call f) j xs hs q h acc))) =
      ((run H rest).1, (run H rest).2.1) := by
  intro P hx c h' rest
  have e := gameNK_call_data sample code nc pc D f j xs hs q h acc H
  have p := run_projection H (gameNK sample code nc pc D (.call f) j xs hs q h acc)
  have hp : (P.1 ++ c.1) ++ (run H rest).1 =
      (eval H (erase (gameNK sample code nc pc D (.call f) j xs hs q h acc))).1 := by
    rw [← p]
    exact (List.append_assoc _ _ _).trans (congrArg Prod.fst e).symm
  have r := Round285.replay_prefix H (erase (gameNK sample code nc pc D (.call f) j xs hs q h acc))
    (P.1 ++ c.1) (run H rest).1 hp
  rw [← p, e] at r
  exact r

#print axioms ask_replay
#print axioms call_replay
end AspisRR.Round292
end
