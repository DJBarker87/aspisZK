import AspisRR314Replay
import AspisRR203Discharge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- Adversary-origin reads, including submission programs, during an interleaved run. -/
def askReads {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    {n k : Nat} → CampNK n k → Nat → History → Nat
  | _, _, .stop, _, _ => 0
  | _, _, .ask a f, j, h => 1 + askReads sample code nc pc D H (f (H a)) j
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩
  | _, _, .call f, j, h =>
      let xh := (eval H (track (sample j (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      askReads sample code nc pc D H (f rh.1.reply) (j+1)
        ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩
  | _, _, .submit P f, j, h =>
      let ih := (eval H (track P h)).2
      let vh := (eval H (track (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ih.1) ih.2)).2
      (eval H P).1.length + askReads sample code nc pc D H (f vh.1) j vh.2

/-- This budget bounds only the number of adversary-origin reads. -/
def AdvBudgetNK {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (Q_H : Nat) : Prop :=
  ∀ (t : Fin n → State), Function.Injective t → ∀ H : Bytes → State,
    askReads (Round196.sampleN (Round196.extTape t)) (Round196.callCodeN (Round196.extTape t))
      Round155.tape Round155.tape D H C 0 Round168.Fixed.initial ≤ Q_H

/-- The structural count is exactly the adversary-origin count in the run. -/
theorem askReads_eq_origins {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (H : Bytes → State) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) :
    askReads sample code nc pc D H C j h =
      ((run H (gameNK sample code nc pc D C j xs hs q h acc)).2.2.1.filter
        (fun o => o = VisitTrace.Origin.adversary)).length := by
  induction C generalizing j xs hs q h acc with
  | stop => rfl
  | ask a f ih =>
      rw [gameNK_ask_data]
      simpa [askReads, Nat.add_comm] using congrArg Nat.succ (ih (H a) j xs hs (q+1)
        ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc)
  | call f ih =>
      rw [gameNK_call_data]
      simp only [askReads, track_eval, List.filter_append, List.filter_replicate,
        List.length_append]
      simpa using ih _ _ _ _ _ _ _
  | submit P f ih =>
      rw [gameNK_sub_data]
      simp only [askReads, track_eval, List.filter_append, List.filter_replicate,
        List.length_append]
      simpa using ih _ _ _ _ _ _ _

#print axioms askReads_eq_origins
end AspisRR.Round314
end
