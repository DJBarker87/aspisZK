import AspisRR228View
import AspisRRKS2Campaign

/-! The submit-constructor case of the executable campaign segment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round291
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- At a submit constructor the KS single-pass program emits exactly the
submission and verifier reads before the genNK continuation. -/
theorem submit_segment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (acc : List (Input × Bool))
    (H : Bytes → State) :
    ∃ tail, (run H (gameNK sample code nc pc D (.submit P f) j xs hs q h acc)).1 =
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 ++ tail ∧
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).2 =
        ((eval H P).2, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).2) := by
  let L := (eval H P).1
  let inp := (eval H P).2
  let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
  let v := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)
  let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
  refine ⟨(run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
    (acc ++ [(inp, v.2)]))).1, ?_⟩
  have e := gameNK_sub_data sample code nc pc D P f j xs hs q h acc H
  constructor
  · simp only [AspisR33.HitMass.original_eval, List.append_assoc]
    exact congrArg Prod.fst e
  · rw [AspisR33.HitMass.original_eval]

#print axioms submit_segment
end AspisRR.Round291
end
