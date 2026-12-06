import AspisRR294Submission

/-! The submission index counts the remaining outcome entries exactly. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round295
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

theorem gameNK_subs_length {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs.length = acc.length + k := by
  induction C generalizing j xs hs q h acc with
  | stop => simp [gameNK, run]
  | ask a f ih =>
    rw [gameNK_ask_data]
    exact ih (H a) _ _ _ _ _ _
  | call f ih =>
    rw [gameNK_call_data]
    exact ih _ _ _ _ _ _ _
  | submit P f ih =>
    rw [gameNK_sub_data]
    dsimp only
    let L := (eval H P).1
    let v := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
    have ht := ih v.2 j xs hs (q + L.length) h2 (acc ++ [((eval H P).2, v.2)])
    simp only [L, v, h1, h2, List.length_append, List.length_cons, List.length_nil] at ht
    omega

#print axioms gameNK_subs_length
end AspisRR.Round295
end
