import AspisRR293Segment

/-! The first submission and its verifier pass form a prefix of the run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round294
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round293

theorem firstSegment_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) (inp : Input)
    (hi : (eval H (firstSegment sample code nc pc C j h)).2 = some inp) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (firstSegment sample code nc pc C j h)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail := by
  induction C generalizing j xs hs q h acc with
  | stop => simp [firstSegment, eval] at hi
  | ask a f ih =>
    simp only [firstSegment, eval] at hi ⊢
    obtain ⟨tail, ht⟩ := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc hi
    refine ⟨tail, ?_⟩
    rw [gameNK_ask_data]
    simp only [ht, List.cons_append]
  | call f ih =>
    simp only [firstSegment, eval_bind, track_eval] at hi ⊢
    rw [gameNK_call_data]
    simp only
    obtain ⟨tail, ht⟩ := ih _ (j+1) _ _ q _ acc hi
    refine ⟨tail, ?_⟩
    rw [ht]
    simp only [List.append_assoc]
  | submit P f ih =>
    simp only [firstSegment, eval_bind, eval, List.append_nil, Option.some.injEq] at hi ⊢
    subst inp
    rw [gameNK_sub_data]
    let L := (eval H P).1
    let v := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
    refine ⟨(run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
      (acc ++ [((eval H P).2, v.2)]))).1, ?_⟩
    exact (List.append_assoc _ _ _).symm

#print axioms firstSegment_verifier_prefix
end AspisRR.Round294
end
