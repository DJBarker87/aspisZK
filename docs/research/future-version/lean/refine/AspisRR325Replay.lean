import AspisRR325Frames

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320 AspisRR.Round324
attribute [local instance] Classical.propDecidable

/-- A block replay needs only the addresses actually issued by those blocks. -/
theorem blocksAt_congr {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H J : Bytes → State) {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (agree : ∀ a ∈ ((blocksAt sample code nc pc D d H C j h).flatMap KBlk.log).map Prod.fst,
      J a = H a) :
    blocksAt sample code nc pc D d J C j h = blocksAt sample code nc pc D d H C j h := by
  induction C generalizing j h with
  | stop => rfl
  | ask a f ih =>
    have ha : J a = H a := agree a (by simp only [blocksAt,List.flatMap_cons,KBlk.log,
      List.singleton_append,List.map_cons,List.mem_cons]; exact Or.inl trivial)
    simp only [blocksAt,ha]
    congr 1
    apply ih
    intro b hb
    exact agree b (by simpa only [blocksAt,List.flatMap_cons,KBlk.log,List.singleton_append,
      List.map_cons,List.mem_cons] using Or.inr hb)
  | call f ih =>
    have hs : eval J (sample j (nc j)) = eval H (sample j (nc j)) := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inl (Or.inl ha)
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
    have hc : eval J (code (pc j) P.2 hx) = eval H (code (pc j) P.2 hx) := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inl (Or.inr ha)
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    have rest := ih c.2.reply (j+1) h' (by
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inr ha)
    simp only [blocksAt,hs,P,hx,hc,c,h',rest]
  | submit P f ih =>
    have hp : eval J P = eval H P := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inl (Or.inl ha)
    have hv : eval J (AspisR33.HitMass.verifier D d (eval H P).2) =
        eval H (AspisR33.HitMass.verifier D d (eval H P).2) := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inl (Or.inr ha)
    let L := (eval H P).1
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ L,h.replies⟩
    let v := eval H (AspisR33.HitMass.verifier D d (eval H P).2)
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table,h1.log ++ v.1,h1.replies⟩
    have rest := ih v.2 j h2 (by
      intro a ha
      apply agree
      simp only [blocksAt,List.flatMap_cons,KBlk.log,List.map_append,List.mem_append]
      exact Or.inr ha)
    simp only [blocksAt,hp,hv,L,h1,v,h2,rest]

/-- Blocks computed from the observed log are exactly the actual execution blocks. -/
theorem blocks_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    blocks node tape C D d (OracleProgramReplay.oracleOf
      (eval H (erase (genNK node tape C D d))).1) = blocks node tape C D d H := by
  apply blocksAt_congr
  intro a ha
  have hl : (eval H (erase (genNK node tape C D d))).1 =
      (blocks node tape C D d H).flatMap KBlk.log :=
    (congrArg Prod.fst (run_projection H (genNK node tape C D d))).symm.trans
      (blocks_run node tape C D d H).1
  apply OracleProgramReplay.oracleOf_eq H _ (FS.eval_consistent H _) a
  simpa only [hl,blocks] using ha

#print axioms blocksAt_congr
#print axioms blocks_replay
end AspisRR.Round325
end
