import AspisRR323Entry
import AspisRR311BoundarySound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round324
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round323
attribute [local instance] Classical.propDecidable

/-- Deterministic blocks of the chosen execution, with actual suffixes on visits. -/
def blocksAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    {n k : Nat} → CampNK n k → Nat → History → List KBlk
  | _, _, .stop, _, _ => []
  | _, _, .ask a f, j, h => .adv [(a,H a)] ::
      blocksAt sample code nc pc D d H (f (H a)) j
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  | _, _, .call f, j, h =>
      let P := eval H (sample j (nc j))
      let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
      let c := eval H (code (pc j) P.2 hx)
      let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
        hx.replies ++ [c.2.reply]⟩
      let bs := blocksAt sample code nc pc D d H (f c.2.reply) (j+1) h'
      .call P.1 c.1 ⟨P.2,hx,c.2,bs.flatMap KBlk.log⟩ :: bs
  | _, _, .submit P f, j, h =>
      let L := (eval H P).1
      let inp := (eval H P).2
      let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ L,h.replies⟩
      let v := eval H (AspisR33.HitMass.verifier D d inp)
      let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table,h1.log ++ v.1,h1.replies⟩
      .sub L inp v.2 v.1 :: blocksAt sample code nc pc D d H (f v.2) j h2

/-- The blocks recover the whole ordered log, visits and indexed outcomes. -/
theorem blocksAt_run {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (xs hs : List Public) (q : Nat) (acc : List (Input × Bool)) :
    let bs := blocksAt sample code nc pc D d H C j h
    let z := run H (gameNKAt sample code nc pc D d C j xs hs q h acc)
    z.1 = bs.flatMap KBlk.log ∧ z.2.2.2 = bs.flatMap KBlk.vis ∧
      z.2.1.subs = acc ++ bs.filterMap KBlk.subRec ∧ (bs.filter KBlk.isSub).length = k := by
  induction C generalizing j h xs hs q acc with
  | stop => simp [blocksAt,gameNKAt,run]
  | ask a f ih =>
      rw [gameNKAt_ask_data]
      obtain ⟨hl,hv,hs,hk⟩ := ih (H a) j _ xs hs (q+1) acc
      simpa only [blocksAt,List.flatMap_cons,KBlk.log,List.singleton_append,KBlk.vis,
        List.nil_append,fm_adv,fs_adv] using And.intro
          (congrArg (List.cons (a,H a)) hl) ⟨hv,hs,hk⟩
  | call f ih =>
      rw [gameNKAt_call_data]
      obtain ⟨hl,hv,hs,hk⟩ := ih _ (j+1) _ _ _ q acc
      dsimp only [blocksAt]
      simp only [List.flatMap_cons,KBlk.log,KBlk.vis,List.singleton_append,fm_call,fs_call]
      refine ⟨by simpa only [List.append_assoc] using congrArg (fun l => _ ++ (_ ++ l)) hl,?_,hs,hk⟩
      rw [hl,hv]
  | submit P f ih =>
      rw [gameNKAt_sub_data]
      obtain ⟨hl,hv,hs,hk⟩ := ih _ j _ xs hs _ _
      dsimp only [blocksAt]
      simp only [List.flatMap_cons,KBlk.log,KBlk.vis,List.nil_append,fm_sub,fs_sub,List.length_cons]
      refine ⟨by simpa only [List.append_assoc] using congrArg (fun l => _ ++ (_ ++ l)) hl,hv,?_,by omega⟩
      simpa only [List.append_assoc,List.singleton_append] using hs

/-- The actual parameterised execution has a canonical block list. -/
def blocks (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) : List KBlk :=
  blocksAt (Round196.sampleN tape) (callCodeN node tape) Round155.tape Round155.tape
    D d H C 0 Round168.Fixed.initial

theorem blocks_run (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    (run H (genNK node tape C D d)).1 = (blocks node tape C D d H).flatMap KBlk.log ∧
    (run H (genNK node tape C D d)).2.2.2 = (blocks node tape C D d H).flatMap KBlk.vis ∧
    (run H (genNK node tape C D d)).2.1.subs = (blocks node tape C D d H).filterMap KBlk.subRec ∧
    ((blocks node tape C D d H).filter KBlk.isSub).length = k :=
  blocksAt_run _ _ _ _ D d H C 0 Round168.Fixed.initial [] [] 0 []

#print axioms blocksAt_run
#print axioms blocks_run
end AspisRR.Round324
end
