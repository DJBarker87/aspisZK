import AspisRR334Source

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

/-- A first read in a selected prefix is outside work, a duplicate honest
save, or an earlier verifier pass. This is an exact source routing receipt. -/
theorem first_leaf_route {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (classified : Round321.HonestReadsClassified item29Node code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (fresh : Round95.InstancePerCall (pre.flatMap KBlk.vis))
    (v : Invocation SRun) (atCall : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t u : Tree) (l : Leaf)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (width : Round84.SourceLeaf u l)
    (early : firstIdx l.address (submissionObservation pre L V inp true).1 < plenK pre)
    (prestart : firstIdx l.address (submissionObservation pre L V inp true).1 < v.history.log.length) :
    Semantics.OutsideAt2 item29Node (submissionObservation pre L V inp true) v l.instanceId t l.address ∨
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
    (∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ .sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
      firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
      eval H (HitMass.verifier D decision inp') = (V',ok') ∧
      Round227.fcount entAddr l.address
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (.sub L inp true V)) = 0) := by
  let z := submissionObservation pre L V inp true
  let i := firstIdx l.address z.1
  change i < plenK pre at early
  change i < v.history.log.length at prestart
  obtain ⟨fallback,pole,commit,origin,atEvent,received,logged⟩ := read
  have saved : Round49.Saved v.call.privateRun t l :=
    ⟨fallback,pole,commit,origin,List.mem_of_getElem? atEvent⟩
  have leafRead : Read z.1 l.address := List.mem_map.mpr ⟨_,List.mem_of_getElem? logged,rfl⟩
  obtain ⟨answer,first⟩ := Round95.firstIdx_read z.1 l.address leafRead
  have prefixRead : (pre.flatMap KBlk.log)[i]? = some (l.address,answer) := by
    change (pre.flatMap KBlk.log ++ L ++ V)[i]? = _ at first
    rw [List.append_assoc,List.getElem?_append_left early] at first
    exact first
  have selectedZero : Round227.fcount entAddr l.address
      (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
      (blockSeg (.sub L inp true V)) = 0 := by
    apply later_block_not_charged
    have mapping : ((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).map entAddr =
        (pre.flatMap KBlk.log).map Prod.fst := by
      have maps (xs : List Ent) : xs.map entAddr = (xs.map Prod.fst).map Prod.fst := by
        simp only [List.map_map,Function.comp_def]
        rfl
      rw [maps,List.map_fst_zip (by rw [flat_orig_lengthK])]
    rw [mapping]
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? prefixRead,rfl⟩
  obtain ⟨before,b,between,eq,lo,hi,tag⟩ := index_blockK pre i early
  have localRead : b.log[i-plenK before]? = some (l.address,answer) := by
    rw [eq,List.flatMap_append,List.flatMap_cons,List.getElem?_append_right lo,
      List.getElem?_append_left (by dsimp only [plenK] at lo hi; omega)] at prefixRead
    exact prefixRead
  have originAt (o : VisitTrace.Origin) (hit : b.orig[i-plenK before]? = some o) :
      z.2.2.1[i]? = some o := by
    change ((pre.flatMap KBlk.orig ++ List.replicate L.length .adversary) ++
      List.replicate V.length .verifier)[i]? = _
    rw [List.getElem?_append_left (by rw [List.length_append,flat_orig_lengthK]; exact lt_of_lt_of_le early (Nat.le_add_right _ _)),
      List.getElem?_append_left (by rw [flat_orig_lengthK]; exact early),tag,hit]
  have outside (o : VisitTrace.Origin) (hit : b.orig[i-plenK before]? = some o)
      (nonHonest : o = .adversary ∨ o = .sampler) :
      Semantics.OutsideAt2 item29Node z v l.instanceId t l.address := by
    refine ⟨event,l,i,answer,⟨fallback,pole,commit,origin,atEvent,received,logged⟩,rfl,rfl,?_,first,?_,?_⟩
    · change i < v.history.log.length + _
      omega
    · rcases nonHonest with rfl | rfl
      · exact Or.inl (originAt _ hit)
      · exact Or.inr (originAt _ hit)
    · exact Round95.firstIdx_fresh z.1 l.address
  cases b with
  | adv A =>
    have bound : i-plenK before < A.length := by simpa only [KBlk.log] using Nat.sub_lt_left_of_lt_add lo hi
    exact Or.inl (outside .adversary (by simp only [KBlk.orig,List.getElem?_replicate,if_pos bound]) (Or.inl rfl))
  | sub A x ok B =>
    simp only [KBlk.log,List.length_append] at hi
    by_cases adv : i-plenK before < A.length
    · exact Or.inl (outside .adversary (by rw [KBlk.orig,List.getElem?_append_left (by simpa only [List.length_replicate] using adv),List.getElem?_replicate,if_pos adv]) (Or.inl rfl))
    · have fullSplit : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
          before ++ .sub A x ok B :: (between ++ .sub L inp true V :: post) := by
        simpa only [eq,List.append_assoc,List.cons_append] using split
      have ev := blocksAt_verifiers sample code nc pc D decision H C 0 Round168.Fixed.initial
        (.sub A x ok B) (by rw [fullSplit]; exact List.mem_append_right _ List.mem_cons_self)
      have lower : plenK before + A.length ≤ i := by omega
      have upper : i < plenK before + A.length + B.length := by omega
      exact Or.inr (Or.inr ⟨before,between,A,B,x,ok,eq,lower,upper,ev,selectedZero⟩)
  | call S CL w =>
    simp only [KBlk.log,List.length_append] at hi
    by_cases sampler : i-plenK before < S.length
    · exact Or.inl (outside .sampler (by rw [KBlk.orig,List.getElem?_append_left (by simpa only [List.length_replicate] using sampler),List.getElem?_replicate,if_pos sampler]) (Or.inr rfl))
    · have fullSplit : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
          before ++ .call S CL w :: (between ++ .sub L inp true V :: post) := by
        simpa only [eq,List.append_assoc,List.cons_append] using split
      obtain ⟨history,seed,callEq,logEq⟩ := blocksAt_call_data sample code nc pc D decision H C 0
        Round168.Fixed.initial before _ S CL w fullSplit
      have wm : w ∈ pre.flatMap KBlk.vis := by rw [eq]; simp [KBlk.vis]
      have fullMember : w ∈ (run H (campaign sample code nc pc D decision C)).2.2.2 := by
        rw [(blocksAt_run sample code nc pc D decision H C 0 Round168.Fixed.initial [] [] 0 []).2.1,split]
        simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
        exact List.mem_append_left _ wm
      have agree := Round224.vagree_member H _
        (Round321.gameNK_vagree H sample code nc pc D decision C 0 [] [] 0 Round168.Fixed.initial []
          (by intro a value hit; cases hit)) w fullMember
      have localCode : (eval (complete w.history.table H) (code seed w.publicInput w.history)).1[i-plenK before-S.length]? = some (l.address,answer) := by
        rw [complete_agrees H w.history.table agree,← logEq]
        change (S ++ CL)[i-plenK before]? = some (l.address,answer) at localRead
        rw [List.getElem?_append_right (by omega : S.length ≤ i-plenK before)] at localRead
        exact localRead
      obtain ⟨kind,kindRead,_⟩ := classified seed w.publicInput w.history H _ _ _ localCode
      rw [complete_agrees H w.history.table agree,← callEq] at kindRead
      have leafKind : kind = .leaf := Round321.frame_kind_unique item29Node item29_node_length Round321.item29_head
        w.publicInput kind .leaf l.address kindRead.1.1 (.leaf u l width)
      subst kind
      obtain ⟨ut,m,_,address,_,save⟩ := kindRead.1.2
      have different : v ≠ w := by
        intro same
        have length : w.history.log.length = plenK before + S.length := by
          simpa only [Round168.Fixed.initial,List.length_append,List.length_nil,Nat.zero_add,plenK] using congrArg List.length history
        rw [same,length] at prestart
        omega
      obtain ⟨ki,vhit⟩ := List.mem_iff_getElem?.mp atCall
      obtain ⟨kj,whit⟩ := List.mem_iff_getElem?.mp wm
      exact Or.inr (Or.inl (Round95.prior_save_duplicate z fresh ki kj v w t ut l m
        vhit whit saved save different address))

#print axioms first_leaf_route
end AspisRR.Round334
end
