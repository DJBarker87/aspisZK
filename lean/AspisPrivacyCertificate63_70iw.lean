import AspisPrivacyCertificate63_70iv
import AspisPrivacyCertificate63_70ck
import AspisPrivacyCertificate63_70cl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback49cP
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] guarded33 sim62


/-- Payload case of the single chain step, with both public root producers
supplied natively. ADDED records_added is ONLY the current nonroot record
payload. It remains OPEN; it is not a construction-free payload theorem.
All empty/default cases and both root cases are discharged in this one lemma. -/
theorem native_publishing_payload_step_of_records70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (t : Fin 115)
    (records_added :
      let gu : GamePublication := ⟨pubU,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
      let gv : GamePublication := ⟨pubV,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
      if t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26)) then
        gu.payload10 ((t.val-1)/3) = gv.payload10 ((t.val-1)/3)
      else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
        gu.payload10 ((t.val-83)/3+27) = gv.payload10 ((t.val-83)/3+27)
      else if t.val = 95 then gu.payload10 31 = gv.payload10 31 else True) :
    let gu : GamePublication := ⟨pubU,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
    let gv : GamePublication := ⟨pubV,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
    if t.val = 0 then pubU.roots.1 = pubV.roots.1
    else if t.val ≤ 81 ∧ (t.val-1)%3 = 0 then
      semanticPayload10 gu ((t.val-1)/3) = semanticPayload10 gv ((t.val-1)/3)
    else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
      gu.payload10 ((t.val-83)/3+27) = gv.payload10 ((t.val-83)/3+27)
    else if t.val = 95 then gu.payload10 31 = gv.payload10 31 else True := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨stageU⟩⟩ := native_published_stage63 sU store HU k.val pubU publishedU_added
  obtain ⟨_,targetV,reachedV,⟨stageV⟩⟩ := native_published_stage63 sV store HV k.val pubV publishedV_added
  have rootPair (tree : TreeFlavour36s) (dU dV : PModel.Input) (ordinal : Nat)
      (coord : (.prefixTranscript,ordinal) = treeCoordinate70 tree (PModel.offset 18 18))
      (slotU : (nativeAfterBlock36s HU sU k.val targetU .prefixTranscript)[ordinal]? = some
        (nativeTreeAddress36s s0.publicInput HU dU tree 18 0,PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU 18 0))
      (slotV : (nativeAfterBlock36s HV sV k.val targetV .prefixTranscript)[ordinal]? = some
        (nativeTreeAddress36s s0.publicInput HV dV tree 18 0,PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV 18 0))
      (valueU : tree = .c1 → PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU 18 0 = pubU.roots.1)
      (valueV : tree = .c1 → PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV 18 0 = pubV.roots.1) :
      PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU 18 0 =
        PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV 18 0 := by
    have ib : 0 < PModel.width 18 18 := by simp only [PModel.width,Nat.sub_self,Nat.pow_zero]; omega
    have ob := offset_lt49 18 0 (by omega) ib
    simp only [Nat.add_zero] at ob
    obtain ⟨i,ia,ib'⟩ := native_publishing_producer_alignment70 s0 store publish0 x u v
      guard_added c2width_added goodU_added goodV_added class_added k pubU pubV publishedU_added publishedV_added
      overlap_added targetU targetV reachedU reachedV ⟨0,by omega⟩ .prefixTranscript rfl ordinal _ _ slotU slotV
    have oneRun (w : J57 → State) (pub : Publication) (d : PModel.Input)
        (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x w))
          (guarded33 (withCoins50 s0 (jointCoins62 w)) store)).2.outcome = .published k.val pub)
        (good : Good65 s0 store publish0 Dc67 x w)
        (hr : (nativeHistory68 s0 store x w)[i.val]? = some
          (((k.val,.prefixTranscript,ordinal),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d tree 18 0),
            PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x w) tree) d 18 0))
        (val : tree = .c1 → PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x w) tree) d 18 0 = pub.roots.1) :
        Sum.inl i ∉ commonInventory69 s0 store publish0 x w ∧
        nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d tree 18 0 ≠ s0.publicInput.pubBytes ∧
        site33 .prefixTranscript ordinal ≠ .poolBinding := by
      let sw := withCoins50 s0 (jointCoins62 w)
      let H := nativeHash68 s0 store x w
      let e : (Occurrence33 × Bytes) × State :=
        (((k.val,.prefixTranscript,ordinal),nativeTreeAddress36s s0.publicInput H d tree 18 0),
          PModel.foldRow s0.publicInput (treeBackend36s H tree) d 18 0)
      have member : e ∈ nativeHistory68 s0 store x w := List.mem_of_getElem? hr
      have shape : Shape35 s0.publicInput.pubBytes.length .parent e.1.2 := parent_shape35 _ _ _
      have site : callSite36s e.1.1 = (k.val,treeSite33 (treeNumber36s tree) (PModel.offset 18 18)) := by
        change (k.val,site33 .prefixTranscript ordinal) = _
        exact Prod.ext rfl ((congrArg (fun c : Block33 × Nat => site33 c.1 c.2) coord).trans
          (tree_coordinate_site70 tree _ ob))
      obtain ⟨p,address,pointSite⟩ := source_tree_read_point70 sw store (cut38 store)
        (fun j => w (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added c2width_added e member .parent shape rfl
      have keys := forest_site_keys70 H sw store _ p tree k.val 18 0 ib (pointSite.trans site)
      have selected : Sum.inl i ∉ commonInventory69 s0 store publish0 x w := by
        by_cases c1 : tree = .c1
        · apply native_published_root_unselected70 s0 store publish0 x w guard_added c2width_added good
            k pub hp i e hr p address.symm keys.2.2.1
          rw [address]
          exact (eval_value65 H (honestCallGuarded21 sw store) (e.1.2,e.2)
            (labelled_source_read36s H sw store e member)).trans (val c1)
        · exact native_nonleft_forest_unselected70 s0 store publish0 x w guard_added c2width_added good
            i e hr p address.symm (Or.inr ⟨keys.2.2.1,by rw [keys.1]; exact c1⟩)
      refine ⟨selected,?_,?_⟩
      · intro he
        have width := (public_guard35 s0.publicInput guard_added).1
        have len : e.1.2.length = 65 := shape.1
        change e.1.2 = s0.publicInput.pubBytes at he
        rw [he] at len
        omega
      · have no : treeSite33 (treeNumber36s tree) (PModel.offset 18 18) ≠ Site33.poolBinding := by
          unfold treeSite33
          split_ifs <;> intro h <;> contradiction
        exact fun h => no ((congrArg Prod.snd site).symm.trans h)
    have safeU := oneRun u pubU dU publishedU_added goodU_added ia valueU
    have safeV := oneRun v pubV dV publishedV_added goodV_added ib' valueV
    have values := nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added
      goodU_added goodV_added i _ _ ia ib' safeU.2.1 safeV.2.1 safeU.2.2 safeV.2.2 safeU.1 safeV.1 overlap_added
    rw [nativeReader_index70 s0 store x u i.val _ ia,nativeReader_index70 s0 store x v i.val _ ib'] at values
    exact values
  have first : pubU.roots.1 = pubV.roots.1 := by
    let dU := input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) stageU.ready
    let dV := input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) stageV.ready
    have ru := stage_c1_root_value70 HU sU k.val targetU pubU stageU
    have rv := stage_c1_root_value70 HV sV k.val targetV pubV stageV
    rw [ru,rv]
    exact rootPair .c1 dU dV (PModel.offset 18 18) rfl
      (by simpa only [Nat.add_zero,nativeAfterBlock36s,treeBackend36s,sU,sV,dU,dV,(withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 v)).1] using stage_c1_coordinate_slot70 HU sU k.val targetU pubU stageU 18 0 (by omega) (by simp [PModel.width]))
      (by simpa only [Nat.add_zero,nativeAfterBlock36s,treeBackend36s,sU,sV,dU,dV,(withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 v)).1] using stage_c1_coordinate_slot70 HV sV k.val targetV pubV stageV 18 0 (by omega) (by simp [PModel.width]))
      (fun _ => ru.symm) (fun _ => rv.symm)
  have second : pubU.roots.2.1 = pubV.roots.2.1 := by
    let dU := Semantic.c2Input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) stageU.ready stageU.sem.helper
      (fun _ => (backbone21 sU).encodeC2 (restrictReady stageU.ready))
    let dV := Semantic.c2Input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) stageV.ready stageV.sem.helper
      (fun _ => (backbone21 sV).encodeC2 (restrictReady stageV.ready))
    rw [stage_c2_root_value70 HU sU k.val targetU pubU stageU,stage_c2_root_value70 HV sV k.val targetV pubV stageV]
    exact rootPair .c2 dU dV (2*2^18+6+PModel.offset 18 18) rfl
      (by simpa only [Nat.add_zero,nativeAfterBlock36s,treeBackend36s,sU,sV,dU,dV,(withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 v)).1] using stage_c2_coordinate_slot70 HU sU k.val targetU pubU stageU 18 0 (by omega) (by simp [PModel.width]))
      (by simpa only [Nat.add_zero,nativeAfterBlock36s,treeBackend36s,sU,sV,dU,dV,(withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 v)).1] using stage_c2_coordinate_slot70 HV sV k.val targetV pubV stageV 18 0 (by omega) (by simp [PModel.width]))
      (fun h => nomatch h) (fun h => nomatch h)
  dsimp only
  by_cases z : t.val = 0
  · simpa only [if_pos z] using first
  rw [if_neg z]
  by_cases sem : t.val ≤ 81 ∧ (t.val-1)%3 = 0
  · rw [if_pos sem]
    by_cases r2 : (t.val-1)/3 = 2
    · simp only [semanticPayload10,r2,if_true,second]
    · by_cases rich : (t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26)
      · have pay := records_added
        dsimp only at pay
        rw [if_pos (show t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26)) from ⟨sem.1,sem.2,rich⟩)] at pay
        simp only [semanticPayload10,if_neg r2]
        split_ifs <;> first | rfl | exact congrArg (fun p : Bytes => (_,p)) pay
      · have r14 : (t.val-1)/3 ≠ 14 := fun h => rich (Or.inl h)
        have round : ¬(15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 24) := fun h => rich (Or.inr ⟨h.1,by omega⟩)
        have r25 : (t.val-1)/3 ≠ 25 := fun h => rich (Or.inr (by omega))
        have r26 : (t.val-1)/3 ≠ 26 := fun h => rich (Or.inr (by omega))
        simp only [semanticPayload10,if_neg r2,if_neg r14,if_neg round,if_neg r25,if_neg r26]
  · rw [if_neg sem]
    have not_record : ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26))) := fun h => sem ⟨h.1,h.2.1⟩
    simpa only [if_neg not_record] using records_added

#print axioms native_publishing_payload_step_of_records70
end PTOP.AspisPrivacyCertificate62
