import AspisPrivacyCertificate63_70ks
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_openings70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) : pu.openings = pv.openings := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  have queries := native_publishing_queries70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  obtain ⟨ready,sem,ctxU,ctxV,seedU,seedV,wordU,wordV,treeU,treeV,word⟩ :=
    native_publishing_opening_inputs70 s0 store publish0 x u v guard_added c2width_added gu gv cl k pu pv hu hv overlap
      targetU targetV reachedU reachedV qU qV
  have query_bound (q : Nat) (member : q ∈ pu.queries) : q < 2^18 := by
    rw [pub_queries47 HU sU k.val targetU pu qU] at member
    exact (queries_bound49 HU sU k.val targetU pu qU q member).1
  have readerPair := native_publishing_tree_all_path_answers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have saltPair := native_publishing_salt_answers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have compare (tree : TreeFlavour36s) (dU dV : PModel.Input)
      (projU : pu.openings.map (openingProjection70 tree) = pu.queries.map (nativeOpening70 s0.publicInput HU dU tree))
      (projV : pv.openings.map (openingProjection70 tree) = pv.queries.map (nativeOpening70 s0.publicInput HV dV tree))
      (payload : ∀ q ∈ pu.queries, dU.payload (openingPosition70 tree q) = dV.payload (openingPosition70 tree q))
      (salt : ∀ q ∈ pu.queries, dU.salt (openingPosition70 tree q) = dV.salt (openingPosition70 tree q))
      (readU : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        let c := treeCoordinate70 tree (PModel.offset 18 l+idx)
        nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 = PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU l idx)
      (readV : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        let c := treeCoordinate70 tree (PModel.offset 18 l+idx)
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 = PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV l idx) :
      pu.openings.map (openingProjection70 tree) = pv.openings.map (openingProjection70 tree) := by
    rw [projU,projV,←queries]
    apply List.map_congr_left
    intro q member
    have pb : openingPosition70 tree q < 2^18 := by
      have qb := query_bound q member
      cases tree <;> simp only [openingPosition70,reduceCtorEq,ite_true,ite_false] <;> omega
    have values (l idx : Nat) (lb : l ≤ 18) (ib : idx < PModel.width 18 l)
        (path : idx = openingPosition70 tree q / 2^l ∨ (l < 18 ∧ idx = siblingIndex8 (openingPosition70 tree q / 2^l))) :
        PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU l idx =
          PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV l idx := by
      exact (readU l idx lb ib).symm.trans ((readerPair tree q member l idx lb path).trans (readV l idx lb ib))
    have leaf := values 0 (openingPosition70 tree q) (by omega) pb (Or.inl (by simp only [Nat.pow_zero,Nat.div_one]))
    change PModel.leafWord s0.publicInput (treeBackend36s HU tree) dU (openingPosition70 tree q) =
      PModel.leafWord s0.publicInput (treeBackend36s HV tree) dV (openingPosition70 tree q) at leaf
    apply congrArg₂ (fun leaf siblings => TreeOpening8.mk (publicationTree70 tree) (openingPosition70 tree q) leaf siblings)
    · rw [payload q member,salt q member,leaf]
    · apply List.map_congr_left
      intro l lm
      have lb := List.mem_range.mp lm
      exact values l _ (by omega) (sib_lt49 _ l lb pb) (Or.inr ⟨lb,rfl⟩)
  have queryProjection (H : Hash) (s : CallInputs21 C D) (target : Store) (pub : Publication)
      (stage : Stage27 H (attemptInput27 H s k.val target) (attemptData7 (backbone21 s).data k.val target) pub) :
      pub.openings.map QueryOpening8.query = pub.queries := by
    rw [pub_openings47 H s k.val target pub stage,pub_queries47 H s k.val target pub stage,List.map_map]
    exact List.map_id _
  apply opening_list_ext70 pu.openings pv.openings
  · rw [queryProjection HU sU targetU pu qU,queryProjection HV sV targetV pv qV,queries]
  · let dU := input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) qU.ready
    let dV := input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) qV.ready
    apply compare .c1 dU dV
    · change pu.openings.map (fun o => openingProjection70 .c1 o) = pu.queries.map (fun q => nativeOpening70 s0.publicInput HU dU .c1 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sU,(withCoins_public50 s0 (jointCoins62 u)).1,reduceCtorEq,ite_false] using stage_c1_openings70 HU sU k.val targetU pu qU
    · change pv.openings.map (fun o => openingProjection70 .c1 o) = pv.queries.map (fun q => nativeOpening70 s0.publicInput HV dV .c1 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sV,(withCoins_public50 s0 (jointCoins62 v)).1,reduceCtorEq,ite_false] using stage_c1_openings70 HV sV k.val targetV pv qV
    · intro q member
      exact congrFun (congrArg Ready21.payload ready) q
    · intro q member
      have qb := query_bound q member
      have saltU := native_stage_material_salt_readers70 s0 store x u guard_added k.val targetU precheck reachedU pu qU false q qb
      have saltV := native_stage_material_salt_readers70 s0 store x v guard_added k.val targetV precheck reachedV pv qV false q qb
      exact saltU.symm.trans ((saltPair q member (.c1Salts,2*q+1) (by simp [publishingSaltCoordinates70])).trans saltV)
    · intro l idx lb ib
      exact (native_stage_c1_coordinate70 s0 store x u k.val targetU precheck reachedU pu qU l idx lb ib).2
    · intro l idx lb ib
      exact (native_stage_c1_coordinate70 s0 store x v k.val targetV precheck reachedV pv qV l idx lb ib).2
  · let dU := Semantic.c2Input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) qU.ready qU.sem.helper (fun _ => (backbone21 sU).encodeC2 (restrictReady qU.ready))
    let dV := Semantic.c2Input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) qV.ready qV.sem.helper (fun _ => (backbone21 sV).encodeC2 (restrictReady qV.ready))
    apply compare .c2 dU dV
    · change pu.openings.map (fun o => openingProjection70 .c2 o) = pu.queries.map (fun q => nativeOpening70 s0.publicInput HU dU .c2 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sU,(withCoins_public50 s0 (jointCoins62 u)).1,reduceCtorEq,ite_false] using stage_c2_openings70 HU sU k.val targetU pu qU
    · change pv.openings.map (fun o => openingProjection70 .c2 o) = pv.queries.map (fun q => nativeOpening70 s0.publicInput HV dV .c2 q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sV,(withCoins_public50 s0 (jointCoins62 v)).1,reduceCtorEq,ite_false] using stage_c2_openings70 HV sV k.val targetV pv qV
    · intro q member
      change s0.encodeC2 (restrictReady21 qU.ready) qU.sem.helper q = s0.encodeC2 (restrictReady21 qV.ready) qV.sem.helper q
      rw [ready,show qU.sem.helper = qV.sem.helper from congrArg Semantic21.helper sem]
    · intro q member
      have qb := query_bound q member
      have saltU := native_stage_material_salt_readers70 s0 store x u guard_added k.val targetU precheck reachedU pu qU true q qb
      have saltV := native_stage_material_salt_readers70 s0 store x v guard_added k.val targetV precheck reachedV pv qV true q qb
      exact saltU.symm.trans ((saltPair q member (.c2Salts,2*q+1) (by simp [publishingSaltCoordinates70])).trans saltV)
    · intro l idx lb ib
      exact (native_stage_c2_coordinate70 s0 store x u k.val targetU precheck reachedU pu qU l idx lb ib).2
    · intro l idx lb ib
      exact (native_stage_c2_coordinate70 s0 store x v k.val targetV precheck reachedV pv qV l idx lb ib).2
  · obtain ⟨dU,wU,cU,sU',ftU,pU,saU,coordsU,saltsU⟩ := native_stage_folded_salt_coordinates70 s0 store x u k.val targetU precheck reachedU pu qU
    obtain ⟨dV,wV,cV,sV',ftV,pV,saV,coordsV,saltsV⟩ := native_stage_folded_salt_coordinates70 s0 store x v k.val targetV precheck reachedV pv qV
    apply compare .folded dU dV
    · change pu.openings.map (fun o => openingProjection70 .folded o) = pu.queries.map (fun q => nativeOpening70 s0.publicInput HU dU .folded q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sU,(withCoins_public50 s0 (jointCoins62 u)).1,ite_true] using (stage_folded_openings70 HU sU k.val targetU pu qU dU ftU).2
    · change pv.openings.map (fun o => openingProjection70 .folded o) = pv.queries.map (fun q => nativeOpening70 s0.publicInput HV dV .folded q)
      simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,treeBackend36s,treeTag36s,sV,(withCoins_public50 s0 (jointCoins62 v)).1,ite_true] using (stage_folded_openings70 HV sV k.val targetV pv qV dV ftV).2
    · intro q member
      have bound : q/4 < 2^18 := by have := query_bound q member; omega
      have a := folded_event_payload70 s0.publicInput HU dU _ (ftU.symm.trans treeU) (q/4) bound
      have b := folded_event_payload70 s0.publicInput HV dV _ (ftV.symm.trans treeV) (q/4) bound
      change dU.payload (q/4) = dV.payload (q/4)
      rw [a,b]
      simp only [foldedInput24,word]
    · intro q member
      have bound : q/4 < 2^18 := by have := query_bound q member; omega
      exact (saltsU (q/4) bound).2.symm.trans ((saltPair q member (.opening,10+(2*(q/4)+1))
        (by simp [publishingSaltCoordinates70])).trans (saltsV (q/4) bound).2)
    · intro l idx lb ib
      exact (coordsU l idx lb ib).2
    · intro l idx lb ib
      exact (coordsV l idx lb ib).2

#print axioms native_publishing_openings70
end PTOP.AspisPrivacyCertificate62
