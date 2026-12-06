import AspisPrivacyCertificate63_70ki
import AspisPrivacyCertificate63_70cq
import AspisPrivacyCertificate63_70cm
import AspisPrivacyCertificate63_70cb
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeWidths35P
open AspisRR.Fixed
open PVSim.PreludeJoin
open PTOP.ComposeReadback47P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_tree_all_path_answers70 {C D Pi : Type}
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
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    ∀ (tree : TreeFlavour36s) (query : Nat), query ∈ pu.queries → ∀ l idx, l ≤ 18 →
      (idx = openingPosition70 tree query / 2^l ∨ (l < 18 ∧ idx = siblingIndex8 (openingPosition70 tree query / 2^l))) →
      let coord := treeCoordinate70 tree (PModel.offset 18 l+idx)
      nativeReader62 (nativeHistory68 s0 store x u) k.val coord.1 coord.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val coord.1 coord.2 := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  have queries := native_publishing_queries70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  intro tree query member l idx level path
  have memberV : query ∈ pv.queries := by rwa [←queries]
  have queryU : query ∈ qU.received.queries := by rwa [pub_queries47 HU sU k.val targetU pu qU] at member
  have queryV : query ∈ qV.received.queries := by rwa [pub_queries47 HV sV k.val targetV pv qV] at memberV
  have index_bound : idx < PModel.width 18 l := by
    have qb := (queries_bound49 HU sU k.val targetU pu qU query queryU).1
    have opb : openingPosition70 tree query < 2^18 := by cases tree <;> simp only [openingPosition70,reduceCtorEq,ite_true,ite_false] <;> omega
    rcases path with rfl | ⟨lower,rfl⟩
    · by_cases root : l = 18
      · subst l; simpa only [PModel.width,Nat.sub_self,Nat.pow_zero] using (show openingPosition70 tree query / 2^18 < 1 by omega)
      · exact (query_parent_boundsX _ l opb (by omega)).1
    · exact sib_lt49 _ l lower opb
  let coord := treeCoordinate70 tree (PModel.offset 18 l+idx)
  have compare (dU dV : PModel.Input)
      (widthU : (dU.payload idx).length = if tree = .c1 then 480 else 128)
      (widthV : (dV.payload idx).length = if tree = .c1 then 480 else 128)
      (slotU : (nativeAfterBlock36s HU sU k.val targetU coord.1)[coord.2]? =
        some (nativeTreeAddress36s s0.publicInput HU dU tree l idx,PModel.foldRow s0.publicInput (treeBackend36s HU tree) dU l idx))
      (slotV : (nativeAfterBlock36s HV sV k.val targetV coord.1)[coord.2]? =
        some (nativeTreeAddress36s s0.publicInput HV dV tree l idx,PModel.foldRow s0.publicInput (treeBackend36s HV tree) dV l idx))
      (safeU : ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a → a.1.2 = nativeTreeAddress36s s0.publicInput HU dU tree l idx →
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u)
      (safeV : ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x v)[i.val]? = some a → a.1.2 = nativeTreeAddress36s s0.publicInput HV dV tree l idx →
        Sum.inl i ∉ commonInventory69 s0 store publish0 x v) :
      nativeReader62 (nativeHistory68 s0 store x u) k.val coord.1 coord.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val coord.1 coord.2 := by
    let t : Fin 115 := if tree = .folded then ⟨82,by omega⟩ else ⟨0,by omega⟩
    have block : (transcriptCoordinateX t.val).1 = coord.1 := by cases tree <;> rfl
    obtain ⟨i,ha,hb⟩ := native_publishing_producer_alignment70 s0 store publish0 x u v guard_added c2width_added gu gv cl
      k pu pv hu hv overlap targetU targetV reachedU reachedV t coord.1 block coord.2 _ _ slotU slotV
    have nonshared (H : Hash) (d : PModel.Input)
        (width : (d.payload idx).length = if tree = .c1 then 480 else 128) : nativeTreeAddress36s s0.publicInput H d tree l idx ≠ s0.publicInput.pubBytes := by
      have shape := native_tree_shape70 s0.publicInput H d tree l idx width
      intro eq
      have len := shape.1
      rw [eq] at len
      have plen := (public_guard35 s0.publicInput guard_added).1
      cases l <;> cases tree <;> simp only [treeKind36s,length35,reduceCtorEq,ite_true,ite_false] at len <;> omega
    have nonbinding : site33 coord.1 coord.2 ≠ .poolBinding := by
      rw [show site33 coord.1 coord.2 = treeSite33 (treeNumber36s tree) (PModel.offset 18 l+idx) from
        tree_coordinate_site70 tree _ (offset_lt49 l idx level index_bound)]
      exact tree_not_binding68 _ _
    exact nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added gu gv i _ _ ha hb
      (nonshared HU dU widthU) (nonshared HV dV widthV) nonbinding nonbinding (safeU i _ ha rfl) (safeV i _ hb rfl) overlap
  cases tree with
  | c1 =>
    let dU := input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) qU.ready
    let dV := input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) qV.ready
    have su := stage_c1_coordinate_slot70 HU sU k.val targetU pu qU l idx level index_bound
    have sv := stage_c1_coordinate_slot70 HV sV k.val targetV pv qV l idx level index_bound
    apply compare dU dV (accepted_width35 HU _ s0.publicInput guard_added qU.ready qU.accepted idx)
      (accepted_width35 HV _ s0.publicInput guard_added qV.ready qV.accepted idx) su sv
    · exact native_c1_path_unselected70 s0 store publish0 x u guard_added c2width_added gu k targetU precheck reachedU pu hu qU query queryU l idx level path
    · exact native_c1_path_unselected70 s0 store publish0 x v guard_added c2width_added gv k targetV precheck reachedV pv hv qV query queryV l idx level path
  | c2 =>
    let dU := Semantic.c2Input (nonceId (attemptData7 (backbone21 sU).data k.val targetU).coins.1) qU.ready qU.sem.helper (fun _ => (backbone21 sU).encodeC2 (restrictReady qU.ready))
    let dV := Semantic.c2Input (nonceId (attemptData7 (backbone21 sV).data k.val targetV).coins.1) qV.ready qV.sem.helper (fun _ => (backbone21 sV).encodeC2 (restrictReady qV.ready))
    have su := stage_c2_coordinate_slot70 HU sU k.val targetU pu qU l idx level index_bound
    have sv := stage_c2_coordinate_slot70 HV sV k.val targetV pv qV l idx level index_bound
    apply compare dU dV (c2width_added (restrictReady qU.ready) qU.sem.helper idx)
      (c2width_added (restrictReady qV.ready) qV.sem.helper idx) su sv
    · exact native_c2_path_unselected70 s0 store publish0 x u guard_added c2width_added gu k targetU precheck reachedU pu hu qU query queryU l idx level path
    · exact native_c2_path_unselected70 s0 store publish0 x v guard_added c2width_added gv k targetV precheck reachedV pv hv qV query queryV l idx level path
  | folded =>
    obtain ⟨dU,wordU,ctxU,seedU,treeU,payloadU,saltU,slotsU⟩ := stage_folded_coordinates70 HU sU k.val targetU pu qU
    obtain ⟨dV,wordV,ctxV,seedV,treeV,payloadV,saltV,slotsV⟩ := stage_folded_coordinates70 HV sV k.val targetV pv qV
    apply compare dU dV (by rw [payloadU idx]; exact (foldedPayload5 (backbone21 sU).arith5 wordU idx).property)
      (by rw [payloadV idx]; exact (foldedPayload5 (backbone21 sV).arith5 wordV idx).property) (slotsU l idx level index_bound) (slotsV l idx level index_bound)
    · apply native_folded_path_unselected70 s0 store publish0 x u guard_added c2width_added gu k targetU pu hu qU dU treeU
        (fun idx => by rw [payloadU idx]; exact (foldedPayload5 (backbone21 sU).arith5 wordU idx).property) _ query queryU l idx level path
      intro l idx lb ib
      exact native_after_slot70 s0 store x u k.val targetU precheck reachedU .opening (Or.inr (Or.inr rfl)) _ _ (slotsU l idx lb ib)
    · apply native_folded_path_unselected70 s0 store publish0 x v guard_added c2width_added gv k targetV pv hv qV dV treeV
        (fun idx => by rw [payloadV idx]; exact (foldedPayload5 (backbone21 sV).arith5 wordV idx).property) _ query queryV l idx level path
      intro l idx lb ib
      exact native_after_slot70 s0 store x v k.val targetV precheck reachedV .opening (Or.inr (Or.inr rfl)) _ _ (slotsV l idx lb ib)

#print axioms native_publishing_tree_all_path_answers70
end PTOP.AspisPrivacyCertificate62
