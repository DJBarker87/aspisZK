import AspisPrivacyCertificate63_70kh
import AspisPrivacyCertificate63_70jh
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeChallenge40P
open AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_folded_root70 {C D Pi : Type}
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
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) : pu.roots.2.2 = pv.roots.2.2 := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  obtain ⟨fdU,_,_,_,ftU,_,_,slotsU⟩ := stage_folded_coordinates70 HU sU k.val targetU pu qU
  obtain ⟨fdV,_,_,_,ftV,_,_,slotsV⟩ := stage_folded_coordinates70 HV sV k.val targetV pv qV
  have bound : 0 < PModel.width 18 18 := by simp only [PModel.width,Nat.sub_self,Nat.pow_zero]; omega
  let ordinal := 10+2*2^18+(PModel.offset 18 18+0)
  have slotU := slotsU 18 0 (by omega) bound
  have slotV := slotsV 18 0 (by omega) bound
  obtain ⟨index,ia,ib⟩ := native_publishing_producer_alignment70 s0 store publish0 x u v
    guard_added c2width_added gu gv cl k pu pv hu hv overlap targetU targetV reachedU reachedV
    ⟨82,by omega⟩ .opening rfl ordinal _ _ slotU slotV
  have oneRun (w : J57 → State) (good : Good65 s0 store publish0 Dc67 x w) (d : PModel.Input)
      (hr : (nativeHistory68 s0 store x w)[index.val]? = some
        (((k.val,.opening,ordinal),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0),
          PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x w)) d 18 0)) :
      Sum.inl index ∉ commonInventory69 s0 store publish0 x w ∧
      nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0 ≠ s0.publicInput.pubBytes ∧
      (callSite36s (k.val,.opening,ordinal)).2 ≠ .poolBinding := by
    let e : (Occurrence33 × Bytes) × State :=
      (((k.val,.opening,ordinal),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0),
        PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x w)) d 18 0)
    have member : e ∈ nativeHistory68 s0 store x w := List.mem_of_getElem? hr
    have shape : Shape35 s0.publicInput.pubBytes.length .parent e.1.2 := parent_shape35 _ _ _
    have count := offset_lt49 18 0 (by omega) bound
    have site : callSite36s e.1.1 = (k.val,treeSite33 (treeNumber36s .folded) (PModel.offset 18 18+0)) := by
      have core := tree_coordinate_site70 .folded (PModel.offset 18 18+0) count
      change site33 .opening ordinal = _ at core
      exact congrArg (fun st : Site33 => (k.val,st)) core
    refine ⟨native_original_nonleft_unselected70 s0 store publish0 x w guard_added c2width_added good
      .folded k.val 18 0 bound (Or.inr ⟨rfl,by decide⟩) e member site .parent shape rfl index e hr rfl,?_,?_⟩
    · intro he
      have width := (public_guard35 s0.publicInput guard_added).1
      have len : e.1.2.length = 66 := shape.1
      change e.1.2 = s0.publicInput.pubBytes at he
      rw [he] at len
      omega
    · have no : treeSite33 (treeNumber36s .folded) (PModel.offset 18 18+0) ≠ Site33.poolBinding := by
        unfold treeSite33
        split_ifs <;> intro h <;> contradiction
      exact fun h => no ((congrArg Prod.snd site).symm.trans h)
  have safeU := oneRun u gu fdU ia
  have safeV := oneRun v gv fdV ib
  have rootValues := nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added
    gu gv index _ _ ia ib safeU.2.1 safeV.2.1 safeU.2.2 safeV.2.2 safeU.1 safeV.1 overlap
  rw [nativeReader_index70 s0 store x u index.val _ ia,nativeReader_index70 s0 store x v index.val _ ib] at rootValues
  have roots : pu.roots.2.2 = pv.roots.2.2 := by
    rw [(stage_folded_openings70 HU sU k.val targetU pu qU fdU ftU).1,
      (stage_folded_openings70 HV sV k.val targetV pv qV fdV ftV).1]
    exact rootValues
  exact roots

#print axioms native_publishing_folded_root70
end PTOP.AspisPrivacyCertificate62
