import AspisPrivacyCertificate63_70ky
import AspisPrivacyCertificate63_70kz
import AspisPrivacyCertificate63_70ea
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P PTOP.ComposeFactor38P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_binding_head70 {C D Pi : Type}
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
    nativeReader62 (nativeHistory68 s0 store x u) k.val .sourceBinding 1 =
      nativeReader62 (nativeHistory68 s0 store x v) k.val .sourceBinding 1 := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  let dU := attemptData7 (backbone21 sU).data k.val targetU
  let dV := attemptData7 (backbone21 sV).data k.val targetV
  obtain ⟨sourceU⟩ := prelude_source35 HU dU s0.publicInput qU.ready qU.accepted
  obtain ⟨sourceV⟩ := prelude_source35 HV dV s0.publicInput qV.ready qV.accepted
  let ctxU := PTOP.ComposeObligations26P.preludeContext26 HU ⟨s0.publicInput,dU.variant⟩ sourceU.sec
  let ctxV := PTOP.ComposeObligations26P.preludeContext26 HV ⟨s0.publicInput,dV.variant⟩ sourceV.sec
  obtain ⟨beforeMU,afterMU,beforeMV,afterMV,materialU,materialV,materialOffset⟩ :=
    native_publishing_material_segments70 s0 store publish0 x u v guard_added c2width_added gu gv cl k pu pv hu hv overlap
      targetU targetV reachedU reachedV qU qV sourceU sourceV
  have maskLength := native_material_mask_length70 s0 store publish0 x u v guard_added precheck c2width_added gu gv
    k.val k.val dU.encoder dV.encoder dU.witness dV.witness ctxU ctxV sourceU.sec sourceV.sec 21375 4096
    beforeMU afterMU beforeMV afterMV materialU materialV materialOffset overlap
  obtain ⟨leadU,tailU,firstU,absentU,countU⟩ := successful_prelude_first_binding70 HU k.val dU s0.publicInput qU.ready sourceU
  obtain ⟨leadV,tailV,firstV,absentV,countV⟩ := successful_prelude_first_binding70 HV k.val dV s0.publicInput qV.ready sourceV
  have leadCount : leadU.length = leadV.length := by
    rw [countU,countV,maskLength]
  obtain ⟨beforeU,afterU,retryU,attemptU⟩ := native_reached_retry_prefix70 s0 store x u k.val targetU precheck reachedU
  obtain ⟨beforeV,afterV,retryV,attemptV⟩ := native_reached_retry_prefix70 s0 store x v k.val targetV precheck reachedV
  have retry := native_publishing_retry_prefix70 s0 store publish0 x u v guard_added c2width_added gu gv cl k pu pv hu hv overlap
  have beforeCount : beforeU.length = beforeV.length := retryU.trans (retry.trans retryV.symm)
  let a : (Occurrence33 × Bytes) × State := (((k.val,.sourceBinding,1),(bindingFrame ctxU).address),answer HU (bindingFrame ctxU))
  let b : (Occurrence33 × Bytes) × State := (((k.val,.sourceBinding,1),(bindingFrame ctxV).address),answer HV (bindingFrame ctxV))
  have ha : (nativeHistory68 s0 store x u)[beforeU.length+leadU.length]? = some a := by
    rw [labelled_attempt_reads36s] at attemptU
    have pre : (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1 = leadU ++ a :: tailU := by
      simpa only [labelled_prelude_identity70,sU,(withCoins_public50 s0 (jointCoins62 u)).1] using firstU
    rw [pre] at attemptU
    rw [attemptU]
    simp only [List.append_assoc,List.cons_append]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  have hb : (nativeHistory68 s0 store x v)[beforeV.length+leadV.length]? = some b := by
    rw [labelled_attempt_reads36s] at attemptV
    have pre : (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1 = leadV ++ b :: tailV := by
      simpa only [labelled_prelude_identity70,sV,(withCoins_public50 s0 (jointCoins62 v)).1] using firstV
    rw [pre] at attemptV
    rw [attemptV]
    simp only [List.append_assoc,List.cons_append]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  rw [←beforeCount,←leadCount] at hb
  let i : Fin 28427056 := ⟨beforeU.length+leadU.length,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)⟩
  have value (w : J57 → State) (good : Good65 s0 store publish0 Dc67 x w) (pub : Publication)
      (published : (eval (nativeLabelHash36s (nativeHash68 s0 store x w)) (guarded33 (withCoins50 s0 (jointCoins62 w)) store)).2.outcome = .published k.val pub)
      (e : (Occurrence33 × Bytes) × State) (read : (nativeHistory68 s0 store x w)[i.val]? = some e)
      (label : e.1.1 = (k.val,.sourceBinding,1)) : e.2 = w (.inl i) := by
    obtain ⟨kind,kindEq,shape⟩ := native_head_shape70 s0 store x w guard_added e (List.mem_of_getElem? read) (Or.inr (congrArg Prod.snd label))
    have nonshared : e.1.2 ≠ s0.publicInput.pubBytes := by
      apply different_kinds35 s0.publicInput.pubBytes.length (public_guard35 s0.publicInput guard_added).1
        kind .statement e.1.2 s0.publicInput.pubBytes shape
        (extra_shape35 s0.publicInput guard_added (.statement s0.publicInput.pubBytes) rfl)
      rcases kindEq with rfl | rfl <;> intro impossible <;> cases impossible
    apply sim_fresh_value68 s0 store publish0 (sharedHash62 s0 store x) w i.val i.isLt e.1.2 e.2 _ nonshared
      (native_publishing_binding_head_fresh70 s0 store publish0 guard_added c2width_added x w good k pub published i.val e read label)
    rw [sim_native_history68,List.getElem?_map,read]
    rfl
  rw [nativeReader_index70 s0 store x u i.val a ha,nativeReader_index70 s0 store x v i.val b hb,
    value u gu pu hu a ha rfl,value v gv pv hv b hb rfl]
  exact overlap (.inl i)
    (native_head_unselected70 s0 store publish0 x u guard_added c2width_added gu i a ha (Or.inr rfl))
    (native_head_unselected70 s0 store publish0 x v guard_added c2width_added gv i b hb (Or.inr rfl))

#print axioms native_publishing_binding_head70
end PTOP.AspisPrivacyCertificate62
