import AspisPrivacyCertificate63_70kv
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

theorem native_publishing_precommit_head70 {C D Pi : Type}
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
    nativeReader62 (nativeHistory68 s0 store x u) k.val .precommit 0 =
      nativeReader62 (nativeHistory68 s0 store x v) k.val .precommit 0 := by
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
  let entryU : MaterialEntry35 HU dU s0.publicInput := ⟨sourceU.sec,sourceU.nextStore,sourceU.secrets,sourceU.reservation⟩
  let entryV : MaterialEntry35 HV dV s0.publicInput := ⟨sourceV.sec,sourceV.nextStore,sourceV.secrets,sourceV.reservation⟩
  obtain ⟨beforeU,afterU,countU,segmentU⟩ := native_reached_retry_prefix70 s0 store x u k.val targetU precheck reachedU
  obtain ⟨beforeV,afterV,countV,segmentV⟩ := native_reached_retry_prefix70 s0 store x v k.val targetV precheck reachedV
  have retry := native_publishing_retry_prefix70 s0 store publish0 x u v guard_added c2width_added
    gu gv cl k pu pv hu hv overlap
  have offset_added : beforeU.length = beforeV.length := countU.trans (retry.trans countV.symm)
  have segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1 ++
      ((eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU) := by
    rw [labelled_attempt_reads36s] at segmentU
    simpa only [List.append_assoc] using segmentU
  have segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1 ++
      ((eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV) := by
    rw [labelled_attempt_reads36s] at segmentV
    simpa only [List.append_assoc] using segmentV
  let ctxU := entryContext35 HU dU s0.publicInput entryU
  let ctxV := entryContext35 HV dV s0.publicInput entryV
  let headU : List ((Occurrence33 × Bytes) × State) :=
    [(((k.val,Block33.statement,0),s0.publicInput.pubBytes),HU s0.publicInput.pubBytes),
     (((k.val,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
       (HU s0.publicInput.pubBytes) entryU.sec.nonce).address),
       HU (ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
         (HU s0.publicInput.pubBytes) entryU.sec.nonce).address)]
  let headV : List ((Occurrence33 × Bytes) × State) :=
    [(((k.val,Block33.statement,0),s0.publicInput.pubBytes),HV s0.publicInput.pubBytes),
     (((k.val,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
       (HV s0.publicInput.pubBytes) entryV.sec.nonce).address),
       HV (ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
         (HV s0.publicInput.pubBytes) entryV.sec.nonce).address)]
  have shapeU : (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1 =
      headU ++ materialReads36s HU k.val dU.encoder dU.witness ctxU entryU.sec := by
    have reserved := entryU.reservation
    change reserve (HU sU.publicInput.pubBytes) entryU.sec.nonce
      (attemptData7 (backbone21 sU).data k.val targetU).store = some entryU.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryU.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxU,entry_context_values36s,headU,dU,sU,
      (withCoins_public50 s0 (jointCoins62 u)).1]
  have shapeV : (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1 =
      headV ++ materialReads36s HV k.val dV.encoder dV.witness ctxV entryV.sec := by
    have reserved := entryV.reservation
    change reserve (HV sV.publicInput.pubBytes) entryV.sec.nonce
      (attemptData7 (backbone21 sV).data k.val targetV).store = some entryV.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryV.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxV,entry_context_values36s,headV,dV,sV,
      (withCoins_public50 s0 (jointCoins62 v)).1]
  let addrU := (ExtraFrame.precommit s0.publicInput.pubBytes dU.variant (HU s0.publicInput.pubBytes) entryU.sec.nonce).address
  let addrV := (ExtraFrame.precommit s0.publicInput.pubBytes dV.variant (HV s0.publicInput.pubBytes) entryV.sec.nonce).address
  have segU : nativeHistory68 s0 store x u = (beforeU ++ [(((k.val,.statement,0),s0.publicInput.pubBytes),HU s0.publicInput.pubBytes)]) ++
      markReads36s k.val .precommit 0 [(addrU,HU addrU)] ++
      (materialReads36s HU k.val dU.encoder dU.witness ctxU entryU.sec ++ (eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU) := by
    rw [shapeU] at segmentU_added
    simpa only [headU,markReads36s,List.cons_append,List.nil_append,List.append_assoc] using segmentU_added
  have segV : nativeHistory68 s0 store x v = (beforeV ++ [(((k.val,.statement,0),s0.publicInput.pubBytes),HV s0.publicInput.pubBytes)]) ++
      markReads36s k.val .precommit 0 [(addrV,HV addrV)] ++
      (materialReads36s HV k.val dV.encoder dV.witness ctxV entryV.sec ++ (eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV) := by
    rw [shapeV] at segmentV_added
    simpa only [headV,markReads36s,List.cons_append,List.nil_append,List.append_assoc] using segmentV_added
  have ha := marked_read_index70 _ _ _ _ _ _ _ segU 0 (addrU,HU addrU) rfl
  have hb := marked_read_index70 _ _ _ _ _ _ _ segV 0 (addrV,HV addrV) rfl
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at ha hb
  rw [←offset_added] at hb
  let i : Fin 28427056 := ⟨beforeU.length+1,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)⟩
  have nonshared (addr : Bytes) (variant : Fin 256) (digest nonce : State)
      (eq : addr = (ExtraFrame.precommit s0.publicInput.pubBytes variant digest nonce).address) : addr ≠ s0.publicInput.pubBytes := by
    intro same
    have len := (extra_lengths35 s0.publicInput.pubBytes variant 0 digest digest nonce nonce nonce nonce 0).2.1
    rw [←eq,same] at len
    omega
  exact nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added gu gv i _ _ ha hb
    (nonshared addrU dU.variant (HU s0.publicInput.pubBytes) entryU.sec.nonce rfl)
    (nonshared addrV dV.variant (HV s0.publicInput.pubBytes) entryV.sec.nonce rfl)
    (by intro h; cases h) (by intro h; cases h)
    (native_head_unselected70 s0 store publish0 x u guard_added c2width_added gu i _ ha (Or.inl rfl))
    (native_head_unselected70 s0 store publish0 x v guard_added c2width_added gv i _ hb (Or.inl rfl)) overlap

#print axioms native_publishing_precommit_head70
end PTOP.AspisPrivacyCertificate62
