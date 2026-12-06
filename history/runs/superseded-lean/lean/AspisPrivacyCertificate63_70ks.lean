import AspisPrivacyCertificate63_70kr
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P PTOP.ComposeArithmetic25P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_salt_answers70 {C D Pi : Type}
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
    ∀ q ∈ pu.queries, ∀ c ∈ publishingSaltCoordinates70 q,
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  have queries := native_publishing_queries70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  intro q member c cm
  have memberV : q ∈ pv.queries := by rwa [←queries]
  have qm : q ∈ qU.received.queries := by rwa [pub_queries47 HU sU k.val targetU pu qU] at member
  have qb := (queries_bound49 HU sU k.val targetU pu qU q qm).1
  have compare (block : Block33) (ordinal : Nat) (cc : c = (block,ordinal))
      (i : Fin 28427056) (a b : Bytes × State)
      (ha : (nativeHistory68 s0 store x u)[i.val]? = some (((k.val,block,ordinal),a.1),a.2))
      (hb : (nativeHistory68 s0 store x v)[i.val]? = some (((k.val,block,ordinal),b.1),b.2))
      (shapeU : Shape35 s0.publicInput.pubBytes.length .salt a.1)
      (shapeV : Shape35 s0.publicInput.pubBytes.length .salt b.1)
      (nb : site33 block ordinal ≠ .poolBinding) :
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
    subst c
    have nonshared (address : Bytes) (shape : Shape35 s0.publicInput.pubBytes.length .salt address) : address ≠ s0.publicInput.pubBytes := by
      intro eq
      have len : address.length = 138 := shape.1
      rw [eq] at len
      have := (public_guard35 s0.publicInput guard_added).1
      omega
    exact nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added gu gv i _ _ ha hb
      (nonshared a.1 shapeU) (nonshared b.1 shapeV) nb nb
      (native_published_salt_coordinates_unselected70 s0 store publish0 x u guard_added c2width_added gu k pu hu q member i _ ha rfl cm)
      (native_published_salt_coordinates_unselected70 s0 store publish0 x v guard_added c2width_added gv k pv hv q memberV i _ hb rfl cm) overlap
  have prelude (second : Bool) (cc : c = (if second then Block33.c2Salts else .c1Salts,2*q+1)) :
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
    let dU := attemptData7 (backbone21 sU).data k.val targetU
    let dV := attemptData7 (backbone21 sV).data k.val targetV
    obtain ⟨sourceU⟩ := prelude_source35 HU dU s0.publicInput qU.ready qU.accepted
    obtain ⟨sourceV⟩ := prelude_source35 HV dV s0.publicInput qV.ready qV.accepted
    let ctxU := PTOP.ComposeObligations26P.preludeContext26 HU ⟨s0.publicInput,dU.variant⟩ sourceU.sec
    let ctxV := PTOP.ComposeObligations26P.preludeContext26 HV ⟨s0.publicInput,dV.variant⟩ sourceV.sec
    obtain ⟨beforeU,afterU,beforeV,afterV,segmentU,segmentV,offset⟩ :=
      native_publishing_material_segments70 s0 store publish0 x u v guard_added c2width_added gu gv cl k pu pv hu hv overlap
        targetU targetV reachedU reachedV qU qV sourceU sourceV
    let tag : Fin 256 := if second then 0xf1 else 0x71
    have saltSlot (H : Hash) (ctx : Context) (sec : Secrets) :
        (eval H (saltsCode ctx sec.saltSeed tag (List.range (2^18)))).1[2*q+1]? = some
          ((saltFrame H ctx sec.saltSeed tag q).address,answer H (saltFrame H ctx sec.saltSeed tag q)) := by
      rw [salts_native_slot36s H ctx sec.saltSeed tag (2*q+1) (by omega)]
      simp only [show (2*q+1)%2=1 by omega,show (2*q+1)/2=q by omega,Nat.one_ne_zero,ite_false]
    obtain ⟨i,ha,hb⟩ := native_material_salt_alignment70 s0 store publish0 x u v guard_added precheck c2width_added gu gv
      k.val k.val dU.encoder dV.encoder dU.witness dV.witness ctxU ctxV sourceU.sec sourceV.sec
      beforeU afterU beforeV afterV segmentU segmentV offset overlap sourceU.nextStore sourceV.nextStore sourceU.raw sourceV.raw
      sourceU.accepted sourceV.accepted second (2*q+1) _ _ (saltSlot HU ctxU sourceU.sec) (saltSlot HV ctxV sourceV.sec)
    apply compare _ _ cc i _ _ ha hb
    · exact extra_shape35 s0.publicInput guard_added (saltFrame HU ctxU sourceU.sec.saltSeed tag q) trivial
    · exact extra_shape35 s0.publicInput guard_added (saltFrame HV ctxV sourceV.sec.saltSeed tag q) trivial
    · cases second <;> simp only [ite_true,Bool.false_eq_true,ite_false,site33,saltSite33,
        show (2*q+1)%2=1 by omega,Nat.one_ne_zero,ite_false,reduceCtorEq,not_false_eq_true] <;> intro h <;> cases h
  have coordinate := cm
  simp only [publishingSaltCoordinates70,List.mem_cons,List.not_mem_nil,or_false] at coordinate
  rcases coordinate with cc | cc | cc
  · exact prelude false cc
  · exact prelude true cc
  · obtain ⟨dU,wordU,ctxU,seedU,treeU,payloadU,saltU,slotsU,saltsU⟩ := stage_folded_salt_coordinates70 HU sU k.val targetU pu qU
    obtain ⟨dV,wordV,ctxV,seedV,treeV,payloadV,saltV,slotsV,saltsV⟩ := stage_folded_salt_coordinates70 HV sV k.val targetV pv qV
    have bound : q/4 < 2^18 := by omega
    obtain ⟨i,ha,hb⟩ := native_publishing_producer_alignment70 s0 store publish0 x u v guard_added c2width_added gu gv cl
      k pu pv hu hv overlap targetU targetV reachedU reachedV ⟨82,by omega⟩ .opening rfl (10+(2*(q/4)+1)) _ _ (saltsU _ bound) (saltsV _ bound)
    apply compare _ _ cc i _ _ ha hb
    · exact extra_shape35 s0.publicInput guard_added (saltFrame HU ctxU seedU 0x72 (q/4)) trivial
    · exact extra_shape35 s0.publicInput guard_added (saltFrame HV ctxV seedV 0x72 (q/4)) trivial
    · rw [opening_salts_site36s _ (by omega)]
      simp only [saltSite33,show (2*(q/4)+1)%2=1 by omega,Nat.one_ne_zero,ite_false,reduceCtorEq,not_false_eq_true] <;> intro h <;> cases h

#print axioms native_publishing_salt_answers70
end PTOP.AspisPrivacyCertificate62
