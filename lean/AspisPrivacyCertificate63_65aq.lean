import AspisPrivacyCertificate63_65ap

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Actual coin sources have a role fixed by the read address's byte kind.
No distinctness or collision premise, and no equality-of-values inference. -/
theorem coin_read_kind65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (a : Bytes) (w : State) (cn : CoinCoord50)
    (source_added : CoinReadOrigin65 H s store a w cn) :
    kindCoinRole65 (kindOf35 s.publicInput.pubBytes.length a) = some (fieldRole65 cn.2) := by
  have width := (public_guard35 s.publicInput guard_added).1
  cases source_added with
  | prelude source =>
    obtain ⟨target,sec,f,role,i,reached,success,fill,member,address,kind,field,value⟩ := source
    have public_fields := prelude_trace_public50
      ⟨s.publicInput,(attemptData7 (backbone21 s).data cn.1.val target).variant⟩ _ _ _ _ _ _ f member
    have shape := extra_shape35 s.publicInput guard_added f public_fields
    rw [← address,kindOf_eq35 _ _ _ width shape,field,fieldRole_roleField65]
    exact frame_role_kind65 f role kind
  | salt e range tree j bound i fill =>
    have fields := prelude_point_operands36s H s store (PreludePoint36s.salt e tree j bound)
    have shape := extra_shape35 s.publicInput guard_added _ fields
    rw [kindOf_eq35 _ _ _ width shape]
    rfl
  | binding e range =>
    have fields := prelude_point_operands36s H s store (PreludePoint36s.poolBinding e)
    have shape := extra_shape35 s.publicInput guard_added _ fields
    rw [kindOf_eq35 _ _ _ width shape]
    rfl

/-- A read whose byte kind has no coin role has no coin-origin witness.
The ADDED role_free_added condition is a local static address test. -/
theorem coin_read_absent65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (a : Bytes)
    (role_free_added : kindCoinRole65 (kindOf35 s.publicInput.pubBytes.length a) = none) :
    ¬∃ w cn, CoinReadOrigin65 H s store a w cn := by
  rintro ⟨w,cn,source⟩
  have classified := coin_read_kind65 H s store guard_added a w cn source
  rw [role_free_added] at classified
  cases classified

#print axioms coin_read_kind65
#print axioms coin_read_absent65
end PTOP.AspisPrivacyCertificate62
