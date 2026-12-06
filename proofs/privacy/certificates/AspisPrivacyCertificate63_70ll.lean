import AspisPrivacyCertificate63_70lj
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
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

set_option maxRecDepth 4096
/-- Both original replay heads have exactly their actual native site support,
including the repeated binding site and its original attempt. -/
theorem native_head_site_census70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (e : (Occurrence33 × Bytes) × State) (he : e ∈ nativeHistory68 s0 store x u)
    (ns : (callSite36s e.1.1).2 ≠ .statement) :
    (∃ a ∈ headReadsX s0.publicInput s0.variant (nativeHash68 s0 store x u s0.publicInput.pubBytes)
      (u (.inr (k,.nonce))) (nativeReader62 (nativeHistory68 s0 store x u) k.val), a.1 = e.1.2) ↔
      callSite36s e.1.1 ∈ [(k.val,.precommit),(k.val,.poolBinding)] := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  let tr := nativeReader62 (nativeHistory68 s0 store x u) k.val
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub hp
  let preAddress := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k.val).coins.1).address
  have first := native_precommit_event63 s store H precheck k.val target reached pub stage
  have firstVal : tr .precommit 0 = H preAddress := nativeReader_mem63 s store H _ first
  obtain ⟨binding,bindingMem,bindingLabel,bindingAddress,bindingValue⟩ := native_binding_event63 s store H precheck k.val target reached pub stage
  let pairs : Bool → Bytes × State := fun b => if b then
    ((ExtraFrame.attemptBinding (tr .precommit 0) (H s.publicInput.pubBytes) (s.data k.val).coins.1).address,tr .sourceBinding 1)
    else (preAddress,tr .precommit 0)
  let sites : Bool → Nat × Site33 := fun b => if b then (k.val,.poolBinding) else (k.val,.precommit)
  have realized (b : Bool) (_ : b ∈ [false,true]) :
      ∃ a ∈ nativeHistory68 s0 store x u, a.1.2 = (pairs b).1 ∧ callSite36s a.1.1 = sites b := by
    cases b with
    | false => exact ⟨_,first,rfl,rfl⟩
    | true =>
      refine ⟨binding,bindingMem,?_,?_⟩
      · simpa only [pairs,if_true,firstVal] using bindingAddress
      · rw [bindingLabel]; rfl
  have result := native_address_support_map70 s0 store publish0 guard_added c2width_added x u good [false,true] pairs sites realized e he ns
  simpa only [pairs,sites,List.map_cons,List.map_nil,Bool.false_eq_true,if_false,if_true,headReadsX,
    preAddress,tr,s,H,withCoins_coins50,coinsOf50,jointCoins62,
    (withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 u)).2] using result

#print axioms native_head_site_census70
end PTOP.AspisPrivacyCertificate62
