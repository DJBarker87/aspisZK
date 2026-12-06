import V1FullPublicSupport
import AspisAdaptivePublicSimulator
import PublicNativeWire

/-! A common finite full-publication carrier for an adaptive finite candidate
family. It is only a typing construction: no cardinality enters a loss bound.
Native support uses the exact original records; public support covers every
simulator publisher value at every candidate's public view. -/
noncomputable section
open Classical
namespace ManySpend.FullPublication
open V1Close ManySpend.AdaptivePublic
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ publicFullSupport nativeEmitX62 guarded33 withCoins50
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E) (a : I → AspisData pivot F E)

def support : Finset PVSim.Causal.Publication :=
  insert publicEmptyPublication
    ((observationUnion a id).biUnion publicPublicationsOf ∪
      (Finset.univ : Finset I).biUnion (fun i => publicFullSupport P (pubView (a i).s (a i).store)))

abbrev Carrier := ↥(support P a)

def encode (p : PVSim.Causal.Publication) : Carrier P a :=
  if hp : p ∈ support P a then ⟨p,hp⟩ else
    ⟨publicEmptyPublication,by unfold support; exact Finset.mem_insert_self _ _⟩

theorem encode_decode (p : PVSim.Causal.Publication) (hp : p ∈ support P a) :
    (encode P a p).val = p := by simp only [encode,dif_pos hp]

theorem native_publication_mem (i : I) (k : Fin 8) (p : PVSim.Causal.Publication)
    (log : List (Bytes × State))
    (h : (.inr (some (k,(p,log))) : RawObservation PVSim.Causal.Publication) ∈
      observationSupport62 (a i).s (a i).store id) : p ∈ support P a := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨_,observation_mem a id i _ h,Finset.mem_singleton_self p⟩

theorem public_support_mem (i : I) (p : PVSim.Causal.Publication)
    (hp : p ∈ publicFullSupport P (pubView (a i).s (a i).store)) : p ∈ support P a := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩

/-- Mapping only the publication preserves terminal tags, attempt index and
all replay addresses and answers, including repeated entries. -/
def mapRaw {Pi Pi' : Type} (f : Pi → Pi') : RawObservation Pi → RawObservation Pi'
  | .inl tag => .inl tag
  | .inr none => .inr none
  | .inr (some (k,(p,log))) => .inr (some (k,(f p,log)))

theorem mapRaw_comp {Pi Pi' Pi'' : Type} (f : Pi → Pi') (g : Pi' → Pi'')
    (o : RawObservation Pi) : mapRaw g (mapRaw f o) = mapRaw (g ∘ f) o := by
  cases o with
  | inl tag => rfl
  | inr op => cases op <;> rfl

theorem supported_decode (i : I) (o : RawObservation PVSim.Causal.Publication)
    (ho : o ∈ observationSupport62 (a i).s (a i).store id) :
    mapRaw Subtype.val (mapRaw (encode P a) o) = o := by
  cases o with
  | inl tag => rfl
  | inr op =>
    cases op with
    | none => rfl
    | some z =>
      obtain ⟨k,p,log⟩ := z
      dsimp only [mapRaw]
      rw [encode_decode P a p (native_publication_mem P a i k p log ho)]

/-- Raw observations at the adaptive union table retain their full contents
under the common finite encoding. No statement-validity premise is used. -/
theorem native_union_decode (i : I) (pc : PC50) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let o := nativeEmitX62 (withCoins50 (a i).s pc) id H
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store))
    mapRaw Subtype.val (mapRaw (encode P a) o) = o := by
  dsimp only
  apply supported_decode P a i
  exact native_observation_supported (a i).s (a i).store id pc (restrictTable a i h)

end ManySpend.FullPublication
end
#print axioms ManySpend.FullPublication.native_publication_mem
#print axioms ManySpend.FullPublication.public_support_mem
#print axioms ManySpend.FullPublication.supported_decode
#print axioms ManySpend.FullPublication.native_union_decode
