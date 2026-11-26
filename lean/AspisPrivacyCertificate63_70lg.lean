import AspisPrivacyCertificate63_70lf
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
/-- Pure membership transport through an explicit list of actual native reads.
The realization premise is local data and is discharged by each segment. -/
theorem native_address_support_map70 {C D Pi I : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (indices : List I) (pairs : I → Bytes × State) (sites : I → Nat × Site33)
    (realized_added : ∀ t ∈ indices, ∃ a ∈ nativeHistory68 s0 store x u,
      a.1.2 = (pairs t).1 ∧ callSite36s a.1.1 = sites t)
    (e : (Occurrence33 × Bytes) × State) (he : e ∈ nativeHistory68 s0 store x u)
    (ns : (callSite36s e.1.1).2 ≠ .statement) :
    (∃ a ∈ indices.map pairs, a.1 = e.1.2) ↔ callSite36s e.1.1 ∈ indices.map sites := by
  simp only [List.mem_map,exists_exists_and_eq_and]
  constructor
  · rintro ⟨t,tm,addr⟩
    obtain ⟨a,ha,aa,sa⟩ := realized_added t tm
    exact ⟨t,tm,((native_nonstatement_address_iff_site70 s0 store publish0 guard_added c2width_added x u good e a he ha ns).mp (addr.symm.trans aa.symm)).trans sa |>.symm⟩
  · rintro ⟨t,tm,site⟩
    obtain ⟨a,ha,aa,sa⟩ := realized_added t tm
    exact ⟨t,tm,aa.symm.trans ((native_nonstatement_address_iff_site70 s0 store publish0 guard_added c2width_added x u good e a he ha ns).mpr (site.symm.trans sa.symm)).symm⟩

/-- Exact support of the original transcript segment, for every native read. -/
theorem native_transcript_site_census70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (e : (Occurrence33 × Bytes) × State) (he : e ∈ nativeHistory68 s0 store x u)
    (ns : (callSite36s e.1.1).2 ≠ .statement) :
    (∃ a ∈ transcriptLogX s0.publicInput pub (nativeReader62 (nativeHistory68 s0 store x u) k.val), a.1 = e.1.2) ↔
      callSite36s e.1.1 ∈ (List.range 115).map (fun t => (k.val,site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2)) := by
  let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
  obtain ⟨target,reached,slots⟩ := native_published_chain_coordinate70 s0 store x u k pub hp
  have realized (t : Fin 115) (_ : t ∈ List.finRange 115) :
      ∃ a ∈ nativeHistory68 s0 store x u,
        a.1.2 = (transcriptChainAddress70 s0.publicInput g t,g.answer10 t.val).1 ∧
        callSite36s a.1.1 = (k.val,site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2) := by
    obtain ⟨i,a,ha,la,rest⟩ := slots t
    have mem := List.mem_of_getElem? ha
    exact ⟨a,mem,(native_chain_current_attachment70 s0 store x u k pub hp t a mem la).1,by rw [la]; rfl⟩
  have result := native_address_support_map70 s0 store publish0 guard_added c2width_added x u good
    (List.finRange 115) (fun t => (transcriptChainAddress70 s0.publicInput g t,g.answer10 t.val))
    (fun t => (k.val,site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2)) realized e he ns
  change (∃ a ∈ transcriptReads10 s0.publicInput g, a.1 = e.1.2) ↔ _
  rw [transcript_chain_enumeration70]
  have support : (List.finRange 115).map (fun t => (k.val,site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2)) =
      (List.range 115).map (fun t => (k.val,site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2)) := by rfl
  simpa only [List.ofFn_eq_map,support] using result

#print axioms native_address_support_map70
#print axioms native_transcript_site_census70
end PTOP.AspisPrivacyCertificate62
