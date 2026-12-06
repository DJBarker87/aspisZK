import AspisPrivacyCertificate63_69ll
import AspisPrivacyCertificate63_69lm
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Original rho designated predecessor at a retained scanner orbit index. -/
def rhoOperandSite69 (attempt selected : Nat) (phase : Fin 3) : Nat × Site33 :=
  (attempt,if phase.val = 0 then match selected with | 0 => .queryAbsorb | n+1 => .queryPair n 1
    else .opening 32 0)

/-- Every original rho operand has its source domain, singleton and native label.
ADDED selected_added and state_added attach the original scanner orbit; the native pair supplier discharges them. -/
theorem rho_operand_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : RhoPoint36s (sourceHash35 s store cut tape sigma) s store)
    (n : Nat) (selected_added : n ≤ 8)
    (state_added : p.state = advanceOrbit35 (sourceHash35 s store cut tape sigma)
      (sourceHash35 s store cut tape sigma (scannerRoot36s (sourceHash35 s store cut tape sigma) s store p.source)) n) :
    ∃ b, b ∈ sourceWhole35 s store cut tape sigma ∧
      windows56 s.publicInput.pubBytes.length (rhoPointAddress36s p) = [sourceHash35 s store cut tape sigma b] ∧
      ∀ e : (Occurrence33 × Bytes) × State,
      e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1 →
      e.1.2 = b → callSite36s e.1.1 = rhoOperandSite69 p.source.attempt n p.phase := by
  have windows_added := rho_window_value69 guard_added p
  by_cases zero_added : p.phase.val = 0
  · rw [if_pos zero_added] at windows_added
    obtain ⟨q,whole_added,site_added,answer_added⟩ := query_orbit_operand_point69 s store cut tape sigma
      precheck_added p.source n selected_added
    refine ⟨queryPointAddress36s q,whole_added,
      windows_added.trans (congrArg (fun st : State => [st]) (state_added.trans answer_added)),?_⟩
    intro e read_added address_added
    exact (native_query_read_site69 s store cut tape sigma guard_added precheck_added c2width_added safe_added
      q e read_added address_added).trans (site_added.trans (by cases n <;> simp only [rhoOperandSite69,zero_added,ite_true]))
  · rw [if_neg zero_added] at windows_added
    let q : RhoPoint36s (sourceHash35 s store cut tape sigma) s store := {p with phase := ⟨0,by omega⟩}
    refine ⟨(OpeningFrame5.absorb p.state 32 []).address,
      source_rho_absorb_domain36s s store cut tape sigma precheck_added p.source p.positions p.state p.accepted,
      windows_added,?_⟩
    intro e read_added address_added
    exact (native_rho_read_site69 s store cut tape sigma guard_added precheck_added c2width_added safe_added
      q e read_added address_added).trans (by simp only [rhoPointSite36s,q,rhoOperandSite69,zero_added,ite_false,Fin.val_mk])

#print axioms rho_operand_read_site69
end PTOP.AspisPrivacyCertificate62
