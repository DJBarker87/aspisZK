import AspisPrivacyCertificate63t5

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
/-- Pure cache coupling on a successful position run, with no concrete call
normalization. ADDED `injective_added`, `support_added`, `run_added` name local data. -/
theorem pos_raw_cache63 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (D : Finset Bytes)
    (injective_added : ∀ b ∈ D, ∀ b' ∈ D, ad b = ad b' → b = b')
    (n : Nat) (p : Code33 O) (u : Fin n → State) (r : Res38 Addr O)
    (support_added : ComposeP.addresses n (erase33 p) ⊆ D)
    (run_added : posRun38 S ad sigma n p (fun _ => none) u = some r) :
    ∀ b ∈ D, AspisRR.Round139.cache (r.evs.map (fun e => (e.ra.2,e.val))) b = r.cache (ad b) := by
  intro b hb
  have fold := pos_fold63 S ad sigma n p (fun _ => none) u r run_added
  have evsSupport := pos_support63 S ad sigma D n p (fun _ => none) u r support_added run_added
  have core := fold_recode63 ad (↑D) injective_added (r.evs.map (fun e => (e.ra.2,e.val)))
    (by intro e he; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he; exact evsSupport v hv)
    (fun _ => none) (fun _ => none) (by intros; rfl) b hb
  simp only [AspisRR.Round139.cache,List.foldl_map,Function.comp_def] at core
  rw [← fold] at core
  simpa only [AspisRR.Round139.cache,List.foldl_map,Function.comp_def] using core

#print axioms pos_raw_cache63
end PTOP.AspisPrivacyCertificate62
