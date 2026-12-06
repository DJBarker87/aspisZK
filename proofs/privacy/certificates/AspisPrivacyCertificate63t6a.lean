import AspisPrivacyCertificate63t6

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
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ
set_option maxHeartbeats 800000
/-- Pure Round147/position interpreter join. ADDED named encoding, support,
tape and execution hypotheses are local interpreter inputs. -/
theorem round_pos63 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (D : Finset Bytes) (pub : Bytes) (H : Hash)
    (injective_added : ∀ b ∈ D, ∀ b' ∈ D, ad b = ad b' → b = b')
    (shared_added : ∀ b ∈ D, (ad b ∈ S ↔ b = pub)) (sigma : ↥S → State)
    (faithful_added : ∀ b ∈ D, ∀ h : ad b ∈ S, sigma ⟨ad b,h⟩ = H b)
    (U : Nat → State) (n : Nat) (p : Code33 O) (u : Fin n → State) (r : Res38 Addr O)
    (support_added : ComposeP.addresses n (erase33 p) ⊆ D)
    (tape_added : (fun t : Fin n => U t.val) = u)
    (run_added : posRun38 S ad sigma n p (fun _ => none) u = some r) :
    AspisRR.Round147.run (fun b => b = pub) H U (toCode58 (erase33 p)) =
      (r.evs.map (fun e => (e.ra.2,e.val)),some r.out) := by
  have raw := run_posRun58 S ad D pub H injective_added shared_added sigma faithful_added
    U n 0 p (fun _ => none) (fun _ => none) r support_added (by intros; rfl) (Or.inl rfl)
  have zero : (fun t : Fin n => U (0+t.val)) = u := by
    simpa only [Nat.zero_add] using tape_added
  have applied := raw (zero.symm ▸ run_added)
  exact (AspisRR.Round146.direct_fresh (fun b => b = pub) H (fun _ => none) U
    (toCode58 (erase33 p))).trans applied

#print axioms round_pos63
end PTOP.AspisPrivacyCertificate62
