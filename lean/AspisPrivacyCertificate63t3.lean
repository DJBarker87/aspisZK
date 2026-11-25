import AspisPrivacyCertificate63t2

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
/-- Exact final position cache as a fold of its original log.
ADDED `run_added` names the position execution; initial cache is arbitrary. -/
theorem pos_fold63 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
      posRun38 S ad sigma n p c u = some r →
      r.cache = r.evs.foldl (fun t e => Function.update t (ad e.ra.2) (some e.val)) c := by
  intro n
  induction n with
  | zero =>
    intro p c u r run_added
    cases p with
    | done o =>
      have hr : r = ⟨o,c,[]⟩ := Option.some.inj run_added.symm
      subst r
      rfl
    | ask ra k => simp [posRun38] at run_added
  | succ n ih =>
    intro p c u r run_added
    cases p with
    | done o =>
      have hr : r = ⟨o,c,[]⟩ := Option.some.inj run_added.symm
      subst r
      rfl
    | ask ra k =>
      obtain ⟨r', tail_added, rfl⟩ := pos_ask_some38 S ad sigma run_added
      have tail := ih _ _ _ _ tail_added
      exact tail

#print axioms pos_fold63
end PTOP.AspisPrivacyCertificate62
