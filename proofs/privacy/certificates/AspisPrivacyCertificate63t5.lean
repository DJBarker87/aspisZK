import AspisPrivacyCertificate63t4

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
/-- Every position-log address belongs to the declared branch support.
ADDED `support_added` and `run_added` are local support/execution inputs. -/
theorem pos_support63 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (D : Finset Bytes) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
      ComposeP.addresses n (erase33 p) ⊆ D →
      posRun38 S ad sigma n p c u = some r →
      ∀ e ∈ r.evs, e.ra.2 ∈ D := by
  intro n
  induction n with
  | zero =>
    intro p c u r support_added run_added e he
    cases p with
    | done o =>
      have hr : r = ⟨o,c,[]⟩ := Option.some.inj run_added.symm
      subst r
      simp at he
    | ask ra k => simp [posRun38] at run_added
  | succ n ih =>
    intro p c u r support_added run_added e he
    cases p with
    | done o =>
      have hr : r = ⟨o,c,[]⟩ := Option.some.inj run_added.symm
      subst r
      simp at he
    | ask ra k =>
      obtain ⟨r',tail_added,rfl⟩ := pos_ask_some38 S ad sigma run_added
      simp only [cons38,List.mem_cons] at he
      rcases he with rfl | he
      · exact support_added (by simp [ComposeP.addresses,erase33])
      · apply ih _ _ _ _ _ tail_added e he
        intro b hb
        apply support_added
        simp only [ComposeP.addresses,erase33,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and]
        exact Or.inr ⟨_,hb⟩

#print axioms pos_support63
end PTOP.AspisPrivacyCertificate62
