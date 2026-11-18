import AspisRR102Q22Kernel
import AspisRR73QueryOccurrences

/-! The scanner bound against the actual prior inventory at an indexed cut.
This local continuation result does not sum over random chronological cuts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round103
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.VisitTrace AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.choose

/-- Apply the proved domination to the same actual indexed prior inventory;
the 264*k cap follows from the existing source opening budget. -/
theorem prior_scanner_bound {Seed O : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State AspisRR.Public)
    (code : Seed → AspisRR.Public → AspisRR.History → Program Bytes State (JointCall SRun))
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (j : Nat) (f : Round72.QueryCut) (id : CommitmentId) (kind : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (Round72.cuts H T [] [])[j]? = some f →
    ∀ (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
      (frameKind : Round84.Kind), Round84.Frame x frameKind absorb →
      frameKind ≠ .advance → frameKind ≠ .squeeze →
    ∀ (t : Table Bytes State),
      (∀ av ∈ f.beforeLog, t av.1 = some av.2) →
    ∀ (p : Program Bytes State O),
      lazyMean p t (fun r => if Round102.ChainScannerEvent iv Q f.beforeLog t absorb
        (Round102.RawScannerInside (Round73.opened f (id,kind))) r then 1 else 0) ≤
          Round44.coverage (Round71.k f.beforeCalls f.beforeCalls.length id) := by
  intro T atCut iv Q x absorb frameKind frame notAdvance notSqueeze t cached p
  have cap := Round73.opened_cap H T j f atCut
    (Round71.operational_budgets H sample code sourceBudget nc pc adv D) (id,kind)
  apply le_trans (Round102.earliestQ22_coverage iv Q x absorb frameKind frame
    notAdvance notSqueeze f.beforeLog t cached p (Round73.opened f (id,kind)))
  unfold Round44.coverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 cap

/-- Exact constant; both binomial coefficients remain symbolic. -/
theorem kernel_one : Round44.coverage 1 =
    (Nat.choose 264 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
  simp only [Round44.coverage,Nat.mul_one]

#print axioms prior_scanner_bound
#print axioms kernel_one
end AspisRR.Round103
end
