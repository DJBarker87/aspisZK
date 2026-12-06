import AspisRR168Coins
import AspisRR168Budgets
import AspisRR165TerminalEnd
import AspisRR168OperationalS7Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Fixed.inputs Fixed.readAll Fixed.sample Fixed.callCode

/-- Private coins are drawn once as a uniform pair and consumed at calls 0 and 1.
No seed is an argument to the public adversary. -/
def campaign (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game sample code (fun _ => coins) (fun _ => coins)
      (Fixed.adv f) 0 [] [] 0 Fixed.initial)

def T (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :=
  campaign coins (Round158.acceptedInput D) D

def address (coins : Fin coinCount) := Fixed.address (expand (decodeCoins coins))

/-- Exact trace identity, including honest writes, issued inputs and verifier. -/
theorem campaign_eq (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign coins f D = Fixed.campaign (expand (decodeCoins coins)) f D := by
  simpa only [campaign,Fixed.campaign,VisitTrace.experiment,Fixed.adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,Round154.Toy.finish_eq] using
    Round168OperationalS7Core.constant_tape coinCount coins sample code
      (Fixed.sample (expand (decodeCoins coins))) (Fixed.callCode (expand (decodeCoins coins)))
      (fun _ => rfl) rfl
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      Fixed.initial Fixed.probe (Round155.fallback Round155.fixedPublic) f

theorem honest (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified code (run H (campaign coins f D)).2.2.2 := by
  rw [campaign_eq]
  exact ⟨classified,(Fixed.honest (expand (decodeCoins coins)) f D H).2⟩

theorem budget (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign coins f D))).1 ≤ Fixed.Q := by
  rw [campaign_eq]
  exact Fixed.budget (expand (decodeCoins coins)) f D H

theorem hashBudget (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign coins f D))).2.1.hashCalls ≤ 1 := by
  rw [campaign_eq]
  exact (Fixed.hashBudget (expand (decodeCoins coins)) f D H).2

theorem samplerTotal (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign coins f D) = Fixed.Q_S := by
  rw [campaign_eq]
  exact Fixed.samplerTotal (expand (decodeCoins coins)) f D H

theorem fresh_inventory (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (campaign coins f D) Fixed.N (address coins) Fixed.coord := by
  rw [campaign_eq]
  exact Fixed.fresh_inventory (expand (decodeCoins coins)) f D

/-- Every current premise of the terminal-only consumer, on this single campaign. -/
theorem current_premises (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed coinCount (Round89.cellCount 18+75) code ∧
    ConditionalTableLawFixed (Round47.simulator runs) coinCount code ∧
    Round71.SourceOpeningBudget code ∧
    (∀ H, Round95.HonestRunsClassified code (run H (T coins D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T coins D))).1 ≤ Fixed.Q) ∧
    (∀ H, (eval H (erase (T coins D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T coins D) = Fixed.Q_S) ∧
    Round165.TerminalOnly.TerminalMissingTarget (T coins D) D 1 ∧
    Round160.FreshSaltInventory (T coins D) Fixed.N (address coins) Fixed.coord ∧
    OutsideTarget (T coins D) D 1 :=
  ⟨provider,conditionalLaw,sourceBudget,honest coins _ D,budget coins _ D,
    hashBudget coins _ D,samplerTotal coins _ D,Toy.mass_le_one _ _,
    fresh_inventory coins _ D,Toy.mass_le_one _ _⟩

#print axioms campaign_eq
#print axioms honest
#print axioms budget
#print axioms hashBudget
#print axioms samplerTotal
#print axioms fresh_inventory
#print axioms current_premises
end AspisRR.Round168
end
