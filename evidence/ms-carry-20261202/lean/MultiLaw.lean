import MultiSeed
import PublicCampaignSelected

noncomputable section
open Classical
namespace ManySpend.MultiCampaign
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
abbrev Seed := Multi.TableSeed P

structure Rest where
  outside : Bytes → State
  own : Nat → Seed P
  tailSeed : Seed P

def seedAt {n : Nat} (fallback : Seed P) (seeds : Fin n → Seed P) (i : Nat) : Seed P :=
  if hi : i < n then seeds ⟨i,hi⟩ else fallback

def drawOf (D : Finset Bytes) (n : Nat) (rest : Rest P)
    (table : ↥D → State) (seeds : Fin n → Seed P) : Draw Unit Bytes State (Seed P) where
  family := ()
  oracle := fun q => if hq : q ∈ D then table ⟨q,hq⟩ else rest.outside q
  samplerCoins := seedAt P rest.tailSeed seeds
  codeCoins := seedAt P rest.tailSeed seeds
  simSamplerCoins := seedAt P rest.tailSeed seeds
  simCodeCoins := seedAt P rest.tailSeed seeds
  ownCoins := rest.own

/-- One shared finite oracle and independent ordinal seeds. Each ordinal's
seed has common wallet coins and all statement-specific public tapes. -/
def law (D : Finset Bytes) (n : Nat) (rest : Rest P) (wallet : Law PC50) :
    Law (Draw Unit Bytes State (Seed P)) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    push (tapeLaw (Multi.tableSeedLaw P wallet) n) (drawOf P D n rest table))

theorem law_mass (D : Finset Bytes) (n : Nat) (rest : Rest P) (wallet : Law PC50)
    (event : Draw Unit Bytes State (Seed P) → Prop) :
    (law P D n rest wallet).mass event =
      average (fun table : ↥D → State =>
        tapeExpect (expectation (Multi.tableSeedLaw P wallet)) n
          (fun seeds => indicator (event (drawOf P D n rest table seeds)))) := by
  rw [law,mass_expectation,expectation_bind,expectation_uniform]
  congr 1
  funext table
  rw [expectation_push,expectation_tapeLaw]

theorem law_selected (D : Finset Bytes) (n : Nat) (rest : Rest P) (wallet : Law PC50) (k : Fin n)
    (event : Draw Unit Bytes State (Seed P) → Prop) :
    (law P D n rest wallet).mass event =
      expectation (uniformLaw (↥D → State)) (fun table =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun other =>
          expectation (Multi.tableSeedLaw P wallet) (fun selected =>
            indicator (event (drawOf P D n rest table (replaceSeed other k selected)))))) := by
  rw [law,mass_expectation,expectation_bind]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  rw [expectation_push]
  exact tapeLaw_selected _ n k _

/-- Selected ordinal replacement is the existing joint real/simulator splice. -/
theorem draw_replace (D : Finset Bytes) (n : Nat) (rest : Rest P) (table : ↥D → State)
    (other : Fin n → Seed P) (k : Fin n) (selected : Seed P) :
    drawOf P D n rest table (replaceSeed other k selected) =
      CampaignSplice.replaceSimulators
        (CampaignSplice.replaceSelected (drawOf P D n rest table other) k.val selected selected)
        (seedAt P rest.tailSeed (replaceSeed other k selected))
        (seedAt P rest.tailSeed (replaceSeed other k selected)) := by
  have seedEq : seedAt P rest.tailSeed (replaceSeed other k selected) =
      fun i => if i = k.val then selected else seedAt P rest.tailSeed other i := by
    funext i
    by_cases hi : i < n
    · by_cases hk : i = k.val
      · subst i
        simp [seedAt,replaceSeed]
      · have hfin : (⟨i,hi⟩ : Fin n) ≠ k := fun h => hk (congrArg Fin.val h)
        simp [seedAt,hi,replaceSeed,hk,hfin]
    · have hk : i ≠ k.val := fun h => hi (h ▸ k.isLt)
      simp [seedAt,hi,hk]
  unfold drawOf CampaignSplice.replaceSimulators CampaignSplice.replaceSelected
  congr 1 <;> exact seedEq

/-- The entire reached prefix is independent of all selected-ordinal seeds.
Thus its adaptive statement choice cannot bias that ordinal's tape marginal. -/
theorem prefix_selected {Sample SimSample : Type}
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit WalletStore WalletStore (Seed P) Sample SimSample)
    (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend2.AspisPublication.Publication
      Bytes State Unit (Seed P))
    (D : Finset Bytes) (n : Nat) (rest : Rest P) (table : ↥D → State)
    (other : Fin n → Seed P) (k : Fin n) (selected : Seed P)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit) :
    let d := drawOf P D n rest table other
    (CampaignSplice.seek RP env (fun _ => .real) k.val
      (drawOf P D n rest table (replaceSeed other k selected)) C ()
      RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty =
    (CampaignSplice.seek RP env (fun _ => .real) k.val d C ()
      RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty := by
  dsimp only
  rw [draw_replace]
  exact CampaignSplice.prefix_receipt_joint RP env k.val _ selected selected _ _ C ()

end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiCampaign.law_mass
#print axioms ManySpend.MultiCampaign.law_selected
#print axioms ManySpend.MultiCampaign.draw_replace
#print axioms ManySpend.MultiCampaign.prefix_selected
