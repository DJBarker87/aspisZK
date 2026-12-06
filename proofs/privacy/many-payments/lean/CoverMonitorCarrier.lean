import CoverCarrierSupport
import CoverMonitorPrefix
import CoverLawSupport

/-! The monitor is covered by the original campaign carrier: only the
folded base-oracle queries matter. This does not require candidate-union
monotonicity, nor that patched reads appear in the base-oracle carrier. -/
noncomputable section
open Classical
namespace ManySpend.PublicCampaign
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
open ManySpend.FiniteTree

open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend.PublicProvider ManySpend.FiniteLaw ManySpend.CampaignSplice
open scoped BigOperators
open PTOP.AspisPrivacyCertificate62

local notation "Wire" => ManySpend2.AspisPublication.Publication

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

variable
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit
      WalletStore WalletStore (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → Finset Bytes)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

set_option hygiene false in
local notation "D" => commonCarrier pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet U C


open ManySpend.Cover ManySpend.CampaignBound

set_option hygiene false in
local notation "MC" => monitorC r s cc p (ManySpend.CampaignBound.inline C)

 theorem monitor_common_congr (r s cc p : Nat)
    (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hs : seeds ∈ support (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    (j : Fin (n+1)) (H H' : Bytes → State) (agree : ∀ q ∈ D, H q = H' q) :
    pscheduledExecution RP env (cutoff j.val) () MC
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) =
    pscheduledExecution RP env (cutoff j.val) () MC
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H') := by
  letI : DecidableEq Bytes := Classical.decEq Bytes
  let d0 := drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds rest.outside
  have sub := monitor_inline_addresses RP env (cutoff j.val) d0 C r s cc p ()
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have own := CampaignCarrier.hybridCarrier_queries RP env
    (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other rest.outside)
    C () seeds hs j
  have cover : addresses (ManySpend.TraceFold.fold (pscheduled RP env (cutoff j.val) d0 MC ()
      RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty) ⊆ D := sub.trans own
  have core := supported_congr _ _
    (supported_addresses (ManySpend.TraceFold.fold (pscheduled RP env (cutoff j.val) d0 MC ()
      RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty))
    H H' (fun q hq => agree q (cover hq))
  rw [ManySpend.TraceFold.fold_run, ManySpend.TraceFold.fold_run] at core
  have first := ManySpend.Carrier.pscheduled_draw_congr RP env (cutoff j.val)
    (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H)
    d0 rfl rfl rfl rfl rfl rfl MC () RP.base.initial RP.base.simInitial 0 0 0
  have second := ManySpend.Carrier.pscheduled_draw_congr RP env (cutoff j.val)
    (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H')
    d0 rfl rfl rfl rfl rfl rfl MC () RP.base.initial RP.base.simInitial 0 0 0
  simp only [pscheduledExecution, drawOracle]
  simp only [drawOracle] at first second
  rw [first, second]
  convert core using 4 <;> first | rfl | exact Subsingleton.elim _ _

 theorem law_monitor_common (r s cc p : Nat) (bigC : Finset Bytes) (sub : D ⊆ bigC)
    (j : Fin (n+1))
    (test : PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () MC d)) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () MC d)) := by
  apply law_carrier_invariant_support pivot g base words layout tower ext terminal queryPoint foldPoint D bigC sub n rest wallet
  intro seeds hs H H' agree
  rw [monitor_common_congr pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet U C r s cc p seeds hs j H H' agree]

/-- The two carriers need not contain one another. Compare both to their
union; the monitored event is local to either carrier. -/
 theorem law_monitor_own_carrier (r s cc p : Nat)
    (UM : Fin (n+1) → (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → Finset Bytes)
    (j : Fin (n+1))
    (test : PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () MC d)) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint
      (commonCarrier pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet UM MC)
      n rest wallet).mass (fun d => test (pscheduledExecution RP env (cutoff j.val) () MC d)) := by
  let DM := commonCarrier pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet UM MC
  exact (law_monitor_common pivot g base words layout tower ext terminal queryPoint foldPoint
    RP env n rest wallet U C r s cc p (D ∪ DM) Finset.subset_union_left j test).trans
    (law_common_scheduled pivot g base words layout tower ext terminal queryPoint foldPoint
      RP env n rest wallet UM MC (D ∪ DM) Finset.subset_union_right j test).symm

 theorem mem_law_support (D' : Finset Bytes)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    d ∈ support (law pivot g base words layout tower ext terminal queryPoint foldPoint D' n rest wallet) ↔
    ∃ (table : ↥D' → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint),
      seeds ∈ support (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) ∧
      drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds
        (extendTable D' rest.outside table) = d := by
  rw [law, mem_support_bind]
  constructor
  · rintro ⟨table, _, hd⟩
    obtain ⟨seeds, hs, he⟩ := (mem_support_push _ _ _).mp hd
    exact ⟨table, seeds, hs, (drawOf_oracle _ _ _ _ _ _ _ _ _ _ D' n rest table seeds).symm.trans he⟩
  · rintro ⟨table, seeds, hs, he⟩
    refine ⟨table, mem_support_uniform table, (mem_support_push _ _ _).mpr ⟨seeds, hs, ?_⟩⟩
    exact (drawOf_oracle _ _ _ _ _ _ _ _ _ _ D' n rest table seeds).trans he

/-- Transfer support-wide budget assertions, including zero-weight entries.
Only the original campaign carrier is needed to determine the monitor run. -/
 theorem monitor_property_carrier (r s cc p : Nat) (D' : Finset Bytes) (j : Fin (n+1))
    (test : PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop)
    (hyp : ∀ d ∈ support (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet),
      test (pscheduledExecution RP env (cutoff j.val) () MC d)) :
    ∀ d ∈ support (law pivot g base words layout tower ext terminal queryPoint foldPoint D' n rest wallet),
      test (pscheduledExecution RP env (cutoff j.val) () MC d) := by
  intro d hd
  obtain ⟨table, seeds, hs, rfl⟩ := (mem_law_support pivot g base words layout tower ext terminal queryPoint foldPoint n rest wallet D' d).mp hd
  let H := extendTable D' rest.outside table
  let inside : ↥D → State := fun q => H q.val
  have inOwn : drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds
      (extendTable D rest.outside inside) ∈ support
      (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) :=
    (mem_law_support pivot g base words layout tower ext terminal queryPoint foldPoint n rest wallet D _).mpr
      ⟨inside,seeds,hs,rfl⟩
  have eq := monitor_common_congr pivot g base words layout tower ext terminal queryPoint foldPoint
    RP env n rest wallet U C r s cc p seeds hs j H (extendTable D rest.outside inside)
    (by intro q hq; simp only [extendTable, dif_pos hq]; rfl)
  rw [eq]
  exact hyp _ inOwn

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.monitor_common_congr
#print axioms ManySpend.PublicCampaign.law_monitor_common

#print axioms ManySpend.PublicCampaign.law_monitor_own_carrier
#print axioms ManySpend.PublicCampaign.mem_law_support
#print axioms ManySpend.PublicCampaign.monitor_property_carrier
