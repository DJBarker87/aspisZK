import MultiCarrier
import CoverMonitorCarrier

/-! Carrier invariance of scheduled and monitored executions on `MultiCampaign.law`:
* `law_carrier_invariant_support`, `law_common_scheduled`
* `law_monitor_common`, `law_monitor_own_carrier`, `monitor_property_carrier` -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRplTr

open V1Close
open ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.Cover ManySpend.CampaignBound
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

attribute [local irreducible] callDraw callStore tapeExpect simLaw Finset.univ Fintype.card

local notation "Wire" => ManySpend2.AspisPublication.Publication

section CarrierInvariance

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)

theorem law_carrier_invariant_support (smallC bigC : Finset Bytes) (sub : smallC ⊆ bigC) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (event : Draw Unit Bytes State (Multi.TableSeed P) → Prop)
    (local_ : ∀ seeds ∈ support (tapeLaw (Multi.tableSeedLaw P wallet) n),
      ∀ H H' : Bytes → State, (∀ q ∈ smallC, H q = H' q) →
      (event (MultiCampaign.drawOracle P n rest seeds H) ↔
       event (MultiCampaign.drawOracle P n rest seeds H'))) :
    (MultiCampaign.law P smallC n rest wallet).mass event =
    (MultiCampaign.law P bigC n rest wallet).mass event := by
  rw [MultiCampaign.law_mass, MultiCampaign.law_mass]
  simp only [MultiCampaign.drawOf_oracle, ← expectation_tapeLaw]
  rw [← expectation_average, ← expectation_average]
  apply expectation_congr_support
  intro seeds hs
  have key := average_extend_split bigC smallC sub rest.outside
    (fun H => indicator (event (MultiCampaign.drawOracle P n rest seeds H)))
  have hloc : ∀ (out : Outside bigC smallC → State) (inside : ↥smallC → State),
      event (MultiCampaign.drawOracle P n rest seeds
        (extendTable smallC (outsideTable bigC smallC rest.outside out) inside)) ↔
      event (MultiCampaign.drawOracle P n rest seeds
        (extendTable smallC rest.outside inside)) := by
    intro out inside
    exact local_ seeds hs _ _ (by intro q hq; simp only [extendTable, dif_pos hq])
  simp only [hloc, average_const] at key
  convert key.symm using 3

variable {SimSample : Type}
variable (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
    WalletStore WalletStore (Multi.TableSeed P) PC50 SimSample)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (Multi.TableSeed P))
    (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → Multi.TableSeed P) → Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

theorem common_scheduled_congr
    (seeds : Fin n → Multi.TableSeed P)
    (hs : seeds ∈ support (tapeLaw (Multi.tableSeedLaw P wallet) n))
    (j : Fin (n+1)) (H H' : Bytes → State)
    (agree : ∀ q ∈ MultiCampaign.commonCarrier P RP env n rest wallet U C, H q = H' q) :
    pscheduledExecution RP env (cutoff j.val) () C
      (MultiCampaign.drawOracle P n rest seeds H) =
    pscheduledExecution RP env (cutoff j.val) () C
      (MultiCampaign.drawOracle P n rest seeds H') := by
  have h := CampaignCarrier.hybrid_receipt_restrict RP env
    (tapeLaw (Multi.tableSeedLaw P wallet) n)
    U (fun j => cutoff j.val)
    (fun other => MultiCampaign.drawOracle P n rest other rest.outside)
    C () seeds hs j rest.outside H
  have h' := CampaignCarrier.hybrid_receipt_restrict RP env
    (tapeLaw (Multi.tableSeedLaw P wallet) n)
    U (fun j => cutoff j.val)
    (fun other => MultiCampaign.drawOracle P n rest other rest.outside)
    C () seeds hs j rest.outside H'
  have tables : (fun q : ↥(MultiCampaign.commonCarrier P RP env n rest wallet U C) => H q.val) =
      (fun q : ↥(MultiCampaign.commonCarrier P RP env n rest wallet U C) => H' q.val) := by
    funext q
    exact agree q.val q.property
  unfold MultiCampaign.commonCarrier at tables
  dsimp only at h h'
  rw [tables] at h
  have result := h.symm.trans h'
  simp only [pscheduledExecution, MultiCampaign.drawOracle] at result ⊢
  convert result using 4 <;> first | rfl | exact Subsingleton.elim _ _

theorem law_common_scheduled (bigC : Finset Bytes)
    (sub : MultiCampaign.commonCarrier P RP env n rest wallet U C ⊆ bigC) (j : Fin (n+1))
    (test : PRun AspisRR.Public ManySpend.Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (MultiCampaign.law P (MultiCampaign.commonCarrier P RP env n rest wallet U C) n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () C d)) =
    (MultiCampaign.law P bigC n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () C d)) := by
  apply law_carrier_invariant_support P (MultiCampaign.commonCarrier P RP env n rest wallet U C) bigC sub n rest wallet
  intro seeds hs H H' agree
  rw [common_scheduled_congr P RP env n rest wallet U C seeds hs j H H' agree]

theorem monitor_common_congr (r s cc p : Nat)
    (seeds : Fin n → Multi.TableSeed P)
    (hs : seeds ∈ support (tapeLaw (Multi.tableSeedLaw P wallet) n))
    (j : Fin (n+1)) (H H' : Bytes → State)
    (agree : ∀ q ∈ MultiCampaign.commonCarrier P RP env n rest wallet U C, H q = H' q) :
    pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C))
      (MultiCampaign.drawOracle P n rest seeds H) =
    pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C))
      (MultiCampaign.drawOracle P n rest seeds H') := by
  letI : DecidableEq Bytes := Classical.decEq Bytes
  let MC := monitorC r s cc p (ManySpend.CampaignBound.inline C)
  let d0 := MultiCampaign.drawOracle P n rest seeds rest.outside
  have sub := monitor_inline_addresses RP env (cutoff j.val) d0 C r s cc p ()
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have own := CampaignCarrier.hybridCarrier_queries RP env
    (tapeLaw (Multi.tableSeedLaw P wallet) n)
    U (fun j => cutoff j.val)
    (fun other => MultiCampaign.drawOracle P n rest other rest.outside)
    C () seeds hs j
  have cover : addresses (ManySpend.TraceFold.fold (pscheduled RP env (cutoff j.val) d0 MC ()
      RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty) ⊆
      MultiCampaign.commonCarrier P RP env n rest wallet U C := sub.trans own
  have core := supported_congr _ _
    (supported_addresses (ManySpend.TraceFold.fold (pscheduled RP env (cutoff j.val) d0 MC ()
      RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty))
    H H' (fun q hq => agree q (cover hq))
  rw [ManySpend.TraceFold.fold_run, ManySpend.TraceFold.fold_run] at core
  have first := ManySpend.Carrier.pscheduled_draw_congr RP env (cutoff j.val)
    (MultiCampaign.drawOracle P n rest seeds H)
    d0 rfl rfl rfl rfl rfl rfl MC () RP.base.initial RP.base.simInitial 0 0 0
  have second := ManySpend.Carrier.pscheduled_draw_congr RP env (cutoff j.val)
    (MultiCampaign.drawOracle P n rest seeds H')
    d0 rfl rfl rfl rfl rfl rfl MC () RP.base.initial RP.base.simInitial 0 0 0
  simp only [pscheduledExecution, MultiCampaign.drawOracle]
  simp only [MultiCampaign.drawOracle] at first second
  rw [first, second]
  convert core using 4 <;> first | rfl | exact Subsingleton.elim _ _

theorem law_monitor_common (r s cc p : Nat) (bigC : Finset Bytes)
    (sub : MultiCampaign.commonCarrier P RP env n rest wallet U C ⊆ bigC)
    (j : Fin (n+1))
    (test : PRun AspisRR.Public ManySpend.Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (MultiCampaign.law P (MultiCampaign.commonCarrier P RP env n rest wallet U C) n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d)) =
    (MultiCampaign.law P bigC n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d)) := by
  apply law_carrier_invariant_support P (MultiCampaign.commonCarrier P RP env n rest wallet U C) bigC sub n rest wallet
  intro seeds hs H H' agree
  rw [monitor_common_congr P RP env n rest wallet U C r s cc p seeds hs j H H' agree]

theorem law_monitor_own_carrier (r s cc p : Nat)
    (UM : Fin (n+1) → (Fin n → Multi.TableSeed P) → Finset Bytes)
    (j : Fin (n+1))
    (test : PRun AspisRR.Public ManySpend.Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (MultiCampaign.law P (MultiCampaign.commonCarrier P RP env n rest wallet U C) n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d)) =
    (MultiCampaign.law P
      (MultiCampaign.commonCarrier P RP env n rest wallet UM (monitorC r s cc p (ManySpend.CampaignBound.inline C)))
      n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d)) := by
  let D := MultiCampaign.commonCarrier P RP env n rest wallet U C
  let DM := MultiCampaign.commonCarrier P RP env n rest wallet UM (monitorC r s cc p (ManySpend.CampaignBound.inline C))
  exact (law_monitor_common P RP env n rest wallet U C r s cc p (D ∪ DM) Finset.subset_union_left j test).trans
    (law_common_scheduled P RP env n rest wallet UM (monitorC r s cc p (ManySpend.CampaignBound.inline C)) (D ∪ DM) Finset.subset_union_right j test).symm

theorem mem_law_support (D' : Finset Bytes)
    (d : Draw Unit Bytes State (Multi.TableSeed P)) :
    d ∈ support (MultiCampaign.law P D' n rest wallet) ↔
    ∃ (table : ↥D' → State) (seeds : Fin n → Multi.TableSeed P),
      seeds ∈ support (tapeLaw (Multi.tableSeedLaw P wallet) n) ∧
      MultiCampaign.drawOracle P n rest seeds (extendTable D' rest.outside table) = d := by
  rw [MultiCampaign.law, mem_support_bind]
  constructor
  · rintro ⟨table, _, hd⟩
    obtain ⟨seeds, hs, he⟩ := (mem_support_push _ _ _).mp hd
    exact ⟨table, seeds, hs, (MultiCampaign.drawOf_oracle P D' n rest table seeds).symm.trans he⟩
  · rintro ⟨table, seeds, hs, he⟩
    refine ⟨table, mem_support_uniform table, (mem_support_push _ _ _).mpr ⟨seeds, hs, ?_⟩⟩
    exact (MultiCampaign.drawOf_oracle P D' n rest table seeds).trans he

theorem monitor_property_carrier (r s cc p : Nat) (D' : Finset Bytes) (j : Fin (n+1))
    (test : PRun AspisRR.Public ManySpend.Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop)
    (hyp : ∀ d ∈ support (MultiCampaign.law P (MultiCampaign.commonCarrier P RP env n rest wallet U C) n rest wallet),
      test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d)) :
    ∀ d ∈ support (MultiCampaign.law P D' n rest wallet),
      test (pscheduledExecution RP env (cutoff j.val) () (monitorC r s cc p (ManySpend.CampaignBound.inline C)) d) := by
  intro d hd
  let D := MultiCampaign.commonCarrier P RP env n rest wallet U C
  obtain ⟨table, seeds, hs, rfl⟩ := (mem_law_support P n rest wallet D' d).mp hd
  let H := extendTable D' rest.outside table
  let inside : ↥D → State := fun q => H q.val
  have inOwn : MultiCampaign.drawOracle P n rest seeds (extendTable D rest.outside inside) ∈
      support (MultiCampaign.law P D n rest wallet) :=
    (mem_law_support P n rest wallet D _).mpr ⟨inside, seeds, hs, rfl⟩
  have eq := monitor_common_congr P RP env n rest wallet U C r s cc p seeds hs j H
    (extendTable D rest.outside inside)
    (by intro q hq; unfold extendTable; rw [dif_pos hq])
  rw [eq]
  exact hyp _ inOwn

end CarrierInvariance
end ManySpend.MultiRplTr
end
