import E2EPortHNightDomainAverage
import E2EPortHNightCampaignProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night

open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisE2E.CostK AspisE2E.CampaignConservation
open AspisBlitzRustCampW2
open AspisE2E.PortH.Night.Sha

/-- Enlarge the sampled domain while keeping the extractor failure event,
adversary, and soundness bound. The verifier's model log remains inside
`BadExtractV` throughout. -/
theorem badExtract_slack_on_superset
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (T : Finset Bytes) (sub : domV D d adv k ⊆ T) (g : Bytes → State) :
    campaignMass T g (BadExtractV D d adv k) ≤ epsSoundSlack Q k := by
  let loss : (Bytes → State) → ℚ := fun H => mean
    (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (BadExtractV D d adv k H coins))
  unfold campaignMass
  simp only [extendWith_eq_ext]
  refine oracleDomain_bound sub loss g _ fun fallback => ?_
  have h := rust_campaign_soundness_slack D d ContractAny ContractReserve adv k Q budget fallback
  rw [← campaignMass_eq_rustCampaignMass] at h
  simpa only [campaignMass, extendWith_eq_ext, loss] using h

/-- Sample the union of the original model domain and the translated
Stage2 campaign's query-program support. The soundness event keeps its
model histories, and the full Stage2 view is sampled on the same oracle. -/
theorem stage2Domain_soundness
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (extra : Finset Bytes) (g : Bytes → State) :
    let p := stage2Campaign adv k
    let T := domV D d adv k ∪ support p ∪ extra
    campaignMass T g (BadExtractV D d adv k) ≤ epsSoundSlack Q k ∧
      (∀ H, (eval H p).1.length ≤ Q + k * 1585) ∧
      (∀ observe, mean (fun h : {q // q ∈ T} → State =>
        observe (eval (AspisRefine.Extension.extendWith T h g) p)) =
        lazyMean p (fun _ => none) observe) := by
  intro p T
  have modelSub : domV D d adv k ⊆ T := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have stageSub : support p ⊆ T := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ h)
  refine ⟨badExtract_slack_on_superset D d ContractAny ContractReserve adv k Q budget
    T modelSub g, ?_, fun observe => AspisRefine.Extension.finite_support_extension_law
      p T stageSub g observe⟩
  intro H
  obtain ⟨account, verifier⟩ := stage2Campaign_account D d ContractAny adv H k
  rw [show p = stage2Campaign adv k from rfl, account]
  exact Nat.add_le_add (budget H _) verifier

#print axioms badExtract_slack_on_superset
#print axioms stage2Domain_soundness

end AspisE2E.PortH.Night
