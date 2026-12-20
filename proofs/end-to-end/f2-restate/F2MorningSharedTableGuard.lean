import F2MorningSharedTableLaw
import F2MorningSeedSupport

/-! Support-quantified frozen drawer premises carry over to the
exact shared transcript law by literal support inclusion. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall HonestCall.Rev2 ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.AspisPrivacyCertificate50P
open AspisRR.Table AspisRR.TableB4

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)

theorem sharedTableSeedLaw_support_subset (wallet : Law PC50) :
    ∀ seed ∈ (sharedTableSeedLaw rows serialize wallet).weights.map Prod.fst,
      seed ∈ (Multi.tableSeedLaw (MultiTable.protocols rows) wallet).weights.map Prod.fst := by
  intro seed hs
  rw [sharedTableSeedLaw, law_mem_bind_iff] at hs
  obtain ⟨real, hr, hs⟩ := hs
  rw [law_mem_bind_iff] at hs
  obtain ⟨sim, hc, hs⟩ := hs
  obtain ⟨t, ht, rfl⟩ := (law_mem_push_iff _ _ _).mp hs
  unfold Multi.tableSeedLaw
  refine (law_mem_bind_iff _ _ _).mpr ⟨real, hr, (law_mem_bind_iff _ _ _).mpr ⟨sim, hc, ?_⟩⟩
  refine (law_mem_push_iff _ _ _).mpr ⟨t, law_mem_pi_of_coordinates _ _ _ _ ?_, rfl⟩
  intro r
  exact rootTape_mem_original (multiRowParams rows serialize r) (t r)

theorem sharedTableLaw_support_subset
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50) :
    ∀ d ∈ (sharedTableLaw rows serialize D n rest wallet).weights.map Prod.fst,
      d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) D n rest wallet).weights.map Prod.fst := by
  intro d hd
  rw [sharedTableLaw, law_mem_bind_iff] at hd
  obtain ⟨table, ht, hd⟩ := hd
  rw [law_mem_bind_iff] at hd
  obtain ⟨real, hr, hd⟩ := hd
  obtain ⟨sim, hs, rfl⟩ := (law_mem_push_iff _ _ _).mp hd
  unfold MultiRpl.lawInd
  refine (law_mem_bind_iff _ _ _).mpr ⟨table, ht, (law_mem_bind_iff _ _ _).mpr ⟨real, hr, ?_⟩⟩
  exact (law_mem_push_iff _ _ _).mpr ⟨sim, (law_mem_tape_iff _ n _).mpr
    (fun i => sharedTableSeedLaw_support_subset rows serialize wallet _ ((law_mem_tape_iff _ n _).mp hs i)), rfl⟩

#print axioms sharedTableSeedLaw_support_subset
#print axioms sharedTableLaw_support_subset
end AspisE2E.F2Morning
