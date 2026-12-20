import E2EHarvestBilling

set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls

theorem suffix_charge (rate : Nat) {pool m : solana_pubkey.Pubkey}
    {ts tail : List ObservedTransaction13} (suffix : tail <:+ ts)
    (live : 0 < billed pool m tail) :
    1 + rate * billed pool m tail ≤ (rate + 1) * billed pool m ts := by
  obtain ⟨pref, rfl⟩ := suffix
  simp only [billed, committedRoots, List.flatMap_append, List.filter_append, List.length_append] at *
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  omega

theorem campaign_charge (rate : Nat) {pool : solana_pubkey.Pubkey}
    (ts : List ObservedTransaction13) (ms : List solana_pubkey.Pubkey) (nd : ms.Nodup)
    (cost : solana_pubkey.Pubkey → Nat)
    (bounds : ∀ m ∈ ms, ∃ tail, tail <:+ ts ∧ 0 < billed pool m tail ∧
      cost m ≤ 1 + rate * billed pool m tail) :
    (ms.map cost).sum ≤ (rate + 1) * ((committedRoots ts).filter (atProgram pool)).length := by
  refine LE.le.trans ?_ (Nat.mul_le_mul_left (rate + 1) (campaign_billing (pool := pool) ms nd ts))
  clear nd
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨tail, hs, hl, hc⟩ := bounds m (by simp)
    have h := hc.trans (suffix_charge rate hs hl)
    have t := ih (fun n hn => bounds n (List.mem_cons_of_mem _ hn))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add h t

#print axioms suffix_charge
#print axioms campaign_charge
end AspisE2E.HarvestCache
