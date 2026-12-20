import E2EPortH3Bound
import E2EAsmGlue
import E2EPortHNightAttemptedCalls

set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.F16BoundCorollary.PortS AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue
attribute [local instance] Classical.propDecidable
variable {pool master other : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}

def owned (pool master : solana_pubkey.Pubkey) : Execution21 → Bool
  | .call ix infos _ _ _ _ _ => decide (ix.program_id = pool ∧
      ∃ a0, Slice.index_usize infos 0#usize = .ok a0 ∧ a0.key = master)
  | _ => false

theorem owner_unique {r : Execution21} (h : owned pool master r)
    (k : owned pool other r) : master = other := by
  cases r <;> simp only [owned, decide_eq_true_eq, Bool.false_eq_true] at h k
  all_goals try contradiction
  obtain ⟨_, a, ha, rfl⟩ := h
  obtain ⟨_, b, hb, rfl⟩ := k
  cases Result.ok_injective (ha.symm.trans hb)
  rfl

theorem owner_pool {r : Execution21} (h : owned pool master r) : atProgram pool r := by
  cases r <;> simp [owned, atProgram] at *
  exact h.1

theorem projected_owned (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    {r : Execution21} (h : rootToEvent pool master masterBytes r ≠ none) :
    owned pool master r := by
  cases r with
  | atom | seq => simp [rootToEvent] at h
  | call ix infos sg b a ok body =>
    simp only [owned, decide_eq_true_eq]
    by_cases hp : ix.program_id = pool
    · refine ⟨hp, ?_⟩
      by_cases hd : RootDepositWitness pool master infos ix.data.slice
      · obtain ⟨_, _, ma, _, _, _, _, hi, hk, _⟩ := hd
        exact ⟨ma, hi, hk⟩
      by_cases ht : RootTerminalWitness pool masterBytes infos ix.data.slice
      · obtain ⟨_, _, hl, _, he⟩ := ht
        obtain ⟨ma, hi, hb⟩ := MasterBytes.load_terminal_master_key_bytes pool infos ix.data.slice _ hl
        rw [he] at hb
        exact ⟨ma, hi, key_eq_of_to_bytes bytesRow hb hMB⟩
      simp [rootToEvent, hp, hd, ht] at h
    · simp [rootToEvent, hp] at h

theorem inserted_owned (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    {r : Execution21} {sp ev} (h : LeafEventFromRootBoundS sp pool master masterBytes r ev) :
    owned pool master r := by
  obtain ⟨_, ix, infos, sg, b, a, ok, body, rfl, hp, hw⟩ := h
  simp only [owned, decide_eq_true_eq]
  refine ⟨hp, ?_⟩
  cases ev
  · obtain ⟨_, _, _, _, _, _, ma, _, _, _, hi, hk, _⟩ := hw
    exact ⟨ma, hi, hk⟩
  all_goals
    obtain ⟨_, _, _, _, _, _, _, hl, he, _⟩ := hw
    obtain ⟨ma, hi, hb⟩ := MasterBytes.load_terminal_master_key_bytes pool infos ix.data.slice _ hl
    rw [he] at hb
    exact ⟨ma, hi, key_eq_of_to_bytes bytesRow hb hMB⟩

#print axioms owner_unique
#print axioms projected_owned
#print axioms inserted_owned

def committedRoots (ts : List ObservedTransaction13) : List Execution21 :=
  ts.flatMap fun t => if t.1.committed then t.1.instructions else []

def billed (pool master : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) : Nat :=
  ((committedRoots ts).filter (owned pool master)).length

private theorem partition_bound (ms : List solana_pubkey.Pubkey) (nd : ms.Nodup)
    (rs : List Execution21) (p : Execution21 → Bool)
    (covers : ∀ m ∈ ms, ∀ r, owned pool m r → p r) :
    (ms.map fun m => (rs.filter (owned pool m)).length).sum ≤ (rs.filter p).length := by
  induction ms generalizing p with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have rem := ih tail (fun r => p r && !owned pool m r) (by
      intro n hn r hr
      exact Bool.and_eq_true_iff.mpr ⟨covers n (by simp [hn]) r hr, by
        simp only [Bool.not_eq_true']
        cases he : owned pool m r with
        | false => rfl
        | true => exact False.elim (fresh ((owner_unique he hr).symm ▸ hn))⟩)
    rw [List.map_cons, List.sum_cons]
    refine (Nat.add_le_add_left rem _).trans ?_
    clear rem ih
    induction rs with
    | nil => simp
    | cons r rs ih =>
      by_cases h : owned pool m r
      · simp [List.filter_cons, h, covers m (by simp) r h] at *
        omega
      · cases hp : p r <;> simp [List.filter_cons, h, hp] <;> omega

theorem campaign_billing (ms : List solana_pubkey.Pubkey) (nd : ms.Nodup)
    (ts : List ObservedTransaction13) :
    (ms.map fun m => billed pool m ts).sum ≤
      ((committedRoots ts).filter (atProgram pool)).length :=
  partition_bound (pool := pool) ms nd (committedRoots ts) (atProgram pool)
    (fun _ _ _ h => owner_pool h)

#print axioms campaign_billing
end AspisE2E.HarvestCache
