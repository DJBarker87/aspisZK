import E2EHarvestRosterWire
set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestTransport
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.HarvestCache (Prog Log runP billed committedRoots)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.poseidonPermutation

/-- Limit the reduction separately per key. An unrelated candidate that
exhausts its share cannot consume any other key's search allowance. -/
def capped (n : Nat) (p : Prog Unit) : Prog Unit :=
  bind (HarvestLimit.limit n p) fun _ => .done ()

theorem capped_log (n : Nat) (p : Prog Unit) :
    (runP (capped n p)).1 = (runP p).1.take n := by
  simp only [runP,capped,eval_bind,HarvestLimit.exact_view,eval,List.append_nil]

theorem capped_batch (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (f : solana_pubkey.Pubkey → Prog Unit) (ms : List solana_pubkey.Pubkey) :
    let log := (runP (bareBatch (fun m => capped (69 * billed pool m ts) (f m)) ms)).1
    log.length ≤ 69 * (ms.map (fun m => billed pool m ts)).sum ∧
    ∀ m ∈ ms, (runP (f m)).1.length ≤ 69 * billed pool m ts → (runP (f m)).1 ⊆ log := by
  induction ms with
  | nil => exact ⟨by simp [bareBatch,runP,eval],fun _ h => nomatch h⟩
  | cons m ms ih =>
    dsimp only at ih ⊢
    have step := capped_log (69 * billed pool m ts) (f m)
    unfold runP at step ih ⊢
    simp only [bareBatch,eval_bind,step,List.length_append,List.length_take,
      List.map_cons,List.sum_cons,Nat.mul_add]
    refine ⟨Nat.add_le_add (min_le_left _ _) ih.1,?_⟩
    intro k hk fit x hx
    rcases List.mem_cons.mp hk with rfl | mem
    · rw [List.take_of_length_le fit]
      exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih.2 k mem fit hx)

theorem capped_total (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (f : solana_pubkey.Pubkey → Prog Unit) (ms : List solana_pubkey.Pubkey) :
    let log := (runP (bareBatch (fun m => capped (69 * billed pool m ts) (f m)) ms.dedup)).1
    log.length ≤ 69 * ((committedRoots ts).filter (atProgram pool)).length ∧
    ∀ m ∈ ms, (runP (f m)).1.length ≤ 69 * billed pool m ts → (runP (f m)).1 ⊆ log := by
  have step := capped_batch pool ts f ms.dedup
  exact ⟨step.1.trans (Nat.mul_le_mul_left _ (HarvestCache.campaign_billing ms.dedup
    (List.nodup_dedup _) ts)), fun m hm => step.2 m (List.mem_dedup.mpr hm)⟩

#print axioms capped_total
end AspisE2E.HarvestTransport
