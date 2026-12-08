import R2LEffectsSharedProvider
import R2LEffectsCallerKeys
import R2LEffectsOSContract

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.R2L
open aspis_prover.state_only_entropy
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Lexicographic rank of a shared entropy cursor over the 8 × 16 draw grid. -/
def cursorRank (s : SharedCursor) : Nat := 16 * s.attempt + s.draw

/-- Every single cursor step (accepted or rejected/errored) strictly increases
cursorRank and increments the total fill count by 1. -/
theorem sharedNext_rank_strict (s : SharedCursor) (accepted : Prop)
    [Decidable accepted] (hdraw : s.draw < 16) :
    cursorRank s < cursorRank (sharedNext s accepted) ∧
    (sharedNext s accepted).fills = s.fills + 1 := by
  unfold cursorRank sharedNext
  split <;> dsimp only <;> omega

/-- The lexicographic rank uniquely determines (attempt, draw) on Fin 8 × Fin 16. -/
theorem cursorRank_injective_on_draws (k1 k2 : Fin 8) (j1 j2 : Fin 16)
    (heq : 16 * k1.val + j1.val = 16 * k2.val + j2.val) :
    k1 = k2 ∧ j1 = j2 := by
  have hk : k1.val = k2.val := by omega
  have hj : j1.val = j2.val := by omega
  exact ⟨Fin.ext hk, Fin.ext hj⟩

/-- Every successful 64-byte callEntropy.fill at cursor (k, j, n) writes the
exact two named PC50 mask coordinates (k, .root j) and (k, .saltSeed j). -/
theorem fill_consumes_named_coords (pc : PC50)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (ready : available k j = true) :
    (callEntropy available failure).fill (pc, ⟨k.val, j.val, n⟩) buffer =
      ok (.Ok (),
        (pc, sharedNext ⟨k.val, j.val, n⟩
          (nonzero (pc (k, .root j)) ∧ nonzero (pc (k, .saltSeed j)))),
        (sourcePair (pc (k, .root j)) (pc (k, .saltSeed j))).to_slice) :=
  call_fill_success pc available failure k j n buffer size ready

/-- The two coordinates read by a fill are distinct from each other and from
every caller-key nonce coordinate. -/
theorem fill_coords_disjoint_from_nonces (k k' : Fin 8) (j : Fin 16) :
    ((k, CoinField50.root j) : CoinCoord50) ≠ (k, CoinField50.saltSeed j) ∧
    ((k, CoinField50.root j) : CoinCoord50) ≠ (k', CoinField50.nonce) ∧
    ((k, CoinField50.saltSeed j) : CoinCoord50) ≠ (k', CoinField50.nonce) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Every returning callEntropy.fill (whether Ok or Err) preserves the immutable
PC50 tape, stays within the 8 × 16 grid, strictly increases cursorRank, and
increments fills by 1. -/
theorem fill_advances_cursor_strict (pc : PC50)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (s : SharedCursor) (buffer : Slice U8)
    (res : core.result.Result Unit getrandom_1.error.Error)
    (pc' : PC50) (s' : SharedCursor) (out : Slice U8)
    (returned : (callEntropy available failure).fill (pc, s) buffer = ok (res, (pc', s'), out)) :
    pc' = pc ∧ s.attempt < 8 ∧ s.draw < 16 ∧ cursorRank s < cursorRank s' ∧ s'.fills = s.fills + 1 := by
  unfold callEntropy sharedEntropy at returned
  dsimp only at returned
  split at returned
  · rename_i hk
    split at returned
    · rename_i hj
      split at returned
      · rename_i hsize
        split at returned
        · simp only [bind_ok, uncurry_apply_pair] at returned
          cases Result.ok_injective returned
          have hstep := sharedNext_rank_strict s
            (nonzero ((coinsOf50 pc ⟨s.attempt, hk⟩).2 ⟨s.draw, hj⟩).1 ∧
             nonzero ((coinsOf50 pc ⟨s.attempt, hk⟩).2 ⟨s.draw, hj⟩).2) hj
          exact ⟨rfl, hk, hj, hstep.1, hstep.2⟩
        · simp only [bind_ok, uncurry_apply_pair] at returned
          cases Result.ok_injective returned
          have hstep := sharedNext_rank_strict s False hj
          exact ⟨rfl, hk, hj, hstep.1, hstep.2⟩
      · obtain ⟨_, hfail, _⟩ := I1.bind_returns _ _ _ returned
        exact absurd hfail Aeneas.Std.fail_not_ok
    · obtain ⟨_, hfail, _⟩ := I1.bind_returns _ _ _ returned
      exact absurd hfail Aeneas.Std.fail_not_ok
  · obtain ⟨_, hfail, _⟩ := I1.bind_returns _ _ _ returned
    exact absurd hfail Aeneas.Std.fail_not_ok

/-- Full attempt-level cursor bookkeeping: under ProviderReady at attempt k,
the provider reads nonce coordinate (k, .nonce) from sourceCallerKeys, executes
getSecretsDetailed on (coinsOf50 pc k), advances fills by detailed.2.length,
and on success lands at ProviderReady (k + 1) with cursorRank strictly raised
from 16 * k to 16 * (k + 1). -/
theorem provider_attempt_cursor_bookkeeping (platform : I1.PlatformWord64)
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (ki : Usize) (n : Nat)
    (order : ki = self.entered)
    (keysEq : self.keys = sourceCallerKeys pc)
    (enteredEq : self.entered.val = k.val)
    (cursorEq : self.entropy = (pc, ⟨k.val, 0, n⟩)) :
    let detailed := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
    let nextSelf := { self with
      entered := Usize.wrapping_add self.entered 1#usize
      entropy := (pc, sharedFinish ⟨k.val, 0, n⟩ detailed.1 detailed.2.length) }
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      (callEntropy available failure) self ki =
      ok (providerEntropyResult (encodeEntropy wrap32 detailed.1), nextSelf) ∧
    nextSelf.entropy.1 = pc ∧
    nextSelf.entropy.2.fills = n + detailed.2.length ∧
    (∀ secret, detailed.1 = .ok secret →
      ProviderReady nextSelf pc (k.val + 1) ∧
      cursorRank ⟨k.val, 0, n⟩ < cursorRank nextSelf.entropy.2) := by
  have hki : ki.val < 8 := by rw [order, enteredEq]; exact k.isLt
  have hidx : Array.index_usize self.keys ki = ok (sourceState (coinsOf50 pc k).1) := by
    rw [keysEq]
    have h := source_caller_keys_index pc ki hki
    have hfin : (⟨ki.val, hki⟩ : Fin 8) = k := Fin.ext (by
      change ki.val = k.val
      rw [order, enteredEq])
    simpa only [hfin] using h
  have href := publication_shared_provider_refines self pc available failure
    wrap32 wrap64 row32 row64 k ki n order hidx cursorEq
  refine ⟨href, rfl, ?_, ?_⟩
  · exact shared_finish_fills ⟨k.val, 0, n⟩ _ _
  · intro secret hok
    have hready : ProviderReady self pc k.val := ⟨enteredEq, n, cursorEq⟩
    have hnext := shared_provider_success_ready platform self pc k.val n
      (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).2.length secret hready k.isLt
    constructor
    · simpa only [hok] using hnext
    · simp only [hok, sharedFinish, cursorRank]
      omega

#print axioms sharedNext_rank_strict
#print axioms cursorRank_injective_on_draws
#print axioms fill_consumes_named_coords
#print axioms fill_coords_disjoint_from_nonces
#print axioms fill_advances_cursor_strict
#print axioms provider_attempt_cursor_bookkeeping
end PTOP.R2L.Gm
end
