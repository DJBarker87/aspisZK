import CoverNativeHeads
import V1PublicJoint

/-! The native first attempt can realize the head of any later successful
simulator attempt: retain its successful entropy fill and replace the nonce.
The AD57 union ranges over all native private coins. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open V1Close PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- A successful entropy fill is independent of the nonce payload. -/
theorem entropy_replace_nonce (old new : State) (t : PrivateTape) (avail : Fin 16 → Bool)
    (sec : Secrets) : ∀ is, entropy old t avail is = .ok sec →
      entropy new t avail is = .ok {sec with nonce := new} := by
  intro is
  induction is with
  | nil => intro h; cases h
  | cons i is ih =>
    intro h
    simp only [entropy] at h ⊢
    by_cases unavailable : (!avail i) = true
    · rw [if_pos unavailable] at h
      cases h
    · rw [if_neg unavailable] at h ⊢
      by_cases usable : nonzero (t i).1 ∧ nonzero (t i).2
      · rw [if_pos usable] at h ⊢
        cases h
        rfl
      · rw [if_neg usable] at h ⊢
        exact ih h

theorem secrets_replace_nonce (coins : Coins) (avail : Fin 16 → Bool) (sec : Secrets)
    (h : getSecrets coins avail = .ok sec) (n : State) (hn : nonzero n) :
    getSecrets (n,coins.2) avail = .ok {sec with nonce := n} := by
  unfold getSecrets at h ⊢
  rw [if_pos hn]
  split at h
  · exact entropy_replace_nonce coins.1 n coins.2 avail sec _ h
  · cases h

theorem environment_none_secrets (coins : Coins) (avail : Fin 16 → Bool) (store : Store)
    (h : environment31 coins avail store = none) :
    ∃ sec, getSecrets coins avail = .ok sec ∧ nonzero coins.1 ∧
      sec.nonce = coins.1 ∧ ¬ ∃ old ∈ store, old.2 = coins.1 := by
  cases hs : getSecrets coins avail with
  | error os => simp only [environment31, hs] at h; cases h
  | ok sec =>
    have fields := entropy_fields50 coins.1 coins.2 avail sec
    have hn : nonzero coins.1 := by
      by_contra hn
      simp only [getSecrets, if_neg hn] at hs
      cases hs
    have ent : entropy coins.1 coins.2 avail (List.finRange 16) = .ok sec := by
      simpa only [getSecrets, if_pos hn] using hs
    have he := (fields _ ent).1
    refine ⟨sec,rfl,hn,he,?_⟩
    simpa only [environment31,hs,he,ite_eq_right_iff,Option.some_ne_none,imp_false] using h

/-- Native head coverage for an arbitrary nonzero, unreserved nonce, using
only one known successful initial entropy attempt. -/
theorem head_addresses_of_entry {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (pc : PC50)
    (entry : publicEntry (pubView s store) pc) (n : State) (hn : nonzero n)
    (fresh : ¬ ∃ old ∈ store, old.2 = n) (pv : State) (tr : Block33 → Nat → State) :
    ∀ z ∈ headReadsX s.publicInput s.variant pv n tr, z.1 ∈ AD57 s store := by
  obtain ⟨sec,hs,_,_,_⟩ := environment_none_secrets (publicCoins pc 0) (s.data 0).available store entry
  let coins : Coins := (n,(publicCoins pc 0).2)
  let pc' : PC50 := pcOf50 (fun _ => coins)
  have hc : coinsOf50 pc' (0 : Fin 8) = coins := congrFun (pcEquiv50.right_inv (fun _ => coins)) 0
  have hs' : getSecrets ((withCoins50 s pc').data 0).coins
      ((withCoins50 s pc').data 0).available = .ok {sec with nonce := n} := by
    rw [withCoins_available, withCoins_publicCoins s pc' 0 (by omega)]
    change getSecrets (coinsOf50 pc' (0 : Fin 8)) (s.data 0).available = _
    rw [hc]
    exact secrets_replace_nonce _ _ sec hs n hn
  have hp : publicPrecheck21 (withCoins50 s pc') = true := hpre
  exact native_head_addresses s store pc' hp {sec with nonce := n} hs' fresh pv tr

end ManySpend.Cover
end
#print axioms ManySpend.Cover.entropy_replace_nonce
#print axioms ManySpend.Cover.secrets_replace_nonce
#print axioms ManySpend.Cover.environment_none_secrets
#print axioms ManySpend.Cover.head_addresses_of_entry
