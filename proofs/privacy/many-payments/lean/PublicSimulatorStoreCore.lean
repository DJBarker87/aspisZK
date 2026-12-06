import V1PublicView
import ReservationLocalForeign

set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.PublicStore
open V1Close PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.ComposeTerminal31P
open ManySpend.LocalReservation ManySpend2.Reservation

theorem public_coin_selected (pc : PC50) (k : Nat) :
    SelectedKeys pc (publicCoins pc k).1 := by
  exact ⟨⟨k % 8,Nat.mod_lt _ (by omega)⟩,rfl⟩

/-- The public simulator's reservation transition preserves agreement on
exactly the selected call's key coordinates, including refusal branches. -/
theorem next_store_same (v w : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (available : v.walletLocal.available = w.walletLocal.available)
    (s t : Store) (same : SameAt (SelectedKeys pc) s t) :
    SameAt (SelectedKeys pc) (publicNextStore v pc dig k s) (publicNextStore w pc dig k t) := by
  unfold publicNextStore
  rw [available]
  cases hg : getSecrets (publicCoins pc k) (w.walletLocal.available k) with
  | error os => exact same
  | ok sec =>
    have key : SelectedKeys pc sec.nonce := by
      rw [(get_secrets_fields50 _ _ _ hg).1]
      exact public_coin_selected pc k
    have dup := same sec.nonce key
    unfold Duplicate at dup
    unfold reserve
    dsimp only
    by_cases h : ∃ old ∈ s, old.2 = sec.nonce
    · rw [if_pos h,if_pos (dup.mp h)]
      exact same
    · rw [if_neg h,if_neg (fun ht => h (dup.mpr ht))]
      exact sameAt_append _ s t same dig sec.nonce

theorem store_at_same (v w : PublicView) (pc : PC50) (dig : State)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store) (k : Nat) :
    SameAt (SelectedKeys pc) (publicStoreAt v pc dig k) (publicStoreAt w pc dig k) := by
  induction k with
  | zero => exact same
  | succ k ih => exact next_store_same v w pc dig k available _ _ ih

/-- Every attempt sees the same entropy/reservation terminal decision. This
does not identify the returned stores or erase their retained history. -/
theorem environment_same (v w : PublicView) (pc : PC50) (dig : State)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store) (k : Nat) :
    publicEnvironment v pc dig k = publicEnvironment w pc dig k := by
  have stores := store_at_same v w pc dig available same k
  unfold publicEnvironment
  congr 1
  funext u
  unfold environment31
  rw [available]
  cases hg : getSecrets (publicCoins pc k) (w.walletLocal.available k) with
  | error os => rfl
  | ok sec =>
    have key : SelectedKeys pc sec.nonce := by
      rw [(get_secrets_fields50 _ _ _ hg).1]
      exact public_coin_selected pc k
    have dup := stores sec.nonce key
    unfold Duplicate at dup
    simp only [dup]

end ManySpend.PublicStore
end
#print axioms ManySpend.PublicStore.public_coin_selected
#print axioms ManySpend.PublicStore.next_store_same
#print axioms ManySpend.PublicStore.store_at_same
#print axioms ManySpend.PublicStore.environment_same
