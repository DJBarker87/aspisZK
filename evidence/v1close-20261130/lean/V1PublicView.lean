import V1Dependency
import AspisPrivacyCertificate50P

noncomputable section
open Classical
set_option pp.fullNames true
namespace V1Close
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep
open PTOP.ComposeInstance42P PTOP.ComposeFactor38P
open PTOP.ComposeStaged32P PTOP.AspisPrivacyCertificate50P

/-- These are call-start wallet-local inputs, NOT on-chain public inputs. -/
structure WalletLocalState where
  available : Nat → Fin 16 → Bool
  store : Store
  history : AspisRR.History

/-- No witness bytes, columns, callbacks, private coins, or execution cover. -/
structure PublicView where
  publicInput : AspisRR.Public
  variant : Fin 256
  walletLocal : WalletLocalState

def pubView {C D : Type} (s : CallInputs21 C D) (store : Store) : PublicView :=
  ⟨s.publicInput, s.variant, ⟨fun k => (s.data k).available, store, s.history⟩⟩

/-- Fresh simulator coins, with a total extension outside the used eight attempts. -/
def publicCoins (pc : PC50) (k : Nat) : Coins :=
  coinsOf50 pc ⟨k % 8, Nat.mod_lt _ (by omega)⟩

def publicNextStore (v : PublicView) (pc : PC50) (dig : State) (k : Nat) (st : Store) : Store :=
  match getSecrets (publicCoins pc k) (v.walletLocal.available k) with
  | .error _ => st
  | .ok sec => match reserve dig sec.nonce st with
    | none => st
    | some ns => ns

def publicStoreAt (v : PublicView) (pc : PC50) (dig : State) : Nat → Store
  | 0 => v.walletLocal.store
  | k+1 => publicNextStore v pc dig k (publicStoreAt v pc dig k)

def publicEnvironment (v : PublicView) (pc : PC50) (dig : State) (k : Nat) : Environment32 Unit :=
  ⟨fun _ => PTOP.ComposeTerminal31P.environment31 (publicCoins pc k)
      (v.walletLocal.available k) (publicStoreAt v pc dig k), fun _ => true, fun _ => true⟩

theorem withCoins_available {C D : Type} (s : CallInputs21 C D) (pc : PC50) (k : Nat) :
    ((withCoins50 s pc).data k).available = (s.data k).available := by
  simp only [withCoins50]
  split <;> rfl

theorem withCoins_publicCoins {C D : Type} (s : CallInputs21 C D) (pc : PC50)
    (k : Nat) (hk : k < 8) : ((withCoins50 s pc).data k).coins = publicCoins pc k := by
  simp only [withCoins50, dite_eq_left hk, publicCoins, Nat.mod_eq_of_lt hk]

theorem nextStore_public {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (dig : State) (k : Nat) (hk : k < 8) (st : Store) :
    nextStore38 (withCoins50 s pc) dig k st = publicNextStore (pubView s store) pc dig k st := by
  unfold nextStore38 publicNextStore
  rw [withCoins_available, withCoins_publicCoins s pc k hk]
  rfl

theorem storeAt_public {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (dig : State) (k : Nat) (hk : k ≤ 8) :
    stAt38 (withCoins50 s pc) store dig k = publicStoreAt (pubView s store) pc dig k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stAt38, publicStoreAt, nextStore_public s store pc dig k (by omega), ih (by omega)]

theorem environment_public {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (dig : State) (j : Fin 8) :
    env42 (withCoins50 s pc) store (fun _ => dig) j.val =
      publicEnvironment (pubView s store) pc dig j.val := by
  unfold env42 publicEnvironment
  change Environment32.mk _ _ _ = Environment32.mk _ _ _
  congr 1
  funext u
  simp only [dig38]
  rw [withCoins_available, withCoins_publicCoins s pc j.val j.isLt,
    storeAt_public s store pc dig j.val (Nat.le_of_lt j.isLt)]
  rfl

theorem pubView_secretGuardCall {C D : Type} (s : CallInputs21 C D) (store : Store)
    (secret : Bool) : pubView (secretGuardCall s secret) store = pubView s store := rfl

#print axioms withCoins_available
#print axioms withCoins_publicCoins
#print axioms nextStore_public
#print axioms storeAt_public
#print axioms environment_public
#print axioms pubView_secretGuardCall
end V1Close
