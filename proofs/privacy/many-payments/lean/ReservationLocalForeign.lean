import ReservationLocalCall
import AspisHybridKeys
import NativeFinalChainJoin

/-! Selected-key disjointness removes foreign reservations from the ACTUAL
native call program. All answers and retry branches are quantified. -/
noncomputable section
namespace ManySpend.LocalReservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open ManySpend2.HistoryInert ManySpend2.Reservation
set_option autoImplicit false

def SelectedKeys (pc : PC50) (n : State) : Prop :=
  ∃ a : Fin PTOP.CallLawPivot.K, pc (a,.nonce) = n

theorem installed_key {C D : Type} (input : CallInputs21 C D) (pc : PC50)
    (a : Nat) (ha : a < PTOP.CallLawPivot.K) :
    SelectedKeys pc ((backbone21 (withCoins50 input pc)).data a).coins.1 := by
  refine ⟨⟨a,ha⟩,?_⟩
  change pc (⟨a,ha⟩,.nonce) = ((withCoins50 input pc).data a).coins.1
  rw [withCoins_coins_nat50 input pc a ha]
  rfl

/-- No accepting/guard/entropy assumption. Old store order and digests do not
matter, and only the selected call's coordinate keys must be absent. -/
theorem remove_foreign {C D : Type} (input : CallInputs21 C D) (pc : PC50)
    (own foreign : Store) (apart : ∀ e ∈ foreign, ¬ SelectedKeys pc e.2) :
    SameAsks (CallState (SelectedKeys pc))
      (honestCallGuarded21 (withCoins50 input pc) (own ++ foreign))
      (honestCallGuarded21 (withCoins50 input pc) own) := by
  exact reservation_only_selected (SelectedKeys pc) (withCoins50 input pc) _ _
    (sameAt_remove_foreign _ own foreign apart) (installed_key input pc)

/-- The entire native read/answer list, call outcome, and receipt views are
identical; the returned stores keep the restricted nonce agreement. -/
theorem remove_foreign_eval {C D : Type} (input : CallInputs21 C D) (pc : PC50)
    (own foreign : Store) (apart : ∀ e ∈ foreign, ¬ SelectedKeys pc e.2) (H : Bytes → State) :
    (eval H (honestCallGuarded21 (withCoins50 input pc) (own ++ foreign))).1 =
      (eval H (honestCallGuarded21 (withCoins50 input pc) own)).1 ∧
    CallState (SelectedKeys pc)
      (eval H (honestCallGuarded21 (withCoins50 input pc) (own ++ foreign))).2
      (eval H (honestCallGuarded21 (withCoins50 input pc) own)).2 :=
  sameAsks_eval (remove_foreign input pc own foreign apart) H

/-- Actual refined event supplies disjointness, provided every foreign store
entry originates in the initial stores or another reached call. This premise
is a store provenance obligation, not an independence assumption. -/
theorem off_keyClash_foreign
    (mode : Nat → HonestCall.World) (d : HonestCall.Draw Unit Bytes State Seed) (k : Nat)
    (initial simInitial : WalletStore)
    (log : HonestCall.Log (Public := AspisRR.Public) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Unit))
    (foreign : Store)
    (origin : ∀ e ∈ foreign, e.2 ∈ HybridKeys.initial initial simInitial d ∨
      ∃ j r x, j ≠ k ∧ HonestCall.Entry.event (.request j r x) ∈ log ∧ e.2 ∈ HybridKeys.batch mode d j)
    (off : ¬ HonestCall.RevPublic.KeyClash (HybridKeys.batch mode)
      (HybridKeys.initial initial simInitial) k d log) :
    ∀ e ∈ foreign, ¬ SelectedKeys (HybridKeys.coins mode d k) e.2 := by
  intro e he hs
  apply off
  exact ⟨e.2,(HybridKeys.mem_batch mode d k e.2).mpr hs,origin e he⟩

end ManySpend.LocalReservation
#print axioms ManySpend.LocalReservation.installed_key
#print axioms ManySpend.LocalReservation.remove_foreign
#print axioms ManySpend.LocalReservation.remove_foreign_eval
#print axioms ManySpend.LocalReservation.off_keyClash_foreign
