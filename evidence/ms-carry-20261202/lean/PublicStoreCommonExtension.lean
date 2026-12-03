import PublicSimulatorStoreCore

noncomputable section
open Classical
namespace ManySpend.PublicStore
open V1Close PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P
open ManySpend.LocalReservation ManySpend2.Reservation
set_option autoImplicit false

/-- Agreeing on selected coordinates makes each reservation transition append
exactly the same list, even when the incoming stores themselves differ. -/
theorem next_common_extension (v w : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (available : v.walletLocal.available = w.walletLocal.available)
    (s t : Store) (same : SameAt (SelectedKeys pc) s t) :
    ∃ extra, publicNextStore v pc dig k s = s ++ extra ∧
      publicNextStore w pc dig k t = t ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  unfold publicNextStore
  rw [available]
  cases hg : getSecrets (publicCoins pc k) (w.walletLocal.available k) with
  | error os => exact ⟨[],by simp,by simp,by simp⟩
  | ok sec =>
    have key : SelectedKeys pc sec.nonce := by
      rw [(get_secrets_fields50 _ _ _ hg).1]
      exact public_coin_selected pc k
    have dup := same sec.nonce key
    unfold Duplicate at dup
    change ∃ extra,
      (match reserve dig sec.nonce s with | none => s | some ns => ns) = s ++ extra ∧
      (match reserve dig sec.nonce t with | none => t | some ns => ns) = t ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2
    unfold reserve
    by_cases h : ∃ old ∈ s, old.2 = sec.nonce
    · rw [if_pos h,if_pos (dup.mp h)]
      exact ⟨[],by simp,by simp,by simp⟩
    · rw [if_neg h,if_neg (fun ht => h (dup.mpr ht))]
      refine ⟨[(dig,sec.nonce)],rfl,rfl,?_⟩
      intro e he
      have eq := List.mem_singleton.mp he
      subst e
      exact key

/-- The entire public reservation scan has the same appended suffix. History
may differ; availability and coordinate-membership agreement are explicit. -/
theorem store_at_common_extension (v w : PublicView) (pc : PC50) (dig : State)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store) (k : Nat) :
    ∃ extra, publicStoreAt v pc dig k = v.walletLocal.store ++ extra ∧
      publicStoreAt w pc dig k = w.walletLocal.store ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  induction k with
  | zero => exact ⟨[],by simp [publicStoreAt],by simp [publicStoreAt],by simp⟩
  | succ k ih =>
    obtain ⟨old,hv,hw,oldKeys⟩ := ih
    obtain ⟨more,hv',hw',moreKeys⟩ := next_common_extension v w pc dig k available _ _
      (store_at_same v w pc dig available same k)
    refine ⟨old ++ more,?_,?_,?_⟩
    · rw [publicStoreAt,hv',hv,List.append_assoc]
    · rw [publicStoreAt,hw',hw,List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact oldKeys e he
      · exact moreKeys e he

end ManySpend.PublicStore
end
#print axioms ManySpend.PublicStore.next_common_extension
#print axioms ManySpend.PublicStore.store_at_common_extension
