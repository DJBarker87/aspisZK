import PublicSimulatorStoreCore

noncomputable section
open Classical
namespace ManySpend.PublicStore
open V1Close PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P
open ManySpend.LocalReservation
set_option autoImplicit false

/-- The pure reservation step either keeps the store or appends its one key. -/
theorem reserve_append_case (dig nonce : State) (st : Store) :
    (match reserve dig nonce st with | none => st | some ns => ns) = st ∨
    (match reserve dig nonce st with | none => st | some ns => ns) = st ++ [(dig,nonce)] := by
  unfold reserve
  split_ifs <;> simp

/-- Each reservation transition only appends a key of this call. Entropy and
duplicate failures append nothing; no freshness assumption is needed. -/
theorem next_extension (v : PublicView) (pc : PC50) (dig : State) (k : Nat) (st : Store) :
    ∃ extra, publicNextStore v pc dig k st = st ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  unfold publicNextStore
  cases h : getSecrets (publicCoins pc k) (v.walletLocal.available k) with
  | error os => exact ⟨[],by simp,by simp⟩
  | ok sec =>
    have key : SelectedKeys pc sec.nonce := by
      rw [(get_secrets_fields50 _ _ _ h).1]
      exact public_coin_selected pc k
    change ∃ extra, (match reserve dig sec.nonce st with | none => st | some ns => ns) = st ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2
    rcases reserve_append_case dig sec.nonce st with kept | appended
    · exact ⟨[],by simpa using kept,by simp⟩
    · refine ⟨[(dig,sec.nonce)],appended,?_⟩
      intro e he
      have eq := List.mem_singleton.mp he
      subst e
      exact key

theorem store_at_extension (v : PublicView) (pc : PC50) (dig : State) (k : Nat) :
    ∃ extra, publicStoreAt v pc dig k = v.walletLocal.store ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  induction k with
  | zero => exact ⟨[],by simp [publicStoreAt],by simp⟩
  | succ k ih =>
    obtain ⟨old,ho,keysOld⟩ := ih
    obtain ⟨more,hm,keysMore⟩ := next_extension v pc dig k (publicStoreAt v pc dig k)
    refine ⟨old ++ more,?_,?_⟩
    · rw [publicStoreAt,hm,ho,List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact keysOld e he
      · exact keysMore e he

end ManySpend.PublicStore
end
#print axioms ManySpend.PublicStore.next_extension
#print axioms ManySpend.PublicStore.store_at_extension
