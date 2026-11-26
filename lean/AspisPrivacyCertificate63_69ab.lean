import AspisPrivacyCertificate63_69r

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Fill closure retains an actual source coordinate at the same attempt. -/
theorem closed_coin_origin69 (inventory : Finset J57) (k : Fin 8) (field : CoinField50)
    (selected_added : Sum.inr (k,field) ∈ coinFillClosure65 inventory) :
    ∃ sourceField, Sum.inr (k,sourceField) ∈ inventory := by
  cases field with
  | nonce => exact ⟨.nonce,(coinFillClosure_nonce65 inventory k).mp selected_added⟩
  | root i =>
    obtain ⟨sourceField,_,source_added⟩ := (closed_root69 inventory k i).mp selected_added
    exact ⟨sourceField,source_added⟩
  | saltSeed i =>
    obtain ⟨sourceField,_,source_added⟩ := (closed_salt69 inventory k i).mp selected_added
    exact ⟨sourceField,source_added⟩

/-- Every coin selected by the fixed common inventory belongs to a reached
attempt whose actual entropy call succeeded. No Good, distinctness, class
or stability premise is needed, and fill closure cannot select a later or
entropy-failed attempt. The sole ADDED fact is selected membership. -/
theorem common_coin_live69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (field : CoinField50)
    (selected_added : Sum.inr (k,field) ∈ commonInventory69 s0 store publish0 x u) :
    ∃ target sec,
      Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
      getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
        ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec := by
  obtain ⟨sourceField,source_added⟩ := closed_coin_origin69 _ k field selected_added
  obtain ⟨a,hidden_added,origin_added,tag_added⟩ := (Finset.mem_filter.mp source_added).2
  obtain ⟨target,sec,reached_added,entropy_added,role_added⟩ :=
    coin_read_live65 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      a (u (.inr (k,sourceField))) (k,sourceField) origin_added.2
  exact ⟨target,sec,reached_added,entropy_added⟩

#print axioms closed_coin_origin69
#print axioms common_coin_live69
end PTOP.AspisPrivacyCertificate62
