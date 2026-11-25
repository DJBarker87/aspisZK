import AspisPrivacyCertificate63_64e
import AspisPrivacyCertificate63t6e
import AspisPrivacyCertificate63q

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate49P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 Finset.univ Fintype.card

/-- Generic finite-alphabet avoiding value. ADDED length_added is a strict
cardinality comparison, not an independence or uniformity assumption. -/
theorem finite_list_avoid64 {A : Type} [Fintype A] (l : List A)
    (length_added : l.length < Fintype.card A) : ∃ a : A, a ∉ l := by
  by_contra missing
  push_neg at missing
  have all : l.toFinset = Finset.univ := by
    apply Finset.ext
    intro a
    simp [missing a]
  have bound := List.toFinset_card_le l
  rw [all, Finset.card_univ] at bound
  omega

/-- Every actual simulator log, including collision runs, stays within the
original call's physical position budget. -/
theorem sim_log_length64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.length ≤ 28427056 := by
  obtain ⟨r, run_added, same⟩ := raw_position63 s0 store publish0 x u
  rw [same]
  simpa only [List.length_map] using pos_length38 (S57 s0 store) (sharedContext (S57 s0 store) x)
    (enc57 s0 store) 28427056 _ (fun _ => none) (fun i => u (.inl i)) r run_added

/-- A hidden address is a literal member of this run's original log. -/
theorem hidden_log_mem64 {Pi : Type} (pub : Bytes)
    (r : List (Bytes × State) × Option (Observation31 (Pi × List (Bytes × State))))
    (a : Bytes) (hidden_added : hiddenRead64 pub r a) : ∃ v, (a,v) ∈ r.1 := by
  have cached := hidden_added.2.1
  simp only [AspisRR.Round139.freshCache, hidden_added.1, if_false] at cached
  unfold AspisRR.Round139.cache at cached
  rcases cache_log58 r.1 (fun _ => none) a cached with absent | found
  · exact False.elim (absent rfl)
  · exact found

/-- There is a State outside every hidden-address window of this actual run.
No premise is added: the log budget and State cardinality supply the gap. -/
theorem exists_avoid_hidden64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ∃ z : State, ∀ a, hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a →
      z ∉ windows56 s0.publicInput.pubBytes.length a := by
  let log := (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1
  let windows := log.flatMap (fun e => windows56 s0.publicInput.pubBytes.length e.1)
  have length : windows.length ≤ 28427056 := by
    have flat := flatMap_le_length48 log (fun e => windows56 s0.publicInput.pubBytes.length e.1) 1
      (fun e => windows_length56 s0.publicInput.pubBytes.length e.1)
    exact flat.trans (by simpa only [Nat.mul_one] using sim_log_length64 s0 store publish0 x u)
  have range : 28427056 < Fintype.card State := by
    rw [state_bits49]
    norm_num
  obtain ⟨z, avoid⟩ := finite_list_avoid64 windows (length.trans_lt range)
  refine ⟨z, ?_⟩
  intro a hidden_added member_added
  obtain ⟨v, member⟩ := hidden_log_mem64 s0.publicInput.pubBytes _ a hidden_added
  exact avoid (List.mem_flatMap.mpr ⟨(a,v),member,member_added⟩)

#print axioms finite_list_avoid64
#print axioms sim_log_length64
#print axioms hidden_log_mem64
#print axioms exists_avoid_hidden64
end PTOP.AspisPrivacyCertificate62
