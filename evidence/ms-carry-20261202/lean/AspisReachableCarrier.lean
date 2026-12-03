import NativeOperationalJoin
import HistoryInert

/-! Finite address envelope for two native calls with an actual returned store.
Enumerating tables/coins is a mathematical finite construction, never evaluated.
No arbitrary outside-oracle value is given a uniform distribution. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.ReachableCarrier
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57bP
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P
variable {C D : Type} (s : CallInputs21 C D) (store : Store)

theorem native_reads_mem (pc : PC50) (H : Bytes → State)
    (q : Bytes × State) (hq : q ∈ (eval H (honestCallGuarded21 (withCoins50 s pc) store)).1) :
    q.1 ∈ AD57 s store := by
  apply sourceAddresses_sub57 s store pc
  apply Finset.mem_insert.mpr
  exact Or.inr (eval_reads_addresses57 H _ _ (read_counts21 H _ store).2 q hq)

theorem native_eval_congr (pc : PC50) (H K : Bytes → State)
    (agree : ∀ q ∈ AD57 s store, H q = K q) :
    eval H (honestCallGuarded21 (withCoins50 s pc) store) =
      eval K (honestCallGuarded21 (withCoins50 s pc) store) := by
  apply eval_congr57
  intro q hq
  exact agree q.1 (native_reads_mem s store pc H q hq)

/-- All returned nonce stores, including terminal and exhausted calls. -/
def returnedStores : Finset Store :=
  Finset.univ.image (fun z : (↥(AD57 s store) → State) × PC50 =>
    (eval (fun b => z.1 (enc57 s store b))
      (honestCallGuarded21 (withCoins50 s z.2) store)).2.store)

theorem returned_mem (pc : PC50) (H : Bytes → State) :
    (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2.store ∈ returnedStores s store := by
  let z : (↥(AD57 s store) → State) × PC50 := (fun q => H q.val, pc)
  have eq := native_eval_congr s store pc H (fun b => z.1 (enc57 s store b))
    (fun q hq => by dsimp only [z]; rw [enc57_val s store q hq])
  rw [eq]
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

/-- The second statement may differ; only its history is normalized away. -/
def twoCallCarrier (second : CallInputs21 C D) : Finset Bytes :=
  AD57 s store ∪ (returnedStores s store).biUnion (fun st => AD57 second st)

theorem first_subset (second : CallInputs21 C D) : AD57 s store ⊆ twoCallCarrier s store second :=
  Finset.subset_union_left

theorem second_subset (second : CallInputs21 C D) (pc : PC50) (H : Bytes → State) :
    AD57 second (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2.store ⊆
      twoCallCarrier s store second := by
  intro q hq
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,returned_mem s store pc H,hq⟩)

/-- Full log and result agree on the union, for both calls and every oracle.
The second call uses the first call's actual returned store and any retained
history; no independence of that store from the oracle is asserted. -/
theorem two_calls_congr (second : CallInputs21 C D) (pc pc' : PC50)
    (history : AspisRR.History) (H K : Bytes → State)
    (agree : ∀ q ∈ twoCallCarrier s store second, H q = K q) :
    let rH := eval H (honestCallGuarded21 (withCoins50 s pc) store)
    let rK := eval K (honestCallGuarded21 (withCoins50 s pc) store)
    rH = rK ∧
    eval H (honestCallGuarded21 (withCoins50 {second with history := history} pc') rH.2.store) =
      eval K (honestCallGuarded21 (withCoins50 {second with history := history} pc') rK.2.store) := by
  dsimp only
  have first := native_eval_congr s store pc H K
    (fun q hq => agree q (first_subset s store second hq))
  refine ⟨first, ?_⟩
  rw [← first,ManySpend2.HistoryInert.withCoins_history,
    ManySpend2.HistoryInert.honest_inert]
  exact native_eval_congr second _ pc' H K
    (fun q hq => agree q (second_subset s store second pc H hq))

end ManySpend.ReachableCarrier
end
#print axioms ManySpend.ReachableCarrier.native_reads_mem
#print axioms ManySpend.ReachableCarrier.native_eval_congr
#print axioms ManySpend.ReachableCarrier.returned_mem
#print axioms ManySpend.ReachableCarrier.first_subset
#print axioms ManySpend.ReachableCarrier.second_subset
#print axioms ManySpend.ReachableCarrier.two_calls_congr
