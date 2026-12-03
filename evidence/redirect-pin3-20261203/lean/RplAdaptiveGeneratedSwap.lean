import RplTaskSelection
import RplFinitePermutation
import RplPublicationBounds

/-! One fixed carrier covers every tree table at fixed transcript/field data.
The selected task list varies with the input table; its mass theorem uses the
proved own-fibre invariance, rather than a frozen-publication mass theorem. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.RplCoupling
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier

section Carrier
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (fields : Full F E 10 64 22)

/-- Finite union over all possible tree readers, never concretely enumerated. -/
def generatedAddressCarrier : Finset Bytes :=
  Finset.univ.biUnion (fun tr : PublicTR qs → State =>
    taskAddressCarrier (publicTRPositions qs)
      (treeTasks (pubOf50 g rep ext qs (finiteReader (publicTRPositions qs) tr) fields)).dedup)

theorem generatedAddressCarrier_cover (tr : PublicTR qs → State) :
    taskAddressCarrier (publicTRPositions qs)
      (treeTasks (pubOf50 g rep ext qs (finiteReader (publicTRPositions qs) tr) fields)).dedup ⊆
        generatedAddressCarrier g rep ext qs fields := by
  intro q hq
  unfold generatedAddressCarrier
  exact Finset.mem_biUnion.mpr ⟨tr, Finset.mem_univ _, hq⟩

end Carrier
section Adaptive
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base)
    (ext : _root_.Equiv E5 E) (qs : List Nat) (fields : Full F E 10 64 22)
    (D : Finset Bytes) (blocked : Finset ↥D)
set_option hygiene false in
local notation "rep" => canonicalRep22 base words tower
set_option hygiene false in
local notation "C" => publicTRPositions qs
attribute [local irreducible] generatedAddressCarrier

/-- All data-dependent complete tasks are computed from the input table. -/
def adaptiveGeneratedSwap
    (cover : generatedAddressCarrier g rep ext qs fields ⊆ D) (t : FiniteTable D C) : FiniteTable D C :=
  generatedSwap g rep ext qs (finiteReader C (seedPart t)) fields D blocked
    ((generatedAddressCarrier_cover g rep ext qs fields (seedPart t)).trans cover) t

theorem adaptiveGeneratedSwap_mass
    (cover : generatedAddressCarrier g rep ext qs fields ⊆ D)
    (bounded : ∀ i : Fin 22, qs.getD i.val 0 < 2^PTOP.ComposeReplayX.treeHeightX)
    (test : FiniteTable D C → ℚ) :
    (∑ t, test (adaptiveGeneratedSwap g base words tower ext qs fields D blocked cover t)) /
      Fintype.card (FiniteTable D C) = (∑ t, test t) / Fintype.card (FiniteTable D C) := by
  unfold adaptiveGeneratedSwap generatedSwap
  apply selectedFiniteTaskSwap_mass
  · intro t a ha
    exact treeTasks_target_not_dependency _
      (pubOf_positions_bounded g base words tower ext qs _ fields bounded) a (List.mem_dedup.mp ha)
  · intro t
    exact congrArg List.dedup (generatedSwap_keeps_tasks g rep ext qs fields D blocked t
      ((generatedAddressCarrier_cover g rep ext qs fields (seedPart t)).trans cover)
      (pubOf_positions_bounded g base words tower ext qs _ fields bounded))

theorem adaptiveGeneratedSwap_preserves_reads
    (cover : generatedAddressCarrier g rep ext qs fields ⊆ D)
    (t : FiniteTable D C) (q : ↥D) (hq : q ∈ blocked) :
    oraclePart (adaptiveGeneratedSwap g base words tower ext qs fields D blocked cover t) q =
      oraclePart t q :=
  generatedSwap_preserves_reads g rep ext qs (finiteReader C (seedPart t)) fields D blocked
    ((generatedAddressCarrier_cover g rep ext qs fields (seedPart t)).trans cover) t q hq

end Adaptive
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.generatedAddressCarrier_cover
#print axioms ManySpend.Rpl.adaptiveGeneratedSwap_mass
#print axioms ManySpend.Rpl.adaptiveGeneratedSwap_preserves_reads
