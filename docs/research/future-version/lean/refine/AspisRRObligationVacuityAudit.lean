import AspisRRProviderConsequences
import AspisRRObligationPublicHybridLaw

/-! Round 18 diagnostic counterexamples. These are statements about the old
interfaces, not replacement source conformance obligations. No source observer
is manufactured from a completed log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round18Audit
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.ReadScope AspisRR.Obligations

/-- The advertised old S6' hypothesis can be supplied for EVERY simulator.
This is the precise log-laundering counterexample from the lead ruling. -/
theorem old_scope_all_simulators (S : Simulator) :
    S6' S (fun _ _ => []) (fun _ d => d.labels)
      (fun _ _ r => ⟨r.log.map Prod.fst, [], ⟨[], []⟩⟩) := by
  intro x h ow hm hp av hav
  exact List.mem_map.mpr ⟨av, hav, rfl⟩

/-- An absent annotation discharges SourcePaths for every simulator, public
encoding and draws observer, irrespective of the read origins. -/
theorem old_source_paths_none (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → Draws) :
    SourcePaths S publicBytes drawn (fun _ _ _ _ => none) := by
  intro x h ow hm hp H hc i av root suffixes hi annotation
  cases annotation

/-- An empty relevant-start predicate discharges DecoderPaths even when a
decoder succeeds. Coverage cannot be left to this free argument. -/
theorem old_decoder_paths_irrelevant (H : Bytes → State)
    (log : List (Bytes × State)) (h : History) (call : CallRecord)
    (target : Bytes) (roots : List State)
    (path : Nat → Option (State × List Bytes)) :
    DecoderPaths H log h call target roots path (fun _ => False) := by
  intro i av irrelevant
  exact irrelevant.elim

/-- S4's publication conjunct contributes nothing when its observer is free. -/
theorem old_publication_is_budget (S : Simulator) (c : Nat) :
    S4 S c (fun r => r.reply) ↔
      ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ow.1.log.length ≤ c := by
  constructor
  · intro hs x h ow hm hp
    exact (hs x h ow hm hp).1
  · intro hs x h ow hm hp
    exact ⟨hs x h ow hm hp, rfl⟩

/-- A reachable predicate containing no history makes old S1 impose no
comparison, even with the numerical delta fixed by its caller. -/
theorem old_density_unreachable (S : Simulator) (real : RealCall)
    (δ : ℚ) (ε : Nat → ℚ) (nonneg : 0 ≤ δ) (small : δ < 1) :
    S1 S real (fun _ => False) δ ε := by
  exact ⟨nonneg, small, fun h unreachable => unreachable.elim⟩

/-- OperationalRealization is an equality join. It can always be satisfied
by *choosing* sim afterwards; it does not identify the source implementation. -/
theorem old_operational_projection (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) :
    OperationalRealization n code
      (fun t x h => bind (code t x h) (fun r => .done r.reply)) := by
  intro t x h
  rfl

/-- ConditionalTableLaw has an additional empty-tape escape when used
without ChronologicalProvider's positive-tape conjunct. The joint consumer
must require the same positive n, rather than auditing these separately. -/
theorem old_empty_tape_law :
    ConditionalTableLaw (fun _ _ => []) 0 (fun t _ _ => Fin.elim0 t) := by
  intro x h f
  simp [mean]

#print axioms old_scope_all_simulators
#print axioms old_source_paths_none
#print axioms old_decoder_paths_irrelevant
#print axioms old_publication_is_budget
#print axioms old_density_unreachable
#print axioms old_operational_projection
#print axioms old_empty_tape_law
end AspisRR.Round18Audit
end
