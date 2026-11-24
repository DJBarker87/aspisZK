import AspisRR253AddressUnion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round255
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- Addresses whose first entry is charged to an adversary or verifier. -/
def paidAddresses (log : List Ent) : List Bytes :=
  (log.map entAddr).filter (fun a => ∃ pre e post,
    log = pre ++ e :: post ∧ entAddr e = a ∧ a ∉ pre.map entAddr ∧
    (e.2 = Origin.adversary ∨ e.2 = Origin.verifier))

/-- A first-reader hit is covered by a union over distinct paid addresses.
This is a pointwise combinatorial step; it does not bound the union's mass. -/
theorem paid_first_hit_union (log : List Ent) (hit : Bytes → Prop) :
    indicator (∃ pre e post, log = pre ++ e :: post ∧
      entAddr e ∉ pre.map entAddr ∧
      (e.2 = Origin.adversary ∨ e.2 = Origin.verifier) ∧ hit (entAddr e)) ≤
    ∑ a ∈ (paidAddresses log).toFinset, indicator (hit a) := by
  apply le_trans (b := indicator (∃ a ∈ paidAddresses log, hit a))
  · apply indicator_mono
    rintro ⟨pre,e,post,split,fresh,origin,hh⟩
    refine ⟨entAddr e, ?_, hh⟩
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨e, ?_, rfl⟩
      rw [split]
      simp
    · simp only [decide_eq_true_eq]
      exact ⟨pre, e, post, split, rfl, fresh, origin⟩
  · exact AspisRR.Round253.address_union_indicator (paidAddresses log) hit

#print axioms paid_first_hit_union
end AspisRR.Round255
end
