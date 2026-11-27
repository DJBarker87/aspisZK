import AspisRRKS41Count

/-! A Done result passes the emitted well-formedness gate, including Done false. -/
set_option autoImplicit false
namespace AspisRR.RoundKS42
open Aeneas Aeneas.Std AspisX1

theorem done_passes_well_formed {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (b : Bool) (offset : Usize) (idx' : Array U32 22#usize)
    (val' : Array (Array U8 32#usize) 22#usize)
    (done : aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done b offset, idx', val')) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) idx { «end» := n } = .ok s ∧
      aspis_r1_cost_probe.multiproof.well_formed_merged s = .ok true := by
  have bounds := AspisRR.RoundKS41.done_count_bounds d hash root idx val n slot b offset idx' val' done
  unfold aspis_r1_cost_probe.multiproof.verify_counting_merged at done
  simp only [if_neg bounds.1, if_neg (not_lt.mpr bounds.2)] at done
  cases hs : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) idx { «end» := n } with
  | vis e k => simp [hs] at done
  | div => simp [hs] at done
  | ret s =>
    cases hw : aspis_r1_cost_probe.multiproof.well_formed_merged s with
    | vis e k => simp [hs, hw] at done
    | div => simp [hs, hw] at done
    | ret v =>
      cases v with
      | false => simp [hs, hw] at done
      | true => exact ⟨s, rfl, hw⟩

#print axioms done_passes_well_formed
end AspisRR.RoundKS42
