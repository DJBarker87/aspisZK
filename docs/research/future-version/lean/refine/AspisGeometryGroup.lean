import AspisGeometryBatch

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

abbrev GeometryArray := Array aspis_core.field.M31 5#usize

/-- A total packaging helper; the execution theorem proves every read is in bounds. -/
def geometryGroupAt (xs : List aspis_core.field.M31) (i : Nat) :
    Array aspis_core.field.M31 5#usize :=
  Array.make 5#usize [xs.getD (5*i) aspis_core.field.M31.ZERO,
    xs.getD (5*i+1) aspis_core.field.M31.ZERO,
    xs.getD (5*i+2) aspis_core.field.M31.ZERO,
    xs.getD (5*i+3) aspis_core.field.M31.ZERO,
    xs.getD (5*i+4) aspis_core.field.M31.ZERO]

def geometryGroups (xs : List aspis_core.field.M31) (i : Nat) : Nat →
    List (Array aspis_core.field.M31 5#usize)
  | 0 => []
  | n+1 => geometryGroupAt xs i :: geometryGroups xs (i+1) n

@[simp] theorem geometry_groups_length (xs : List aspis_core.field.M31) (i n : Nat) :
    (geometryGroups xs i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [geometryGroups, ih]

theorem geometry_groups_entry (xs : List aspis_core.field.M31) (i n j : Nat)
    (hj : j < n) :
    (geometryGroups xs i n)[j]'(by simpa using hj) = geometryGroupAt xs (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [geometryGroups]
    | succ j => simpa [geometryGroups, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i+1) j (by omega)

theorem geometry_group_entry (xs : List aspis_core.field.M31) (i : Nat) (k : Fin 5) :
    (geometryGroupAt xs i).val[k.val]'(by simp [geometryGroupAt]) =
      xs.getD (5*i+k.val) aspis_core.field.M31.ZERO := by
  rcases k with ⟨k,hk⟩
  interval_cases k <;> rfl

/-- Actual emitted regrouping, including zero count. No field assumption is needed. -/
theorem geometry_group_refines (flat : Slice aspis_core.field.M31) (count : Usize)
    (hc : count.val ≤ 22) (hl : 5*count.val ≤ flat.val.length) :
    ∃ out, aspis_r1_cost_probe.verifier.group_inverses flat count = Result.ok out ∧
      out.val = geometryGroups flat.val 0 count.val := by
  have aux (n : Nat) : ∀ (i : Usize) (v : alloc.vec.Vec GeometryArray),
      i.val+n = count.val → v.val.length = i.val →
      ∃ out, aspis_r1_cost_probe.verifier.group_inverses_loop flat count v i = Result.ok out ∧
        out.val = v.val ++ geometryGroups flat.val i.val n := by
    induction n with
    | zero =>
      intro i v he hv
      have hg : ¬i < count := by change ¬i.val < count.val; omega
      refine ⟨v,?_,by simp [geometryGroups]⟩
      unfold aspis_r1_cost_probe.verifier.group_inverses_loop
      rw [loop]
      simp [aspis_r1_cost_probe.verifier.group_inverses_loop.body, hg]
    | succ n ih =>
      intro i v he hv
      have hi : i.val < count.val := by omega
      have hg : i < count := hi
      have hm := (geometry_group_index_no_wrap i count 0#usize hi hc (by decide)).1
      have ha (k : Usize) (hk : k.val ≤ 4) :=
        (geometry_group_index_no_wrap i count k hi hc hk).2
      have hb (k : Nat) (hk : k ≤ 4) : 5*i.val+k < flat.val.length := by omega
      have hr (k : Usize) (hk : k.val ≤ 4) :
          Slice.index_usize flat (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) k) =
          Result.ok (flat.val.getD (5*i.val+k.val) aspis_core.field.M31.ZERO) := by
        simp [Slice.index_usize, ha k hk, hb k.val hk, List.getD]
      have hr0 : Slice.index_usize flat (Usize.wrapping_mul 5#usize i) =
          Result.ok (flat.val.getD (5*i.val) aspis_core.field.M31.ZERO) := by
        have hb0 : 5*i.val < flat.val.length := by have := hb 0 (by decide); omega
        simp [Slice.index_usize, hm, hb0, List.getD]
      let a := geometryGroupAt flat.val i.val
      let v1 := alloc.vec.Vec.from (v.val ++ [a]) (by
        have := geometry_word_size_lower
        have : 22 ≤ Usize.max := by scalar_tac
        simp only [List.length_append, List.length_singleton]; omega)
      have hp : alloc.vec.Vec.push v a = Result.ok v1 := by
        unfold alloc.vec.Vec.push
        have hb : v.val.length+1 ≤ Usize.max := by
          have := geometry_word_size_lower
          have : 22 ≤ Usize.max := by scalar_tac
          omega
        simp [hb, v1, List.concat_eq_append]
      dsimp only [a, geometryGroupAt] at hp
      simp only [List.getD] at hp
      let i1 := Usize.wrapping_add i 1#usize
      have ei : i1.val = i.val+1 := geometry_guard_increment_no_wrap i count hi
      obtain ⟨out,ho,eo⟩ := ih i1 v1 (by omega) (by simp [v1, ei, hv])
      refine ⟨out,?_,?_⟩
      · unfold aspis_r1_cost_probe.verifier.group_inverses_loop at ho ⊢
        rw [loop]
        simpa [aspis_r1_cost_probe.verifier.group_inverses_loop.body, hg,
          bind_lift, hr0, hr 1#usize (by decide), hr 2#usize (by decide),
          hr 3#usize (by decide), hr 4#usize (by decide), hp, a, geometryGroupAt, i1] using ho
      · simpa [geometryGroups, v1, a, ei, List.append_assoc] using eo
  obtain ⟨out,ho,eo⟩ := aux count.val 0#usize (alloc.vec.Vec.with_capacity _ count) (by simp) (by rfl)
  exact ⟨out,ho,by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using eo⟩

#print axioms geometry_groups_length
#print axioms geometry_groups_entry
#print axioms geometry_group_entry
#print axioms geometry_group_refines
end AspisRefine
