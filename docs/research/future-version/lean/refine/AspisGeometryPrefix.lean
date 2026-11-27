import AspisGeometryBatchStep
import AspisGeometryScalar

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Mathematical prefix recurrence for the Montgomery helper, not a new
protocol geometry. Each stored prefix excludes its corresponding entry. -/
def geometryPrefixes (xs : List M31Exact) (p : M31Exact) : List M31Exact × M31Exact :=
  match xs with
  | [] => ([],p)
  | x::xs => let r := geometryPrefixes xs (p*x); (p::r.1,r.2)

/-- Actual emitted prefix helper; no nonzero condition is needed until inv. -/
theorem geometry_prefix_products_refines (flat : Slice aspis_core.field.M31)
    (cf : ∀ x ∈ flat.val, CanonM31 x) :
    ∃ prefixes product,
      aspis_r1_cost_probe.verifier.batch_prefix_products flat = Result.ok (prefixes,product) ∧
      CanonM31 product ∧ (∀ x ∈ prefixes.val, CanonM31 x) ∧
      (prefixes.val.map absM31, absM31 product) =
        geometryPrefixes (flat.val.map absM31) 1 := by
  have aux (n : Nat) : ∀ (i : Usize) (pre : alloc.vec.Vec aspis_core.field.M31)
      (p : aspis_core.field.M31), CanonM31 p → (∀ x ∈ pre.val, CanonM31 x) → pre.val.length = i.val →
      i.val ≤ flat.val.length → flat.val.length - i.val = n →
      ∃ out product,
        aspis_r1_cost_probe.verifier.batch_prefix_products_loop flat pre p i =
          Result.ok (out,product) ∧ CanonM31 product ∧ (∀ x ∈ out.val, CanonM31 x) ∧
        out.val.map absM31 = pre.val.map absM31 ++
          (geometryPrefixes ((flat.val.drop i.val).map absM31) (absM31 p)).1 ∧
        absM31 product =
          (geometryPrefixes ((flat.val.drop i.val).map absM31) (absM31 p)).2 := by
    induction n with
    | zero =>
      intro i pre p cp cpre hpre hle hn
      have hi : i.val = flat.val.length := by omega
      have hg : ¬i < Slice.len flat := by simpa using (show ¬i.val < flat.val.length by omega)
      refine ⟨pre,p,?_,cp,cpre,?_,?_⟩
      · unfold aspis_r1_cost_probe.verifier.batch_prefix_products_loop
        rw [loop]
        simp [aspis_r1_cost_probe.verifier.batch_prefix_products_loop.body, hg]
      · simp [hi, geometryPrefixes]
      · simp [hi, geometryPrefixes]
    | succ n ih =>
      intro i pre p cp cpre hpre hle hn
      have hlt : i.val < flat.val.length := by omega
      have hg : i < Slice.len flat := by simpa using hlt
      let x := flat.val[i.val]
      have cx : CanonM31 x := cf x (List.getElem_mem hlt)
      have hidx : Slice.index_usize flat i = Result.ok x := by
        simp [Slice.index_usize, x, hlt]
        rfl
      obtain ⟨p1,hm,cp1,ep1⟩ := m31_mul_refines p x cp cx
      have hb : pre.val.length + 1 ≤ Usize.max := by
        have := flat.property
        omega
      let pre1 : alloc.vec.Vec aspis_core.field.M31 :=
        alloc.vec.Vec.from (pre.val ++ [p]) (by simpa using hb)
      have hpush : alloc.vec.Vec.push pre p = Result.ok pre1 := by
        unfold alloc.vec.Vec.push
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        split
        · congr 1
          apply alloc.vec.Vec.ext
          simp [pre1, List.concat_eq_append]
        · rename_i bad
          exact False.elim (bad (Or.inr hb))
      let i1 := Usize.wrapping_add i 1#usize
      have ei1 : i1.val = i.val + 1 := by
        dsimp [i1]
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        simp only [UScalar.ofNatCore_val_eq]
        apply Nat.mod_eq_of_lt
        have := flat.property
        simp only [Usize.max, Usize.numBits] at this
        omega
      have hp1 : pre1.val.length = i1.val := by simp [pre1, ei1, hpre]
      have cpre1 : ∀ y ∈ pre1.val, CanonM31 y := by
        intro y hy
        simp only [pre1, alloc.vec.Vec.from_val, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact cpre y hy
        · simpa only [hy] using cp
      obtain ⟨out,product,he,ce,co,ep,ee⟩ := ih i1 pre1 p1 cp1 cpre1 hp1 (by omega) (by omega)
      have hdrop : flat.val.drop i.val = x :: flat.val.drop (i.val+1) := by
        exact List.drop_eq_getElem_cons hlt
      refine ⟨out,product,?_,ce,co,?_,?_⟩
      · unfold aspis_r1_cost_probe.verifier.batch_prefix_products_loop at he ⊢
        rw [loop]
        simpa only [aspis_r1_cost_probe.verifier.batch_prefix_products_loop.body,
          hg, if_pos, hidx, bind_ok, hpush, hm, bind_lift] using he
      · rw [ep, hdrop, List.map_cons, geometryPrefixes]
        simp only [pre1, alloc.vec.Vec.from_val, List.map_append,
          List.map_cons, List.map_nil, ei1, ep1, List.append_assoc, List.cons_append, List.nil_append]
      · rw [ee, hdrop, List.map_cons, geometryPrefixes, ei1, ep1]
  obtain ⟨out,product,he,ce,co,ep,ee⟩ := aux flat.val.length 0#usize
    (alloc.vec.Vec.new _) aspis_core.field.M31.ONE m31_one_canon (by simp) (by rfl)
    (by simp) (by simp)
  refine ⟨out,product,he,ce,co,?_⟩
  apply Prod.ext
  · simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, absM31_one,
      alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.nil_append] using ep
  · simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, absM31_one] using ee

#print axioms geometry_prefix_products_refines
end AspisRefine
