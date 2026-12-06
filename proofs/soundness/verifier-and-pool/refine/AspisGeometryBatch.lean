import AspisGeometryPrefixAlgebra
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Full emitted prefix/backward batch inversion on its nonzero domain. -/
theorem geometry_batch_nonzero_refines (flat : Slice aspis_core.field.M31)
    (cf : ∀ x ∈ flat.val, CanonM31 x)
    (nf : ∀ x ∈ flat.val, absM31 x ≠ 0) :
    ∃ (inverse : alloc.vec.Vec aspis_core.field.M31) (li : inverse.val.length = flat.val.length),
      (do
        let (prefixes,product) ← aspis_r1_cost_probe.verifier.batch_prefix_products flat
        aspis_r1_cost_probe.verifier.batch_suffix_inverses flat
          (alloc.vec.Vec.deref prefixes) product) = Result.ok inverse ∧
      ∀ j (hj : j < flat.val.length),
        CanonM31 (inverse.val[j]'(by omega)) ∧
        absM31 (inverse.val[j]'(by omega)) = (absM31 flat.val[j])⁻¹ := by
  let xs := flat.val.map absM31
  have hn : ∀ x ∈ xs, x ≠ 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact nf y hy
  obtain ⟨prefixes,product,hp,cp,cpp,ep⟩ := geometry_prefix_products_refines flat cf
  have epf := congrArg Prod.fst ep
  have epp := congrArg Prod.snd ep
  have hprod : absM31 product = xs.prod := by
    simpa only [geometry_prefix_product, one_mul] using epp
  have lp : prefixes.val.length = flat.val.length := by
    have h := congrArg List.length epf
    simpa only [List.length_map, geometry_prefix_length] using h
  have pe (j : Nat) (hj : j < flat.val.length) :
      absM31 (prefixes.val[j]'(by omega)) = (xs.take j).prod := by
    have h : some (absM31 (prefixes.val[j]'(by omega))) = some ((xs.take j).prod) := by
      calc
        _ = (prefixes.val.map absM31)[j]? := by simp [hj, lp]
        _ = (geometryPrefixes xs 1).1[j]? := congrArg (fun l => l[j]?) epf
        _ = _ := by simpa only [one_mul] using geometry_prefix_entry xs 1 j (by simpa [xs] using hj)
    exact Option.some.inj h
  obtain ⟨inv,hi,ci,ei⟩ := m31_inv_refines product cp (by rw [hprod]; exact geometry_prod_ne_zero xs hn)
  have aux (n : Nat) : ∀ (i : Usize) (s : aspis_core.field.M31)
      (v : alloc.vec.Vec aspis_core.field.M31),
      i.val = n → i.val ≤ flat.val.length → ∀ (lv : v.val.length = flat.val.length),
      CanonM31 s → absM31 s = (xs.take i.val).prod⁻¹ →
      (∀ j (hj : j < flat.val.length), i.val ≤ j →
        CanonM31 (v.val[j]'(by omega)) ∧
        absM31 (v.val[j]'(by omega)) = (absM31 flat.val[j])⁻¹) →
      ∃ (out : alloc.vec.Vec aspis_core.field.M31) (lo : out.val.length = flat.val.length), aspis_r1_cost_probe.verifier.batch_suffix_inverses_loop flat
        (alloc.vec.Vec.deref prefixes) s v i = Result.ok out ∧
        ∀ j (hj : j < flat.val.length),
          CanonM31 (out.val[j]'(by omega)) ∧
          absM31 (out.val[j]'(by omega)) = (absM31 flat.val[j])⁻¹ := by
    induction n with
    | zero =>
      intro i s v he hle lv cs es hv
      have hg : ¬i > 0#usize := by change ¬0 < i.val; omega
      refine ⟨v,lv,?_,?_⟩
      · unfold aspis_r1_cost_probe.verifier.batch_suffix_inverses_loop
        rw [loop]
        simp [aspis_r1_cost_probe.verifier.batch_suffix_inverses_loop.body, hg]
      · intro j hj; exact hv j hj (by omega)
    | succ n ih =>
      intro i s v he hle lv cs es hv
      have hg : i > 0#usize := by change 0 < i.val; omega
      let k := Usize.wrapping_sub i 1#usize
      have ek : k.val = i.val-1 := geometry_suffix_decrement_no_wrap i (by omega)
      have hk : k.val < flat.val.length := by omega
      let p := prefixes.val[k.val]'(by omega)
      let x := flat.val[k.val]
      have cp' : CanonM31 p := cpp p (List.getElem_mem (by omega))
      have cx : CanonM31 x := cf x (List.getElem_mem hk)
      have np : absM31 p ≠ 0 := by
        rw [pe k.val hk]
        exact geometry_prod_ne_zero _ (by intro y hy; exact hn y (List.mem_of_mem_take hy))
      have nx : absM31 x ≠ 0 := nf x (List.getElem_mem hk)
      have ht : (xs.take i.val).prod = absM31 p * absM31 x := by
        rw [show i.val = k.val+1 by omega, List.take_succ_eq_append_getElem (by simpa [xs] using hk),
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, pe k.val hk]
        simp only [xs, x, List.getElem_map]
      obtain ⟨out,ho,co,eo⟩ := m31_mul_refines s p cs cp'
      obtain ⟨s1,hs1,cs1,es1⟩ := m31_mul_refines s x cs cx
      have eo' : absM31 out = (absM31 x)⁻¹ := by
        rw [eo, es, ht]; exact (geometry_montgomery_identity _ _ np nx).1
      have es1' : absM31 s1 = (xs.take k.val).prod⁻¹ := by
        rw [es1, es, ht, ← pe k.val hk]
        exact (geometry_montgomery_identity _ _ np nx).2
      let v1 := alloc.vec.Vec.set v k out
      have lv1 : v1.val.length = flat.val.length := by simp [v1, lv]
      have hv1 : ∀ j (hj : j < flat.val.length), k.val ≤ j →
          CanonM31 (v1.val[j]'(by omega)) ∧
          absM31 (v1.val[j]'(by omega)) = (absM31 flat.val[j])⁻¹ := by
        intro j hj hkj
        by_cases hje : k.val = j
        · subst j
          simpa only [v1, alloc.vec.Vec.set_val_eq, List.getElem_set_self] using And.intro co eo'
        · have hge : i.val ≤ j := by omega
          simpa only [v1, alloc.vec.Vec.set_val_eq, List.getElem_set_ne hje] using hv j hj hge
      obtain ⟨final,lfinal,hfinal,efinal⟩ := ih k s1 v1 (by omega) (by omega) lv1 cs1 es1' hv1
      have hpr : Slice.index_usize (alloc.vec.Vec.deref prefixes) k = Result.ok p := by
        simp [Slice.index_usize, alloc.vec.Vec.deref, p, lp, hk]
      have hxr : Slice.index_usize flat k = Result.ok x := by
        simp [Slice.index_usize, x, hk]
      have hvr : alloc.vec.Vec.index_usize v k = Result.ok (v.val[k.val]'(by omega)) := by
        simp [alloc.vec.Vec.index_usize, lv, hk]
      refine ⟨final,lfinal,?_,efinal⟩
      unfold aspis_r1_cost_probe.verifier.batch_suffix_inverses_loop at hfinal ⊢
      rw [loop]
      simp only [k] at hpr hxr hvr
      simpa [k, v1, aspis_r1_cost_probe.verifier.batch_suffix_inverses_loop.body,
        hg, ite_true, bind_lift, hpr, bind_ok, ho, alloc.vec.Vec.index_mut_slice_index,
        alloc.vec.Vec.index_mut_usize, hvr, hxr, hs1] using hfinal
  let v : alloc.vec.Vec aspis_core.field.M31 := alloc.vec.Vec.from
    (List.replicate flat.val.length aspis_core.field.M31.ZERO) (by simpa using flat.property)
  have hv : alloc.vec.Vec.resize aspis_core.field.M31.Insts.CoreCloneClone
      (alloc.vec.Vec.with_capacity _ (Slice.len flat)) (Slice.len flat) aspis_core.field.M31.ZERO = Result.ok v := by
    simp [alloc.vec.Vec.resize, alloc.vec.Vec.with_capacity,
      aspis_core.field.M31.Insts.CoreCloneClone, aspis_core.field.M31.Insts.CoreCloneClone.clone,
      alloc.vec.Vec.new, v]
    apply alloc.vec.Vec.ext
    simp [List.resize]
  have esi : absM31 inv = (xs.take (Slice.len flat).val).prod⁻¹ := by
    have lxs : xs.length = flat.val.length := by simp [xs]
    simp only [Slice.len_val, Slice.length]
    rw [← lxs, List.take_length, ei, hprod]
  obtain ⟨out,le,he,ee⟩ := aux flat.val.length (Slice.len flat) inv v (by simp) (by simp)
    (by simp [v]) ci esi (by
      intro j hj hge
      have hl : (Slice.len flat).val = flat.val.length := by simp
      omega)
  have hrun : aspis_r1_cost_probe.verifier.batch_suffix_inverses flat
      (alloc.vec.Vec.deref prefixes) product = Result.ok out := by
    simp only [aspis_r1_cost_probe.verifier.batch_suffix_inverses, hi, bind_ok, hv, he]
  refine ⟨out,le,?_,ee⟩
  rw [hp, bind_ok]
  exact hrun

#print axioms geometry_batch_nonzero_refines
end AspisRefine
