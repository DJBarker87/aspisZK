import MerkleTreeRefine
import P10.Merkle

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Recomputed Merkle Multiproof Refinement (`MultiproofRefine`)

Refines `f5w24_prover.PrunedArityTree.multiproof_recomputed` (`AspisV2Prover/Funs.lean:26379`)
directly to `Strict.Run.siblings` (`P10/Merkle.lean:23`) and discharges the `none`
(`Err verifier.Error.Merkle` in `append_paths`) branch on every committed tree.
-/

/-- Missing siblings of an explicit list of leaf indices (sorted ascending per level), matching
`Strict.Run.siblings` in `P10/Merkle.lean`. -/
def merkleSiblingsOfList (indices : List ℕ) (a : Layers) : Bytes :=
  (List.range 21).flatMap fun n =>
    let s : Finset ℕ := (indices.map (· / 2 ^ n)).toFinset
    (((s.image Strict.Run.sibling) \ s).sort (· ≤ ·)).flatMap fun i => octets (a n i)

theorem merkleSiblingsOfList_eq_siblings (u : Locations) (indices : List ℕ) (a : Layers)
    (hcov : ∀ x, x ∈ indices ↔ ∃ j : Fin 21, u j = x) :
    merkleSiblingsOfList indices a = Strict.Run.siblings u a := by
  unfold merkleSiblingsOfList Strict.Run.siblings
  apply List.flatMap_congr
  intro n _
  have hset : (indices.map (· / 2 ^ n)).toFinset = active u n := by
    ext y
    simp only [List.mem_toFinset, List.mem_map, active, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (hcov x).mp hx
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨u j, (hcov (u j)).mpr ⟨j, rfl⟩, rfl⟩
  rw [hset]

private def dedupParents : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    match dedupParents rest with
    | [] => [a / 2]
    | p :: ps => if a / 2 = p then p :: ps else a / 2 :: p :: ps

private def levelMissing : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    if a % 2 = 0 then
      match rest with
      | b :: tail =>
        if b = a + 1 then levelMissing tail
        else (a + 1) :: levelMissing (b :: tail)
      | [] => [a + 1]
    else
      (a - 1) :: levelMissing rest

private theorem dedupParents_spec (row : List ℕ) (hs : List.Pairwise (· < ·) row) :
    List.Pairwise (· < ·) (dedupParents row) ∧
    (∀ p, p ∈ dedupParents row ↔ ∃ a ∈ row, a / 2 = p) := by
  induction row with
  | nil => simp [dedupParents]
  | cons a rest ih =>
    obtain ⟨hgt, hrest⟩ := List.pairwise_cons.mp hs
    obtain ⟨hp_sorted, hp_mem⟩ := ih hrest
    cases hdp : dedupParents rest with
    | nil =>
      rw [dedupParents, hdp]
      refine ⟨List.pairwise_singleton _ _, ?_⟩
      intro p
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (rfl | ⟨b, hb, rfl⟩)
        · rfl
        · exfalso; have := (hp_mem (b / 2)).mpr ⟨b, hb, rfl⟩; rw [hdp] at this; simp at this
    | cons q qs =>
      have hq_mem : q ∈ dedupParents rest := by rw [hdp]; exact List.mem_cons_self
      obtain ⟨b, hb, hbq⟩ := (hp_mem q).mp hq_mem
      have hab : a < b := hgt b hb
      rw [dedupParents, hdp]; dsimp only
      by_cases heq : a / 2 = q
      · rw [ite_eq_left heq]
        rw [hdp] at hp_sorted
        refine ⟨hp_sorted, ?_⟩
        intro p
        rw [← hdp, hp_mem]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, rfl⟩
        · rintro (rfl | h)
          · exact ⟨b, hb, by omega⟩
          · exact h
      · rw [ite_eq_right heq]
        have hlt : a / 2 < q := by omega
        rw [hdp] at hp_sorted
        obtain ⟨hq_lt, _⟩ := List.pairwise_cons.mp hp_sorted
        refine ⟨List.pairwise_cons.mpr ⟨?_, hp_sorted⟩, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact hlt
          · exact lt_trans hlt (hq_lt x hxs)
        · intro p
          have hpm := hp_mem p
          rw [hdp, List.mem_cons] at hpm
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (hpm.mp h)
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (hpm.mpr h)

private theorem levelMissing_spec_aux : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n →
    List.Pairwise (· < ·) l →
    List.Pairwise (· < ·) (levelMissing l) ∧
    (∀ x, x ∈ levelMissing l ↔ (∃ y ∈ l, Strict.Run.sibling y = x) ∧ x ∉ l)
  | 0, l, hl, _ => by
    cases l with
    | nil => simp [levelMissing]
    | cons _ _ => simp at hl
  | n + 1, l, hl, hpl => by
    cases l with
    | nil => simp [levelMissing]
    | cons u rest' =>
      obtain ⟨hu_lt, hrest_p⟩ := List.pairwise_cons.mp hpl
      unfold levelMissing
      by_cases hev : u % 2 = 0
      · rw [ite_eq_left hev]
        cases rest' with
        | nil =>
          refine ⟨List.pairwise_singleton _ _, ?_⟩
          intro x
          simp only [List.mem_cons, List.not_mem_nil, or_false, Strict.Run.sibling]
          constructor
          · rintro rfl; exact ⟨⟨u, rfl, ite_eq_left hev⟩, by omega⟩
          · rintro ⟨⟨y, rfl, h⟩, _⟩; rw [ite_eq_left hev] at h; exact h.symm
        | cons v tail =>
          dsimp only
          obtain ⟨hv_lt, htail_p⟩ := List.pairwise_cons.mp hrest_p
          have huv : u < v := hu_lt v List.mem_cons_self
          by_cases hpair : v = u + 1
          · rw [ite_eq_left hpair]
            obtain ⟨hsp, hsm⟩ := levelMissing_spec_aux n tail (by simp at hl; omega) htail_p
            refine ⟨hsp, ?_⟩
            intro x
            rw [hsm]
            have hgt_tail : ∀ z ∈ tail, u + 1 < z := fun z hz => hpair ▸ hv_lt z hz
            constructor
            · rintro ⟨⟨z, hz, rfl⟩, hx_nt⟩
              have hsz : Strict.Run.sibling z ≠ u ∧ Strict.Run.sibling z ≠ v := by
                have hzgt := hgt_tail z hz; unfold Strict.Run.sibling; split <;> omega
              refine ⟨⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), rfl⟩, ?_⟩
              simp only [List.mem_cons, not_or]; exact ⟨hsz.1, hsz.2, hx_nt⟩
            · rintro ⟨⟨z, hz, rfl⟩, hx_n⟩
              simp only [List.mem_cons, not_or] at hx_n
              rcases List.mem_cons.mp hz with rfl | hzv
              · exfalso; apply hx_n.2.1; simp [Strict.Run.sibling, hev, hpair]
              · rcases List.mem_cons.mp hzv with rfl | hzt
                · exfalso; apply hx_n.1
                  have hvodd : (u + 1) % 2 ≠ 0 := by omega
                  simp [Strict.Run.sibling, hpair, hvodd]
                · exact ⟨⟨z, hzt, rfl⟩, hx_n.2.2⟩
          · rw [ite_eq_right hpair]
            obtain ⟨hsp, hsm⟩ := levelMissing_spec_aux n (v :: tail) (by simp only [List.length_cons] at hl ⊢; omega) hrest_p
            have hv_ge : u + 2 ≤ v := by omega
            have hlt_all : ∀ y ∈ levelMissing (v :: tail), u + 1 < y := by
              intro y hy
              obtain ⟨⟨z, hz, rfl⟩, _⟩ := (hsm y).mp hy
              have hz_ge : u + 2 ≤ z := by
                rcases List.mem_cons.mp hz with rfl | hzt
                · exact hv_ge
                · have := hv_lt z hzt; omega
              by_cases hz_eq : z = u + 2
              · subst hz_eq; have hze : (u + 2) % 2 = 0 := by omega
                simp [Strict.Run.sibling, hze]
              · unfold Strict.Run.sibling; split <;> omega
            refine ⟨List.pairwise_cons.mpr ⟨hlt_all, hsp⟩, ?_⟩
            intro x
            rw [List.mem_cons, hsm]
            have hnt_u1 : u + 1 ∉ u :: v :: tail := by
              simp only [List.mem_cons, not_or]
              refine ⟨by omega, by omega, fun h => by have := hv_lt _ h; omega⟩
            constructor
            · rintro (rfl | ⟨⟨z, hz, rfl⟩, hx_n⟩)
              · exact ⟨⟨u, List.mem_cons_self, by simp [Strict.Run.sibling, hev]⟩, hnt_u1⟩
              · have hne_u : Strict.Run.sibling z ≠ u := by
                  have hz_ge : u + 2 ≤ z := by
                    rcases List.mem_cons.mp hz with rfl | hzt
                    · exact hv_ge
                    · have := hv_lt z hzt; omega
                  unfold Strict.Run.sibling; split <;> omega
                exact ⟨⟨z, List.mem_cons_of_mem _ hz, rfl⟩, by
                  simp only [List.mem_cons, not_or]; exact ⟨hne_u, by simpa [List.mem_cons, not_or] using hx_n⟩⟩
            · rintro ⟨⟨z, hz, rfl⟩, hx_n⟩
              rcases List.mem_cons.mp hz with rfl | hzv
              · left; simp [Strict.Run.sibling, hev]
              · right; exact ⟨⟨z, hzv, rfl⟩, fun hm => hx_n (List.mem_cons_of_mem _ hm)⟩
      · rw [ite_eq_right hev]
        obtain ⟨hsp, hsm⟩ := levelMissing_spec_aux n rest' (by simp at hl; omega) hrest_p
        have hlt_all : ∀ y ∈ levelMissing rest', u - 1 < y := by
          intro y hy
          obtain ⟨⟨z, hz, rfl⟩, _⟩ := (hsm y).mp hy
          have huz : u < z := hu_lt z hz
          by_cases hz_eq : z = u + 1
          · subst hz_eq; have hze : (u + 1) % 2 = 0 := by omega
            simp [Strict.Run.sibling, hze]; omega
          · unfold Strict.Run.sibling; split <;> omega
        refine ⟨List.pairwise_cons.mpr ⟨hlt_all, hsp⟩, ?_⟩
        intro x
        rw [List.mem_cons, hsm]
        have hnt_um1 : u - 1 ∉ u :: rest' := by
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, fun h => by have := hu_lt _ h; omega⟩
        constructor
        · rintro (rfl | ⟨⟨z, hz, rfl⟩, hx_n⟩)
          · exact ⟨⟨u, List.mem_cons_self, by simp [Strict.Run.sibling, hev]⟩, hnt_um1⟩
          · have hne_u : Strict.Run.sibling z ≠ u := by
              have huz : u < z := hu_lt z hz
              by_cases hz_eq : z = u + 1
              · subst hz_eq; have hze : (u + 1) % 2 = 0 := by omega
                simp [Strict.Run.sibling, hze]; omega
              · unfold Strict.Run.sibling; split <;> omega
            exact ⟨⟨z, List.mem_cons_of_mem _ hz, rfl⟩, by
              simp only [List.mem_cons, not_or]; exact ⟨hne_u, hx_n⟩⟩
        · rintro ⟨⟨z, hz, rfl⟩, hx_n⟩
          rcases List.mem_cons.mp hz with rfl | hzr
          · left; simp [Strict.Run.sibling, hev]
          · right; exact ⟨⟨z, hzr, rfl⟩, fun hm => hx_n (List.mem_cons_of_mem _ hm)⟩

private theorem levelMissing_eq_finset_sort (row : List ℕ) (hs : List.Pairwise (· < ·) row) :
    levelMissing row = ((row.toFinset.image Strict.Run.sibling) \ row.toFinset).sort (· ≤ ·) := by
  obtain ⟨hp, hm⟩ := levelMissing_spec_aux row.length row le_rfl hs
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (hp.imp fun h => le_of_lt h)
    (((row.toFinset.image Strict.Run.sibling) \ row.toFinset).pairwise_sort (· ≤ ·)) ?_
  refine (List.perm_ext_iff_of_nodup (hp.imp fun h => ne_of_lt h)
    (((row.toFinset.image Strict.Run.sibling) \ row.toFinset).sort_nodup (· ≤ ·))).mpr ?_
  intro x
  rw [hm, Finset.mem_sort, Finset.mem_sdiff, Finset.mem_image]
  simp only [List.mem_toFinset]

private theorem dedupParents_iter (indices : List ℕ) (hs : List.Pairwise (· < ·) indices) (n : ℕ) :
    List.Pairwise (· < ·) (dedupParents^[n] indices) ∧
    (dedupParents^[n] indices).toFinset = (indices.map (· / 2 ^ n)).toFinset := by
  induction n with
  | zero => refine ⟨hs, ?_⟩; ext x; simp
  | succ n ih =>
    obtain ⟨hp, hset⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨hp', hm'⟩ := dedupParents_spec _ hp
    refine ⟨hp', ?_⟩
    ext y
    simp only [List.mem_toFinset, hm', List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ (dedupParents^[n] indices).toFinset := List.mem_toFinset.mpr ha
      rw [hset, List.mem_toFinset, List.mem_map] at ha'
      obtain ⟨x, hx, rfl⟩ := ha'
      exact ⟨x, hx, by rw [pow_succ, Nat.div_div_eq_div_mul]⟩
    · rintro ⟨x, hx, rfl⟩
      have ha' : x / 2 ^ n ∈ (dedupParents^[n] indices).toFinset := by
        rw [hset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      exact ⟨x / 2 ^ n, List.mem_toFinset.mp ha', by rw [pow_succ, Nat.div_div_eq_div_mul]⟩

private theorem u32_step_next_lt (p lim : U32) (hp : p.val < lim.val) (hlim : lim.val ≤ 2) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := p, «end» := lim } =
      Result.ok (some p, {
        start := UScalar.ofNatCore (p.val + 1) (by change p.val + 1 < 2 ^ 32; omega),
        «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.clone.CloneU32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU32.lt p lim = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt, hp]
  have hcl : liftFun1 core.clone.impls.CloneU32.clone p = Result.ok p := rfl
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked p 1#usize =
      Result.ok (some (UScalar.ofNatCore (p.val + 1) (by change p.val + 1 < 2 ^ 32; omega))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : p.val + (1#usize).val ≤ UScalar.max .U32 := by
      have h1v : (1#usize).val = 1 := rfl
      have hmax : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max_eq]
      omega
    rw [dite_eq_left hltmax]
    rfl
  rw [hfc, bind_ok]

private theorem u32_step_next_eq (lim : U32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := lim, «end» := lim } =
      Result.ok (none, { start := lim, «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU32.lt lim lim = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt]
  rw [hlt, bind_ok]; simp

private theorem u32_or_val (a b : U32) : (a ||| b).val = a.val ||| b.val :=
  BitVec.toNat_or a.bv b.bv

private theorem u32_and_val (a b : U32) : (a &&& b).val = a.val &&& b.val :=
  BitVec.toNat_and a.bv b.bv

private theorem u32_shl_val (a b : U32) (hb : b.val < 32) :
    (U32.wrapping_shl a b).val = (a.val <<< b.val) % 2 ^ 32 := by
  change (a.bv <<< (b.val % 32)).toNat = (a.val <<< b.val) % 2 ^ 32
  rw [Nat.mod_eq_of_lt hb, BitVec.toNat_shiftLeft]; rfl

private theorem u32_shr_val (a b : U32) (hb : b.val < 32) :
    (U32.wrapping_shr a b).val = a.val >>> b.val := by
  change (a.bv >>> (b.val % 32)).toNat = a.val >>> b.val
  rw [Nat.mod_eq_of_lt hb, BitVec.toNat_ushiftRight]; rfl

private theorem u32_or_slot_val (base slot : U32) (hslot : slot.val < 2) (hbase_even : base.val % 2 = 0) :
    (base ||| slot).val = base.val + slot.val := by
  rw [u32_or_val]
  rcases (show slot.val = 0 ∨ slot.val = 1 by omega) with h0 | h1
  · rw [h0]; simp
  · rw [h1]
    have hbit : base.val ||| 1 = base.val + 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
        have : (base.val + 1) % 2 = 1 := by omega
        simp [this]
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have h1k : (1 / 2 : ℕ).testBit k = false := by simp
        have hdiv : (base.val + 1) / 2 = base.val / 2 := by omega
        rw [h1k, Bool.or_false, hdiv]
    exact hbit

private theorem mp_loop0_refines (indices : Slice U32) (hlen_le : indices.val.length ≤ 21)
    (hsorted : List.Pairwise (· < ·) (indices.val.map (·.val))) :
    ∃ sub_out : alloc.vec.Vec U32,
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0
        { start := 0#usize, «end» := Slice.len indices } indices (alloc.vec.Vec.new U32) =
        Result.ok (sub_out, true) ∧
      sub_out.val.map (·.val) = (indices.val.map (·.val)).map (· / 256) := by
  let idxNat := indices.val.map (·.val)
  have haux : ∀ (k : ℕ) (i : Usize) (_ : i.val + k = indices.val.length)
      (sub_ids : alloc.vec.Vec U32)
      (hacc : sub_ids.val.map (·.val) = (idxNat.take i.val).map (· / 256)),
      ∃ sub_out : alloc.vec.Vec U32,
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0
          { start := i, «end» := Slice.len indices } indices sub_ids = Result.ok (sub_out, true) ∧
        sub_out.val.map (·.val) = idxNat.map (· / 256) := by
    intro k; induction k with
    | zero =>
      intro i hi sub_ids hacc
      have hieq : i = Slice.len indices := UScalar.val_eq_imp _ _ (by change i.val = indices.val.length; omega)
      subst hieq
      refine ⟨sub_ids, ?_, ?_⟩
      · have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body indices
            { start := Slice.len indices, «end» := Slice.len indices } sub_ids =
            Result.ok (ControlFlow.done (sub_ids, true)) := by
          unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body
          rw [usize_step_next_eq_w, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]
      · rw [hacc, List.take_of_length_le (by simp [idxNat])]
    | succ k ih =>
      intro i hi sub_ids hacc
      have hilt : i.val < indices.val.length := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_w (i.val + 1) (by omega))
      have hnext := usize_step_next_lt_w i (Slice.len indices) hilt (by change indices.val.length ≤ 2 ^ 25; omega)
      let x := indices.val[i.val]'hilt
      have hidx_cur : Slice.index_usize indices i = Result.ok x :=
        slice_index_usize_eq indices i hilt
      have hsb : UScalar.cast .U32 f5w24_prover.SUBTREE_BITS = 8#u32 := by
        unfold f5w24_prover.SUBTREE_BITS; apply UScalar.val_eq_imp
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 8 < 2 ^ 32; omega)]; rfl
      let sid := U32.wrapping_shr x 8#u32
      have hsid_val : sid.val = x.val / 256 := by
        rw [u32_shr_val x 8#u32 (by decide), Nat.shiftRight_eq_div_pow, show (8#u32).val = 8 from rfl]
      have hsub_len : sub_ids.val.length = i.val := by
        have := congrArg List.length hacc
        simp only [List.length_map, List.length_take, idxNat] at this; omega
      obtain ⟨sub_ids1, hpush, hsub1⟩ := push_vec_ok sub_ids sid (by omega)
      have hacc1 : sub_ids1.val.map (·.val) = (idxNat.take i1.val).map (· / 256) := by
        rw [hsub1, List.map_append, List.map_singleton, hacc, hsid_val]
        have ht : idxNat.take (i.val + 1) = idxNat.take i.val ++ [x.val] := by
          rw [List.take_succ_eq_append_getElem (by simp [idxNat]; exact hilt)]; simp [idxNat, x]
        change _ = (idxNat.take (i.val + 1)).map (· / 256)
        rw [ht, List.map_append, List.map_singleton]
      obtain ⟨sub_out, hout, hout_map⟩ := ih i1 (by change i.val + 1 + k = indices.val.length; omega) sub_ids1 hacc1
      refine ⟨sub_out, ?_, hout_map⟩
      have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body indices
          { start := i, «end» := Slice.len indices } sub_ids =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := Slice.len indices }, sub_ids1)) := by
        unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        by_cases hgt0 : i > 0#usize
        · rw [ite_eq_left hgt0]
          have hi_pos : 0 < i.val := hgt0
          let iprev := Usize.wrapping_sub i 1#usize
          have hiprev : iprev.val = i.val - 1 := by
            rw [Usize.wrapping_sub_val_eq]
            have hlt_s : i.val - 1 < UScalar.size .Usize := by
              rw [UScalar.size_def]; exact usize_lt_pow_w _ (by omega)
            have : i.val + (UScalar.size .Usize - 1) = (i.val - 1) + UScalar.size .Usize := by omega
            change (i.val + (UScalar.size .Usize - 1)) % UScalar.size .Usize = i.val - 1
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]
          let xp := indices.val[i.val - 1]'(by omega)
          have hidx_prev : Slice.index_usize indices iprev = Result.ok xp := by
            rw [slice_index_usize_eq indices iprev (by omega)]
            congr 1; simp [xp, hiprev]
          have hxp_lt : xp.val < x.val := by
            have hp := List.pairwise_iff_getElem.mp hsorted (i.val - 1) i.val
              (by simp; omega) (by simp; omega) (by omega)
            simpa [xp, x] using hp
          have hnge : ¬ (xp ≥ x) := by intro h; have : xp.val ≥ x.val := h; omega
          rw [bind_lift, show Usize.wrapping_sub i 1#usize = iprev from rfl, hidx_prev, bind_ok,
              hidx_cur, bind_ok, ite_eq_right hnge, bind_lift, hsb, bind_lift,
              show U32.wrapping_shr x 8#u32 = sid from rfl, hpush, bind_ok]
        · rw [ite_eq_right hgt0, hidx_cur, bind_ok, bind_lift, hsb, bind_lift,
              show U32.wrapping_shr x 8#u32 = sid from rfl, hpush, bind_ok]
      conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
  exact haux indices.val.length 0#usize (by simp) (alloc.vec.Vec.new U32) (by simp [alloc.vec.Vec.new])

private theorem mp_loop1_refines {H FLeaves : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (fnInst : core.ops.function.Fn FLeaves U32 (core.result.Result (alloc.vec.Vec Block) verifier.Error))
    (O : Bytes → Block) (hO : SingleOracle inst hash O) (htrunc : VecTruncateSpec)
    (leaves : ℕ → Block) (tree : f5w24_prover.PrunedArityTree) (htree : TreeCommitted O leaves tree)
    (fast_sha : Bool) (build_sub : FLeaves) (sub_ids1 : alloc.vec.Vec U32)
    (hsub1_len : sub_ids1.val.length ≤ 21) (hsub1_lt : ∀ s ∈ sub_ids1.val, s.val < 8192)
    (hsub_fn : ∀ sid : U32, sid.val < 8192 →
      ∃ sub_leaves : alloc.vec.Vec Block,
        fnInst.call build_sub sid = Result.ok (core.result.Result.Ok sub_leaves) ∧
        sub_leaves.val = fullMerkleRow O leaves 0 (256 * sid.val) 256) :
    let count := alloc.vec.Vec.len sub_ids1
      ∃ locals_out : alloc.vec.Vec f5w24_prover.LocalSubtree,
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 inst fnInst
          { start := 0#usize, «end» := count } tree hash fast_sha build_sub sub_ids1
          (alloc.vec.Vec.with_capacity f5w24_prover.LocalSubtree count) =
          Result.ok (tree, locals_out) ∧
        ∃ hloc_out : locals_out.val.length = count.val,
          ∀ (j : ℕ) (hj : j < count.val),
            LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals_out.val[j]'(by omega)) := by
  let count := alloc.vec.Vec.len sub_ids1
  have haux : ∀ (k : ℕ) (idx : Usize) (_ : idx.val + k = count.val)
      (locals : alloc.vec.Vec f5w24_prover.LocalSubtree)
      (hloc_len : locals.val.length = idx.val)
      (hloc_inv : ∀ (j : ℕ) (hj : j < idx.val),
        LocalSubtreeCommitted O leaves (sub_ids1.val[j]'(by change j < count.val at *; omega))
          (locals.val[j]'(by omega))),
      ∃ locals_out : alloc.vec.Vec f5w24_prover.LocalSubtree,
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 inst fnInst
          { start := idx, «end» := count } tree hash fast_sha build_sub sub_ids1 locals =
          Result.ok (tree, locals_out) ∧
        ∃ hloc_out : locals_out.val.length = count.val,
          ∀ (j : ℕ) (hj : j < count.val),
            LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals_out.val[j]'(by omega)) := by
    intro k; induction k with
    | zero =>
      intro idx hidx locals hloc_len hloc_inv
      have heq : idx = count := UScalar.val_eq_imp idx count (by omega)
      subst heq
      refine ⟨locals, ?_, hloc_len, hloc_inv⟩
      have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body inst fnInst
          tree hash fast_sha build_sub sub_ids1 { start := count, «end» := count } locals =
          Result.ok (ControlFlow.done (tree, locals)) := by
        unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro idx hidx locals hloc_len hloc_inv
      have hcnt : count.val = sub_ids1.val.length := rfl
      have hilt : idx.val < count.val := by omega
      let idx1 : Usize := UScalar.ofNatCore (idx.val + 1) (usize_lt_pow_w (idx.val + 1) (by omega))
      have hidx1 : idx1.val = idx.val + 1 := rfl
      have hnext := usize_step_next_lt_w idx count hilt (by omega)
      let sid := sub_ids1.val[idx.val]'hilt
      have hsid_lt : sid.val < 8192 := hsub1_lt sid (List.getElem_mem _)
      have hsid_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) sub_ids1 idx = Result.ok sid :=
        vec_index_usize_eq sub_ids1 idx hilt
      obtain ⟨sub_leaves, hfn_ok, hsub_row⟩ := hsub_fn sid hsid_lt
      obtain ⟨ls, hls_ok, hls_comm⟩ := local_subtree_new_refines inst hash O hO htrunc leaves sid sub_leaves fast_sha hsub_row
      let lv0 := tree.levels.val[0]'(by rw [htree.levels_len]; omega)
      have hlv0_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
          tree.levels 0#usize = Result.ok lv0 :=
        vec_index_usize_eq tree.levels 0#usize (by change 0 < tree.levels.val.length; rw [htree.levels_len]; decide)
      have hlv0_row : lv0.val = fullMerkleRow O leaves 8 0 8192 := by
        simpa [lv0] using htree.level_row 0 (by decide)
      have hsid_cast : (UScalar.cast .Usize sid).val = sid.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by omega))
      have ha_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) lv0
          (UScalar.cast .Usize sid) = Result.ok (fullMerkleLayer O leaves 8 sid.val) := by
        have hlen_lv0 : lv0.val.length = 8192 := by rw [hlv0_row, fullMerkleRow_length]
        rw [vec_index_usize_eq lv0 (UScalar.cast .Usize sid) (by rw [hsid_cast, hlen_lv0]; exact hsid_lt)]
        apply congrArg Result.ok
        simp only [hlv0_row, fullMerkleRow, List.getElem_map, List.getElem_range, hsid_cast, zero_add]
      have hpeq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ls.root
          (fullMerkleLayer O leaves 8 sid.val) = Result.ok true := by
        rw [hls_comm.root_eq]
        unfold core.array.equality.PartialEqArray.eq
        simp only [↓reduceIte]
        have hne_self : ∀ a : U8, liftFun2 core.cmp.impls.PartialEqU8.ne a a = Result.ok false := fun a => by
          simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
        have hl : ∀ (xs : List U8),
            List.allM (fun (x, y) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; Result.ok (decide (¬ b = true)))
              (xs.zip xs) = Result.ok true := by
          intro xs; induction xs with
          | nil => rfl
          | cons a t iht =>
            rw [List.zip_cons_cons, List.allM_cons]; dsimp only
            rw [hne_self, bind_ok]
            have hstep : (do
                let __do_lift ← Result.ok (decide (¬ false = true))
                if __do_lift = true then
                  List.allM (fun x : U8 × U8 => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2; Result.ok (decide (¬ b = true))) (t.zip t)
                else pure false) =
                List.allM (fun (x, y) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; Result.ok (decide (¬ b = true))) (t.zip t) := by
              rw [show (decide (¬ false = true)) = true from rfl]
              change Std.bind (Result.ok true) (fun b => if b = true then
                  List.allM (fun x : U8 × U8 => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2; Result.ok (decide (¬ b = true))) (t.zip t)
                else pure false) = _
              rw [bind_ok]; simp only [↓reduceIte]
            rw [hstep]; exact iht
        exact hl _
      obtain ⟨locals1, hpush_loc, hloc1_val⟩ := push_vec_ok locals ls (by omega)
      have hloc1_len : locals1.val.length = idx1.val := by
        rw [hloc1_val, List.length_append]; simp; omega
      have hloc1_inv : ∀ (j : ℕ) (hj : j < idx1.val),
          LocalSubtreeCommitted O leaves (sub_ids1.val[j]'(by omega)) (locals1.val[j]'(by omega)) := by
        intro j hj
        by_cases hltj : j < idx.val
        · have heq : locals1.val[j]'(by omega) = locals.val[j]'(by omega) := by
            simp only [hloc1_val]; rw [List.getElem_append_left (by omega)]
          rw [heq]; exact hloc_inv j hltj
        · have hjeq : j = idx.val := by omega
          subst hjeq
          have heq : locals1.val[idx.val]'(by omega) = ls := by
            simp only [hloc1_val]; rw [List.getElem_append_right (by omega)]; simp [hloc_len]
          rw [heq]; exact hls_comm
      obtain ⟨locals_out, hout, hout_len, hout_inv⟩ :=
        ih idx1 (by omega) locals1 hloc1_len hloc1_inv
      refine ⟨locals_out, ?_, hout_len, hout_inv⟩
      have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body inst fnInst
          tree hash fast_sha build_sub sub_ids1 { start := idx, «end» := count } locals =
          Result.ok (ControlFlow.cont ({ start := idx1, «end» := count }, locals1)) := by
        unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hsid_get, bind_ok, hfn_ok, bind_ok]; dsimp only
        rw [hls_ok, bind_ok, hlv0_get, bind_ok, bind_lift, ha_get, bind_ok, hpeq, bind_ok]
        simp only [↓reduceIte, hpush_loc, bind_ok]; rfl
      conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
  exact haux count.val 0#usize (by simp)
    (alloc.vec.Vec.with_capacity f5w24_prover.LocalSubtree count)
    (by simp [alloc.vec.Vec.with_capacity]) (fun _ hj => by change _ < 0 at hj; omega)

private theorem mp_scan_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (sub_ids1 : alloc.vec.Vec U32) (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hsub1_len : sub_ids1.val.length ≤ 21)
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hlocals_inv : ∀ (j : ℕ) (hj : j < sub_ids1.val.length),
      LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals1.val[j]'(by omega)))
    (sid : U32) (hmem : ∃ j : ℕ, j < sub_ids1.val.length ∧ sub_ids1.val[j]? = some sid) :
    let count := alloc.vec.Vec.len sub_ids1
    ∃ pos : Usize, ∃ hplt_out : pos.val < count.val,
      (locals1.val[pos.val]'(by have : count.val = sub_ids1.val.length := rfl; omega)).subtree_id = sid ∧
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0
        count locals1 sid 0#usize = Result.ok pos ∧
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1
        count locals1 sid 0#usize = Result.ok pos := by
  let count := alloc.vec.Vec.len sub_ids1
  have hcnt : count.val = sub_ids1.val.length := rfl
  obtain ⟨j0, hj0, hj0_eq⟩ := hmem
  have haux : ∀ (k : ℕ) (pos : Usize) (_ : pos.val + k = count.val)
      (_ : ∃ j, pos.val ≤ j ∧ j < count.val ∧ sub_ids1.val[j]? = some sid),
      ∃ p : Usize, ∃ hp_out : p.val < count.val, (locals1.val[p.val]'(by omega)).subtree_id = sid ∧
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0
          count locals1 sid pos = Result.ok p ∧
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1
          count locals1 sid pos = Result.ok p := by
    intro k; induction k with
    | zero => intro pos hp ⟨j, hj1, hj2, _⟩; omega
    | succ k ih =>
      intro pos hp ⟨j, hj1, hj2, hj_eq⟩
      have hplt : pos.val < count.val := by omega
      have hplt_us : pos < count := hplt
      let ls := locals1.val[pos.val]'(by omega)
      have hls_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice f5w24_prover.LocalSubtree)
          locals1 pos = Result.ok ls :=
        vec_index_usize_eq locals1 pos (by omega)
      have hls_id : ls.subtree_id = sub_ids1.val[pos.val]'hplt := (hlocals_inv pos.val hplt).id_eq
      by_cases heq : ls.subtree_id = sid
      · refine ⟨pos, hplt, heq, ?_, ?_⟩
        · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0; rw [loop]
          have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body
              count locals1 sid pos = Result.ok (ControlFlow.done pos) := by
            unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body
            rw [ite_eq_left hplt_us, hls_get, bind_ok, heq]; simp
          rw [hbody, bind_ok]
        · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1; rw [loop]
          have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body
              count locals1 sid pos = Result.ok (ControlFlow.done pos) := by
            unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body
            rw [ite_eq_left hplt_us, hls_get, bind_ok, heq]; simp
          rw [hbody, bind_ok]
      · have hj_gt : pos.val + 1 ≤ j := by
          by_contra hle; have : j = pos.val := by omega
          subst this; rw [List.getElem?_eq_getElem hplt] at hj_eq
          injection hj_eq with h'; exact heq (hls_id.trans h')
        let pos1 : Usize := Usize.wrapping_add pos 1#usize
        have hpos1 : pos1.val = pos.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        obtain ⟨p, hp_lt, hp_id, h0, h1⟩ := ih pos1 (by omega) ⟨j, by omega, hj2, hj_eq⟩
        refine ⟨p, hp_lt, hp_id, ?_, ?_⟩
        · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0; rw [loop]
          have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body
              count locals1 sid pos = Result.ok (ControlFlow.cont pos1) := by
            unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body
            rw [ite_eq_left hplt_us, hls_get, bind_ok, ite_eq_left (by simp [heq]), bind_lift]
          rw [hbody, bind_ok]; exact h0
        · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1; rw [loop]
          have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body
              count locals1 sid pos = Result.ok (ControlFlow.cont pos1) := by
            unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body
            rw [ite_eq_left hplt_us, hls_get, bind_ok, ite_eq_left (by simp [heq]), bind_lift]
          rw [hbody, bind_ok]; exact h1
  exact haux count.val 0#usize (by simp) ⟨j0, Nat.zero_le _, hj0, hj0_eq⟩

private theorem mp_lookup_local_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (sub_ids1 : alloc.vec.Vec U32) (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hsub1_len : sub_ids1.val.length ≤ 21)
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hlocals_inv : ∀ (j : ℕ) (hj : j < sub_ids1.val.length),
      LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals1.val[j]'(by omega)))
    (depth : Usize) (hd : depth.val < 8) (child : U32)
    (hcov_ch : ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (child.val / 2 ^ (8 - depth.val))) :
    let count := alloc.vec.Vec.len sub_ids1
    let i3 := Usize.wrapping_sub f5w24_prover.KEEP_LEVEL depth
    let shift := Usize.wrapping_mul f5w24_prover.SHIFT_PER_LEVEL i3
    let i4 := UScalar.cast .U32 shift
    let sid := U32.wrapping_shr child i4
    let i6 := U32.wrapping_shl 1#u32 i4
    let i7 := U32.wrapping_sub i6 1#u32
    let i8 := child &&& i7
    let local_idx := UScalar.cast .Usize i8
    ∃ (pos : Usize) (ls : f5w24_prover.LocalSubtree) (v : alloc.vec.Vec Block),
      pos.val < count.val ∧
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0
        count locals1 sid 0#usize = Result.ok pos ∧
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1
        count locals1 sid 0#usize = Result.ok pos ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice f5w24_prover.LocalSubtree) locals1 pos = Result.ok ls ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) ls.levels depth = Result.ok v ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) v local_idx =
        Result.ok (fullMerkleLayer O leaves depth.val child.val) := by
  dsimp only
  obtain ⟨j0, hj0, hj0_val⟩ := hcov_ch
  have hkeep : f5w24_prover.KEEP_LEVEL.val = 8 := by unfold f5w24_prover.KEEP_LEVEL; rfl
  have hspl : f5w24_prover.SHIFT_PER_LEVEL.val = 1 := by unfold f5w24_prover.SHIFT_PER_LEVEL; rfl
  let i3 := Usize.wrapping_sub f5w24_prover.KEEP_LEVEL depth
  have hi3 : i3.val = 8 - depth.val := by
    rw [Usize.wrapping_sub_val_eq, hkeep]
    have hlt_s : 8 - depth.val < UScalar.size .Usize := by
      rw [UScalar.size_def]; exact usize_lt_pow_w _ (by omega)
    have : 8 + (UScalar.size .Usize - depth.val) = (8 - depth.val) + UScalar.size .Usize := by
      have := usize_lt_pow_w 8 (by decide); rw [UScalar.size_def]; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]
  let shift := Usize.wrapping_mul f5w24_prover.SHIFT_PER_LEVEL i3
  have hshift : shift.val = 8 - depth.val := by
    rw [Usize.wrapping_mul_val_eq, hspl, hi3, one_mul, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
  let i4 := UScalar.cast .U32 shift
  have hi4 : i4.val = 8 - depth.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change shift.val < 2 ^ 32; omega), hshift]
  let sid := U32.wrapping_shr child i4
  have hsid : sid.val = child.val / 2 ^ (8 - depth.val) := by
    rw [u32_shr_val child i4 (by omega), Nat.shiftRight_eq_div_pow, hi4]
  have hsub_eq : sub_ids1.val[j0]? = some sid := by
    rw [List.getElem?_eq_getElem hj0] at hj0_val ⊢
    simp only [Option.map_some, Option.some.injEq] at hj0_val
    congr 1; apply UScalar.val_eq_imp; omega
  obtain ⟨pos, hpos_lt, hpos_id, hsc0, hsc1⟩ :=
    mp_scan_refines O leaves sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv sid ⟨j0, hj0, hsub_eq⟩
  let i6 := U32.wrapping_shl 1#u32 i4
  have hi6 : i6.val = 2 ^ (8 - depth.val) := by
    rw [u32_shl_val 1#u32 i4 (by omega), show (1#u32).val = 1 from rfl, Nat.shiftLeft_eq, one_mul, hi4]
    have hle256 : 2 ^ (8 - depth.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (by omega)
  let i7 := U32.wrapping_sub i6 1#u32
  have hi7 : i7.val = 2 ^ (8 - depth.val) - 1 := by
    have hpos_p : 1 ≤ 2 ^ (8 - depth.val) := Nat.one_le_two_pow
    rw [U32.wrapping_sub_val_eq, hi6, show (1#u32).val = 1 from rfl]
    have hle256 : 2 ^ (8 - depth.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hs : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
    rw [hs]
    have : 2 ^ (8 - depth.val) + (2 ^ 32 - 1) = (2 ^ (8 - depth.val) - 1) + 2 ^ 32 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let i8 := child &&& i7
  have hi8 : i8.val = child.val % 2 ^ (8 - depth.val) := by
    rw [u32_and_val child i7, hi7, Nat.and_two_pow_sub_one_eq_mod]
  let local_idx := UScalar.cast .Usize i8
  have hloc_idx : local_idx.val = child.val % 2 ^ (8 - depth.val) := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have : 2 ^ (8 - depth.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mod_lt child.val (show 0 < 2 ^ (8 - depth.val) from Nat.two_pow_pos _)
      exact usize_lt_pow_w _ (by omega)), hi8]
  let ls := locals1.val[pos.val]'(by change pos.val < sub_ids1.val.length at hpos_lt; omega)
  have hls_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice f5w24_prover.LocalSubtree) locals1 pos =
      Result.ok ls :=
    vec_index_usize_eq locals1 pos (by change pos.val < sub_ids1.val.length at hpos_lt; omega)
  have hls_comm : LocalSubtreeCommitted O leaves sid ls := by
    have hcomm := hlocals_inv pos.val hpos_lt
    have hsid_eq : sub_ids1.val[pos.val]'hpos_lt = sid := by rw [← hcomm.id_eq]; exact hpos_id
    rw [hsid_eq] at hcomm; exact hcomm
  let v := ls.levels.val[depth.val]'(by rw [hls_comm.levels_len]; exact hd)
  have hv_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) ls.levels depth =
      Result.ok v :=
    vec_index_usize_eq ls.levels depth (by rw [hls_comm.levels_len]; exact hd)
  have hv_row : v.val = fullMerkleRow O leaves depth.val (2 ^ (8 - depth.val) * sid.val) (256 / 2 ^ depth.val) :=
    hls_comm.level_row depth.val hd
  have hdiv_pow : 256 / 2 ^ depth.val = 2 ^ (8 - depth.val) := by
    have : 256 = 2 ^ 8 := by decide
    rw [this, Nat.pow_div (by omega) (by decide)]
  have hloc_lt : local_idx.val < v.val.length := by
    rw [hv_row, fullMerkleRow_length, hdiv_pow, hloc_idx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨pos, ls, v, hpos_lt, hsc0, hsc1, hls_get, hv_get, ?_⟩
  rw [vec_index_usize_eq v local_idx hloc_lt]
  apply congrArg Result.ok
  simp only [hv_row, fullMerkleRow, List.getElem_map, List.getElem_range, hsid, hloc_idx]
  congr 1; exact Nat.div_add_mod child.val (2 ^ (8 - depth.val))

private theorem mp_lookup_top_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) (htree : TreeCommitted O leaves tree)
    (depth : Usize) (hd1 : 8 ≤ depth.val) (hd2 : depth.val < 21)
    (child : U32) (hch : child.val < 2 ^ (21 - depth.val)) :
    let i3 := Usize.wrapping_sub depth f5w24_prover.KEEP_LEVEL
    let i4 := UScalar.cast .Usize child
    ∃ v : alloc.vec.Vec Block,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) tree.levels i3 = Result.ok v ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) v i4 =
        Result.ok (fullMerkleLayer O leaves depth.val child.val) := by
  dsimp only
  have hkeep : f5w24_prover.KEEP_LEVEL.val = 8 := by unfold f5w24_prover.KEEP_LEVEL; rfl
  let i3 := Usize.wrapping_sub depth f5w24_prover.KEEP_LEVEL
  have hi3 : i3.val = depth.val - 8 := by
    rw [Usize.wrapping_sub_val_eq, hkeep]
    have hlt_s : depth.val - 8 < UScalar.size .Usize := by
      rw [UScalar.size_def]; exact usize_lt_pow_w _ (by omega)
    have : depth.val + (UScalar.size .Usize - 8) = (depth.val - 8) + UScalar.size .Usize := by
      have := usize_lt_pow_w 21 (by decide); rw [UScalar.size_def]; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]
  let i4 := UScalar.cast .Usize child
  have hi4 : i4.val = child.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have : 2 ^ (21 - depth.val) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
      exact usize_lt_pow_w _ (by omega))
  let v := tree.levels.val[i3.val]'(by rw [htree.levels_len, hi3]; omega)
  have hv_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) tree.levels i3 =
      Result.ok v :=
    vec_index_usize_eq tree.levels i3 (by rw [htree.levels_len, hi3]; omega)
  have hv_row : v.val = fullMerkleRow O leaves (8 + i3.val) 0 (8192 / 2 ^ i3.val) :=
    htree.level_row i3.val (by omega)
  have hdiv_pow : 8192 / 2 ^ i3.val = 2 ^ (21 - depth.val) := by
    have h13 : 8192 = 2 ^ 13 := by decide
    rw [h13, Nat.pow_div (by omega) (by decide), hi3]; congr 1; omega
  have hi4_lt : i4.val < v.val.length := by
    rw [hv_row, fullMerkleRow_length, hdiv_pow, hi4]; exact hch
  refine ⟨v, hv_get, ?_⟩
  rw [vec_index_usize_eq v i4 hi4_lt]
  apply congrArg Result.ok
  simp only [hv_row, fullMerkleRow, List.getElem_map, List.getElem_range, zero_add, hi4]
  congr 1; omega

private theorem mp_slot_emit_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) (htree : TreeCommitted O leaves tree)
    (sub_ids1 : alloc.vec.Vec U32) (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hsub1_len : sub_ids1.val.length ≤ 21)
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hlocals_inv : ∀ (j : ℕ) (hj : j < sub_ids1.val.length),
      LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals1.val[j]'(by omega)))
    (depth : Usize) (hd : depth.val < 21) (row : alloc.vec.Vec U32)
    (i : Usize) (base slot : U32) (hslot : slot.val < 2)
    (hbase_even : base.val % 2 = 0) (hbase_lt : base.val + 1 < 2 ^ (21 - depth.val))
    (hcov_base : depth.val < 8 → ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (base.val / 2 ^ (8 - depth.val)))
    (out : alloc.vec.Vec U8) (hout_bd : out.val.length + 32 ≤ 2 ^ 30)
    (hmiss : ∀ (hi : i.val < row.val.length), (row.val[i.val]'hi).val ≠ base.val + slot.val) :
    let count := alloc.vec.Vec.len sub_ids1
    let slot1 : U32 := UScalar.ofNatCore (slot.val + 1) (by change slot.val + 1 < 2 ^ 32; omega)
    ∃ out1 : alloc.vec.Vec U8,
      out1.val = out.val ++ (fullMerkleLayer O leaves depth.val (base.val + slot.val)).val ∧
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
        tree count locals1 row true depth base { start := slot, «end» := 2#u32 } out i =
      Result.ok (ControlFlow.cont ({ start := slot1, «end» := 2#u32 }, out1, i)) := by
  dsimp only
  let count := alloc.vec.Vec.len sub_ids1
  have hcnt : count.val = sub_ids1.val.length := rfl
  let child := base ||| slot
  have hchild : child.val = base.val + slot.val := u32_or_slot_val base slot hslot hbase_even
  have hchild_lt : child.val < 2 ^ (21 - depth.val) := by omega
  have hchild_cov : depth.val < 8 → ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (child.val / 2 ^ (8 - depth.val)) := by
    intro hd8
    have hdiv_eq : child.val / 2 ^ (8 - depth.val) = base.val / 2 ^ (8 - depth.val) := by
      have h2d : 2 ∣ 2 ^ (8 - depth.val) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := h2d
      rw [hchild, hq]
      have : (base.val + slot.val) / 2 = base.val / 2 := by omega
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, this]
    rw [hdiv_eq]; exact hcov_base hd8
  let blk := fullMerkleLayer O leaves depth.val child.val
  obtain ⟨out1, hext, hout1⟩ := vec_extend_u8 out (Array.to_slice blk) (by
    rw [Array.val_to_slice, blk.property]; exact hout_bd)
  refine ⟨out1, ?_, ?_⟩
  · rw [hout1, Array.val_to_slice]; simp only [blk, hchild]
  · unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
    rw [u32_step_next_lt slot 2#u32 hslot le_rfl, prod_bind_ok]; dsimp only
    rw [bind_lift]
    by_cases hilt : i < alloc.vec.Vec.len row
    · rw [ite_eq_left hilt]
      have hi_lt : i.val < row.val.length := hilt
      have hr_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row i =
          Result.ok (row.val[i.val]'hi_lt) :=
        vec_index_usize_eq row i hi_lt
      have hneq : row.val[i.val]'hi_lt ≠ child := fun heq => hmiss hi_lt (by rw [← hchild, heq])
      rw [hr_get, bind_ok, ite_eq_right hneq]
      by_cases hd8 : depth < f5w24_prover.KEEP_LEVEL
      · rw [ite_eq_left hd8]
        have hd8' : depth.val < 8 := by unfold f5w24_prover.KEEP_LEVEL at hd8; exact hd8
        obtain ⟨pos, ls, v, hpos_lt, hsc0, _, hls_g, hv_g, ha_g⟩ :=
          mp_lookup_local_refines O leaves sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv depth hd8' child (hchild_cov hd8')
        have hpos_ne : pos ≠ count := fun h => Nat.lt_irrefl _ (h ▸ hpos_lt)
        simp only [bind_lift]
        rw [hsc0, bind_ok, ite_eq_right hpos_ne, hls_g, bind_ok, hv_g, bind_ok, ha_g, bind_ok, hext, bind_ok]
      · rw [ite_eq_right hd8]
        have hd8' : 8 ≤ depth.val := by
          have hk8 : f5w24_prover.KEEP_LEVEL.val = 8 := by unfold f5w24_prover.KEEP_LEVEL; rfl
          have hnge : ¬ (depth.val < f5w24_prover.KEEP_LEVEL.val) := hd8
          omega
        obtain ⟨v, hv_g, ha_g⟩ := mp_lookup_top_refines O leaves tree htree depth hd8' hd child hchild_lt
        simp only [bind_lift]
        rw [hv_g, bind_ok, ha_g, bind_ok, hext, bind_ok]
    · rw [ite_eq_right hilt]
      by_cases hd8 : depth < f5w24_prover.KEEP_LEVEL
      · rw [ite_eq_left hd8]
        have hd8' : depth.val < 8 := by unfold f5w24_prover.KEEP_LEVEL at hd8; exact hd8
        obtain ⟨pos, ls, v, hpos_lt, _, hsc1, hls_g, hv_g, ha_g⟩ :=
          mp_lookup_local_refines O leaves sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv depth hd8' child (hchild_cov hd8')
        have hpos_ne : pos ≠ count := fun h => Nat.lt_irrefl _ (h ▸ hpos_lt)
        simp only [bind_lift]
        rw [hsc1, bind_ok, ite_eq_right hpos_ne, hls_g, bind_ok, hv_g, bind_ok, ha_g, bind_ok, hext, bind_ok]
      · rw [ite_eq_right hd8]
        have hd8' : 8 ≤ depth.val := by
          have hk8 : f5w24_prover.KEEP_LEVEL.val = 8 := by unfold f5w24_prover.KEEP_LEVEL; rfl
          have hnge : ¬ (depth.val < f5w24_prover.KEEP_LEVEL.val) := hd8
          omega
        obtain ⟨v, hv_g, ha_g⟩ := mp_lookup_top_refines O leaves tree htree depth hd8' hd child hchild_lt
        simp only [bind_lift]
        rw [hv_g, bind_ok, ha_g, bind_ok, hext, bind_ok]

private theorem mp_slot_hit_refines (tree : f5w24_prover.PrunedArityTree) (count : Usize)
    (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree) (depth : Usize) (row : alloc.vec.Vec U32)
    (i : Usize) (hi : i.val < row.val.length) (base slot : U32) (hslot : slot.val < 2)
    (hbase_even : base.val % 2 = 0) (out : alloc.vec.Vec U8)
    (hhit : (row.val[i.val]'hi).val = base.val + slot.val) :
    let slot1 : U32 := UScalar.ofNatCore (slot.val + 1) (by change slot.val + 1 < 2 ^ 32; omega)
    f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
      tree count locals1 row true depth base { start := slot, «end» := 2#u32 } out i =
    Result.ok (ControlFlow.cont ({ start := slot1, «end» := 2#u32 }, out, Usize.wrapping_add i 1#usize)) := by
  have hchild : (base ||| slot).val = base.val + slot.val := u32_or_slot_val base slot hslot hbase_even
  unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
  rw [u32_step_next_lt slot 2#u32 hslot le_rfl, prod_bind_ok]; dsimp only
  rw [bind_lift, ite_eq_left (show i < alloc.vec.Vec.len row from hi)]
  have hr_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row i =
      Result.ok (row.val[i.val]'hi) :=
    vec_index_usize_eq row i hi
  have heq : row.val[i.val]'hi = base ||| slot := UScalar.val_eq_imp _ _ (by omega)
  rw [hr_get, bind_ok, ite_eq_left heq, bind_lift]

private theorem mp_slot_done_refines (tree : f5w24_prover.PrunedArityTree) (count : Usize)
    (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree) (depth : Usize) (row : alloc.vec.Vec U32)
    (i : Usize) (base : U32) (out : alloc.vec.Vec U8) :
    f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0
      { start := 2#u32, «end» := 2#u32 } tree count locals1 out row true depth i base =
    Result.ok (tree, out, true, i) := by
  conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0; rw [loop]
  have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
      tree count locals1 row true depth base { start := 2#u32, «end» := 2#u32 } out i =
      Result.ok (ControlFlow.done (tree, out, true, i)) := by
    unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
    rw [u32_step_next_eq, prod_bind_ok]
  dsimp only; rw [hbody, bind_ok]

private theorem mp_level_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) (htree : TreeCommitted O leaves tree)
    (sub_ids1 : alloc.vec.Vec U32) (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hsub1_len : sub_ids1.val.length ≤ 21)
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hlocals_inv : ∀ (j : ℕ) (hj : j < sub_ids1.val.length),
      LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals1.val[j]'(by omega)))
    (depth : Usize) (hd : depth.val < 21) (row : alloc.vec.Vec U32)
    (hr_len : row.val.length ≤ 21)
    (hr_sorted : List.Pairwise (· < ·) (row.val.map (·.val)))
    (hr_lt : ∀ x ∈ row.val, x.val < 2 ^ (21 - depth.val))
    (hr_cov : depth.val < 8 → ∀ x ∈ row.val, ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (x.val / 2 ^ (8 - depth.val)))
    (out : alloc.vec.Vec U8) (hout_bd : out.val.length + 32 * row.val.length ≤ 2 ^ 30) :
    let count := alloc.vec.Vec.len sub_ids1
    ∃ (out1 : alloc.vec.Vec U8) (nxt : alloc.vec.Vec U32),
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0
        tree count locals1 out row true depth (alloc.vec.Vec.new U32) 0#usize =
        Result.ok (tree, out1, true, nxt) ∧
      bytes out1.val = bytes out.val ++
        ((levelMissing (row.val.map (·.val))).flatMap fun j => octets (value (fullMerkleLayer O leaves depth.val j))) ∧
      nxt.val.map (·.val) = dedupParents (row.val.map (·.val)) ∧
      nxt.val.length ≤ row.val.length ∧
      out1.val.length ≤ out.val.length + 32 * row.val.length := by
  let count := alloc.vec.Vec.len sub_ids1
  have haux : ∀ (rem : ℕ) (i : Usize) (_ : row.val.length - i.val ≤ rem)
      (hi_le : i.val ≤ row.val.length)
      (cur_out : alloc.vec.Vec U8) (cur_nxt : alloc.vec.Vec U32)
      (hcur_bd : cur_out.val.length + 32 * (row.val.length - i.val) ≤ 2 ^ 30)
      (hnxt_len : cur_nxt.val.length ≤ i.val),
      ∃ (out1 : alloc.vec.Vec U8) (nxt : alloc.vec.Vec U32),
        f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0
          tree count locals1 cur_out row true depth cur_nxt i =
          Result.ok (tree, out1, true, nxt) ∧
        bytes out1.val = bytes cur_out.val ++
          ((levelMissing ((row.val.map (·.val)).drop i.val)).flatMap fun j =>
            octets (value (fullMerkleLayer O leaves depth.val j))) ∧
        nxt.val.map (·.val) = cur_nxt.val.map (·.val) ++ dedupParents ((row.val.map (·.val)).drop i.val) ∧
        nxt.val.length ≤ cur_nxt.val.length + (row.val.length - i.val) ∧
        out1.val.length ≤ cur_out.val.length + 32 * (row.val.length - i.val) := by
    intro rem; induction rem with
    | zero =>
      intro i hrem hi_le cur_out cur_nxt _ _
      have hieq : i.val = row.val.length := by omega
      refine ⟨cur_out, cur_nxt, ?_, ?_, ?_, by omega, by omega⟩
      · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0; rw [loop]
        have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
            count locals1 row depth tree cur_out true cur_nxt i =
            Result.ok (ControlFlow.done (tree, cur_out, true, cur_nxt)) := by
          unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
          simp only [↓reduceIte]
          have hge : ¬ (i < alloc.vec.Vec.len row) := by change ¬ (i.val < row.val.length); omega
          rw [ite_eq_right hge]
        dsimp only; rw [hbody, bind_ok]
      · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [levelMissing]
      · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [dedupParents]
    | succ rem ih =>
      intro i hrem hi_le cur_out cur_nxt hcur_bd hnxt_len
      by_cases hilt : i.val < row.val.length
      · let cur := row.val[i.val]'hilt
        have hcur_lt : cur.val < 2 ^ (21 - depth.val) := hr_lt cur (List.getElem_mem _)
        have hcur_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row i = Result.ok cur :=
          vec_index_usize_eq row i hilt
        have hspl : UScalar.cast .U32 f5w24_prover.SHIFT_PER_LEVEL = 1#u32 := by
          unfold f5w24_prover.SHIFT_PER_LEVEL; apply UScalar.val_eq_imp
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 1 < 2 ^ 32; decide)]; rfl
        have har : UScalar.cast .U32 f5w24_prover.TREE_ARITY_LOCAL = 2#u32 := by
          unfold f5w24_prover.TREE_ARITY_LOCAL; apply UScalar.val_eq_imp
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 2 < 2 ^ 32; decide)]; rfl
        let parent := U32.wrapping_shr cur 1#u32
        have hparent : parent.val = cur.val / 2 := by
          rw [u32_shr_val cur 1#u32 (by decide), Nat.shiftRight_eq_div_pow]; simp
        let base := U32.wrapping_shl parent 1#u32
        have hbase : base.val = 2 * (cur.val / 2) := by
          have hlt21 : 2 ^ (21 - depth.val) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
          rw [u32_shl_val parent 1#u32 (by decide), show (1#u32).val = 1 from rfl, Nat.shiftLeft_eq, hparent,
              Nat.mod_eq_of_lt (by omega)]; ring
        have hbase_even : base.val % 2 = 0 := by omega
        have hbase_lt : base.val + 1 < 2 ^ (21 - depth.val) := by
          have h2d : 2 ∣ 2 ^ (21 - depth.val) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := h2d; omega
        have hbase_cov : depth.val < 8 → ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (base.val / 2 ^ (8 - depth.val)) := by
          intro hd8
          have hdiv_eq : base.val / 2 ^ (8 - depth.val) = cur.val / 2 ^ (8 - depth.val) := by
            have h2d : 2 ∣ 2 ^ (8 - depth.val) := dvd_pow_self 2 (by omega)
            obtain ⟨q, hq⟩ := h2d
            rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
          rw [hdiv_eq]; exact hr_cov hd8 cur (List.getElem_mem _)
        obtain ⟨nxt1, hpush_p, hnxt1_val⟩ := push_vec_ok cur_nxt parent (by omega)
        let i1 := Usize.wrapping_add i 1#usize
        have hi1 : i1.val = i.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hdrop_i : (row.val.map (·.val)).drop i.val = cur.val :: (row.val.map (·.val)).drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; exact hilt)]; simp [cur]
        by_cases hev : cur.val % 2 = 0
        · have hs0 := mp_slot_hit_refines tree count locals1 depth row i hilt base 0#u32 (by decide) hbase_even cur_out (by change cur.val = base.val + 0; omega)
          by_cases hpair : ∃ h1 : i.val + 1 < row.val.length, (row.val[i.val + 1]'h1).val = cur.val + 1
          · obtain ⟨hi1_lt, hrow_i1⟩ := hpair
            let i2 := Usize.wrapping_add i1 1#usize
            have hi2 : i2.val = i.val + 2 := by
              rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi1, show (1#usize).val = 1 from rfl]
              exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
            have hi1_lt' : i1.val < row.val.length := by omega
            have hrow_i1' : (row.val[i1.val]'hi1_lt').val = base.val + (1#u32).val := by
              have heq_el : row.val[i1.val]'hi1_lt' = row.val[i.val + 1]'hi1_lt := by congr 1
              rw [heq_el, hrow_i1]; change cur.val + 1 = base.val + 1; omega
            have hs1 := mp_slot_hit_refines tree count locals1 depth row i1 hi1_lt' base 1#u32 (by decide) hbase_even cur_out hrow_i1'
            have hloop4 : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0
                { start := 0#u32, «end» := 2#u32 } tree count locals1 cur_out row true depth i base =
                Result.ok (tree, cur_out, true, i2) := by
              conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0; rw [loop]
              dsimp only; rw [hs0, bind_ok]; dsimp only
              conv_lhs => rw [loop]
              dsimp only; rw [show UScalar.ofNatCore ((0#u32).val + 1) _ = 1#u32 from rfl, hs1, bind_ok]; dsimp only
              exact mp_slot_done_refines tree count locals1 depth row i2 base cur_out
            obtain ⟨out1, nxt, hrest, hout_b, hnxt_m, hnxt_l, hout_l⟩ :=
              ih i2 (by omega) (by omega) cur_out nxt1 (by omega) (by rw [hnxt1_val, List.length_append]; simp; omega)
            refine ⟨out1, nxt, ?_, ?_, ?_, ?_, ?_⟩
            · have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
                  count locals1 row depth tree cur_out true cur_nxt i =
                  Result.ok (ControlFlow.cont (tree, cur_out, true, nxt1, i2)) := by
                unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
                rw [ite_eq_left rfl, ite_eq_left (show i < alloc.vec.Vec.len row from hilt),
                    hcur_get, bind_ok, bind_lift, hspl, bind_lift, bind_lift, bind_lift, bind_lift, har,
                    show U32.wrapping_shr cur 1#u32 = parent from rfl,
                    show U32.wrapping_shl parent 1#u32 = base from rfl, hloop4, prod_bind_ok]
                simp only [hpush_p, bind_ok]; rfl
              conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0; rw [loop]
              dsimp only; rw [hbody, bind_ok]; exact hrest
            · have hdrop2 : (row.val.map (·.val)).drop (i.val + 1) =
                  (cur.val + 1) :: (row.val.map (·.val)).drop (i.val + 2) := by
                rw [List.drop_eq_getElem_cons (by simp; exact hi1_lt)]; simp [hrow_i1]
              rw [hdrop_i, hdrop2]; simp only [levelMissing, ite_eq_left hev, ↓reduceIte]
              simpa [hi2] using hout_b
            · have hdrop2 : (row.val.map (·.val)).drop (i.val + 1) =
                  (cur.val + 1) :: (row.val.map (·.val)).drop (i.val + 2) := by
                rw [List.drop_eq_getElem_cons (by simp; exact hi1_lt)]; simp [hrow_i1]
              rw [hnxt_m, hnxt1_val, List.map_append, List.map_singleton, List.append_assoc,
                  List.singleton_append, hparent, hdrop_i, hdrop2, hi2]
              congr 1
              have hgt2 : ∀ x ∈ (row.val.map (·.val)).drop (i.val + 2), cur.val + 1 < x := by
                intro x hx
                obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_drop, List.getElem_map]
                have hp := List.pairwise_iff_getElem.mp hr_sorted (i.val + 1) (i.val + 2 + m)
                  (by simp; omega) (by simp at hm; simp; omega) (by omega)
                simpa [hrow_i1] using hp
              have hp_eq : (cur.val + 1) / 2 = cur.val / 2 := by omega
              cases hdp : dedupParents ((row.val.map (·.val)).drop (i.val + 2)) with
              | nil =>
                rw [dedupParents, dedupParents, hdp]; simp [hp_eq]
              | cons q qs =>
                have hq_mem : q ∈ dedupParents ((row.val.map (·.val)).drop (i.val + 2)) := by rw [hdp]; exact List.mem_cons_self
                obtain ⟨x, hx, hxq⟩ := ((dedupParents_spec _ (hr_sorted.sublist (List.drop_sublist _ _))).2 q).mp hq_mem
                have hne2 : ¬ (cur.val / 2 = q) := by have := hgt2 x hx; omega
                rw [dedupParents, dedupParents, hdp]; simp [hp_eq, hne2]
            · rw [hnxt1_val, List.length_append] at hnxt_l; simp at hnxt_l; omega
            · omega
          · have hmiss1 : ∀ (hi : i1.val < row.val.length), (row.val[i1.val]'hi).val ≠ base.val + (1#u32).val := by
              intro hi heq; apply hpair
              refine ⟨by omega, ?_⟩
              have heq_el : row.val[i.val + 1]'(by omega) = row.val[i1.val]'hi := by congr 1; exact hi1.symm
              rw [heq_el, heq]; change base.val + 1 = cur.val + 1; omega
            obtain ⟨out_mid, hout_mid_val, hs1⟩ :=
              mp_slot_emit_refines O leaves tree htree sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv
                depth hd row i1 base 1#u32 (by decide) hbase_even hbase_lt hbase_cov cur_out (by omega) hmiss1
            have hloop4 : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0
                { start := 0#u32, «end» := 2#u32 } tree count locals1 cur_out row true depth i base =
                Result.ok (tree, out_mid, true, i1) := by
              conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0; rw [loop]
              dsimp only; rw [hs0, bind_ok]; dsimp only
              conv_lhs => rw [loop]
              dsimp only; rw [show UScalar.ofNatCore ((0#u32).val + 1) _ = 1#u32 from rfl, hs1, bind_ok]; dsimp only
              exact mp_slot_done_refines tree count locals1 depth row i1 base out_mid
            have hout_mid_len : out_mid.val.length = cur_out.val.length + 32 := by
              rw [hout_mid_val, List.length_append, (fullMerkleLayer O leaves depth.val (base.val + (1#u32).val)).property]; rfl
            obtain ⟨out1, nxt, hrest, hout_b, hnxt_m, hnxt_l, hout_l⟩ :=
              ih i1 (by omega) (by omega) out_mid nxt1 (by omega) (by rw [hnxt1_val, List.length_append]; simp; omega)
            refine ⟨out1, nxt, ?_, ?_, ?_, ?_, ?_⟩
            · have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
                  count locals1 row depth tree cur_out true cur_nxt i =
                  Result.ok (ControlFlow.cont (tree, out_mid, true, nxt1, i1)) := by
                unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
                rw [ite_eq_left rfl, ite_eq_left (show i < alloc.vec.Vec.len row from hilt),
                    hcur_get, bind_ok, bind_lift, hspl, bind_lift, bind_lift, bind_lift, bind_lift, har,
                    show U32.wrapping_shr cur 1#u32 = parent from rfl,
                    show U32.wrapping_shl parent 1#u32 = base from rfl, hloop4, prod_bind_ok]
                simp only [hpush_p, bind_ok]; rfl
              conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0; rw [loop]
              dsimp only; rw [hbody, bind_ok]; exact hrest
            · rw [hout_b, hout_mid_val, bytes_append, ← octets_value, List.append_assoc, hdrop_i, hi1]
              congr 1
              have hbase1 : base.val + (1#u32).val = cur.val + 1 := by change base.val + 1 = _; omega
              rw [hbase1]
              cases htl : (row.val.map (·.val)).drop (i.val + 1) with
              | nil => simp [levelMissing, ite_eq_left hev]
              | cons b bs =>
                have hne_b : b ≠ cur.val + 1 := by
                  intro hb; apply hpair
                  have hlt1 : i.val + 1 < row.val.length := by
                    by_contra hge; rw [List.drop_eq_nil_of_le (by simp; omega)] at htl; simp at htl
                  refine ⟨hlt1, ?_⟩
                  have h1 : (row.val.map (·.val)).drop (i.val + 1) =
                      (row.val[i.val + 1]'hlt1).val :: (row.val.map (·.val)).drop (i.val + 2) := by
                    rw [List.drop_eq_getElem_cons (by simp; exact hlt1)]; simp
                  rw [h1] at htl; injection htl with h'; omega
                simp [levelMissing, ite_eq_left hev, ite_eq_right hne_b]
            · rw [hnxt_m, hnxt1_val, List.map_append, List.map_singleton, List.append_assoc,
                  List.singleton_append, hparent, hdrop_i, hi1]
              congr 1
              have hgt1 : ∀ x ∈ (row.val.map (·.val)).drop (i.val + 1), cur.val + 1 < x := by
                intro x hx
                obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_drop, List.getElem_map]
                have hlen_m : i.val + 1 + m < row.val.length := by simp at hm; omega
                have hp := List.pairwise_iff_getElem.mp hr_sorted i.val (i.val + 1 + m)
                  (by simp; omega) (by simp; omega) (by omega)
                have hcur_lt_x : cur.val < (row.val[i.val + 1 + m]'hlen_m).val := by simpa [cur] using hp
                by_cases hm0 : m = 0
                · subst hm0
                  simp only [Nat.add_zero] at hcur_lt_x ⊢
                  have hne : (row.val[i.val + 1]'(by omega)).val ≠ cur.val + 1 :=
                    fun heq => hpair ⟨by omega, heq⟩
                  omega
                · have hp2 := List.pairwise_iff_getElem.mp hr_sorted (i.val + 1) (i.val + 1 + m)
                    (by simp; omega) (by simp; omega) (by omega)
                  have hp1 := List.pairwise_iff_getElem.mp hr_sorted i.val (i.val + 1)
                    (by simp; omega) (by simp; omega) (by omega)
                  simp only [List.getElem_map] at hp1 hp2
                  have hcur_eq : (row.val[i.val]'hilt).val = cur.val := rfl
                  omega
              cases hdp : dedupParents ((row.val.map (·.val)).drop (i.val + 1)) with
              | nil => rw [dedupParents, hdp]
              | cons q qs =>
                have hq_mem : q ∈ dedupParents ((row.val.map (·.val)).drop (i.val + 1)) := by rw [hdp]; exact List.mem_cons_self
                obtain ⟨x, hx, hxq⟩ := ((dedupParents_spec _ (hr_sorted.sublist (List.drop_sublist _ _))).2 q).mp hq_mem
                have hne1 : ¬ (cur.val / 2 = q) := by have := hgt1 x hx; omega
                rw [dedupParents, hdp]; simp [hne1]
            · rw [hnxt1_val, List.length_append] at hnxt_l; simp at hnxt_l; omega
            · omega
        · have hmiss0 : ∀ (hi : i.val < row.val.length), (row.val[i.val]'hi).val ≠ base.val + (0#u32).val := by
            intro hi; change (row.val[i.val]'hi).val ≠ base.val + 0
            have : (row.val[i.val]'hi).val = cur.val := rfl; omega
          obtain ⟨out_mid, hout_mid_val, hs0⟩ :=
            mp_slot_emit_refines O leaves tree htree sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv
              depth hd row i base 0#u32 (by decide) hbase_even hbase_lt hbase_cov cur_out (by omega) hmiss0
          have hs1 := mp_slot_hit_refines tree count locals1 depth row i hilt base 1#u32 (by decide) hbase_even out_mid
            (by change cur.val = base.val + 1; omega)
          have hloop4 : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0
              { start := 0#u32, «end» := 2#u32 } tree count locals1 cur_out row true depth i base =
              Result.ok (tree, out_mid, true, i1) := by
            conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0; rw [loop]
            dsimp only; rw [hs0, bind_ok]; dsimp only
            conv_lhs => rw [loop]
            dsimp only; rw [show UScalar.ofNatCore ((0#u32).val + 1) _ = 1#u32 from rfl, hs1, bind_ok]; dsimp only
            exact mp_slot_done_refines tree count locals1 depth row i1 base out_mid
          have hout_mid_len : out_mid.val.length = cur_out.val.length + 32 := by
            rw [hout_mid_val, List.length_append, (fullMerkleLayer O leaves depth.val (base.val + (0#u32).val)).property]; rfl
          obtain ⟨out1, nxt, hrest, hout_b, hnxt_m, hnxt_l, hout_l⟩ :=
            ih i1 (by omega) (by omega) out_mid nxt1 (by omega) (by rw [hnxt1_val, List.length_append]; simp; omega)
          refine ⟨out1, nxt, ?_, ?_, ?_, ?_, ?_⟩
          · have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
                count locals1 row depth tree cur_out true cur_nxt i =
                Result.ok (ControlFlow.cont (tree, out_mid, true, nxt1, i1)) := by
              unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
              rw [ite_eq_left rfl, ite_eq_left (show i < alloc.vec.Vec.len row from hilt),
                  hcur_get, bind_ok, bind_lift, hspl, bind_lift, bind_lift, bind_lift, bind_lift, har,
                  show U32.wrapping_shr cur 1#u32 = parent from rfl,
                  show U32.wrapping_shl parent 1#u32 = base from rfl, hloop4, prod_bind_ok]
              simp only [hpush_p, bind_ok]; rfl
            conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0; rw [loop]
            dsimp only; rw [hbody, bind_ok]; exact hrest
          · rw [hout_b, hout_mid_val, bytes_append, ← octets_value, List.append_assoc, hdrop_i, hi1]
            congr 1
            have hbase0 : base.val + (0#u32).val = cur.val - 1 := by change base.val + 0 = _; omega
            rw [hbase0]; conv_rhs => unfold levelMissing
            rw [ite_eq_right hev, List.flatMap_cons]
          · rw [hnxt_m, hnxt1_val, List.map_append, List.map_singleton, List.append_assoc,
                List.singleton_append, hparent, hdrop_i, hi1]
            congr 1
            have hgt1 : ∀ x ∈ (row.val.map (·.val)).drop (i.val + 1), cur.val < x := by
              intro x hx
              obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
              rw [List.getElem_drop, List.getElem_map]
              have hp := List.pairwise_iff_getElem.mp hr_sorted i.val (i.val + 1 + m)
                (by simp; omega) (by simp at hm; simp; omega) (by omega)
              simpa [cur] using hp
            cases hdp : dedupParents ((row.val.map (·.val)).drop (i.val + 1)) with
            | nil => rw [dedupParents, hdp]
            | cons q qs =>
              have hq_mem : q ∈ dedupParents ((row.val.map (·.val)).drop (i.val + 1)) := by rw [hdp]; exact List.mem_cons_self
              obtain ⟨x, hx, hxq⟩ := ((dedupParents_spec _ (hr_sorted.sublist (List.drop_sublist _ _))).2 q).mp hq_mem
              have hne1 : ¬ (cur.val / 2 = q) := by have := hgt1 x hx; omega
              rw [dedupParents, hdp]; simp [hne1]
          · rw [hnxt1_val, List.length_append] at hnxt_l; simp at hnxt_l; omega
          · omega
      · have hieq : i.val = row.val.length := by omega
        refine ⟨cur_out, cur_nxt, ?_, ?_, ?_, by omega, by omega⟩
        · conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0; rw [loop]
          have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
              count locals1 row depth tree cur_out true cur_nxt i =
              Result.ok (ControlFlow.done (tree, cur_out, true, cur_nxt)) := by
            unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
            simp only [↓reduceIte]
            have hge : ¬ (i < alloc.vec.Vec.len row) := by change ¬ (i.val < row.val.length); omega
            rw [ite_eq_right hge]
          dsimp only; rw [hbody, bind_ok]
        · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [levelMissing]
        · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [dedupParents]
  obtain ⟨out1, nxt, hres, hb, hm, hl, hol⟩ :=
    haux row.val.length 0#usize (by simp) (Nat.zero_le _) out (alloc.vec.Vec.new U32) (by simpa using hout_bd) (by simp [alloc.vec.Vec.new])
  refine ⟨out1, nxt, hres, by simpa using hb, by simpa [alloc.vec.Vec.new] using hm,
          by simpa [alloc.vec.Vec.new] using hl, by simpa using hol⟩

private theorem mp_loop2_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) (htree : TreeCommitted O leaves tree)
    (indices : Slice U32) (sub_ids1 : alloc.vec.Vec U32)
    (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hsorted : List.Pairwise (· < ·) (indices.val.map (·.val)))
    (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 21)
    (hsub1_len : sub_ids1.val.length ≤ 21)
    (hsub1_cov : ∀ u ∈ indices.val, ∃ s ∈ sub_ids1.val, s.val = u.val / 256)
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hlocals_inv : ∀ (j : ℕ) (hj : j < sub_ids1.val.length),
      LocalSubtreeCommitted O leaves (sub_ids1.val[j]'hj) (locals1.val[j]'(by omega)))
    (k : ℕ) (depth : Usize) (hd : depth.val + k = 21)
    (row : alloc.vec.Vec U32) (out : alloc.vec.Vec U8)
    (hrow_eq : row.val.map (·.val) = dedupParents^[depth.val] (indices.val.map (·.val)))
    (hrow_len : row.val.length ≤ 21)
    (hout_bd : out.val.length + 32 * 21 * k ≤ 2 ^ 30) :
    ∃ out_final : alloc.vec.Vec U8,
      f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2
        { start := depth, «end» := f5w24_prover.TOTAL_TREE_LEVELS } tree
        (alloc.vec.Vec.len sub_ids1) locals1 out row true =
        Result.ok (out_final, true) ∧
      bytes out_final.val = bytes out.val ++
        ((List.range' depth.val k).flatMap fun n =>
          let s : Finset ℕ := ((indices.val.map (·.val)).map (· / 2 ^ n)).toFinset
          (((s.image Strict.Run.sibling) \ s).sort (· ≤ ·)).flatMap fun i =>
            octets (value (fullMerkleLayer O leaves n i))) := by
  let idxNat := indices.val.map (·.val)
  let count := alloc.vec.Vec.len sub_ids1
  induction k generalizing depth row out with
  | zero =>
    have hdeq : depth = f5w24_prover.TOTAL_TREE_LEVELS :=
      UScalar.val_eq_imp _ _ (by unfold f5w24_prover.TOTAL_TREE_LEVELS; change depth.val = 21; omega)
    subst hdeq
    refine ⟨out, ?_, by simp⟩
    have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body count locals1
        { start := f5w24_prover.TOTAL_TREE_LEVELS, «end» := f5w24_prover.TOTAL_TREE_LEVELS }
        tree out row true = Result.ok (ControlFlow.done (out, true)) := by
      unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body
      rw [usize_step_next_eq_w, prod_bind_ok]
    conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2; rw [loop]
    dsimp only; rw [hbody, bind_ok]
  | succ k ih =>
    have hd_lt : depth.val < 21 := by omega
    have htot : f5w24_prover.TOTAL_TREE_LEVELS.val = 21 := by unfold f5w24_prover.TOTAL_TREE_LEVELS; rfl
    let depth1 : Usize := UScalar.ofNatCore (depth.val + 1) (usize_lt_pow_w (depth.val + 1) (by omega))
    have hnext := usize_step_next_lt_w depth f5w24_prover.TOTAL_TREE_LEVELS (by omega) (by omega)
    obtain ⟨hdp_sorted, hdp_set⟩ := dedupParents_iter idxNat hsorted depth.val
    have hr_sorted : List.Pairwise (· < ·) (row.val.map (·.val)) := hrow_eq ▸ hdp_sorted
    have hr_lt : ∀ x ∈ row.val, x.val < 2 ^ (21 - depth.val) := by
      intro x hx
      have hm : x.val ∈ (dedupParents^[depth.val] idxNat).toFinset := by
        rw [← hrow_eq, List.mem_toFinset]; exact List.mem_map_of_mem hx
      rw [hdp_set, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨u, hu, hu_div⟩ := hm
      obtain ⟨u32, hu32, hu_val⟩ := List.mem_map.mp hu
      have h21 := hlt u32 hu32
      have hpow : 2 ^ 21 = 2 ^ (21 - depth.val) * 2 ^ depth.val := by rw [← pow_add]; congr 1; omega
      rw [← hu_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
    have hr_cov : depth.val < 8 → ∀ x ∈ row.val, ∃ j, j < sub_ids1.val.length ∧ sub_ids1.val[j]?.map (·.val) = some (x.val / 2 ^ (8 - depth.val)) := by
      intro hd8 x hx
      have hm : x.val ∈ (dedupParents^[depth.val] idxNat).toFinset := by
        rw [← hrow_eq, List.mem_toFinset]; exact List.mem_map_of_mem hx
      rw [hdp_set, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨u, hu, hu_div⟩ := hm
      obtain ⟨u32, hu32, hu_val⟩ := List.mem_map.mp hu
      obtain ⟨s, hs, hsv⟩ := hsub1_cov u32 hu32
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      refine ⟨j, hj, ?_⟩
      rw [List.getElem?_eq_getElem hj, Option.map_some]
      congr 1
      rw [hsv, ← hu_div, ← hu_val, Nat.div_div_eq_div_mul, ← pow_add, show depth.val + (8 - depth.val) = 8 by omega]
      rfl
    obtain ⟨out1, nxt, hlv, hout1_b, hnxt_m, hnxt_l, hout1_l⟩ :=
      mp_level_refines O leaves tree htree sub_ids1 locals1 hsub1_len hlocals_len hlocals_inv
        depth hd_lt row hrow_len hr_sorted hr_lt hr_cov out (by omega)
    have hnxt_eq : nxt.val.map (·.val) = dedupParents^[depth1.val] idxNat := by
      change nxt.val.map (·.val) = dedupParents^[depth.val + 1] idxNat
      rw [Function.iterate_succ_apply', ← hrow_eq]; exact hnxt_m
    obtain ⟨out_final, hrest, hfinal_b⟩ :=
      ih depth1 (by change depth.val + 1 + k = 21; omega) nxt out1 hnxt_eq (by omega) (by omega)
    refine ⟨out_final, ?_, ?_⟩
    · have hbody : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body count locals1
          { start := depth, «end» := f5w24_prover.TOTAL_TREE_LEVELS } tree out row true =
          Result.ok (ControlFlow.cont ({ start := depth1, «end» := f5w24_prover.TOTAL_TREE_LEVELS },
            tree, out1, nxt, true)) := by
        unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hlv, prod_bind_ok]; rfl
      conv_lhs => unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
    · rw [hfinal_b, hout1_b, List.append_assoc, List.range'_succ, List.flatMap_cons]
      congr 1; congr 1
      rw [levelMissing_eq_finset_sort _ hr_sorted, hrow_eq, hdp_set]

private theorem mp_recomputed_exec {H FLeaves : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (fnInst : core.ops.function.Fn FLeaves U32 (core.result.Result (alloc.vec.Vec Block) verifier.Error))
    (tree : f5w24_prover.PrunedArityTree) (indices : Slice U32) (fast_sha : Bool) (build_sub : FLeaves)
    (hne : 0 < indices.val.length)
    (sub_ids sub_ids1 : alloc.vec.Vec U32)
    (locals1 : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (row0 : alloc.vec.Vec U32) (out_final : alloc.vec.Vec U8) (lastU32 : U32)
    (hloop0_ok : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0
      { start := 0#usize, «end» := Slice.len indices } indices (alloc.vec.Vec.new U32) = Result.ok (sub_ids, true))
    (hlast_get : Slice.index_usize indices (Usize.wrapping_sub (Slice.len indices) 1#usize) = Result.ok lastU32)
    (hlast_lt : lastU32.val < 2097152)
    (hdedup_ok : alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 sub_ids = Result.ok sub_ids1)
    (hloop1_ok : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 inst fnInst
      { start := 0#usize, «end» := alloc.vec.Vec.len sub_ids1 } tree hash fast_sha build_sub sub_ids1
      (alloc.vec.Vec.with_capacity f5w24_prover.LocalSubtree (alloc.vec.Vec.len sub_ids1)) = Result.ok (tree, locals1))
    (hlocals_len : locals1.val.length = sub_ids1.val.length)
    (hto_vec : alloc.slice.Slice.to_vec core.clone.CloneU32 indices = Result.ok row0)
    (hloop2_ok : f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2
      { start := 0#usize, «end» := f5w24_prover.TOTAL_TREE_LEVELS } tree
      (alloc.vec.Vec.len sub_ids1) locals1 (alloc.vec.Vec.new U8) row0 true = Result.ok (out_final, true)) :
    f5w24_prover.PrunedArityTree.multiproof_recomputed inst fnInst tree hash indices fast_sha build_sub =
      Result.ok (some out_final) := by
  unfold f5w24_prover.PrunedArityTree.multiproof_recomputed
  have hnot_empty : core.slice.Slice.is_empty indices = Result.ok false := by
    unfold core.slice.Slice.is_empty
    simp [show indices.val.length ≠ 0 by omega]
  rw [hnot_empty, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hloop0_ok, prod_bind_ok]; simp only [↓reduceIte, bind_lift]
  rw [hlast_get, bind_ok, fibre_count_eq, bind_ok]
  have hnge : ¬ (UScalar.cast .Usize lastU32 ≥ 2097152#usize) := by
    have hc : (UScalar.cast .Usize lastU32).val = lastU32.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by omega))
    have h209 : (2097152#usize).val = 2097152 := by simp
    intro h
    have hle : (2097152#usize).val ≤ (UScalar.cast .Usize lastU32).val := h
    omega
  rw [ite_eq_right hnge, hdedup_ok, bind_ok, hloop1_ok, prod_bind_ok]
  have hlen_eq : alloc.vec.Vec.len locals1 = alloc.vec.Vec.len sub_ids1 := UScalar.val_eq_imp _ _ hlocals_len
  rw [hlen_eq]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hto_vec, bind_ok, hloop2_ok, prod_bind_ok]; simp only [↓reduceIte]

private theorem mp_recomputed_bytes (a : Layers)
    (indices : Slice U32) (out_final : alloc.vec.Vec U8)
    (hfinal_b : bytes out_final.val = bytes (alloc.vec.Vec.new U8).val ++
      ((List.range' (0#usize).val 21).flatMap fun n =>
        let s : Finset ℕ := ((indices.val.map (·.val)).map (· / 2 ^ n)).toFinset
        (((s.image Strict.Run.sibling) \ s).sort (· ≤ ·)).flatMap fun i =>
          octets (a n i))) :
    bytes out_final.val =
      merkleSiblingsOfList (indices.val.map (·.val)) a := by
  have hrg : List.range' (0#usize).val 21 = List.range 21 := by
    change List.range' 0 21 = List.range 21
    rw [List.range'_eq_map_range]; simp
  rw [hfinal_b, hrg]
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, ProverRefine2.bytes, List.map_nil, List.nil_append]
  unfold merkleSiblingsOfList
  apply List.flatMap_congr; intro n _; rfl

/-- Full refinement of `PrunedArityTree.multiproof_recomputed` to `merkleSiblingsOfList`
(and hence `Strict.Run.siblings` in `P10/Merkle.lean`). Simultaneously proves the `none`
(`Err verifier.Error.Merkle`) branch is unreachable for every valid committed tree. -/
theorem multiproof_recomputed_refines {H FLeaves : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (fnInst : core.ops.function.Fn FLeaves U32 (core.result.Result (alloc.vec.Vec Block) verifier.Error))
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (hdedup : VecDedupU32Spec) (htrunc : VecTruncateSpec)
    (leaves : ℕ → Block) (tree : f5w24_prover.PrunedArityTree)
    (htree : TreeCommitted O leaves tree)
    (indices : Slice U32) (fast_sha : Bool) (build_sub : FLeaves)
    (hne : 0 < indices.val.length) (hlen_le : indices.val.length ≤ 21)
    (hsorted : List.Pairwise (· < ·) (indices.val.map (·.val)))
    (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 21)
    (hsub_fn : ∀ sid : U32, sid.val < 8192 →
      ∃ sub_leaves : alloc.vec.Vec Block,
        fnInst.call build_sub sid = Result.ok (core.result.Result.Ok sub_leaves) ∧
        sub_leaves.val = fullMerkleRow O leaves 0 (256 * sid.val) 256) :
    ∃ out : alloc.vec.Vec U8,
      f5w24_prover.PrunedArityTree.multiproof_recomputed inst fnInst tree hash indices fast_sha build_sub =
        Result.ok (some out) ∧
      bytes out.val =
        merkleSiblingsOfList (indices.val.map (·.val)) (fun n j => value (fullMerkleLayer O leaves n j)) := by
  obtain ⟨sub_ids, hloop0_ok, hsub_map⟩ := mp_loop0_refines indices hlen_le hsorted
  have hlast_idx : Usize.wrapping_sub (Slice.len indices) 1#usize =
      UScalar.ofNatCore (indices.val.length - 1) (usize_lt_pow_w _ (by omega)) := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_sub_val_eq]
    have hlt_s : indices.val.length - 1 < UScalar.size .Usize := by
      rw [UScalar.size_def]; exact usize_lt_pow_w _ (by omega)
    have : (Slice.len indices).val + (UScalar.size .Usize - (1#usize).val) =
        (indices.val.length - 1) + UScalar.size .Usize := by
      change indices.val.length + (UScalar.size .Usize - 1) = _; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]; rfl
  let lastU32 := indices.val[indices.val.length - 1]'(by omega)
  have hlast_get : Slice.index_usize indices (Usize.wrapping_sub (Slice.len indices) 1#usize) = Result.ok lastU32 := by
    rw [hlast_idx]; exact slice_index_usize_eq indices _ (by change indices.val.length - 1 < indices.val.length; omega)
  have hlast_lt : lastU32.val < 2097152 := by
    have h21 := hlt lastU32 (List.getElem_mem _)
    have : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    omega
  obtain ⟨sub_ids1, hdedup_ok, hdedup_eq⟩ := hdedup sub_ids
  have hdedup_mem : ∀ s : U32, s ∈ sub_ids1.val ↔ s ∈ sub_ids.val := by
    rw [hdedup_eq]
    have haux : ∀ (l : List U32) (s : U32), s ∈ listDedup l ↔ s ∈ l := by
      intro l; induction l with
      | nil => intro s; simp [listDedup]
      | cons a t ih =>
        cases t with
        | nil => intro s; simp [listDedup]
        | cons b rest =>
          intro s; unfold listDedup
          split
          · rename_i h; subst h; rw [ih]; simp
          · simp [ih]
    exact haux sub_ids.val
  have hdedup_sub : sub_ids1.val.Sublist sub_ids.val := by
    rw [hdedup_eq]
    have haux : ∀ (l : List U32), (listDedup l).Sublist l := by
      intro l; induction l with
      | nil => simp [listDedup]
      | cons a t ih =>
        cases t with
        | nil => simp [listDedup]
        | cons b rest =>
          unfold listDedup; split
          · exact List.Sublist.cons a ih
          · exact List.Sublist.cons_cons a ih
    exact haux sub_ids.val
  have hsub1_len : sub_ids1.val.length ≤ 21 := by
    have h1 := List.Sublist.length_le hdedup_sub
    have h2 : sub_ids.val.length = indices.val.length := by
      have := congrArg List.length hsub_map; simp at this; exact this
    omega
  have hsub1_lt : ∀ s ∈ sub_ids1.val, s.val < 8192 := by
    intro s hs
    have hmv : s.val ∈ sub_ids.val.map (·.val) := List.mem_map_of_mem ((hdedup_mem s).mp hs)
    rw [hsub_map, List.mem_map] at hmv
    obtain ⟨x, hx, hx_eq⟩ := hmv
    obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp hx
    have := hlt u hu; omega
  have hsub1_cov : ∀ u ∈ indices.val, ∃ s ∈ sub_ids1.val, s.val = u.val / 256 := by
    intro u hu
    have hmv : u.val / 256 ∈ sub_ids.val.map (·.val) := by
      rw [hsub_map, List.mem_map]; exact ⟨u.val, List.mem_map_of_mem hu, rfl⟩
    obtain ⟨s, hs, hsv⟩ := List.mem_map.mp hmv
    exact ⟨s, (hdedup_mem s).mpr hs, hsv⟩
  obtain ⟨locals1, hloop1_ok, hlocals_len, hlocals_inv⟩ :=
    mp_loop1_refines inst hash fnInst O hO htrunc leaves tree htree fast_sha build_sub sub_ids1 hsub1_len hsub1_lt hsub_fn
  let row0 : alloc.vec.Vec U32 := { slice := indices }
  have hto_vec : alloc.slice.Slice.to_vec core.clone.CloneU32 indices = Result.ok row0 := by
    have hs : Slice.clone core.clone.CloneU32.clone indices = Result.ok indices :=
      wp_spec_eq_ok (Slice.clone_spec (s := indices) (fun _ _ => rfl))
    unfold alloc.slice.Slice.to_vec
    rw [hs]; simp only [Bind.bind, bind_ok]; rfl
  have hrow0_eq : row0.val.map (·.val) = dedupParents^[(0#usize).val] (indices.val.map (·.val)) := by
    change indices.val.map (·.val) = dedupParents^[0] (indices.val.map (·.val)); rfl
  obtain ⟨out_final, hloop2_ok, hfinal_b⟩ :=
    mp_loop2_refines O leaves tree htree indices sub_ids1 locals1 hsorted hlt hsub1_len hsub1_cov
      hlocals_len hlocals_inv 21 0#usize (by change 0 + 21 = 21; omega) row0 (alloc.vec.Vec.new U8)
      hrow0_eq hlen_le (by simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil]; omega)
  exact ⟨out_final,
    mp_recomputed_exec inst hash fnInst tree indices fast_sha build_sub hne sub_ids sub_ids1 locals1 row0 out_final
      lastU32 hloop0_ok hlast_get hlast_lt hdedup_ok hloop1_ok hlocals_len hto_vec hloop2_ok,
    mp_recomputed_bytes (fun n j => value (fullMerkleLayer O leaves n j)) indices out_final hfinal_b⟩

#print axioms merkleSiblingsOfList_eq_siblings
#print axioms multiproof_recomputed_refines

end
end V2.ProverRefine4
