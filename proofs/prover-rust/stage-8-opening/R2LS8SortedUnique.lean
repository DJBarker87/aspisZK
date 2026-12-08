import R2LS8CompactValues
import PlatformWord

/-!
# R2LS8SortedUnique: `prover.sorted_unique_indices` Value Specification

Proves that `prover.sorted_unique_indices queries begin endIdx folded` succeeds and returns a
strictly increasing, deduplicated, domain-bounded `Vec U32` whose `.val.map UScalar.val` equals
`R2LS8Payload.sortedUniqueIndices` on the corresponding slice of `queries`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PTOP.R2L.S57

private theorem vec_push_pub {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length < Usize.max) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hsp := alloc.vec.Vec.push_spec v x h
  obtain ⟨v', hv', hv'v⟩ := I2.spec_to_ok29 hsp
  exact ⟨v', hv', by simpa [List.concat_eq_append] using hv'v⟩

private theorem vec_insert_pub {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (hi : i.val < v.val.length) (hmax : v.val.length < Usize.max) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.insert v i x = ok v' ∧
      v'.val = v.val.insertIdx i.val x := by
  unfold alloc.vec.Vec.insert
  have hlt1 : i.val < v.length := hi
  have hlt2 : v.length < Usize.max := hmax
  simp only [hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
  exact ⟨_, rfl, by simp⟩

private theorem u32_div_ok_pub (a b : U32) (hb : b.val ≠ 0) :
    ∃ r : U32, a / b = ok r ∧ r.val = a.val / b.val := by
  have hbv : b.bv ≠ 0#32 := by
    intro heq; apply hb; change b.bv.toNat = 0; rw [heq]; simp
  refine ⟨⟨a.bv / b.bv⟩, ?_, ?_⟩
  · simp [HDiv.hDiv, UScalar.div, hbv]
  · change (a.bv / b.bv).toNat = a.val / b.val
    exact BitVec.toNat_udiv

private theorem insertSortedUnique_mem (v : Nat) :
    ∀ l : List Nat, ∀ y, y ∈ insertSortedUnique v l ↔ y = v ∨ y ∈ l
  | [], y => by simp [insertSortedUnique]
  | x :: xs, y => by
    unfold insertSortedUnique
    split_ifs with h1 h2
    · simp [or_left_comm, or_comm]
    · subst h2; simp [or_comm]
    · simp [insertSortedUnique_mem v xs y, or_left_comm, or_comm]

private theorem insertSortedUnique_pairwise (v : Nat) :
    ∀ l : List Nat, l.Pairwise (· < ·) → (insertSortedUnique v l).Pairwise (· < ·)
  | [], _ => by simp [insertSortedUnique]
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    unfold insertSortedUnique
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h1
      · exact Nat.lt_trans h1 (hp.1 y hmem)
    · exact List.pairwise_cons.mpr hp
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, insertSortedUnique_pairwise v xs hp.2⟩
      rcases (insertSortedUnique_mem v xs y).mp hy with rfl | h'
      · omega
      · exact hp.1 y h'

private theorem insertSortedUnique_len (v : Nat) :
    ∀ l : List Nat, l.length ≤ (insertSortedUnique v l).length ∧
      (insertSortedUnique v l).length ≤ l.length + 1
  | [] => by simp [insertSortedUnique]
  | x :: xs => by
    unfold insertSortedUnique
    split_ifs
    · simp
    · simp
    · have ih := insertSortedUnique_len v xs
      simp; omega

private theorem insertSortedUnique_eq_at (v : Nat) :
    ∀ (l : List Nat) (k : Nat),
      l.Pairwise (· < ·) →
      k ≤ l.length →
      (∀ j, j < k → l[j]! < v) →
      (k < l.length → v ≤ l[k]!) →
      insertSortedUnique v l =
        if k = l.length then l ++ [v]
        else if l[k]! = v then l
        else l.insertIdx k v
  | [], k, _, hk, _, _ => by
    simp at hk; subst hk; simp [insertSortedUnique]
  | x :: xs, 0, hp, _, _, hge => by
    have hxv : v ≤ x := by simpa using hge (by simp)
    unfold insertSortedUnique
    by_cases heq : x = v
    · subst heq; simp
    · have hlt : v < x := by omega
      simp [hlt, heq]
  | x :: xs, k + 1, hp, hk, hlt, hge => by
    rw [List.pairwise_cons] at hp
    have hxlt : x < v := by simpa using hlt 0 (by omega)
    have hnotlt : ¬(v < x) := by omega
    have hne : v ≠ x := by omega
    unfold insertSortedUnique
    simp only [hnotlt, hne, ↓reduceIte]
    have ih := insertSortedUnique_eq_at v xs k hp.2 (by simp at hk; omega)
      (fun j hj => by simpa using hlt (j + 1) (by omega))
      (fun hkl => by simpa using hge (by simp; omega))
    rw [ih]
    have hcons_get : (x :: xs)[k + 1]! = xs[k]! := by
      simp [List.getElem!_eq_getElem?_getD]
    by_cases h1 : k = xs.length
    · subst h1; simp
    · by_cases h2 : xs[k]! = v
      · simp only [h1, h2, hcons_get, ↓reduceIte, List.length_cons, Nat.succ.injEq]
      · simp only [h1, h2, hcons_get, ↓reduceIte, List.length_cons, Nat.succ.injEq, List.insertIdx_succ_cons]

private theorem sorted_unique_inner_spec (platform : I1.PlatformWord64)
    (out : alloc.vec.Vec U32) (value : U32)
    (hmax_out : out.val.length < Usize.max) :
    ∀ (rem : Nat) (atIdx : Usize),
      atIdx.val + rem = out.val.length →
      (∀ j, j < atIdx.val → out.val[j]!.val < value.val) →
      ∃ k : Usize,
        prover.sorted_unique_indices_loop0_loop0 out value atIdx = ok k ∧
        k.val ≤ out.val.length ∧
        (∀ j, j < k.val → out.val[j]!.val < value.val) ∧
        (k.val < out.val.length → value.val ≤ out.val[k.val]!.val)
  | 0, atIdx, har, hlt => by
    have hnotlt : ¬(atIdx < alloc.vec.Vec.len out) := by
      change ¬(atIdx.val < out.val.length); omega
    unfold prover.sorted_unique_indices_loop0_loop0
    rw [loop.eq_def]; dsimp only [prover.sorted_unique_indices_loop0_loop0.body]
    simp only [hnotlt, ↓reduceIte, bind_ok]
    exact ⟨atIdx, rfl, by omega, hlt, fun h => by omega⟩
  | rem + 1, atIdx, har, hlt => by
    have h1v : (1#usize).val = 1 := rfl
    have hlt_len : atIdx < alloc.vec.Vec.len out := by
      change atIdx.val < out.val.length; omega
    have hidx := vec_index_usize_pub out atIdx (by omega)
    by_cases hcmp : out.val[atIdx.val]! < value
    · have hcmp_nat : out.val[atIdx.val]!.val < value.val := hcmp
      have hat1 : (Usize.wrapping_add atIdx 1#usize).val = atIdx.val + 1 := by
        rw [Usize.wrapping_add_val_eq, h1v]
        exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
      have hbody : prover.sorted_unique_indices_loop0_loop0.body out value atIdx =
          ok (.cont (Usize.wrapping_add atIdx 1#usize)) := by
        unfold prover.sorted_unique_indices_loop0_loop0.body
        simp only [hlt_len, ↓reduceIte, hidx, bind_ok, hcmp, lift]
      unfold prover.sorted_unique_indices_loop0_loop0
      rw [loop.eq_def]; rw [hbody, bind_ok]
      exact sorted_unique_inner_spec platform out value hmax_out rem
        (Usize.wrapping_add atIdx 1#usize) (by omega)
        (fun j hj => by
          by_cases hje : j = atIdx.val
          · subst hje; exact hcmp_nat
          · exact hlt j (by omega))
    · have hge_nat : value.val ≤ out.val[atIdx.val]!.val := by
        change ¬(out.val[atIdx.val]!.val < value.val) at hcmp; omega
      have hbody : prover.sorted_unique_indices_loop0_loop0.body out value atIdx =
          ok (.done atIdx) := by
        unfold prover.sorted_unique_indices_loop0_loop0.body
        simp only [hlt_len, ↓reduceIte, hidx, bind_ok, hcmp]
      unfold prover.sorted_unique_indices_loop0_loop0
      rw [loop.eq_def]; rw [hbody, bind_ok]
      exact ⟨atIdx, rfl, by omega, hlt, fun _ => hge_nat⟩

private theorem sorted_unique_outer_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (endIdx : Usize) (folded : Bool)
    (hend : endIdx.val ≤ 22) :
    ∀ (rem : Nat) (out : alloc.vec.Vec U32) (i : Usize),
      i.val + rem = endIdx.val →
      (out.val.map UScalar.val).Pairwise (· < ·) →
      out.val.length + rem < Usize.max →
      ∃ out' : alloc.vec.Vec U32,
        prover.sorted_unique_indices_loop0 queries endIdx folded out i = ok out' ∧
        out'.val.map UScalar.val =
          ((List.range rem).map fun j =>
            if folded then queries.val[i.val + j]!.val / 4
            else queries.val[i.val + j]!.val).foldl
            (fun acc v => insertSortedUnique v acc)
            (out.val.map UScalar.val)
  | 0, out, i, hir, _, _ => by
    have hnotlt : ¬(i < endIdx) := by change ¬(i.val < endIdx.val); omega
    unfold prover.sorted_unique_indices_loop0
    rw [loop.eq_def]; dsimp only [prover.sorted_unique_indices_loop0.body]
    simp only [hnotlt, ↓reduceIte, bind_ok]
    exact ⟨out, rfl, rfl⟩
  | rem + 1, out, i, hir, hpw, hfit => by
    have h1v : (1#usize).val = 1 := rfl
    have hqlen : queries.val.length = 22 :=
      queries.property.trans (show (22#usize).val = 22 from rfl)
    have hlt : i < endIdx := by change i.val < endIdx.val; omega
    have hqi := array_index_usize_pub queries i (by omega)
    have hval_ex : ∃ val : U32,
        (if folded then do let i1 ← Array.index_usize queries i; i1 / 4#u32
         else Array.index_usize queries i) = ok val ∧
        val.val = if folded then queries.val[i.val]!.val / 4 else queries.val[i.val]!.val := by
      cases folded
      · exact ⟨queries.val[i.val]!, by simpa using hqi, rfl⟩
      · obtain ⟨q4, hq4, hq4v⟩ := u32_div_ok_pub queries.val[i.val]! 4#u32 (by decide)
        refine ⟨q4, ?_, by simpa [show (4#u32).val = 4 from rfl] using hq4v⟩
        simp only [↓reduceIte, hqi, bind_ok, hq4]
    obtain ⟨val, hval_ok, hval_v⟩ := hval_ex
    obtain ⟨k, hk_ok, hk_le, hk_lt, hk_ge⟩ :=
      sorted_unique_inner_spec platform out val (by omega) out.val.length 0#usize
        (by rw [show (0#usize).val = 0 from rfl]; omega)
        (fun j hj => by rw [show (0#usize).val = 0 from rfl] at hj; omega)
    have hstep_out : ∃ out1 : alloc.vec.Vec U32,
        (if k = alloc.vec.Vec.len out then alloc.vec.Vec.push out val
         else do
           let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) out k
           if i2 != val then alloc.vec.Vec.insert out k val else ok out) = ok out1 ∧
        out1.val.map UScalar.val = insertSortedUnique val.val (out.val.map UScalar.val) ∧
        out1.val.length ≤ out.val.length + 1 := by
      have hmap_eq := insertSortedUnique_eq_at val.val (out.val.map UScalar.val) k.val hpw
        (by simp [hk_le])
        (fun j hj => by
          have hjlt : j < out.val.length := by omega
          rw [getElem!_pos (out.val.map UScalar.val) j (by simp [hjlt]), List.getElem_map,
              ← getElem!_pos out.val j hjlt]
          exact hk_lt j hj)
        (fun hkl => by
          have hklt : k.val < out.val.length := by simpa using hkl
          rw [getElem!_pos (out.val.map UScalar.val) k.val (by simp [hklt]), List.getElem_map,
              ← getElem!_pos out.val k.val hklt]
          exact hk_ge hklt)
      by_cases hkeq : k = alloc.vec.Vec.len out
      · have hkv : k.val = out.val.length := congrArg UScalar.val hkeq
        obtain ⟨out1, hout1, hout1v⟩ := vec_push_pub out val (by omega)
        refine ⟨out1, by simp only [hkeq, ↓reduceIte, hout1], ?_, by rw [hout1v]; simp⟩
        rw [hmap_eq, hout1v, List.map_append]
        simp [hkv]
      · have hklt : k.val < out.val.length := by
          have hne : k.val ≠ out.val.length := fun h =>
            hkeq (UScalar.eq_of_val_eq h)
          omega
        have hk_idx := vec_index_usize_pub out k hklt
        have hmap_k : (out.val.map UScalar.val)[k.val]! = out.val[k.val]!.val := by
          rw [getElem!_pos (out.val.map UScalar.val) k.val (by simp [hklt]), List.getElem_map,
              ← getElem!_pos out.val k.val hklt]
        by_cases hne : (out.val[k.val]! != val) = true
        · have hne_val : out.val[k.val]!.val ≠ val.val := by
            intro heq
            have : out.val[k.val]! = val := UScalar.eq_of_val_eq heq
            simp [this] at hne
          obtain ⟨out1, hout1, hout1v⟩ := vec_insert_pub out k val hklt (by omega)
          refine ⟨out1, by simp only [hkeq, ↓reduceIte, hk_idx, bind_ok, hne, hout1], ?_,
            by rw [hout1v]; exact List.length_insertIdx_le_succ⟩
          rw [hmap_eq, hout1v, List.map_insertIdx, List.length_map,
              if_neg (show k.val ≠ out.val.length by omega), hmap_k, if_neg hne_val]
        · have hne_f : (out.val[k.val]! != val) = false := Bool.eq_false_iff.mpr hne
          have heq_val : out.val[k.val]!.val = val.val := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
            exact congrArg UScalar.val hne
          refine ⟨out, by simp only [hkeq, ↓reduceIte, hk_idx, bind_ok, hne_f, Bool.false_eq_true], ?_, by omega⟩
          rw [hmap_eq, List.length_map,
              if_neg (show k.val ≠ out.val.length by omega), hmap_k, if_pos heq_val]
    obtain ⟨out1, hout1_ok, hout1_map, hout1_len⟩ := hstep_out
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      (usize_add_val_pub platform i 1#usize (by omega)).trans (by omega)
    have hbody : prover.sorted_unique_indices_loop0.body queries endIdx folded out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold prover.sorted_unique_indices_loop0.body
      simp only [hlt, ↓reduceIte, hval_ok, bind_ok, hk_ok, hout1_ok, lift, bind_tc_eq]
    unfold prover.sorted_unique_indices_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    obtain ⟨out', hout'_ok, hout'_map⟩ :=
      sorted_unique_outer_spec platform queries endIdx folded hend rem out1
        (Usize.wrapping_add i 1#usize) (by omega)
        (by rw [hout1_map]; exact insertSortedUnique_pairwise val.val _ hpw)
        (by omega)
    refine ⟨out', hout'_ok, ?_⟩
    rw [hout'_map, hout1_map, hval_v, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.foldl_cons]
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, hi1v]
    have har : i.val + 1 + j = i.val + (j + 1) := by omega
    rw [har]

/-- Full specification of `prover.sorted_unique_indices`: succeeds and matches
`R2LS8Payload.sortedUniqueIndices`, returning a strictly increasing, non-empty,
domain-bounded `Vec U32`. -/
theorem sorted_unique_indices_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize)
    (hq_lt : ∀ i, i < 22 → queries.val[i]!.val < 2 ^ 18)
    (begin endIdx : Usize) (folded : Bool)
    (hbe : begin.val < endIdx.val) (hend : endIdx.val ≤ 22) :
    ∃ out : alloc.vec.Vec U32,
      prover.sorted_unique_indices queries begin endIdx folded = ok out ∧
      out.val.map UScalar.val =
        sortedUniqueIndices (((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val) folded ∧
      (out.val.map UScalar.val).Pairwise (· < ·) ∧
      1 ≤ out.val.length ∧
      out.val.length ≤ endIdx.val - begin.val ∧
      (∀ x ∈ out.val.map UScalar.val,
        ∃ q ∈ ((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val,
          x = if folded then q / 4 else q) ∧
      (∀ x ∈ out.val, x.val < if folded then 2 ^ 16 else 2 ^ 18) := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hqlen : queries.val.length = 22 :=
    queries.property.trans (show (22#usize).val = 22 from rfl)
  set cap := Usize.wrapping_sub endIdx begin
  set emptyVec := alloc.vec.Vec.with_capacity U32 cap
  have hempty : emptyVec.val = [] := rfl
  obtain ⟨out, hout_ok, hout_map⟩ :=
    sorted_unique_outer_spec platform queries endIdx folded hend (endIdx.val - begin.val)
      emptyVec begin (by omega) (by simp [hempty]) (by simp [hempty]; omega)
  have hslice_eq : ((List.range (endIdx.val - begin.val)).map fun j =>
      if folded then queries.val[begin.val + j]!.val / 4
      else queries.val[begin.val + j]!.val) =
      (((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val).map
        (fun q => if folded then q / 4 else q) := by
    apply List.ext_getElem
    · simp [hqlen]; omega
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [getElem!_pos queries.val (begin.val + j) (by simp at h1; omega)]
  have hfold_eq :
      (((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val |>.map
        (fun q => if folded then q / 4 else q)).foldl (fun acc v => insertSortedUnique v acc) [] =
      sortedUniqueIndices (((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val) folded := by
    unfold sortedUniqueIndices
    rw [List.foldl_map]
  have hout_su : out.val.map UScalar.val =
      sortedUniqueIndices (((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val) folded := by
    rw [hout_map, hempty, List.map_nil, hslice_eq, hfold_eq]
  have hfold_props : ∀ (xs acc : List Nat),
      acc.Pairwise (· < ·) →
      let res := xs.foldl (fun a q => insertSortedUnique (if folded then q / 4 else q) a) acc
      res.Pairwise (· < ·) ∧
      acc.length ≤ res.length ∧
      res.length ≤ acc.length + xs.length ∧
      (∀ x ∈ res, x ∈ acc ∨ ∃ q ∈ xs, x = if folded then q / 4 else q) ∧
      (xs ≠ [] → 1 ≤ res.length) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hpw
      exact ⟨hpw, le_refl _, by simp, fun x hx => Or.inl hx, fun h => absurd rfl h⟩
    | cons q qs ih =>
      intro acc hpw
      dsimp only [List.foldl_cons]
      have hpw1 := insertSortedUnique_pairwise (if folded then q / 4 else q) acc hpw
      have hlen1 := insertSortedUnique_len (if folded then q / 4 else q) acc
      have hpos1 : 1 ≤ (insertSortedUnique (if folded then q / 4 else q) acc).length := by
        have hmem : (if folded then q / 4 else q) ∈ insertSortedUnique (if folded then q / 4 else q) acc :=
          (insertSortedUnique_mem _ acc _).mpr (Or.inl rfl)
        exact List.length_pos_of_mem hmem
      have ⟨hpw2, hge2, hle2, hmem2, _⟩ := ih _ hpw1
      refine ⟨hpw2, by omega, by simp; omega, fun x hx => ?_, fun _ => by omega⟩
      rcases hmem2 x hx with h1 | ⟨q', hq', rfl⟩
      · rcases (insertSortedUnique_mem _ acc x).mp h1 with rfl | hacc
        · exact Or.inr ⟨q, List.mem_cons_self, rfl⟩
        · exact Or.inl hacc
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩
  set qsSlice := ((queries.val.drop begin.val).take (endIdx.val - begin.val)).map UScalar.val
  have hqs_len : qsSlice.length = endIdx.val - begin.val := by
    simp [qsSlice, hqlen]; omega
  have hqs_ne : qsSlice ≠ [] := by
    intro h; have := congrArg List.length h; simp [hqs_len] at this; omega
  have ⟨hpw, _, hle, hmem, hpos⟩ := hfold_props qsSlice [] (by simp)
  have hout_len_eq : out.val.length = (out.val.map UScalar.val).length := (List.length_map _).symm
  refine ⟨out, ?_, hout_su, ?_, ?_, ?_, ?_, ?_⟩
  · unfold prover.sorted_unique_indices
    simp only [lift, bind_ok]
    exact hout_ok
  · rw [hout_su]; exact hpw
  · rw [hout_len_eq, hout_su]; exact hpos hqs_ne
  · rw [hout_len_eq, hout_su]; simpa [sortedUniqueIndices, hqs_len] using hle
  · intro x hx
    rw [hout_su] at hx
    rcases hmem x hx with h | ⟨q, hq, rfl⟩
    · simp at h
    · exact ⟨q, hq, rfl⟩
  · intro x hx
    have hxm : x.val ∈ out.val.map UScalar.val := List.mem_map_of_mem hx
    rw [hout_su] at hxm
    rcases hmem x.val hxm with h | ⟨q, hq, hxq⟩
    · simp at h
    · rw [List.mem_map] at hq
      obtain ⟨qU, hqU_mem, rfl⟩ := hq
      have hqU_lt : qU.val < 2 ^ 18 := by
        have hqU_in : qU ∈ queries.val := List.mem_of_mem_drop (List.mem_of_mem_take hqU_mem)
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqU_in
        rw [← getElem!_pos queries.val idx hidx]
        exact hq_lt idx (by omega)
      rw [hxq]
      cases folded <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

#print axioms sorted_unique_indices_spec

end PTOP.R2L.S8
end
