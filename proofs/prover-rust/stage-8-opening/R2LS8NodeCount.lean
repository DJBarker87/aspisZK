import PlatformWord
import R2LS8MultiproofComb

/-!
# R2LS8NodeCount: `multiproof.well_formed` and `multiproof.node_count` Value Specs
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.SourceDuplexStep
open PTOP.R2L.S57

/-! ## 2. Emitted `multiproof.well_formed` and `multiproof.node_count` -/

theorem usize_sub_val_pub (_platform : I1.PlatformWord64) (a b : Usize)
    (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = a.val - b.val
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem u32_shr_one_val (x : U32) : (U32.wrapping_shr x 1#u32).val = x.val / 2 := by
  change (x.bv >>> ((1#u32).bv.toNat % 32)).toNat = x.val / 2
  rw [BitVec.toNat_ushiftRight]; rfl

theorem step_u32_next (_platform : I1.PlatformWord64) (a b : U32) (h : a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := a, «end» := b } =
      ok (some a, { start := U32.ofNatCore (a.val + 1) (by
        have hb : b.val < 2 ^ 32 := b.hBounds
        change a.val + 1 < 2 ^ 32; omega), «end» := b }) := by
  have h1v : (1#usize).val = 1 := rfl
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hadd : a.val + (1#usize).val ≤ UScalar.max .U32 := by
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq, h1v]; omega
  have hcmp : decide (a.val < b.val) = true := decide_eq_true h
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32
    core.iter.range.UScalarStep core.iter.range.UScalarStep.forward_checked
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt core.clone.CloneU32
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  apply congrArg ok; apply congrArg (Prod.mk _)
  congr 1

theorem step_u32_done (a b : U32) (h : ¬(a.val < b.val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := a, «end» := b } =
      ok (none, { start := a, «end» := b }) := by
  have hcmp : decide (a.val < b.val) = false := decide_eq_false h
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

private theorem inside_leaf_domain_loop_true (platform : I1.PlatformWord64)
    (indices : Slice U32) (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 18) :
    ∀ (rem : Nat) (i : Usize),
      i.val + rem = indices.val.length →
      multiproof.inside_leaf_domain_loop indices true i = ok true
  | 0, i, hir => by
    have hnotlt : ¬(i < Slice.len indices) := by change ¬(i.val < indices.val.length); omega
    unfold multiproof.inside_leaf_domain_loop
    rw [loop.eq_def]; dsimp only [multiproof.inside_leaf_domain_loop.body]
    simp [hnotlt]
  | rem + 1, i, hir => by
    have h1v : (1#usize).val = 1 := rfl
    have hlt_i : i < Slice.len indices := by change i.val < indices.val.length; omega
    have hidx : Slice.index_usize indices i = ok indices.val[i.val]! := by
      have hsp := Slice.index_usize_spec indices i (by change i.val < indices.val.length; omega)
      obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
      rw [hr, hrv, getElem!_pos indices.val i.val (by omega)]
    have hshl : (U32.wrapping_shl 1#u32 multiproof.LEAF_BITS).val = 2 ^ 18 := by
      unfold multiproof.LEAF_BITS; decide
    have hxi_lt : indices.val[i.val]!.val < 2 ^ 18 := by
      rw [getElem!_pos indices.val i.val (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hnotge : ¬(indices.val[i.val]! ≥ U32.wrapping_shl 1#u32 multiproof.LEAF_BITS) := by
      change ¬(indices.val[i.val]!.val ≥ (U32.wrapping_shl 1#u32 multiproof.LEAF_BITS).val); omega
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have hlen_le := indices.property
      rw [Usize.wrapping_add_val_eq, h1v]
      exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
    have hbody : multiproof.inside_leaf_domain_loop.body indices true i =
        ok (.cont (true, Usize.wrapping_add i 1#usize)) := by
      unfold multiproof.inside_leaf_domain_loop.body
      simp only [hlt_i, ↓reduceIte, hidx, bind_ok, lift, bind_tc_eq, hnotge]
    unfold multiproof.inside_leaf_domain_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact inside_leaf_domain_loop_true platform indices hlt rem (Usize.wrapping_add i 1#usize) (by omega)

private theorem strictly_increasing_loop_true (platform : I1.PlatformWord64)
    (indices : Slice U32) (hpw : (indices.val.map UScalar.val).Pairwise (· < ·)) :
    ∀ (rem : Nat) (i : Usize),
      1 ≤ i.val →
      i.val + rem = indices.val.length →
      multiproof.strictly_increasing_loop indices true i = ok true
  | 0, i, _, hir => by
    have hnotlt : ¬(i < Slice.len indices) := by change ¬(i.val < indices.val.length); omega
    unfold multiproof.strictly_increasing_loop
    rw [loop.eq_def]; dsimp only [multiproof.strictly_increasing_loop.body]
    simp [hnotlt]
  | rem + 1, i, hi1, hir => by
    have h1v : (1#usize).val = 1 := rfl
    have hlt_i : i < Slice.len indices := by change i.val < indices.val.length; omega
    have hsub : (Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
      rw [usize_sub_val_pub platform i 1#usize (by omega), h1v]
    have hidx1 : Slice.index_usize indices (Usize.wrapping_sub i 1#usize) = ok indices.val[i.val - 1]! := by
      have hsp := Slice.index_usize_spec indices (Usize.wrapping_sub i 1#usize)
        (by change (Usize.wrapping_sub i 1#usize).val < indices.val.length; omega)
      obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
      rw [hr, hrv, ← getElem!_pos indices.val _ (by omega), hsub]
    have hidx2 : Slice.index_usize indices i = ok indices.val[i.val]! := by
      have hsp := Slice.index_usize_spec indices i (by change i.val < indices.val.length; omega)
      obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
      rw [hr, hrv, getElem!_pos indices.val i.val (by omega)]
    have hlt_pair : indices.val[i.val - 1]!.val < indices.val[i.val]!.val := by
      have hpw' := List.pairwise_iff_getElem.mp hpw
      have h := hpw' (i.val - 1) i.val (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_map] at h
      rw [getElem!_pos indices.val (i.val - 1) (by omega), getElem!_pos indices.val i.val (by omega)]
      exact h
    have hnotge : ¬(indices.val[i.val - 1]! ≥ indices.val[i.val]!) := by
      change ¬(indices.val[i.val - 1]!.val ≥ indices.val[i.val]!.val); omega
    have hi_next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have hlen_le := indices.property
      rw [Usize.wrapping_add_val_eq, h1v]
      exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
    have hbody : multiproof.strictly_increasing_loop.body indices true i =
        ok (.cont (true, Usize.wrapping_add i 1#usize)) := by
      unfold multiproof.strictly_increasing_loop.body
      simp only [hlt_i, ↓reduceIte, lift, bind_tc_eq, bind_ok, hidx1, hidx2, hnotge]
    unfold multiproof.strictly_increasing_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact strictly_increasing_loop_true platform indices hpw rem (Usize.wrapping_add i 1#usize)
      (by omega) (by omega)

theorem well_formed_eq_true (platform : I1.PlatformWord64)
    (indices : Slice U32)
    (hpos : 1 ≤ indices.val.length) (hle : indices.val.length ≤ 16)
    (hpw : (indices.val.map UScalar.val).Pairwise (· < ·))
    (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 18) :
    multiproof.well_formed indices = ok true := by
  have hne : decide (indices.length = 0) = false :=
    decide_eq_false (by change indices.val.length ≠ 0; omega)
  have hle_mb : Slice.len indices ≤ multiproof.MAX_BATCH := by
    unfold multiproof.MAX_BATCH
    change indices.val.length ≤ (16#usize).val
    rw [show (16#usize).val = 16 from rfl]; omega
  have hsi : multiproof.strictly_increasing indices = ok true :=
    strictly_increasing_loop_true platform indices hpw (indices.val.length - 1) 1#usize
      (by rw [show (1#usize).val = 1 from rfl]) (by rw [show (1#usize).val = 1 from rfl]; omega)
  have hild : multiproof.inside_leaf_domain indices = ok true :=
    inside_leaf_domain_loop_true platform indices hlt indices.val.length 0#usize
      (by rw [show (0#usize).val = 0 from rfl]; omega)
  unfold multiproof.well_formed core.slice.Slice.is_empty
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok, hle_mb, hsi, hild]

private theorem node_count_level_spec (platform : I1.PlatformWord64)
    (n : Usize) (hn : n.val ≤ 16) :
    ∀ (rem : Nat) (level : Array U32 16#usize) (count w i : Usize),
      i.val + rem = n.val →
      w.val ≤ i.val →
      count.val + rem ≤ 1000 →
      (((level.val.drop i.val).take rem).map UScalar.val).Pairwise (· < ·) →
      ∃ (level' : Array U32 16#usize) (count' w' : Usize),
        multiproof.node_count_loop0_loop0 .Two level n count w i = ok (level', count', w') ∧
        count'.val = count.val + binStepCount (((level.val.drop i.val).take rem).map UScalar.val) ∧
        w'.val = w.val + (binStepParents (((level.val.drop i.val).take rem).map UScalar.val)).length ∧
        ((level'.val.take w'.val).map UScalar.val) =
          ((level.val.take w.val).map UScalar.val) ++
            binStepParents (((level.val.drop i.val).take rem).map UScalar.val) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro level count w i hir hwi hcnt hpw_tail
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hlen16 : level.val.length = 16 := level.property.trans (show (16#usize).val = 16 from rfl)
    cases rem with
    | zero =>
      have hnotlt : ¬(i < n) := by change ¬(i.val < n.val); omega
      unfold multiproof.node_count_loop0_loop0
      rw [loop.eq_def]; dsimp only [multiproof.node_count_loop0_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
      exact ⟨level, count, w, rfl, by simp [binStepCount], by simp [binStepParents], by simp [binStepParents]⟩
    | succ rem' =>
      have hi_lt : i < n := by change i.val < n.val; omega
      have hidx_i : multiproof.index_at level i = ok level.val[i.val]! :=
        array_index_usize_pub level i (by omega)
      set x := level.val[i.val]!.val
      set parent := U32.wrapping_shr level.val[i.val]! 1#u32
      have hpv : parent.val = x / 2 := u32_shr_one_val level.val[i.val]!
      -- Build a full-length pairwise view on [i..n) for node_count_inner_two?
      -- Even better: note node_count_inner_two only compares i with i+1 and i+1 with i+2!
      -- We just check the two cases directly from hpw_tail:
      have htail_cons : ((level.val.drop i.val).take (rem' + 1)).map UScalar.val =
          x :: ((level.val.drop (i.val + 1)).take rem').map UScalar.val := by
        have h1 : level.val.drop i.val = level.val[i.val]! :: level.val.drop (i.val + 1) := by
          rw [getElem!_pos level.val i.val (by omega), List.drop_eq_getElem_cons (by omega)]
        rw [h1, List.take_succ_cons, List.map_cons]
      -- Compute inner loop result directly
      have hwidth : multiproof.Arity.width .Two = ok 2#usize := by
        unfold multiproof.Arity.width multiproof.Arity.bits
        simp only [bind_ok]; apply congrArg ok; apply UScalar.eq_of_val_eq
        have h1u : (1#u32).val = 1 := rfl
        have hshl := PlatformWord.usize_wrapping_shl_val 1#usize 1#u32 (by rw [h1u]; omega) (by rw [h1v, h1u]; omega)
        simp [hshl, h1v, h1u, h2v]
      have hstep1_v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        (usize_add_val_pub platform i 1#usize (by omega)).trans (by omega)
      have hinner_b1 : multiproof.node_count_loop0_loop0_loop0.body .Two level n parent i =
          ok (.cont (Usize.wrapping_add i 1#usize)) := by
        unfold multiproof.node_count_loop0_loop0_loop0.body multiproof.Arity.bits
        simp only [hi_lt, ↓reduceIte, hidx_i, bind_ok, lift, bind_tc_eq, parent]
      have hw_upd := array_update_pub level w parent (by omega)
      obtain ⟨level1, hlevel1_ok, hlevel1_val⟩ := hw_upd
      have hw1_v : (Usize.wrapping_add w 1#usize).val = w.val + 1 :=
        (usize_add_val_pub platform w 1#usize (by omega)).trans (by omega)
      have htake_w1 : (level1.val.take (w.val + 1)).map UScalar.val =
          (level.val.take w.val).map UScalar.val ++ [x / 2] := by
        rw [hlevel1_val, List.take_succ_eq_append_getElem (by simp [hlen16]; omega)]
        rw [List.getElem_set_self (by simp [hlen16]; omega), List.take_set_of_le (le_refl _)]
        simp [hpv]
      cases rem' with
      | zero =>
        -- Only 1 element left: [x]
        have hnotlt1 : ¬(Usize.wrapping_add i 1#usize < n) := by
          change ¬((Usize.wrapping_add i 1#usize).val < n.val); omega
        have hinner : multiproof.node_count_loop0_loop0_loop0 .Two level n parent i =
            ok (Usize.wrapping_add i 1#usize) := by
          unfold multiproof.node_count_loop0_loop0_loop0
          rw [loop.eq_def, hinner_b1, bind_ok]; dsimp only
          rw [loop.eq_def]; dsimp only [multiproof.node_count_loop0_loop0_loop0.body]
          simp only [hnotlt1, ↓reduceIte, bind_ok]
        have hsub1 : (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) i).val = 1 := by
          rw [usize_sub_val_pub platform _ _ (by omega), hstep1_v]; omega
        have hsub2 : (Usize.wrapping_sub 2#usize (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) i)).val = 1 := by
          rw [usize_sub_val_pub platform _ _ (by omega), h2v, hsub1]
        have hcnt1_v : (Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) i))).val =
            count.val + 1 :=
          (usize_add_val_pub platform _ _ (by omega)).trans (by omega)
        have hbody : multiproof.node_count_loop0_loop0.body .Two n level count w i =
            ok (.cont (level1,
              Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub (Usize.wrapping_add i 1#usize) i)),
              Usize.wrapping_add w 1#usize, Usize.wrapping_add i 1#usize)) := by
          unfold multiproof.node_count_loop0_loop0.body multiproof.Arity.bits
          dsimp only [parent] at hinner hlevel1_ok
          simp only [hi_lt, ↓reduceIte, hidx_i, bind_ok, lift, bind_tc_eq, hinner, hwidth, hlevel1_ok]
        unfold multiproof.node_count_loop0_loop0
        rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]; dsimp only
        -- Next iteration exits immediately (rem = 0)
        rw [loop.eq_def]; dsimp only [multiproof.node_count_loop0_loop0.body]
        simp only [hnotlt1, ↓reduceIte, bind_ok]
        refine ⟨level1, _, _, rfl, ?_, ?_, ?_⟩
        · rw [htail_cons]; simp [binStepCount, hcnt1_v]
        · rw [htail_cons]; simp [binStepParents, hw1_v]
        · rw [htail_cons, hw1_v, htake_w1]; simp [binStepParents]
      | succ rem'' =>
        -- At least 2 elements left: x :: y :: rest
        set y := level.val[i.val + 1]!.val
        have htail_cons2 : ((level.val.drop i.val).take (rem'' + 2)).map UScalar.val =
            x :: y :: ((level.val.drop (i.val + 2)).take rem'').map UScalar.val := by
          rw [htail_cons]
          have h2 : level.val.drop (i.val + 1) = level.val[i.val + 1]! :: level.val.drop (i.val + 2) := by
            rw [getElem!_pos level.val (i.val + 1) (by omega), List.drop_eq_getElem_cons (by omega)]
          rw [h2, List.take_succ_cons, List.map_cons]
        rw [htail_cons2] at hpw_tail
        have hpw_xy := List.pairwise_cons.mp hpw_tail
        have hxy : x < y := hpw_xy.1 y List.mem_cons_self
        have hi1_lt : Usize.wrapping_add i 1#usize < n := by
          change (Usize.wrapping_add i 1#usize).val < n.val; omega
        have hidx_i1 : multiproof.index_at level (Usize.wrapping_add i 1#usize) = ok level.val[i.val + 1]! := by
          have := array_index_usize_pub level (Usize.wrapping_add i 1#usize) (by omega)
          rwa [hstep1_v] at this
        -- Preserve tail beyond w after updating level[w]
        have hdrop_eq : ∀ k, i.val + 1 ≤ k → level1.val.drop k = level.val.drop k := by
          intro k hk
          rw [hlevel1_val]
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_drop]
            rw [List.getElem_set_ne (by omega)]
        by_cases hpair : x % 2 = 0 ∧ y = x + 1
        · -- Matched pair: j advances by 2, count += 0
          have hshr_y : U32.wrapping_shr level.val[i.val + 1]! 1#u32 = parent := by
            apply UScalar.eq_of_val_eq; rw [u32_shr_one_val, hpv]; omega
          have hstep2_v : (Usize.wrapping_add (Usize.wrapping_add i 1#usize) 1#usize).val = i.val + 2 :=
            (usize_add_val_pub platform _ 1#usize (by omega)).trans (by omega)
          set i2 := Usize.wrapping_add (Usize.wrapping_add i 1#usize) 1#usize
          have hinner : multiproof.node_count_loop0_loop0_loop0 .Two level n parent i = ok i2 := by
            unfold multiproof.node_count_loop0_loop0_loop0
            rw [loop.eq_def, hinner_b1, bind_ok]; dsimp only
            have hb2 : multiproof.node_count_loop0_loop0_loop0.body .Two level n parent (Usize.wrapping_add i 1#usize) =
                ok (.cont i2) := by
              unfold multiproof.node_count_loop0_loop0_loop0.body multiproof.Arity.bits
              simp only [hi1_lt, ↓reduceIte, hidx_i1, bind_ok, lift, bind_tc_eq, hshr_y, eq_self_iff_true]
              rfl
            rw [loop.eq_def, hb2, bind_ok]; dsimp only
            have hb3 : multiproof.node_count_loop0_loop0_loop0.body .Two level n parent i2 = ok (.done i2) := by
              unfold multiproof.node_count_loop0_loop0_loop0.body multiproof.Arity.bits
              by_cases hi2_lt : i2 < n
              · have hi2_n : i.val + 2 < n.val := by change i2.val < n.val at hi2_lt; omega
                have hidx_i2 : multiproof.index_at level i2 = ok level.val[i.val + 2]! := by
                  have := array_index_usize_pub level i2 (by omega)
                  rwa [hstep2_v] at this
                have hyz : y < level.val[i.val + 2]!.val := by
                  have hpw_y := (List.pairwise_cons.mp hpw_xy.2).1
                  apply hpw_y
                  have hmem : level.val[i.val + 2]! ∈ (level.val.drop (i.val + 2)).take rem'' := by
                    have hrpos : 0 < rem'' := by omega
                    rw [getElem!_pos level.val (i.val + 2) (by omega)]
                    have : ((level.val.drop (i.val + 2)).take rem'')[0]'(by simp [hlen16]; omega) =
                        level.val[i.val + 2]'(by omega) := by simp [List.getElem_take, List.getElem_drop]
                    rw [← this]; exact List.getElem_mem _
                  exact List.mem_map_of_mem hmem
                have hshr_z : U32.wrapping_shr level.val[i.val + 2]! 1#u32 ≠ parent := by
                  intro heq; have := congrArg UScalar.val heq; rw [u32_shr_one_val, hpv] at this; omega
                simp only [hi2_lt, ↓reduceIte, hidx_i2, bind_ok, lift, bind_tc_eq, hshr_z]
              · simp only [hi2_lt, ↓reduceIte]
            rw [loop.eq_def, hb3, bind_ok]
          have hsub1 : (Usize.wrapping_sub i2 i).val = 2 := by
            rw [usize_sub_val_pub platform _ _ (by omega), hstep2_v]; omega
          have hsub2 : (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i2 i)).val = 0 := by
            rw [usize_sub_val_pub platform _ _ (by omega), h2v, hsub1]
          have hcnt1_v : (Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i2 i))).val =
              count.val :=
            (usize_add_val_pub platform _ _ (by omega)).trans (by omega)
          have hbody : multiproof.node_count_loop0_loop0.body .Two n level count w i =
              ok (.cont (level1,
                Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i2 i)),
                Usize.wrapping_add w 1#usize, i2)) := by
            unfold multiproof.node_count_loop0_loop0.body multiproof.Arity.bits
            dsimp only [parent] at hinner hlevel1_ok
            simp only [hi_lt, ↓reduceIte, hidx_i, bind_ok, lift, bind_tc_eq, hinner, hwidth, hlevel1_ok]
          unfold multiproof.node_count_loop0_loop0
          rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]; dsimp only
          have hdrop2 : level1.val.drop i2.val = level.val.drop (i.val + 2) := by
            rw [hstep2_v]; exact hdrop_eq (i.val + 2) (by omega)
          obtain ⟨level', count', w', hrec, hrec_cnt, hrec_w, hrec_take⟩ :=
            ih rem'' (by omega) level1
              (Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i2 i)))
              (Usize.wrapping_add w 1#usize) i2
              (by omega) (by omega) (by omega)
              (by rw [hdrop2]; exact (List.pairwise_cons.mp hpw_xy.2).2)
          refine ⟨level', count', w', hrec, ?_, ?_, ?_⟩
          · rw [htail_cons2, hrec_cnt, hcnt1_v, hdrop2]
            conv_rhs => unfold binStepCount
            simp only [hpair, and_self, ↓reduceIte]
          · rw [htail_cons2, hrec_w, hw1_v, hdrop2]
            conv_rhs => unfold binStepParents
            simp only [hpair, and_self, ↓reduceIte, List.length_cons]; omega
          · rw [htail_cons2, hrec_take, hw1_v, htake_w1, hdrop2, List.append_assoc]
            conv_rhs => unfold binStepParents
            simp only [hpair, and_self, ↓reduceIte, List.singleton_append]
        · -- Unmatched: j advances by 1, count += 1
          have hshr_y : U32.wrapping_shr level.val[i.val + 1]! 1#u32 ≠ parent := by
            intro heq; have := congrArg UScalar.val heq; rw [u32_shr_one_val, hpv] at this; omega
          set i1 := Usize.wrapping_add i 1#usize
          have hinner : multiproof.node_count_loop0_loop0_loop0 .Two level n parent i = ok i1 := by
            unfold multiproof.node_count_loop0_loop0_loop0
            rw [loop.eq_def, hinner_b1, bind_ok]; dsimp only
            have hb2 : multiproof.node_count_loop0_loop0_loop0.body .Two level n parent i1 = ok (.done i1) := by
              unfold multiproof.node_count_loop0_loop0_loop0.body multiproof.Arity.bits
              simp only [hi1_lt, ↓reduceIte, hidx_i1, bind_ok, lift, bind_tc_eq, hshr_y]
            rw [loop.eq_def, hb2, bind_ok]
          have hsub1 : (Usize.wrapping_sub i1 i).val = 1 := by
            rw [usize_sub_val_pub platform _ _ (by omega), hstep1_v]; omega
          have hsub2 : (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i1 i)).val = 1 := by
            rw [usize_sub_val_pub platform _ _ (by omega), h2v, hsub1]
          have hcnt1_v : (Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i1 i))).val =
              count.val + 1 :=
            (usize_add_val_pub platform _ _ (by omega)).trans (by omega)
          have hbody : multiproof.node_count_loop0_loop0.body .Two n level count w i =
              ok (.cont (level1,
                Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i1 i)),
                Usize.wrapping_add w 1#usize, i1)) := by
            unfold multiproof.node_count_loop0_loop0.body multiproof.Arity.bits
            dsimp only [parent] at hinner hlevel1_ok
            simp only [hi_lt, ↓reduceIte, hidx_i, bind_ok, lift, bind_tc_eq, hinner, hwidth, hlevel1_ok]
          unfold multiproof.node_count_loop0_loop0
          rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
          have hdrop1 : level1.val.drop i1.val = level.val.drop (i.val + 1) := by
            rw [hstep1_v]; exact hdrop_eq (i.val + 1) (by omega)
          have htake1_eq : ((level.val.drop (i.val + 1)).take (rem'' + 1)).map UScalar.val =
              y :: ((level.val.drop (i.val + 2)).take rem'').map UScalar.val := by
            have h2 : level.val.drop (i.val + 1) = level.val[i.val + 1]! :: level.val.drop (i.val + 2) := by
              rw [getElem!_pos level.val (i.val + 1) (by omega), List.drop_eq_getElem_cons (by omega)]
            rw [h2, List.take_succ_cons, List.map_cons]
          obtain ⟨level', count', w', hrec, hrec_cnt, hrec_w, hrec_take⟩ :=
            ih (rem'' + 1) (by omega) level1
              (Usize.wrapping_add count (Usize.wrapping_sub 2#usize (Usize.wrapping_sub i1 i)))
              (Usize.wrapping_add w 1#usize) i1
              (by omega) (by omega) (by omega)
              (by rw [hdrop1, htake1_eq]; exact hpw_xy.2)
          refine ⟨level', count', w', hrec, ?_, ?_, ?_⟩
          · rw [htail_cons2, hrec_cnt, hcnt1_v, hdrop1, htake1_eq]
            conv_rhs => unfold binStepCount
            simp only [hpair, ↓reduceIte]; omega
          · rw [htail_cons2, hrec_w, hw1_v, hdrop1, htake1_eq]
            conv_rhs => unfold binStepParents
            simp only [hpair, ↓reduceIte, List.length_cons]; omega
          · rw [htail_cons2, hrec_take, hw1_v, htake_w1, hdrop1, htake1_eq, List.append_assoc]
            conv_rhs => unfold binStepParents
            simp only [hpair, ↓reduceIte, List.singleton_append]

private theorem node_count_outer_spec (platform : I1.PlatformWord64)
    (l0 : List Nat) (hpw0 : l0.Pairwise (· < ·)) (hle0 : l0.length ≤ 16) :
    ∀ (rem : Nat) (d : U32) (level : Array U32 16#usize) (n count : Usize),
      d.val + rem = 18 →
      n.val = (binLevels l0 d.val).length →
      (level.val.take n.val).map UScalar.val = binLevels l0 d.val →
      count.val = binTotalCount l0 d.val →
      ∃ count' : Usize,
        multiproof.node_count_loop0 { start := d, «end» := 18#u32 } .Two level n count = ok count' ∧
        count'.val = binTotalCount l0 18
  | 0, d, level, n, count, hdr, _, _, hcnt => by
    have hdone := step_u32_done d 18#u32 (by change ¬(d.val < 18); omega)
    unfold multiproof.node_count_loop0
    rw [loop.eq_def]; dsimp only [multiproof.node_count_loop0.body]
    rw [bind_pair_ok (hm := hdone)]
    simp only [bind_ok]
    exact ⟨count, rfl, by rw [hcnt, show d.val = 18 by omega]⟩
  | rem + 1, d, level, n, count, hdr, hn_eq, htake, hcnt => by
    have h0v : (0#usize).val = 0 := rfl
    have hnext := step_u32_next platform d 18#u32 (by change d.val < 18; omega)
    have hpw_d : (binLevels l0 d.val).Pairwise (· < ·) := by
      clear hdr hn_eq htake hcnt hnext
      induction d.val with
      | zero => exact hpw0
      | succ k ih => exact binStepParents_pairwise _ ih
    have hle_d : (binLevels l0 d.val).length ≤ l0.length := by
      clear hdr hn_eq htake hcnt hnext hpw_d
      induction d.val with
      | zero => exact le_refl _
      | succ k ih => exact le_trans (binStepParents_len_le _) ih
    have hcnt_le : binTotalCount l0 d.val ≤ 16 * d.val := by
      clear hdr hn_eq htake hcnt hnext hpw_d hle_d
      induction d.val with
      | zero => simp [binTotalCount]
      | succ k ih =>
        unfold binTotalCount at ih ⊢
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hstep := binStepCount_telescoping (binLevels l0 k)
        have hle_k : (binLevels l0 k).length ≤ 16 := by
          have : (binLevels l0 k).length ≤ l0.length := by
            clear ih hstep
            induction k with
            | zero => exact le_refl _
            | succ m ihm => exact le_trans (binStepParents_len_le _) ihm
          omega
        have hle_k1 := binStepParents_len_le (binLevels l0 k)
        omega
    obtain ⟨level1, count1, w1, hlv1, hcnt1, hw1, htake1⟩ :=
      node_count_level_spec platform n (by omega) n.val level count 0#usize 0#usize
        (by omega) (by omega) (by omega) (by simpa [h0v, htake] using hpw_d)
    have hbody : multiproof.node_count_loop0.body .Two { start := d, «end» := 18#u32 } level n count =
        ok (.cont ({ start := U32.ofNatCore (d.val + 1) (by change d.val + 1 < 2 ^ 32; omega), «end» := 18#u32 }, level1, w1, count1)) := by
      unfold multiproof.node_count_loop0.body
      rw [bind_pair_ok (hm := hnext)]
      simp [hlv1]
    unfold multiproof.node_count_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]; dsimp only
    set d1 := U32.ofNatCore (d.val + 1) (by change d.val + 1 < 2 ^ 32; omega)
    have hd1v : d1.val = d.val + 1 := U32.ofNatCore_val_eq _
    have hcnt1_eq : count1.val = binTotalCount l0 d1.val := by
      rw [hcnt1, hcnt, hd1v]
      unfold binTotalCount
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      simp [h0v, htake]
    have htake1_eq : (level1.val.take w1.val).map UScalar.val = binLevels l0 d1.val := by
      rw [htake1, h0v, hd1v]
      simp [htake, binLevels]
    have hw1_eq : w1.val = (binLevels l0 d1.val).length := by
      rw [hw1, h0v, hd1v]
      simp [htake, binLevels]
    exact node_count_outer_spec platform l0 hpw0 hle0 rem d1 level1 w1 count1
      (by omega) hw1_eq htake1_eq hcnt1_eq

/-- Full specification of `multiproof.node_count .Two indices` on well-formed indices. -/
theorem node_count_spec (platform : I1.PlatformWord64)
    (indices : Slice U32)
    (hpos : 1 ≤ indices.val.length) (hle : indices.val.length ≤ 16)
    (hpw : (indices.val.map UScalar.val).Pairwise (· < ·))
    (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 18) :
    ∃ count : Usize,
      multiproof.node_count .Two indices = ok (some count) ∧
      count.val = binTotalCount (indices.val.map UScalar.val) 18 := by
  have hwf := well_formed_eq_true platform indices hpos hle hpw hlt
  set level0 := Array.repeat 16#usize 0#u32
  have hlen0 : level0.val.length = 16 := level0.property.trans (show (16#usize).val = 16 from rfl)
  -- Unfold Array.index_mut directly for RangeToUsize
  have him_eq : ∃ s back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U32)) level0
        { «end» := Slice.len indices } = ok (s, back) ∧
      s.val.length = indices.val.length ∧
      (back indices).val.take indices.val.length = indices.val := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      core.slice.index.Slice.index_mut
    have hle_l : indices.len.val ≤ level0.val.length := by
      change indices.val.length ≤ level0.val.length; omega
    simp only [Array.to_slice, Slice.from_val, Slice.length, hle_l, ↓reduceIte, bind_tc_eq, bind_ok]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [Slice.from_val, List.slice, List.length_take, List.length_drop, Nat.sub_zero, hlen0]
      change min indices.val.length 16 = indices.val.length; omega
    · have hlen_set : (Slice.from (level0.val.setSlice! 0 indices.val) (by
          simp only [List.length_setSlice!, hlen0]
          have := usize_max_eq64 platform; omega)).val.length = (16#usize).val := by
        simp only [Slice.from_val, List.length_setSlice!, hlen0]
        rfl
      rw [Array.from_slice_val level0 _ hlen_set]
      simp only [Slice.from_val, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero,
        show min indices.val.length level0.val.length = indices.val.length by omega,
        List.take_of_length_le (show indices.val.length ≤ level0.val.length by omega)]
      simp [List.take_left]
  obtain ⟨s, back, him_ok, hslen, hback_take⟩ := him_eq
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU32 s indices = ok indices := by
    unfold core.slice.Slice.copy_from_slice
    have heq : s.len = indices.len := UScalar.eq_of_val_eq hslen
    simp only [heq, ↓reduceIte]
  have hlevels : multiproof.Arity.levels .Two = ok 18#u32 := by
    unfold multiproof.Arity.levels multiproof.Arity.bits multiproof.LEAF_BITS
    simp only [bind_ok]; rfl
  obtain ⟨count, hcnt_ok, hcnt_val⟩ :=
    node_count_outer_spec platform (indices.val.map UScalar.val) hpw (by simp; exact hle)
      18 0#u32 (back indices) (Slice.len indices) 0#usize
      (by decide) (by simp [binLevels])
      (by simp [binLevels, Slice.len, hback_take])
      (by simp [binTotalCount, show (0#usize).val = 0 from rfl])
  refine ⟨count, ?_, hcnt_val⟩
  unfold multiproof.node_count
  dsimp only [level0] at him_ok
  simp only [hwf, ↓reduceIte, bind_ok]
  rw [bind_pair_ok (hm := him_ok)]
  simp only [hcopy, bind_ok, hlevels, hcnt_ok]

#print axioms well_formed_eq_true
#print axioms node_count_spec

end PTOP.R2L.S8
end
