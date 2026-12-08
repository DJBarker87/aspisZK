import PlatformWord
import R2LS8CompactValues

/-!
# Stage 8 Compact Publication — `compact.compact_semantic` (`R2LS8CompactSemantic`)

Proves `compact_semantic_spec`: `compact.compact_semantic` compacts `built.bytes` into
`compactSemanticBytes` (7,015 bytes) from `Stage7To8Values.semantic_bytes_eq` +
`SemanticRowsHighZero`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## 4. `compact.compact_semantic` Specification -/

private theorem u8_lt_256_of_lt27 (r : Nat) (hr : r < 27) : r < 2 ^ UScalarTy.U8.numBits := by
  change r < 2 ^ 8; omega

private theorem semanticRowSize_lt_usizeSize (_platform : I1.PlatformWord64) (r : Nat) :
    semanticRowSize r < 2 ^ UScalarTy.Usize.numBits := by
  have : semanticRowSize r ≤ 3712 := by
    unfold semanticRowSize; split_ifs <;> omega
  exact PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)

private theorem r1_wire_row_shape_val (platform : I1.PlatformWord64) (r : Nat) (hr : r < 27) :
    r1_wire.row_shape (U8.ofNatCore r (u8_lt_256_of_lt27 r hr)) =
      ok (some (U8.ofNatCore (semanticWireTag r).val (by change (semanticWireTag r).val < 2 ^ 8; exact (semanticWireTag r).isLt),
                Usize.ofNatCore (semanticRowSize r) (semanticRowSize_lt_usizeSize platform r))) := by
  have hmax := usize_max_eq64 platform
  have hclaims : r1_wire.CLAIMS = ok 87#usize := by
    unfold r1_wire.CLAIMS r1_wire.POINTS r1_wire.LANES
    have h3 : (3#usize).val = 3 := rfl
    have h29 : (29#usize).val = 29 := rfl
    have h87 : (87#usize).val = 87 := rfl
    obtain ⟨x, hx, hxv⟩ := usize_mul_ok_pub platform 3#usize 29#usize (by rw [h3, h29]; omega)
    rw [hx]; congr 1; apply UScalar.eq_of_val_eq; rw [hxv, h3, h29, h87]
  have h87_29 : (Usize.wrapping_add 87#usize r1_wire.LANES).val = 116 := by
    unfold r1_wire.LANES
    have h87 : (87#usize).val = 87 := rfl
    have h29 : (29#usize).val = 29 := rfl
    exact (usize_add_val_pub platform 87#usize 29#usize (by rw [h87, h29]; omega)).trans (by rw [h87, h29])
  have h116_32 : (Usize.wrapping_mul (Usize.wrapping_add 87#usize r1_wire.LANES) 32#usize).val = 3712 := by
    have h32 : (32#usize).val = 32 := rfl
    exact (usize_mul_val_pub platform _ 32#usize (by rw [h87_29, h32]; omega)).trans (by rw [h87_29, h32])
  have h29_32 : (Usize.wrapping_mul r1_wire.LANES 32#usize).val = 928 := by
    unfold r1_wire.LANES
    have h29 : (29#usize).val = 29 := rfl
    have h32 : (32#usize).val = 32 := rfl
    exact (usize_mul_val_pub platform 29#usize 32#usize (by rw [h29, h32]; omega)).trans (by rw [h29, h32])
  have h28_32 : (Usize.wrapping_mul 28#usize 32#usize).val = 896 := by
    have h28 : (28#usize).val = 28 := rfl
    have h32 : (32#usize).val = 32 := rfl
    exact (usize_mul_val_pub platform 28#usize 32#usize (by rw [h28, h32]; omega)).trans (by rw [h28, h32])
  have h0v : (0#usize).val = 0 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have hval : (U8.ofNatCore r (u8_lt_256_of_lt27 r hr)).val = r := U8.ofNatCore_val_eq _
  unfold r1_wire.row_shape
  split
  · rename_i heq
    have hr0 : r = 0 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr0
    apply congrArg ok; apply congrArg some; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h0v, UScalar.ofNatCore_val_eq]
  · rename_i heq
    have hr1 : r = 1 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr1
    apply congrArg ok; apply congrArg some; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h0v, UScalar.ofNatCore_val_eq]
  · rename_i heq
    have hr2 : r = 2 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr2
    apply congrArg ok; apply congrArg some; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h32v, UScalar.ofNatCore_val_eq]
  · rename_i heq
    have hr14 : r = 14 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr14
    apply congrArg ok; apply congrArg some; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h32v, UScalar.ofNatCore_val_eq]
  · rename_i heq
    have hr25 : r = 25 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr25
    rw [hclaims]; simp only [lift, bind_ok]
    congr 1; congr 1; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h116_32]
  · rename_i heq
    have hr26 : r = 26 := by have := congrArg UScalar.val heq; rw [hval] at this; exact this
    subst hr26
    simp only [lift, bind_tc_eq, bind_ok]
    congr 1; congr 1; apply Prod.ext
    · apply UScalar.eq_of_val_eq; simp [semanticWireTag, UScalar.ofNatCore_val_eq]
    · apply UScalar.eq_of_val_eq; simp [semanticRowSize, h29_32]
  · rename_i hne0 hne1 hne2 hne14 hne25 hne26
    have hr_ne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 14 ∧ r ≠ 25 ∧ r ≠ 26 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
      · exact hne0 rfl
      · exact hne1 rfl
      · exact hne2 rfl
      · exact hne14 rfl
      · exact hne25 rfl
      · exact hne26 rfl
    have hge3 : 3#u8 ≤ U8.ofNatCore r (u8_lt_256_of_lt27 r hr) := by
      change (3#u8).val ≤ (U8.ofNatCore r _).val; rw [hval]; have : (3#u8).val = 3 := rfl; omega
    by_cases hle13 : r ≤ 13
    · have hle13u : U8.ofNatCore r (u8_lt_256_of_lt27 r hr) ≤ 13#u8 := by
        change (U8.ofNatCore r _).val ≤ (13#u8).val; rw [hval]; have : (13#u8).val = 13 := rfl; omega
      simp only [hge3, hle13u, ↓reduceIte]
      congr 1; congr 1; apply Prod.ext
      · apply UScalar.eq_of_val_eq
        simp only [UScalar.ofNatCore_val_eq, semanticWireTag]
        have : ¬(15 ≤ r ∧ r ≤ 24) := by omega
        simp [hr_ne.2.2.1, hr_ne.2.2.2.1, this, hr_ne.2.2.2.2.1, hr_ne.2.2.2.2.2]
      · apply UScalar.eq_of_val_eq
        simp only [UScalar.ofNatCore_val_eq, semanticRowSize]
        have : ¬(15 ≤ r ∧ r ≤ 24) := by omega
        have h0v : (0#usize).val = 0 := rfl
        simp only [hr_ne.2.2.1, hr_ne.2.2.2.1, this, hr_ne.2.2.2.2.1, hr_ne.2.2.2.2.2, ↓reduceIte, h0v]
        rfl
    · have hgt13u : ¬(U8.ofNatCore r (u8_lt_256_of_lt27 r hr) ≤ 13#u8) := by
        change ¬((U8.ofNatCore r _).val ≤ (13#u8).val); rw [hval]; have : (13#u8).val = 13 := rfl; omega
      have hge15u : 15#u8 ≤ U8.ofNatCore r (u8_lt_256_of_lt27 r hr) := by
        change (15#u8).val ≤ (U8.ofNatCore r _).val; rw [hval]; have : (15#u8).val = 15 := rfl; omega
      have hle24u : U8.ofNatCore r (u8_lt_256_of_lt27 r hr) ≤ 24#u8 := by
        change (U8.ofNatCore r _).val ≤ (24#u8).val; rw [hval]; have : (24#u8).val = 24 := rfl; omega
      simp only [hge3, hgt13u, hge15u, hle24u, ↓reduceIte, lift, bind_tc_eq, bind_ok]
      congr 1; congr 1; apply Prod.ext
      · apply UScalar.eq_of_val_eq
        simp only [UScalar.ofNatCore_val_eq, semanticWireTag]
        have : 15 ≤ r ∧ r ≤ 24 := by omega
        simp [hr_ne.2.2.1, hr_ne.2.2.2.1, this]
      · apply UScalar.eq_of_val_eq
        simp only [UScalar.ofNatCore_val_eq, semanticRowSize, h28_32]
        have : 15 ≤ r ∧ r ≤ 24 := by omega
        simp [hr_ne.2.2.1, hr_ne.2.2.2.1, this]

private theorem semantic_row_framed_len (c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    (framed4 (semanticPayloadOf c2Root records r).1 (semanticPayloadOf c2Root records r).2).length =
      5 + semanticRowSize r := by
  have hfl : ∀ t p, (framed4 t p).length = 5 + p.length := by
    intro t p; simp [framed4, le, List.length_append]; omega
  rw [hfl]
  unfold semanticPayloadOf
  by_cases h2 : r = 2
  · simp [h2, bytes, semanticRowSize]
  · by_cases h14 : 14 ≤ r ∧ r ≤ 26
    · have hlen := (hhigh r h14.1 h14.2).1
      simp only [h2, ↓reduceIte, h14, and_self, hlen]
    · simp only [h2, ↓reduceIte, h14, List.length_nil]
      unfold semanticRowSize
      have : r ≠ 14 ∧ ¬(15 ≤ r ∧ r ≤ 24) ∧ r ≠ 25 ∧ r ≠ 26 := by omega
      simp [h2, this.1, this.2.1, this.2.2.1, this.2.2.2]

private theorem semantic_rows_total_len (c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) :
    ((List.range 27).flatMap fun r =>
      let p := semanticPayloadOf c2Root records r
      framed4 p.1 p.2).length = 13799 := by
  rw [List.length_flatMap]
  have hmap : (List.range 27).map (fun r =>
      (framed4 (semanticPayloadOf c2Root records r).1 (semanticPayloadOf c2Root records r).2).length) =
      (List.range 27).map (fun r => 5 + semanticRowSize r) := by
    apply List.map_congr_left
    intro r hr
    exact semantic_row_framed_len c2Root records hhigh r (List.mem_range.mp hr)
  rw [hmap]
  decide

private theorem compact_row_len (c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    (let p := semanticPayloadOf c2Root records r
     if 14 ≤ r then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
     else framed4 p.1 p.2).length =
    if 14 ≤ r then 5 + 16 * (semanticRowSize r / 32) else 5 + semanticRowSize r := by
  dsimp only
  split_ifs with h14
  · have hlen := (hhigh r h14 (by omega)).1
    have hp2 : (semanticPayloadOf c2Root records r).2 = recordPayload records r := by
      unfold semanticPayloadOf
      have : r ≠ 2 := by omega
      have hle : 14 ≤ r ∧ r ≤ 26 := ⟨h14, by omega⟩
      simp [this, hle]
    rw [hp2]
    simp only [List.length_append, List.length_cons, List.length_nil, le, List.length_map,
      List.length_range]
    unfold compactValuesBytes
    rw [hlen, List.length_flatMap]
    have hdiv : semanticRowSize r = 32 * (semanticRowSize r / 32) := by
      unfold semanticRowSize; split_ifs <;> omega
    have h16 : (List.range (semanticRowSize r / 32)).map (fun i =>
        (((recordPayload records r).drop (32 * i)).take 16).length) =
        List.replicate (semanticRowSize r / 32) 16 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
          List.length_take, List.length_drop, hlen]
        have hi : i < semanticRowSize r / 32 := by simpa using hi1
        omega
    rw [h16, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  · exact semantic_row_framed_len c2Root records hhigh r hr

theorem compactSemanticBytes_length (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) :
    (compactSemanticBytes c1Root c2Root records).length = 7015 := by
  unfold compactSemanticBytes
  rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes], List.length_flatMap]
  have hmap : (List.range 27).map (fun r =>
      (let p := semanticPayloadOf c2Root records r
       if 14 ≤ r then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
       else framed4 p.1 p.2).length) =
      (List.range 27).map (fun r =>
        if 14 ≤ r then 5 + 16 * (semanticRowSize r / 32) else 5 + semanticRowSize r) := by
    apply List.map_congr_left
    intro r hr
    exact compact_row_len c2Root records hhigh r (List.mem_range.mp hr)
  rw [hmap]
  decide

private def prefix_row_offset (r : Nat) : Nat :=
  32 + ((List.range r).map (fun k => 5 + semanticRowSize k)).sum

private theorem drop_rebuildSemantic_at (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r ≤ 27) :
    (rebuildSemanticBytes c1Root c2Root records).drop (prefix_row_offset r) =
      ((List.range (27 - r)).flatMap fun j =>
        let p := semanticPayloadOf c2Root records (r + j)
        framed4 p.1 p.2) := by
  unfold rebuildSemanticBytes prefix_row_offset
  have h32 : (bytes c1Root).length = 32 := by simp [bytes]
  rw [List.drop_append]
  have hdrop0 : (bytes c1Root).drop (32 + ((List.range r).map (fun k => 5 + semanticRowSize k)).sum) = [] := by
    rw [List.drop_eq_nil_iff]; omega
  rw [hdrop0, List.nil_append, show 32 + ((List.range r).map (fun k => 5 + semanticRowSize k)).sum - (bytes c1Root).length =
    ((List.range r).map (fun k => 5 + semanticRowSize k)).sum from by omega]
  have hsplit : List.range 27 = List.range r ++ (List.range (27 - r)).map (r + ·) := by
    have : 27 = r + (27 - r) := by omega
    conv_lhs => rw [this, List.range_add]
  rw [hsplit, List.flatMap_append, List.flatMap_map]
  have hpref_len : ((List.range r).flatMap fun k =>
      let p := semanticPayloadOf c2Root records k
      framed4 p.1 p.2).length =
      ((List.range r).map (fun k => 5 + semanticRowSize k)).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k hk
    exact semantic_row_framed_len c2Root records hhigh k (by have := List.mem_range.mp hk; omega)
  rw [List.drop_append, List.drop_eq_nil_iff.mpr (by omega), List.nil_append, hpref_len,
      Nat.sub_self, List.drop_zero]

private theorem step_u8_next_lt27 (_platform : I1.PlatformWord64) (r : Nat) (hr : r < 27) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := U8.ofNatCore r (by change r < 2 ^ 8; omega),
        «end» := compact.SEMANTIC_ROWS } =
      ok (some (U8.ofNatCore r (by change r < 2 ^ 8; omega)),
          { start := U8.ofNatCore (r + 1) (by change r + 1 < 2 ^ 8; omega),
            «end» := compact.SEMANTIC_ROWS }) := by
  have h1v : (1#usize).val = 1 := rfl
  have hrval : (U8.ofNatCore r (by change r < 2 ^ 8; omega)).val = r := U8.ofNatCore_val_eq _
  have hadd : (U8.ofNatCore r (by change r < 2 ^ 8; omega)).val + (1#usize).val ≤ UScalar.max .U8 := by
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq, hrval, h1v]; omega
  have h27 : (27#u8).val = 27 := rfl
  have hcmp : (decide ((U8.ofNatCore r (by change r < 2 ^ 8; omega)).val < (27#u8).val)) = true :=
    decide_eq_true (by rw [hrval, h27]; exact hr)
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdU8
    core.cmp.impls.PartialOrdU8.lt core.clone.CloneU8 compact.SEMANTIC_ROWS
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  apply congrArg ok; apply congrArg (Prod.mk _)
  congr 1

private theorem compact_semantic_loop_spec (platform : I1.PlatformWord64)
    (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records)
    (logical : Slice U8)
    (hlog : logical.val.map sourceByte = rebuildSemanticBytes c1Root c2Root records) :
    ∀ (rem r : Nat) (out : alloc.vec.Vec U8) (atPos : Usize) (hrr : r + rem = 27),
      atPos.val = prefix_row_offset r →
      out.val.length + ((List.range rem).map (fun j =>
        if 14 ≤ r + j then 5 + 16 * (semanticRowSize (r + j) / 32)
        else 5 + semanticRowSize (r + j))).sum ≤ Usize.max →
      ∃ out' : alloc.vec.Vec U8,
        compact.compact_semantic_loop
          { start := U8.ofNatCore r (by change r < 2 ^ 8; omega),
            «end» := compact.SEMANTIC_ROWS }
          logical out atPos = ok (core.result.Result.Ok (), out') ∧
        out'.val.map sourceByte =
          out.val.map sourceByte ++
          ((List.range rem).flatMap fun j =>
            let p := semanticPayloadOf c2Root records (r + j)
            if 14 ≤ r + j then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
            else framed4 p.1 p.2)
  | 0, r, out, atPos, hrr, hat, _ => by
      have hr27 : r = 27 := by omega
      subst hr27
      have hloglen : logical.val.length = 13831 := by
        have := congrArg List.length hlog
        rw [List.length_map] at this
        unfold rebuildSemanticBytes at this
        rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes],
          semantic_rows_total_len c2Root records hhigh] at this
        exact this
      have hpref27 : prefix_row_offset 27 = 13831 := by decide
      have hat_eq : atPos = Slice.len logical := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, hloglen, hat, hpref27]
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU8
          { start := U8.ofNatCore 27 (by change 27 < 2 ^ 8; omega),
            «end» := compact.SEMANTIC_ROWS } =
          ok (none, { start := U8.ofNatCore 27 (by change 27 < 2 ^ 8; omega),
                      «end» := compact.SEMANTIC_ROWS }) := by
        unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
          core.cmp.PartialOrdU8 core.cmp.impls.PartialOrdU8.lt compact.SEMANTIC_ROWS
        have hcmp : (decide ((U8.ofNatCore 27 (by change 27 < 2 ^ 8; omega)).val < (27#u8).val)) = false :=
          decide_eq_false (by rw [U8.ofNatCore_val_eq]; decide)
        simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]
      unfold compact.compact_semantic_loop
      rw [loop.eq_def]
      dsimp only [compact.compact_semantic_loop.body]
      rw [bind_pair_ok (hm := hnext)]
      simp [hat_eq]
  | rem + 1, r, out, atPos, hrr, hat, hfit => by
      have hloglen : logical.val.length = 13831 := by
        have := congrArg List.length hlog
        rw [List.length_map] at this
        unfold rebuildSemanticBytes at this
        rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes],
          semantic_rows_total_len c2Root records hhigh] at this
        exact this
      have h5v : (5#usize).val = 5 := rfl
      have hnext := step_u8_next_lt27 platform r (by omega)
      have hshape := r1_wire_row_shape_val platform r (by omega)
      set sz := semanticRowSize r
      set szU := Usize.ofNatCore sz (semanticRowSize_lt_usizeSize platform r)
      have hszv : szU.val = sz := UScalar.ofNatCore_val_eq _
      have hpref_next : prefix_row_offset (r + 1) = prefix_row_offset r + 5 + sz := by
        unfold prefix_row_offset
        rw [List.range_succ, List.map_append, List.sum_append]
        simp [sz]; omega
      have hpref_le : prefix_row_offset (r + 1) ≤ 13831 := by
        have h27 : prefix_row_offset 27 = 13831 := by decide
        rw [← h27]
        have hmono : ∀ a b, a ≤ b → prefix_row_offset a ≤ prefix_row_offset b := by
          intro a b hab
          unfold prefix_row_offset
          have hsp : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
            have : b = a + (b - a) := by omega
            conv_lhs => rw [this, List.range_add]
          rw [hsp, List.map_append, List.sum_append]; omega
        exact hmono (r + 1) 27 (by omega)
      have hat5 : (Usize.wrapping_add atPos 5#usize).val = atPos.val + 5 :=
        (usize_add_val_pub platform atPos 5#usize (by omega)).trans (by omega)
      have hat5sz : (Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU).val =
          atPos.val + 5 + sz :=
        (usize_add_val_pub platform _ szU (by omega)).trans (by omega)
      obtain ⟨sh, hsh, hshval⟩ := slice_index_range_u8 logical atPos (Usize.wrapping_add atPos 5#usize)
        (by omega) (by omega)
      obtain ⟨sp, hsp, hspval⟩ := slice_index_range_u8 logical (Usize.wrapping_add atPos 5#usize)
        (Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU)
        (by omega) (by omega)
      have hdrop_r := drop_rebuildSemantic_at c1Root c2Root records hhigh r (by omega)
      have hrem_pos : 27 - r = (27 - r - 1) + 1 := by omega
      have hdrop_cons : (rebuildSemanticBytes c1Root c2Root records).drop atPos.val =
          framed4 (semanticPayloadOf c2Root records r).1 (semanticPayloadOf c2Root records r).2 ++
          ((List.range (27 - r - 1)).flatMap fun j =>
            let p := semanticPayloadOf c2Root records (r + 1 + j)
            framed4 p.1 p.2) := by
        rw [hat, hdrop_r, hrem_pos, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        congr 1
        apply List.flatMap_congr
        intro j _
        have hj : r + j.succ = r + 1 + j := by omega
        simp [hj]
      set p := semanticPayloadOf c2Root records r
      have hp_len : p.2.length = sz := by
        have hfl := semantic_row_framed_len c2Root records hhigh r (by omega)
        simp only [framed4, le, List.length_append, List.length_cons, List.length_nil,
          List.length_map, List.length_range] at hfl
        dsimp only [p, sz]
        omega
      have hsh_map : sh.val.map sourceByte = [p.1] ++ le p.2.length 4 := by
        rw [hshval, hat5, Nat.add_sub_cancel_left, List.map_take, List.map_drop, hlog, hdrop_cons]
        change (([p.1] ++ le p.2.length 4 ++ p.2) ++ _).take 5 = [p.1] ++ le p.2.length 4
        have h5len : ([p.1] ++ le p.2.length 4).length = 5 := by simp [le]
        rw [List.append_assoc, List.take_left' h5len]
      have hsp_map : sp.val.map sourceByte = p.2 := by
        rw [hspval, hat5sz, hat5, show atPos.val + 5 + sz - (atPos.val + 5) = sz from by omega,
          List.map_take, List.map_drop, hlog, ← List.drop_drop, hdrop_cons]
        change ((([p.1] ++ le p.2.length 4 ++ p.2) ++ _).drop 5).take sz = p.2
        have h5len : ([p.1] ++ le p.2.length 4).length = 5 := by simp [le]
        rw [List.append_assoc, List.drop_left' h5len, List.take_left' hp_len]
      have hsh_len : sh.val.length = 5 := by
        have := congrArg List.length hsh_map; simp [le] at this; exact this
      have hsp_len : sp.val.length = sz := by
        have := congrArg List.length hsp_map; rw [List.length_map] at this; omega
      have hfit_split :
          (if 14 ≤ r then 5 + 16 * (sz / 32) else 5 + sz) +
          ((List.range rem).map (fun j =>
            if 14 ≤ r + 1 + j then 5 + 16 * (semanticRowSize (r + 1 + j) / 32)
            else 5 + semanticRowSize (r + 1 + j))).sum =
          ((List.range (rem + 1)).map (fun j =>
            if 14 ≤ r + j then 5 + 16 * (semanticRowSize (r + j) / 32)
            else 5 + semanticRowSize (r + j))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 2
        apply List.map_congr_left
        intro j _
        have hj : r + j.succ = r + 1 + j := by omega
        simp [hj]
      obtain ⟨out1, hout1, hout1val⟩ := vec_extend_from_slice_u8_spec out sh (by
        split_ifs at hfit_split <;> omega)
      have hrval : (U8.ofNatCore r (by change r < 2 ^ 8; omega)).val = r := U8.ofNatCore_val_eq _
      by_cases h14 : 14 ≤ r
      · have hcrow : compact.compact_row (U8.ofNatCore r (by change r < 2 ^ 8; omega)) = ok true := by
          unfold compact.compact_row
          have hge : 14#u8 ≤ U8.ofNatCore r (by change r < 2 ^ 8; omega) := by
            change (14#u8).val ≤ (U8.ofNatCore r _).val
            rw [hrval]
            exact h14
          simp [hge]
        have hsz_mod : sp.val.length % 32 = 0 := by
          rw [hsp_len]; unfold sz semanticRowSize; split_ifs <;> omega
        have hp2_eq : p.2 = recordPayload records r := by
          unfold p semanticPayloadOf
          have : r ≠ 2 := by omega
          have hle : 14 ≤ r ∧ r ≤ 26 := ⟨h14, by omega⟩
          simp [this, hle]
        have hsp_zero : ∀ i, i < sp.val.length / 32 →
            ∀ k, 16 ≤ k → k < 32 → sp.val[32 * i + k]! = 0#u8 := by
          intro i hi k hk16 hk32
          have hlt_sp : 32 * i + k < sp.val.length := by omega
          have hsb : sourceByte sp.val[32 * i + k]! = ⟨0, by omega⟩ := by
            have hget : (sp.val.map sourceByte)[32 * i + k]! = sourceByte sp.val[32 * i + k]! := by
              rw [getElem!_pos (sp.val.map sourceByte) _ (by rw [List.length_map]; exact hlt_sp),
                  getElem!_pos sp.val _ hlt_sp, List.getElem_map]
            rw [← hget, hsp_map, hp2_eq]
            exact (hhigh r h14 (by omega)).2 i (by omega) k hk16 hk32
          apply UScalar.eq_of_val_eq
          have hv := sourceByte_val sp.val[32 * i + k]!
          have h0 : (0#u8).val = 0 := rfl
          rw [hsb] at hv; exact hv.symm.trans h0.symm
        obtain ⟨out2, hout2, hout2_map, hout2_len⟩ := compact_values_spec platform sp out1
          hsz_mod hsp_zero (by rw [hout1val, List.length_append, hsh_len, hsp_len]; simp [h14] at hfit_split; omega)
        have hbody : compact.compact_semantic_loop.body logical
            { start := U8.ofNatCore r (by change r < 2 ^ 8; omega),
              «end» := compact.SEMANTIC_ROWS } out atPos =
            ok (.cont ({ start := U8.ofNatCore (r + 1) (by change r + 1 < 2 ^ 8; omega),
                         «end» := compact.SEMANTIC_ROWS },
              out2, Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU)) := by
          unfold compact.compact_semantic_loop.body
          rw [bind_pair_ok (hm := hnext)]
          dsimp only
          rw [hshape, bind_ok]
          simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice] at hsh hsp
          simp [lift, hsh, hout1, hcrow, hsp, hout2, core.result.Result.Insts.CoreOpsTry.branch]
        unfold compact.compact_semantic_loop
        rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
        obtain ⟨out', hout', hout'_map⟩ := compact_semantic_loop_spec platform c1Root c2Root records
          hhigh logical hlog rem (r + 1) out2
          (Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU)
          (by omega) (by rw [hat5sz, hat, hpref_next])
          (by rw [hout2_len, hout1val, List.length_append, hsh_len, hsp_len]; simp [h14] at hfit_split; omega)
        refine ⟨out', hout', ?_⟩
        rw [hout'_map, hout2_map, hout1val, List.map_append, hsh_map, hsp_map]
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero, h14, ↓reduceIte, List.cons_append, List.nil_append,
          List.append_assoc, p]
        congr 1; congr 1; congr 1; congr 1
        apply List.flatMap_congr
        intro j _
        have hj : r + j.succ = r + 1 + j := by omega
        simp [hj]
      · have hcrow : compact.compact_row (U8.ofNatCore r (by change r < 2 ^ 8; omega)) = ok false := by
          unfold compact.compact_row
          have hnge : ¬(14#u8 ≤ U8.ofNatCore r (by change r < 2 ^ 8; omega)) := by
            change ¬((14#u8).val ≤ (U8.ofNatCore r _).val)
            rw [hrval]
            exact h14
          simp [hnge]
        obtain ⟨out2, hout2, hout2val⟩ := vec_extend_from_slice_u8_spec out1 sp
          (by rw [hout1val, List.length_append, hsh_len, hsp_len]; simp [h14] at hfit_split; omega)
        have hbody : compact.compact_semantic_loop.body logical
            { start := U8.ofNatCore r (by change r < 2 ^ 8; omega),
              «end» := compact.SEMANTIC_ROWS } out atPos =
            ok (.cont ({ start := U8.ofNatCore (r + 1) (by change r + 1 < 2 ^ 8; omega),
                         «end» := compact.SEMANTIC_ROWS },
              out2, Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU)) := by
          unfold compact.compact_semantic_loop.body
          rw [bind_pair_ok (hm := hnext)]
          dsimp only
          rw [hshape, bind_ok]
          simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice] at hsh hsp
          simp [lift, hsh, hout1, hcrow, hsp, hout2]
        unfold compact.compact_semantic_loop
        rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
        obtain ⟨out', hout', hout'_map⟩ := compact_semantic_loop_spec platform c1Root c2Root records
          hhigh logical hlog rem (r + 1) out2
          (Usize.wrapping_add (Usize.wrapping_add atPos 5#usize) szU)
          (by omega) (by rw [hat5sz, hat, hpref_next])
          (by rw [hout2val, hout1val, List.length_append, List.length_append, hsh_len, hsp_len];
              simp [h14] at hfit_split; omega)
        refine ⟨out', hout', ?_⟩
        rw [hout'_map, hout2val, hout1val, List.map_append, List.map_append, hsh_map, hsp_map]
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero, h14, ↓reduceIte, framed4, List.cons_append, List.nil_append,
          List.append_assoc, p]
        congr 1; congr 1; congr 1; congr 1
        apply List.flatMap_congr
        intro j _
        have hj : r + j.succ = r + 1 + j := by omega
        simp [hj]

theorem compact_semantic_spec (platform : I1.PlatformWord64)
    (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records)
    (logical : Slice U8) (out : alloc.vec.Vec U8)
    (hlog : logical.val.map sourceByte = rebuildSemanticBytes c1Root c2Root records)
    (hfit : out.val.length + 7015 ≤ Usize.max) :
    ∃ out' : alloc.vec.Vec U8,
      compact.compact_semantic logical out = ok (core.result.Result.Ok (), out') ∧
      out'.val.map sourceByte =
        out.val.map sourceByte ++ compactSemanticBytes c1Root c2Root records ∧
      out'.val.length = out.val.length + 7015 := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := usize_max_eq64 platform
  have hloglen : logical.val.length = 13831 := by
    have := congrArg List.length hlog
    rw [List.length_map] at this
    unfold rebuildSemanticBytes at this
    rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes],
      semantic_rows_total_len c2Root records hhigh] at this
    exact this
  have hsem_const : compact.LOGICAL_SEMANTIC = ok 13831#usize := by
    unfold compact.LOGICAL_SEMANTIC verifier.SEMANTIC_BYTES
    have h29 : (29#usize).val = 29 := rfl
    have h32 : (32#usize).val = 32 := rfl
    have h928 : (928#usize).val = 928 := rfl
    have h12903 : (12903#usize).val = 12903 := rfl
    have h13831 : (13831#usize).val = 13831 := rfl
    have hmul : 29#usize * 32#usize = ok 928#usize := by
      obtain ⟨x, hx, hxv⟩ := usize_mul_ok_pub platform 29#usize 32#usize (by rw [h29, h32]; omega)
      rw [hx]; congr 1; apply UScalar.eq_of_val_eq; rw [hxv, h29, h32, h928]
    rw [hmul, bind_ok]
    obtain ⟨x, hx, hxv⟩ := usize_add_ok_pub platform 12903#usize 928#usize (by rw [h12903, h928]; omega)
    rw [hx]; congr 1; apply UScalar.eq_of_val_eq; rw [hxv, h12903, h928, h13831]
  have hlen_eq : Slice.len logical = 13831#usize := by
    apply UScalar.eq_of_val_eq
    have h3 : (13831#usize).val = 13831 := rfl
    simp [Slice.len, hloglen, h3]
  have h32v : (32#usize).val = 32 := rfl
  obtain ⟨s, hs, hsval⟩ := slice_index_range_to_u8 logical 32#usize (by omega)
  have hs_map : s.val.map sourceByte = bytes c1Root := by
    rw [hsval, h32v, List.map_take, hlog]
    unfold rebuildSemanticBytes
    exact List.take_left' (by simp [bytes])
  have hs_len : s.val.length = 32 := by
    have := congrArg List.length hs_map; simp [bytes] at this; exact this
  obtain ⟨out1, hout1, hout1val⟩ := vec_extend_from_slice_u8_spec out s (by omega)
  have hsum_rows : ((List.range 27).map (fun j =>
      if 14 ≤ 0 + j then 5 + 16 * (semanticRowSize (0 + j) / 32)
      else 5 + semanticRowSize (0 + j))).sum = 6983 := by decide
  obtain ⟨out', hout', hout'_map⟩ := compact_semantic_loop_spec platform c1Root c2Root records
    hhigh logical hlog 27 0 out1 32#usize (by omega)
    (by simp [prefix_row_offset, h32v])
    (by rw [hout1val, List.length_append, hs_len, hsum_rows]; omega)
  have hsem_ok : compact.compact_semantic logical out = ok (core.result.Result.Ok (), out') := by
    unfold compact.compact_semantic
    simp only [hsem_const, bind_ok, hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hs, hout1]
    exact hout'
  have hout'_bytes : out'.val.map sourceByte =
      out.val.map sourceByte ++ compactSemanticBytes c1Root c2Root records := by
    rw [hout'_map, hout1val, List.map_append, hs_map, List.append_assoc]
    unfold compactSemanticBytes
    simp only [Nat.zero_add, List.append_assoc]
  have hout'_len : out'.val.length = out.val.length + 7015 := by
    have := congrArg List.length hout'_bytes
    rw [List.length_map, List.length_append, List.length_map,
      compactSemanticBytes_length c1Root c2Root records hhigh] at this
    exact this
  exact ⟨out', hsem_ok, hout'_bytes, hout'_len⟩

#print axioms compact_semantic_spec

end PTOP.R2L.S8
end
