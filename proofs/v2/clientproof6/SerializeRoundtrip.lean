import WorkerEquivalence
noncomputable section
namespace V2.ClientProof.Split
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (Seed Output inc number more ended returned)
open V2.ClientProof.Matrix (Range pick fromSpec)
open V2.ClientProof.Decoding (count)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 140

def u32Bytes (w : U32) : List U8 := (core.num.U32.to_le_bytes w).val

theorem u32Bytes_length (w : U32) : (u32Bytes w).length = 4 := by
  simp only [u32Bytes, Array.property, UScalar.ofNatCore_val_eq]

theorem u32_from_to_le (w : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes w) = w := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast]
  have hm : List.map U8.bv (core.num.U32.to_le_bytes w).val = w.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    exact List.map_id' _
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

def m31x4Bytes (x : M31x4) : List U8 := x.val.flatMap u32Bytes

theorem m31x4Bytes_length (x : M31x4) : (m31x4Bytes x).length = 16 := by
  have hx : x.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  have h : ∀ (l : List U32), l.length = 4 → (l.flatMap u32Bytes).length = 16 := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all [u32Bytes_length]
  exact h x.val hx

theorem extend_u8_val (buf : Output) (s : Slice U8)
    (hle : buf.val.length + s.val.length ≤ Usize.max) :
    ∃ b, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s = .ok b ∧
      b.val = buf.val ++ s.val := by
  have hcl : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    clear hle
    induction s.val with
    | nil => rfl
    | cons y ys ih =>
      unfold List.mapM_with_length
      rw [ih, bind_tc_ok]
      dsimp only
      rw [show liftFun1 core.clone.impls.CloneU8.clone y = Result.ok y from rfl, bind_tc_ok]
      rfl
  refine ⟨alloc.vec.Vec.from (buf.val ++ s.val) (by rw [List.length_append]; exact hle), ?_, ?_⟩
  · unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left hle, hcl, bind_tc_ok]
  · simp only [alloc.vec.Vec.from_val]

theorem writeList_val (xs : List U32) (buf : Output)
    (room : buf.val.length + xs.length * 4 ≤ 131072) :
    ∃ b, write_m31x4_le_loop xs buf = .ok b ∧
      b.val = buf.val ++ xs.flatMap u32Bytes := by
  have big : 131072 ≤ Usize.max := by scalar_tac
  induction xs generalizing buf with
  | nil =>
    unfold write_m31x4_le_loop
    rw [loop.eq_1]
    simp only [write_m31x4_le_loop.body,
      AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      uncurry, bind_ok]
    exact ⟨buf, rfl, by simp⟩
  | cons w ws ih =>
    rw [List.length_cons] at room
    obtain ⟨v, hv, ev⟩ := extend_u8_val buf (core.num.U32.to_le_bytes w).to_slice (by
      simp only [Array.to_slice, Slice.from_val, Array.property, UScalar.ofNatCore_val_eq]; omega)
    have lv : v.val.length = buf.val.length + 4 := by
      rw [ev, List.length_append]
      simp only [Array.to_slice, Slice.from_val, Array.property, UScalar.ofNatCore_val_eq]
    obtain ⟨b, hb, eb⟩ := ih v (by omega)
    unfold write_m31x4_le_loop at hb ⊢
    rw [loop.eq_1]
    simp only [write_m31x4_le_loop.body,
      AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      uncurry, bind_ok, lift, hv]
    simp only [write_m31x4_le_loop.body,
      AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      lift, bind_ok] at hb
    refine ⟨b, hb, ?_⟩
    rw [eb, ev, List.flatMap_cons, List.append_assoc]
    simp only [Array.to_slice, Slice.from_val, u32Bytes]

theorem write_m31x4_le_eq (x : M31x4) (buf : Output) (room : buf.val.length + 16 ≤ 131072) :
    ∃ b, write_m31x4_le x buf = .ok b ∧ b.val = buf.val ++ m31x4Bytes x := by
  have hx : x.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  obtain ⟨b, hb, eb⟩ := writeList_val x.val buf (by rw [hx]; exact room)
  refine ⟨b, ?_, eb⟩
  unfold write_m31x4_le M31x4.to_array
    AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  simp only [AspisV2Client.core.array.iter.IntoIter, bind_ok]
  exact hb

theorem read_m31x4_le_eq (s : Slice U8) (x : M31x4) (hs : s.val = m31x4Bytes x) :
    read_m31x4_le s = .ok x := by
  have hx : x.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  have hbytes (w : U32) :
      ∃ b0 b1 b2 b3, u32Bytes w = [b0, b1, b2, b3] ∧
        core.num.U32.to_le_bytes w = Array.make 4#usize [b0, b1, b2, b3] := by
    have hlen := u32Bytes_length w
    rcases h : (core.num.U32.to_le_bytes w).val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    all_goals simp only [u32Bytes, h, List.length_nil, List.length_cons] at hlen
    all_goals try omega
    exact ⟨b0, b1, b2, b3, h, (Array.eq_iff _ _).mpr h⟩
  have h4 : ∀ (l : List U32), l.length = 4 → x.val = l → read_m31x4_le s = .ok x := by
    intro l hl hxl
    rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hl
    all_goals try omega
    obtain ⟨a0, a1, a2, a3, ha, hae⟩ := hbytes w0
    obtain ⟨b0, b1, b2, b3, hb, hbe⟩ := hbytes w1
    obtain ⟨c0, c1, c2, c3, hc, hce⟩ := hbytes w2
    obtain ⟨d0, d1, d2, d3, hd, hde⟩ := hbytes w3
    have hflat : s.val = [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3] := by
      rw [hs, m31x4Bytes, hxl]; simp [ha, hb, hc, hd]
    have atB (i : Usize) (hi : i.val < 16) :
        Slice.index_usize s i = .ok (s.val[i.val]'(by rw [hflat]; exact hi)) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem (show i.val < s.val.length by rw [hflat]; exact hi)]
    unfold read_m31x4_le
    iterate 16
      rw [atB _ (by decide)]
    simp only [hflat, UScalar.ofNatCore_val_eq, List.getElem_cons_zero, List.getElem_cons_succ,
      lift, bind_ok, ← hae, ← hbe, ← hce, ← hde, u32_from_to_le, M31x4.from_array]
    exact congrArg Result.ok ((Array.eq_iff _ _).mpr (by rw [hxl]; rfl))
  exact h4 x.val hx rfl

theorem slice_index_range_eq {α : Type} (s : Slice α) (p q : Usize)
    (hpq : p.val ≤ q.val) (hq : q.val ≤ s.val.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      s ⟨p, q⟩ = .ok r ∧ r.val = (s.val.drop p.val).take (q.val - p.val) := by
  obtain ⟨r, hr, he, _⟩ := fromSpec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨p, q⟩ s hpq hq)
  exact ⟨r, hr, by rw [he]; simp [List.slice]⟩

def arrBytes (arr : Array M31x4 256#usize) : List U8 := arr.val.flatMap m31x4Bytes

theorem flatMap_m31x4_len (xs : List M31x4) : (xs.flatMap m31x4Bytes).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, m31x4Bytes_length, ih]; omega

theorem arrBytes_length (arr : Array M31x4 256#usize) : (arrBytes arr).length = 4096 := by
  have harr : arr.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  rw [arrBytes, flatMap_m31x4_len, harr]

theorem arrBytes_take (arr : Array M31x4 256#usize) (j : Nat) (hj : j < 256) :
    ((arrBytes arr).drop (16 * j)).take 16 =
      m31x4Bytes (arr.val[j]'(by rw [arr.property]; exact hj)) := by
  have hflat : ∀ (xs : List M31x4) (k : Nat) (hk : k < xs.length),
      ((xs.flatMap m31x4Bytes).drop (16 * k)).take 16 = m31x4Bytes (xs[k]'hk) := by
    intro xs; induction xs with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero =>
        simp [List.flatMap_cons, List.take_left' (m31x4Bytes_length x)]
      | succ k =>
        have e : 16 * (k + 1) = (m31x4Bytes x).length + 16 * k := by rw [m31x4Bytes_length]; omega
        rw [List.flatMap_cons, e, ← List.drop_drop, List.drop_left]
        exact ih k (by simp only [List.length_cons] at hk; omega)
  exact hflat arr.val j (by rw [arr.property]; exact hj)

theorem flatMap_arr_len (xs : List (Array M31x4 256#usize)) :
    (xs.flatMap arrBytes).length = 4096 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, arrBytes_length, ih]; omega

theorem flatMap_arr_take (xs : List (Array M31x4 256#usize)) (k : Nat) (hk : k < xs.length) :
    ((xs.flatMap arrBytes).drop (4096 * k)).take 4096 = arrBytes (xs[k]'hk) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [List.flatMap_cons, List.take_left' (arrBytes_length x)]
    | succ k =>
      have e : 4096 * (k + 1) = (arrBytes x).length + 4096 * k := by rw [arrBytes_length]; omega
      rw [List.flatMap_cons, e, ← List.drop_drop, List.drop_left]
      exact ih k (by simp only [List.length_cons] at hk; omega)

theorem list_take_succ_append {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

theorem serialize_arr_c1 (arr : Array M31x4 256#usize) (buf : Output)
    (room : buf.val.length + 4096 ≤ 131072) :
    ∃ b, serialize_c1_packed_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ buf arr = .ok b ∧
      b.val = buf.val ++ arrBytes arr := by
  have harr : arr.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let inv (k : Nat) (b : Output) : Prop :=
    b.val = buf.val ++ (arr.val.take k).flatMap m31x4Bytes
  obtain ⟨b, hb, hinv⟩ := count 256#usize inv id
    (fun (r, o) => serialize_c1_packed_loop0_loop0_loop0.body arr r o) buf
    (by simp [inv])
    (fun j hj o ho => by
      change j.val < 256 at hj
      have lt : j.val < arr.val.length := by omega
      have hidx : Array.index_usize arr j = .ok (arr.val[j.val]'lt) := by
        simp [Array.index_usize, List.getElem?_eq_getElem lt]
      have hro : o.val.length + 16 ≤ 131072 := by
        rw [ho, List.length_append, flatMap_m31x4_len, List.length_take, harr, Nat.min_eq_left (by omega)]
        omega
      obtain ⟨o1, ho1, eo1⟩ := write_m31x4_le_eq (arr.val[j.val]'lt) o hro
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_c1_packed_loop0_loop0_loop0.body, more j 256#usize hj,
          uncurry, bind_ok, hidx, ho1]
      · simp only [inv]
        rw [eo1, ho, list_take_succ_append arr.val j.val lt, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc])
    (fun o => by simp only [serialize_c1_packed_loop0_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
  refine ⟨b, hb, ?_⟩
  rw [hinv, List.take_of_length_le (by change arr.val.length ≤ 256; omega)]; rfl

theorem serialize_arr_c2 (arr : Array M31x4 256#usize) (buf : Output)
    (room : buf.val.length + 4096 ≤ 131072) :
    ∃ b, serialize_c2_packed_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ buf arr = .ok b ∧
      b.val = buf.val ++ arrBytes arr := by
  have harr : arr.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let inv (k : Nat) (b : Output) : Prop :=
    b.val = buf.val ++ (arr.val.take k).flatMap m31x4Bytes
  obtain ⟨b, hb, hinv⟩ := count 256#usize inv id
    (fun (r, o) => serialize_c2_packed_loop0_loop0_loop0.body arr r o) buf
    (by simp [inv])
    (fun j hj o ho => by
      change j.val < 256 at hj
      have lt : j.val < arr.val.length := by omega
      have hidx : Array.index_usize arr j = .ok (arr.val[j.val]'lt) := by
        simp [Array.index_usize, List.getElem?_eq_getElem lt]
      have hro : o.val.length + 16 ≤ 131072 := by
        rw [ho, List.length_append, flatMap_m31x4_len, List.length_take, harr, Nat.min_eq_left (by omega)]
        omega
      obtain ⟨o1, ho1, eo1⟩ := write_m31x4_le_eq (arr.val[j.val]'lt) o hro
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_c2_packed_loop0_loop0_loop0.body, more j 256#usize hj,
          uncurry, bind_ok, hidx, ho1]
      · simp only [inv]
        rw [eo1, ho, list_take_succ_append arr.val j.val lt, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc])
    (fun o => by simp only [serialize_c2_packed_loop0_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
  refine ⟨b, hb, ?_⟩
  rw [hinv, List.take_of_length_le (by change arr.val.length ≤ 256; omega)]; rfl

theorem serialize_arr_q1 (q1 : Array (Array M31x4 256#usize) 3#usize) (g : Usize) (hg : g.val < 3)
    (buf : Output) (room : buf.val.length + 4096 ≤ 131072) :
    ∃ b, serialize_q1_packed_loop0_loop0 ⟨0#usize, 256#usize⟩ q1 buf g = .ok b ∧
      b.val = buf.val ++ arrBytes (q1.val[g.val]'(by rw [q1.property]; exact hg)) := by
  have ltg : g.val < q1.val.length := by rw [q1.property]; exact hg
  have hgetg : Array.index_usize q1 g = .ok (q1.val[g.val]'ltg) := by
    simp [Array.index_usize, List.getElem?_eq_getElem ltg]
  have harr : (q1.val[g.val]'ltg).val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let inv (k : Nat) (b : Output) : Prop :=
    b.val = buf.val ++ ((q1.val[g.val]'ltg).val.take k).flatMap m31x4Bytes
  obtain ⟨b, hb, hinv⟩ := count 256#usize inv id
    (fun (r, o) => serialize_q1_packed_loop0_loop0.body q1 g r o) buf
    (by simp [inv])
    (fun j hj o ho => by
      change j.val < 256 at hj
      have lt : j.val < (q1.val[g.val]'ltg).val.length := by omega
      have hidx : Array.index_usize (q1.val[g.val]'ltg) j = .ok ((q1.val[g.val]'ltg).val[j.val]'lt) := by
        simp [Array.index_usize, List.getElem?_eq_getElem lt]
      have hro : o.val.length + 16 ≤ 131072 := by
        rw [ho, List.length_append, flatMap_m31x4_len, List.length_take, harr, Nat.min_eq_left (by omega)]
        omega
      obtain ⟨o1, ho1, eo1⟩ := write_m31x4_le_eq ((q1.val[g.val]'ltg).val[j.val]'lt) o hro
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_q1_packed_loop0_loop0.body, more j 256#usize hj,
          uncurry, bind_ok, hgetg, hidx, ho1]
      · simp only [inv]
        rw [eo1, ho, list_take_succ_append (q1.val[g.val]'ltg).val j.val lt, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc])
    (fun o => by simp only [serialize_q1_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
  refine ⟨b, hb, ?_⟩
  rw [hinv, List.take_of_length_le (by change (q1.val[g.val]'ltg).val.length ≤ 256; omega)]; rfl

theorem array_index_mut_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = .ok (x, back) ∧
      x = a.val[i.val]'(by rw [a.property]; exact hi) ∧
      ∀ y, (back y).val = a.val.set i.val y := by
  have lt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.val[i.val]'lt, a.set i, ?_, rfl, fun y => by simp [Array.set_val_eq]⟩
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem lt]

theorem usize_size_gt : 262144 < UScalar.size UScalarTy.Usize := by
  simp only [UScalar.size, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem array_update_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) (x : α) :
    ∃ b, Array.update a i x = .ok b ∧ b.val = a.val.set i.val x := by
  have lt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.set i x, ?_, by simp [Array.set_val_eq]⟩
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'lt) := List.getElem?_eq_getElem lt
  rw [hget]
  exact congrArg Result.ok ((Array.eq_iff _ _).mpr (by rw [Array.from_val, Array.set_val_eq]))

theorem q1Roundtrip (q1_packed : Array (Array M31x4 256#usize) 3#usize) :
    ∃ out, serialize_q1_packed_loop0 ⟨0#usize, 3#usize⟩ q1_packed (alloc.vec.Vec.with_capacity U8 12288#usize) = .ok out ∧
      deserialize_q1_packed out.deref = .ok (.Ok q1_packed) := by
  have hq3 : q1_packed.val.length = 3 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let invS (g : Nat) (o : Output) : Prop :=
    o.val = (q1_packed.val.take g).flatMap arrBytes
  obtain ⟨out, hout, eout⟩ := count 3#usize invS id
    (fun (r, o) => serialize_q1_packed_loop0.body q1_packed r o)
    (alloc.vec.Vec.with_capacity U8 12288#usize)
    (by simp [invS, alloc.vec.Vec.with_capacity])
    (fun g hg o ho => by
      change g.val < 3 at hg
      have lt : g.val < q1_packed.val.length := by omega
      have hro : o.val.length + 4096 ≤ 131072 := by
        rw [ho, flatMap_arr_len, List.length_take, hq3, Nat.min_eq_left (by omega)]; omega
      obtain ⟨o1, ho1, eo1⟩ := serialize_arr_q1 q1_packed g hg o hro
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_q1_packed_loop0.body, more g 3#usize hg, uncurry, bind_ok, ho1]
      · simp only [invS]
        rw [eo1, ho, list_take_succ_append q1_packed.val g.val lt, List.flatMap_append,
          List.flatMap_singleton])
    (fun o => by simp only [serialize_q1_packed_loop0.body, ended, uncurry, bind_ok]; rfl)
  have houtVal : out.val = q1_packed.val.flatMap arrBytes := by
    rw [eout, List.take_of_length_le (by change q1_packed.val.length ≤ 3; omega)]
  have houtLen : out.val.length = 12288 := by
    rw [houtVal, flatMap_arr_len, hq3]
  have hbyteAt (g j : Nat) (hg : g < 3) (hj : j < 256) :
      (out.val.drop (4096 * g + 16 * j)).take 16 =
      m31x4Bytes ((q1_packed.val[g]'(by omega)).val[j]'(by rw [Array.property]; exact hj)) := by
    rw [houtVal, ← List.drop_drop, ← arrBytes_take _ j hj,
      ← flatMap_arr_take q1_packed.val g (by omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨out, hout, ?_⟩
  unfold deserialize_q1_packed
  have hqbytes : Q1_PACKED_BYTES_24 = .ok 12288#usize := by
    unfold Q1_PACKED_BYTES_24
    have h1 : (3#usize * 256#usize : Result Usize) = .ok 768#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3#usize) (y := 256#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h2 : (768#usize * 16#usize : Result Usize) = .ok 12288#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 768#usize) (y := 16#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    simp only [h1, h2, bind_ok]
  have hlenEq : (Slice.len out.deref != 12288#usize) = false := by
    have : Slice.len out.deref = 12288#usize := UScalar.eq_of_val_eq (by
      simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, houtLen]; rfl)
    rw [this]; decide
  simp only [hqbytes, bind_ok, hlenEq, Bool.false_eq_true, ite_false, M31x4.zero]
  let invD (g : Nat) (st : Usize × Array (Array M31x4 256#usize) 3#usize) : Prop :=
    st.1.val = 4096 * g ∧
    ∀ g' < g, st.2.val[g']? = q1_packed.val[g']?
  have hinit : invD 0 (0#usize, Array.repeat 3#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32))) :=
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨⟨posF, res⟩, hres, _, hagree⟩ := count 3#usize invD Prod.snd
    (fun (r, p, pk) => deserialize_q1_packed_loop0.body out.deref r p pk)
    (0#usize, Array.repeat 3#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32)))
    hinit
    (fun g hg ⟨pos, pk⟩ ⟨hpos, hpre⟩ => by
      change g.val < 3 at hg
      change pos.val = 4096 * g.val at hpos
      let target := q1_packed.val[g.val]'(by omega)
      have htg : target.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      let invIn (j : Nat) (st : Usize × Array (Array M31x4 256#usize) 3#usize) : Prop :=
        st.1.val = 4096 * g.val + 16 * j ∧
        (∀ g' < g.val, st.2.val[g']? = q1_packed.val[g']?) ∧
        ∀ j' < j, (st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[j']? = target.val[j']?
      obtain ⟨⟨p1, pk1⟩, hin, hp1, hpre1, hrow⟩ := count 256#usize invIn id
        (fun (r, p, pk') => deserialize_q1_packed_loop0_loop0.body out.deref g r p pk')
        (pos, pk)
        ⟨by omega, hpre, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun j hj ⟨p', pk'⟩ ⟨hp', hpg', hrow'⟩ => by
          change j.val < 256 at hj
          change p'.val = 4096 * g.val + 16 * j.val at hp'
          have big : 12288 < UScalar.size UScalarTy.Usize := Nat.lt_trans (by decide) usize_size_gt
          have hadd : (Usize.wrapping_add p' 16#usize).val = p'.val + 16 := by
            rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨sl, hsl, esl⟩ := slice_index_range_eq out.deref p' (Usize.wrapping_add p' 16#usize)
            (by omega) (by simp only [alloc.vec.Vec.deref, Slice.from_val, houtLen]; omega)
          have hread : read_m31x4_le sl = .ok (target.val[j.val]'(by omega)) := by
            apply read_m31x4_le_eq
            rw [esl, hadd, show p'.val + 16 - p'.val = 16 by omega, hp']
            simp only [alloc.vec.Vec.deref, Slice.from_val]
            exact hbyteAt g.val j.val hg hj
          obtain ⟨a, back, hmut, ha, hback⟩ := array_index_mut_eq pk' g hg
          obtain ⟨a1, hupd, ea1⟩ := array_update_eq a j hj (target.val[j.val]'(by omega))
          refine ⟨(Usize.wrapping_add p' 16#usize, back a1), ?_, ?_, ?_, ?_⟩
          · simp only [deserialize_q1_packed_loop0_loop0.body, more j 256#usize hj,
              uncurry, lift, bind_ok, hsl, hread, hmut, hupd]
          · dsimp only; omega
          · intro g' hg'
            dsimp only
            rw [hback, List.getElem?_set_ne (by omega)]
            exact hpg' g' hg'
          · intro j' hj'
            dsimp only
            have hset : (back a1).val[g.val]'(by rw [(back a1).property]; exact hg) = a1 := by
              simp only [hback, List.getElem_set_self]
            rw [hset, ea1]
            by_cases e : j' = j.val
            · subst e
              rw [List.getElem?_set_self (by rw [a.property]; exact hj),
                List.getElem?_eq_getElem (by omega)]
            · rw [List.getElem?_set_ne (Ne.symm e), ha]
              exact hrow' j' (by omega))
        (fun st => by simp only [deserialize_q1_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
      refine ⟨(p1, pk1), ?_, ?_, ?_⟩
      · simp only [deserialize_q1_packed_loop0.body, more g 3#usize hg, uncurry, bind_ok]
        unfold deserialize_q1_packed_loop0_loop0
        rw [hin, bind_ok]
        rfl
      · dsimp only; change p1.val = 4096 * g.val + 16 * 256 at hp1; omega
      · intro g' hg'
        dsimp only
        by_cases e : g' = g.val
        · subst e
          rw [List.getElem?_eq_getElem (by rw [pk1.property]; exact hg),
            List.getElem?_eq_getElem (by omega)]
          congr 1
          apply (Array.eq_iff _ _).mpr
          apply List.ext_getElem?
          intro k
          by_cases hk : k < 256
          · exact hrow k hk
          · have hl1 : (pk1.val[g.val]'(by rw [pk1.property]; exact hg)).val.length = 256 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            have hl2 : (q1_packed.val[g.val]'(by omega)).val.length = 256 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            rw [List.getElem?_eq_none (by omega)]
            rw [List.getElem?_eq_none (by omega)]
        · exact hpre1 g' (by omega))
    (fun st => by simp only [deserialize_q1_packed_loop0.body, ended, uncurry, bind_ok])
  unfold deserialize_q1_packed_loop0
  rw [hres, bind_ok]
  congr 2
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro g
  dsimp only
  have hres3 : res.val.length = 3 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  by_cases hg : g < 3
  · exact hagree g hg
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem topLeavesRoundtrip (leaves : alloc.vec.Vec (Array U8 32#usize))
    (hlen : leaves.val.length = 8192)
    (bytes : Output) (hbytes : bytes.val = leaves.val.flatMap (fun a => a.val))
    (init : alloc.vec.Vec (Array U8 32#usize)) (hinit : init.val.length = 8192) :
    deserialize_top_leaves_loop ⟨0#usize, 8192#usize⟩ bytes.deref init = .ok leaves := by
  have hfLen : ∀ (xs : List (Array U8 32#usize)), (xs.flatMap (fun a => a.val)).length = 32 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx : x.val.length = 32 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      simp [List.flatMap_cons, hx, ih]; omega
  have hblen : bytes.val.length = 262144 := by rw [hbytes, hfLen, hlen]
  have hslice (i : Nat) (hi : i < 8192) :
      (bytes.val.drop (32 * i)).take 32 = (leaves.val[i]'(by omega)).val := by
    have hf : ∀ (xs : List (Array U8 32#usize)) (k : Nat) (hk : k < xs.length),
        ((xs.flatMap (fun a => a.val)).drop (32 * k)).take 32 = (xs[k]'hk).val := by
      intro xs; induction xs with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        have hx : x.val.length = 32 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
        cases k with
        | zero => simp [List.flatMap_cons, List.take_left' hx]
        | succ k =>
          have e : 32 * (k + 1) = x.val.length + 32 * k := by omega
          rw [List.flatMap_cons, e, ← List.drop_drop, List.drop_left]
          exact ih k (by simp only [List.length_cons] at hk; omega)
    rw [hbytes]
    exact hf leaves.val i (by omega)
  let inv (k : Nat) (v : alloc.vec.Vec (Array U8 32#usize)) : Prop :=
    v.val.length = 8192 ∧ ∀ j < k, v.val[j]? = leaves.val[j]?
  obtain ⟨res, hres, hlenRes, hagree⟩ := count 8192#usize inv id
    (fun (r, v) => deserialize_top_leaves_loop.body bytes.deref r v) init
    ⟨hinit, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun i hi v ⟨hvlen, hvpre⟩ => by
      change i.val < 8192 at hi
      have lt : i.val < v.val.length := by omega
      have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize)) v i =
          .ok (v.val[i.val]'lt, fun a => { slice := v.slice.set i a }) := by
        unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice
        simp only [Slice.index_mut_usize, Slice.index_usize]
        have hget : v.slice[i]? = some (v.val[i.val]'lt) := by
          change v.slice.val[i.val]? = some (v.val[i.val]'lt)
          exact List.getElem?_eq_getElem (show i.val < v.slice.val.length from lt)
        rw [hget]
        simp only [bind_tc_ok]
        rfl
      have big : 262144 < UScalar.size UScalarTy.Usize := usize_size_gt
      have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
      have ha : (Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 32#usize).val = 32 * i.val + 32 := by
        rw [Usize.wrapping_add_val_eq, hm, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨sl, hsl, esl⟩ := slice_index_range_eq bytes.deref
        (Usize.wrapping_mul 32#usize i)
        (Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 32#usize)
        (by omega) (by simp only [alloc.vec.Vec.deref, Slice.from_val, hblen]; omega)
      have esl' : sl.val = (leaves.val[i.val]'(by omega)).val := by
        rw [esl, hm, ha, show 32 * i.val + 32 - 32 * i.val = 32 by omega]
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        exact hslice i.val hi
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 (v.val[i.val]'lt).to_slice sl = .ok sl := by
        unfold core.slice.Slice.copy_from_slice
        have hlenEq : (v.val[i.val]'lt).to_slice.len = sl.len := by
          apply UScalar.eq_of_val_eq
          have h1 : (v.val[i.val]'lt).to_slice.len.val = 32 := by
            simp only [Slice.len, UScalar.ofNatCore_val_eq, Array.to_slice, Slice.from_val,
              Array.property]; rfl
          have h2 : sl.len.val = 32 := by
            simp only [Slice.len, UScalar.ofNatCore_val_eq, esl', Array.property]; rfl
          exact h1.trans h2.symm
        simp [hlenEq]
      let newA : Array U8 32#usize := (v.val[i.val]'lt).from_slice sl
      have hnewA : newA = leaves.val[i.val]'(by omega) := by
        apply (Array.eq_iff _ _).mpr
        have h2 : (leaves.val[i.val]'(by omega)).val.length = 32 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
        have h3 : sl.val.length = (32#usize).val := by rw [esl', h2]; rfl
        simp only [newA, Array.from_slice, h3, dite_eq_left, Array.from_val]
        exact esl'
      refine ⟨{ slice := v.slice.set i newA }, ?_, ?_, ?_⟩
      · simp only [deserialize_top_leaves_loop.body, more i 8192#usize hi, uncurry,
          lift, bind_ok, hmut, Array.to_slice_mut, hsl, hcopy]
        rfl
      · change (v.slice.set i newA).val.length = 8192
        rw [Slice.set_val_eq, List.length_set]; exact hvlen
      · intro j hj
        change (v.slice.set i newA).val[j]? = leaves.val[j]?
        rw [Slice.set_val_eq]
        by_cases e : j = i.val
        · subst e
          rw [List.getElem?_set_self (show i.val < v.slice.val.length from lt), hnewA,
            List.getElem?_eq_getElem (by omega)]
        · rw [List.getElem?_set_ne (Ne.symm e)]
          exact hvpre j (by omega))
    (fun v => by simp only [deserialize_top_leaves_loop.body, ended, uncurry, bind_ok]; rfl)
  unfold deserialize_top_leaves_loop
  rw [hres]
  congr 1
  apply (alloc.vec.Vec.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro j
  change res.val[j]? = leaves.val[j]?
  change res.val.length = 8192 at hlenRes
  by_cases hj : j < 8192
  · exact hagree j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem from_fn_val_eq {T F : Type} (N : Usize) (inst : core.ops.function.FnMut F Usize T)
    (f : F) (elem : Nat → T)
    (h : ∀ i : Usize, i.val < N.val → inst.call_mut f i = .ok (elem i.val, f)) :
    ∃ a, core.array.from_fn N inst f = .ok a ∧
      ∀ i < N.val, a.val[i]? = some (elem i) := by
  obtain ⟨a, ha, hspec⟩ := fromSpec (core.array.from_fn.spec N inst f
    (fun _ u => u = f) (fun i y => y = elem i) rfl (by
      rintro i _ hi rfl
      rw [h i hi]
      exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩))
  refine ⟨a, ha, fun i hi => ?_⟩
  have lt : i < a.val.length := by rw [a.property]; exact hi
  rw [List.getElem?_eq_getElem lt]
  congr 1
  exact hspec i lt

def groupBytes (g : Array (Array M31x4 256#usize) 4#usize) : List U8 := g.val.flatMap arrBytes

theorem groupBytes_length (g : Array (Array M31x4 256#usize) 4#usize) : (groupBytes g).length = 16384 := by
  have hg4 : g.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  rw [groupBytes, flatMap_arr_len, hg4]

theorem flatMap_gb_len (xs : List (Array (Array M31x4 256#usize) 4#usize)) :
    (xs.flatMap groupBytes).length = 16384 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, groupBytes_length, ih]; omega

theorem flatMap_gb_take (xs : List (Array (Array M31x4 256#usize) 4#usize)) (k : Nat) (hk : k < xs.length) :
    ((xs.flatMap groupBytes).drop (16384 * k)).take 16384 = groupBytes (xs[k]'hk) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [List.flatMap_cons, List.take_left' (groupBytes_length x)]
    | succ k =>
      have e : 16384 * (k + 1) = (groupBytes x).length + 16384 * k := by rw [groupBytes_length]; omega
      rw [List.flatMap_cons, e, ← List.drop_drop, List.drop_left]
      exact ih k (by simp only [List.length_cons] at hk; omega)

theorem c1Roundtrip {H : Type} (hInst : aspis_core.digest.Digest32 H)
    (b : Decoding.Base) (d : Decoding.Q) :
    ∃ out packed,
      serialize_c1_packed b d = .ok out ∧
      deserialize_c1_packed out.deref = .ok (.Ok packed) ∧
      core.array.from_fn 8#usize
        (commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 hInst)
        (b, d) = .ok packed := by
  have hinner (g : Usize) (hg : g.val < 8) :
      ∃ arr4 : Array (Array M31x4 256#usize) 4#usize,
        core.array.from_fn 4#usize
          (commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (b, d, g) = .ok arr4 ∧
        ∀ s : Usize, (hs : s.val < 4) →
          pack_c1_channel_coeffs b d g s = .ok (arr4.val[s.val]'(by rw [arr4.property]; exact hs)) := by
    let f (s : Nat) : Array M31x4 256#usize :=
      if hs : s < 4 then (Decoding.first b d g (UScalar.ofNatCore s (by scalar_tac)) hs).choose
      else Array.repeat 256#usize (Array.repeat 4#usize 0#u32)
    have hf (s : Usize) (hs : s.val < 4) : pack_c1_channel_coeffs b d g s = .ok (f s.val) := by
      simp only [f, hs, dite_eq_left]
      have es : UScalar.ofNatCore s.val (by scalar_tac) = s := UScalar.eq_of_val_eq rfl
      exact (congrArg (pack_c1_channel_coeffs b d g) es).symm.trans
        (Decoding.first b d g (UScalar.ofNatCore s.val (by scalar_tac)) hs).choose_spec
    obtain ⟨arr4, harr4, hspec4⟩ := from_fn_val_eq 4#usize
      (commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
      (b, d, g) f (fun s hs => by
        change s.val < 4 at hs
        change Std.bind (pack_c1_channel_coeffs b d g s) _ = _
        rw [hf s hs, bind_ok])
    refine ⟨arr4, harr4, fun s hs => ?_⟩
    have hget := hspec4 s.val hs
    rw [List.getElem?_eq_getElem (by rw [arr4.property]; exact hs)] at hget
    rw [Option.some.inj hget]
    exact hf s hs
  let fOut (g : Nat) : Array (Array M31x4 256#usize) 4#usize :=
    if hg : g < 8 then (hinner (UScalar.ofNatCore g (by scalar_tac)) hg).choose
    else Array.repeat 4#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32))
  obtain ⟨packed, hpacked, hspec8⟩ := from_fn_val_eq 8#usize
    (commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 hInst)
    (b, d) fOut (fun g hg => by
      change g.val < 8 at hg
      have eg : UScalar.ofNatCore g.val (by scalar_tac) = g := UScalar.eq_of_val_eq rfl
      have h1 : core.array.from_fn 4#usize
          (commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (b, d, g) = .ok (fOut g.val) := by
        simp only [fOut, hg, dite_eq_left]
        exact (congrArg (fun x => core.array.from_fn 4#usize
          (commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (b, d, x)) eg).symm.trans (hinner (UScalar.ofNatCore g.val (by scalar_tac)) hg).choose_spec.1
      exact (congrArg (fun r => Std.bind r (fun a2 => Result.ok (a2, (b, d)))) h1).trans (bind_ok _ _))
  have hpackCell (g s : Usize) (hg : g.val < 8) (hs : s.val < 4) :
      pack_c1_channel_coeffs b d g s =
        .ok ((packed.val[g.val]'(by rw [packed.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)) := by
    have hget := hspec8 g.val hg
    rw [List.getElem?_eq_getElem (by rw [packed.property]; exact hg)] at hget
    have e1 := Option.some.inj hget
    have eg : UScalar.ofNatCore g.val (by scalar_tac) = g := UScalar.eq_of_val_eq rfl
    have h2 := (hinner (UScalar.ofNatCore g.val (by scalar_tac)) hg).choose_spec.2 s hs
    have h2' : pack_c1_channel_coeffs b d g s = .ok (((fOut g.val).val)[s.val]'(by rw [Array.property]; exact hs)) := by
      simp only [fOut, hg, dite_eq_left]
      exact (congrArg (fun x => pack_c1_channel_coeffs b d x s) eg).symm.trans h2
    simpa only [e1] using h2'
  have hc1bytes : C1_PACKED_BYTES_24 = .ok 131072#usize := by
    unfold C1_PACKED_BYTES_24
    have h1 : (8#usize * 4#usize : Result Usize) = .ok 32#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 8#usize) (y := 4#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h2 : (32#usize * 256#usize : Result Usize) = .ok 8192#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 32#usize) (y := 256#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h3 : (8192#usize * 16#usize : Result Usize) = .ok 131072#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 8192#usize) (y := 16#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    simp only [h1, h2, h3, bind_ok]
  have hp8 : packed.val.length = 8 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let invS (g : Nat) (o : Output) : Prop := o.val = (packed.val.take g).flatMap groupBytes
  obtain ⟨out, hout, eout⟩ := count 8#usize invS id
    (fun (r, o) => serialize_c1_packed_loop0.body b d r o)
    (alloc.vec.Vec.with_capacity U8 131072#usize)
    (by simp [invS, alloc.vec.Vec.with_capacity])
    (fun g hg o ho => by
      change g.val < 8 at hg
      have ltg : g.val < packed.val.length := by omega
      have hgrp4 : (packed.val[g.val]'ltg).val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      let invIn (s : Nat) (o' : Output) : Prop :=
        o'.val = o.val ++ ((packed.val[g.val]'ltg).val.take s).flatMap arrBytes
      obtain ⟨o1, ho1, eo1⟩ := count 4#usize invIn id
        (fun (r, o') => serialize_c1_packed_loop0_loop0.body b d g r o') o
        (by simp [invIn])
        (fun s hs o' ho' => by
          change s.val < 4 at hs
          have lts : s.val < (packed.val[g.val]'ltg).val.length := by omega
          have hro : o'.val.length + 4096 ≤ 131072 := by
            rw [ho', List.length_append, ho, flatMap_gb_len, List.length_take, hp8,
              Nat.min_eq_left (by omega), flatMap_arr_len, List.length_take, hgrp4,
              Nat.min_eq_left (by omega)]
            omega
          obtain ⟨o2, ho2, eo2⟩ := serialize_arr_c1 ((packed.val[g.val]'ltg).val[s.val]'lts) o' hro
          refine ⟨o2, ?_, ?_⟩
          · simp only [serialize_c1_packed_loop0_loop0.body, more s 4#usize hs,
              uncurry, bind_ok, hpackCell g s hg hs, ho2]
          · simp only [invIn]
            rw [eo2, ho', list_take_succ_append (packed.val[g.val]'ltg).val s.val lts,
              List.flatMap_append, List.flatMap_singleton, List.append_assoc])
        (fun o' => by simp only [serialize_c1_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_c1_packed_loop0.body, more g 8#usize hg, uncurry, bind_ok]
        unfold serialize_c1_packed_loop0_loop0
        rw [ho1, bind_ok]; rfl
      · simp only [invS]
        rw [eo1, List.take_of_length_le (by change (packed.val[g.val]'ltg).val.length ≤ 4; omega), ho,
          list_take_succ_append packed.val g.val ltg, List.flatMap_append, List.flatMap_singleton]; rfl)
    (fun o => by simp only [serialize_c1_packed_loop0.body, ended, uncurry, bind_ok]; rfl)
  have hser : serialize_c1_packed b d = .ok out := by
    unfold serialize_c1_packed serialize_c1_packed_loop0
    simp only [hc1bytes, bind_ok]
    exact hout
  have houtVal : out.val = packed.val.flatMap groupBytes := by
    rw [eout, List.take_of_length_le (by change packed.val.length ≤ 8; omega)]
  have houtLen : out.val.length = 131072 := by rw [houtVal, flatMap_gb_len, hp8]
  have hbyteAt (g s j : Nat) (hg : g < 8) (hs : s < 4) (hj : j < 256) :
      (out.val.drop (16384 * g + 4096 * s + 16 * j)).take 16 =
      m31x4Bytes (((packed.val[g]'(by omega)).val[s]'(by rw [Array.property]; exact hs)).val[j]'(by rw [Array.property]; exact hj)) := by
    rw [houtVal, ← List.drop_drop, ← List.drop_drop, ← arrBytes_take _ j hj,
      ← flatMap_arr_take (packed.val[g]'(by omega)).val s (by rw [Array.property]; exact hs)]
    have h1 := flatMap_gb_take packed.val g (by omega)
    rw [groupBytes] at h1
    simp only [← h1, List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  refine ⟨out, packed, hser, ?_, hpacked⟩
  unfold deserialize_c1_packed
  have hlenEq : (Slice.len out.deref != 131072#usize) = false := by
    have : Slice.len out.deref = 131072#usize := UScalar.eq_of_val_eq (by
      simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, houtLen]; rfl)
    rw [this]; decide
  simp only [hc1bytes, bind_ok, hlenEq, Bool.false_eq_true, ite_false, M31x4.zero]
  let invD (g : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 8#usize) : Prop :=
    st.1.val = 16384 * g ∧ ∀ g' < g, st.2.val[g']? = packed.val[g']?
  obtain ⟨⟨posF, res⟩, hres, _, hagree⟩ := count 8#usize invD Prod.snd
    (fun (r, p, pk) => deserialize_c1_packed_loop0.body out.deref r p pk)
    (0#usize, Array.repeat 8#usize (Array.repeat 4#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32))))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun g hg ⟨pos, pk⟩ ⟨hpos, hpre⟩ => by
      change g.val < 8 at hg; change pos.val = 16384 * g.val at hpos
      let targetG := packed.val[g.val]'(by omega)
      have htg4 : targetG.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      let invM (s : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 8#usize) : Prop :=
        st.1.val = 16384 * g.val + 4096 * s ∧
        (∀ g' < g.val, st.2.val[g']? = packed.val[g']?) ∧
        ∀ s' < s, (st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s']? = targetG.val[s']?
      obtain ⟨⟨pM, pkM⟩, hm, hpM, hpreM, hrowM⟩ := count 4#usize invM id
        (fun (r, p, pk') => deserialize_c1_packed_loop0_loop0.body out.deref g r p pk')
        (pos, pk)
        ⟨by omega, hpre, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun s hs ⟨pS, pkS⟩ ⟨hpS, hpgS, hrsS⟩ => by
          change s.val < 4 at hs; change pS.val = 16384 * g.val + 4096 * s.val at hpS
          let targetS := targetG.val[s.val]'(by omega)
          have hts256 : targetS.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
          let invIn (j : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 8#usize) : Prop :=
            st.1.val = 16384 * g.val + 4096 * s.val + 16 * j ∧
            (∀ g' < g.val, st.2.val[g']? = packed.val[g']?) ∧
            (∀ s' < s.val, (st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s']? = targetG.val[s']?) ∧
            ∀ j' < j, ((st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)).val[j']? = targetS.val[j']?
          obtain ⟨⟨pJ, pkJ⟩, hjLoop, hpJ, hpgJ, hrsJ, hrjJ⟩ := count 256#usize invIn id
            (fun (r, p, pk') => deserialize_c1_packed_loop0_loop0_loop0.body out.deref g s r p pk')
            (pS, pkS)
            ⟨by omega, hpgS, hrsS, fun _ h => absurd h (Nat.not_lt_zero _)⟩
            (fun j hj ⟨p', pk'⟩ ⟨hp', hpg', hrs', hrj'⟩ => by
              change j.val < 256 at hj
              change p'.val = 16384 * g.val + 4096 * s.val + 16 * j.val at hp'
              have big : 131072 < UScalar.size UScalarTy.Usize := Nat.lt_trans (by decide) usize_size_gt
              have hadd : (Usize.wrapping_add p' 16#usize).val = p'.val + 16 := by
                rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨sl, hsl, esl⟩ := slice_index_range_eq out.deref p' (Usize.wrapping_add p' 16#usize)
                (by omega) (by simp only [alloc.vec.Vec.deref, Slice.from_val, houtLen]; omega)
              have hread : read_m31x4_le sl = .ok (targetS.val[j.val]'(by omega)) := by
                apply read_m31x4_le_eq
                rw [esl, hadd, show p'.val + 16 - p'.val = 16 by omega, hp']
                simp only [alloc.vec.Vec.deref, Slice.from_val]
                exact hbyteAt g.val s.val j.val hg hs hj
              have hidxG : Array.index_usize pk' g = .ok (pk'.val[g.val]'(by rw [pk'.property]; exact hg)) := by
                simp [Array.index_usize, List.getElem?_eq_getElem (show g.val < pk'.val.length by rw [pk'.property]; exact hg)]
              have hidxS : Array.index_usize (pk'.val[g.val]'(by rw [pk'.property]; exact hg)) s =
                  .ok ((pk'.val[g.val]'(by rw [pk'.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)) := by
                simp [Array.index_usize, List.getElem?_eq_getElem (show s.val < (pk'.val[g.val]'(by rw [pk'.property]; exact hg)).val.length by rw [Array.property]; exact hs)]
              obtain ⟨a1, back1, hmut1, ha1, hback1⟩ := array_index_mut_eq pk' g hg
              obtain ⟨a2, back2, hmut2, ha2, hback2⟩ := array_index_mut_eq a1 s hs
              obtain ⟨a3, hupd, ea3⟩ := array_update_eq a2 j hj (targetS.val[j.val]'(by omega))
              have hset1 : (back1 (back2 a3)).val[g.val]'(by rw [(back1 (back2 a3)).property]; exact hg) = back2 a3 := by
                simp only [hback1, List.getElem_set_self]
              have hset2 : (back2 a3).val[s.val]'(by rw [(back2 a3).property]; exact hs) = a3 := by
                simp only [hback2, List.getElem_set_self]
              refine ⟨(Usize.wrapping_add p' 16#usize, back1 (back2 a3)), ?_, ?_, ?_, ?_, ?_⟩
              · simp only [deserialize_c1_packed_loop0_loop0_loop0.body, more j 256#usize hj,
                  uncurry, lift, bind_ok, hsl, hread, hidxG, hidxS, hmut1, hmut2, hupd]
              · dsimp only; omega
              · intro g' hg'; dsimp only
                rw [hback1, List.getElem?_set_ne (by omega)]; exact hpg' g' hg'
              · intro s' hs'; dsimp only
                rw [hset1, hback2, List.getElem?_set_ne (by omega), ha1]; exact hrs' s' hs'
              · intro j' hj'; dsimp only
                rw [hset1, hset2, ea3]
                by_cases e : j' = j.val
                · subst e
                  rw [List.getElem?_set_self (by rw [a2.property]; exact hj),
                    List.getElem?_eq_getElem (by omega)]
                · rw [List.getElem?_set_ne (Ne.symm e), ha2, ha1]; exact hrj' j' (by omega))
            (fun st => by simp only [deserialize_c1_packed_loop0_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
          refine ⟨(pJ, pkJ), ?_, ?_, ?_, ?_⟩
          · simp only [deserialize_c1_packed_loop0_loop0.body, more s 4#usize hs, uncurry, bind_ok]
            unfold deserialize_c1_packed_loop0_loop0_loop0
            rw [hjLoop, bind_ok]; rfl
          · dsimp only
            have hpJ' : pJ.val = 16384 * g.val + 4096 * s.val + 16 * 256 := hpJ
            rw [hpJ', show 16 * 256 = 4096 by decide, Nat.mul_succ, ← Nat.add_assoc]
          · exact hpgJ
          · intro s' hs'; dsimp only
            by_cases e : s' = s.val
            · subst e
              have hlt1 : s.val < (pkJ.val[g.val]'(by rw [pkJ.property]; exact hg)).val.length := by
                simp only [Array.property, UScalar.ofNatCore_val_eq]; exact hs
              have hlt2 : s.val < (packed.val[g.val]'(by omega)).val.length := by
                simp only [Array.property, UScalar.ofNatCore_val_eq]; exact hs
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
              congr 1
              apply (Array.eq_iff _ _).mpr
              apply List.ext_getElem?
              intro k
              by_cases hk : k < 256
              · exact hrjJ k hk
              · have h1 : ((pkJ.val[g.val]'(by rw [pkJ.property]; exact hg)).val[s.val]'hlt1).val.length = 256 := by
                  simp only [Array.property, UScalar.ofNatCore_val_eq]
                have h2 : ((packed.val[g.val]'(by omega)).val[s.val]'hlt2).val.length = 256 := by
                  simp only [Array.property, UScalar.ofNatCore_val_eq]
                rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            · exact hrsJ s' (by omega))
        (fun st => by simp only [deserialize_c1_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
      refine ⟨(pM, pkM), ?_, ?_, ?_⟩
      · simp only [deserialize_c1_packed_loop0.body, more g 8#usize hg, uncurry, bind_ok]
        unfold deserialize_c1_packed_loop0_loop0
        rw [hm, bind_ok]; rfl
      · dsimp only; change pM.val = 16384 * g.val + 4096 * 4 at hpM; omega
      · intro g' hg'; dsimp only
        by_cases e : g' = g.val
        · subst e
          rw [List.getElem?_eq_getElem (by rw [pkM.property]; exact hg),
            List.getElem?_eq_getElem (by omega)]
          congr 1
          apply (Array.eq_iff _ _).mpr
          apply List.ext_getElem?
          intro s'
          by_cases hs' : s' < 4
          · exact hrowM s' hs'
          · have h1 : (pkM.val[g.val]'(by rw [pkM.property]; exact hg)).val.length = 4 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            have h2 : (packed.val[g.val]'(by omega)).val.length = 4 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        · exact hpreM g' (by omega))
    (fun st => by simp only [deserialize_c1_packed_loop0.body, ended, uncurry, bind_ok])
  unfold deserialize_c1_packed_loop0
  rw [hres, bind_ok]
  congr 2
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro g
  dsimp only
  have hres8 : res.val.length = 8 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  by_cases hg : g < 8
  · exact hagree g hg
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem c2Roundtrip {H : Type} (hInst : aspis_core.digest.Digest32 H)
    (h1 h2 : Decoding.Q) :
    ∃ out packed,
      serialize_c2_packed h1 h2 = .ok out ∧
      deserialize_c2_packed out.deref = .ok (.Ok packed) ∧
      core.array.from_fn 3#usize
        (commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 hInst)
        (h1, h2) = .ok packed := by
  have hinner (g : Usize) (hg : g.val < 3) :
      ∃ arr4 : Array (Array M31x4 256#usize) 4#usize,
        core.array.from_fn 4#usize
          (commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (h1, h2, g) = .ok arr4 ∧
        ∀ s : Usize, (hs : s.val < 4) →
          pack_c2_channel_coeffs h1 h2 g s = .ok (arr4.val[s.val]'(by rw [arr4.property]; exact hs)) := by
    let f (s : Nat) : Array M31x4 256#usize :=
      if hs : s < 4 then (Decoding.second h1 h2 g (UScalar.ofNatCore s (by scalar_tac)) hs).choose
      else Array.repeat 256#usize (Array.repeat 4#usize 0#u32)
    have hf (s : Usize) (hs : s.val < 4) : pack_c2_channel_coeffs h1 h2 g s = .ok (f s.val) := by
      simp only [f, hs, dite_eq_left]
      have es : UScalar.ofNatCore s.val (by scalar_tac) = s := UScalar.eq_of_val_eq rfl
      exact (congrArg (pack_c2_channel_coeffs h1 h2 g) es).symm.trans
        (Decoding.second h1 h2 g (UScalar.ofNatCore s.val (by scalar_tac)) hs).choose_spec
    obtain ⟨arr4, harr4, hspec4⟩ := from_fn_val_eq 4#usize
      (commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
      (h1, h2, g) f (fun s hs => by
        change s.val < 4 at hs
        change Std.bind (pack_c2_channel_coeffs h1 h2 g s) _ = _
        rw [hf s hs, bind_ok])
    refine ⟨arr4, harr4, fun s hs => ?_⟩
    have hget := hspec4 s.val hs
    rw [List.getElem?_eq_getElem (by rw [arr4.property]; exact hs)] at hget
    rw [Option.some.inj hget]
    exact hf s hs
  let fOut (g : Nat) : Array (Array M31x4 256#usize) 4#usize :=
    if hg : g < 3 then (hinner (UScalar.ofNatCore g (by scalar_tac)) hg).choose
    else Array.repeat 4#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32))
  obtain ⟨packed, hpacked, hspec3⟩ := from_fn_val_eq 3#usize
    (commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 hInst)
    (h1, h2) fOut (fun g hg => by
      change g.val < 3 at hg
      have eg : UScalar.ofNatCore g.val (by scalar_tac) = g := UScalar.eq_of_val_eq rfl
      have h1' : core.array.from_fn 4#usize
          (commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (h1, h2, g) = .ok (fOut g.val) := by
        simp only [fOut, hg, dite_eq_left]
        exact (congrArg (fun x => core.array.from_fn 4#usize
          (commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 hInst)
          (h1, h2, x)) eg).symm.trans (hinner (UScalar.ofNatCore g.val (by scalar_tac)) hg).choose_spec.1
      exact (congrArg (fun r => Std.bind r (fun a2 => Result.ok (a2, (h1, h2)))) h1').trans (bind_ok _ _))
  have hpackCell (g s : Usize) (hg : g.val < 3) (hs : s.val < 4) :
      pack_c2_channel_coeffs h1 h2 g s =
        .ok ((packed.val[g.val]'(by rw [packed.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)) := by
    have hget := hspec3 g.val hg
    rw [List.getElem?_eq_getElem (by rw [packed.property]; exact hg)] at hget
    have e1 := Option.some.inj hget
    have eg : UScalar.ofNatCore g.val (by scalar_tac) = g := UScalar.eq_of_val_eq rfl
    have h2' := (hinner (UScalar.ofNatCore g.val (by scalar_tac)) hg).choose_spec.2 s hs
    have h2'' : pack_c2_channel_coeffs h1 h2 g s = .ok (((fOut g.val).val)[s.val]'(by rw [Array.property]; exact hs)) := by
      simp only [fOut, hg, dite_eq_left]
      exact (congrArg (fun x => pack_c2_channel_coeffs h1 h2 x s) eg).symm.trans h2'
    simpa only [e1] using h2''
  have hc2bytes : C2_PACKED_BYTES_24 = .ok 49152#usize := by
    unfold C2_PACKED_BYTES_24
    have h1' : (3#usize * 4#usize : Result Usize) = .ok 12#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3#usize) (y := 4#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h2' : (12#usize * 256#usize : Result Usize) = .ok 3072#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 12#usize) (y := 256#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h3' : (3072#usize * 16#usize : Result Usize) = .ok 49152#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3072#usize) (y := 16#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    simp only [h1', h2', h3', bind_ok]
  have hp3 : packed.val.length = 3 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  let invS (g : Nat) (o : Output) : Prop := o.val = (packed.val.take g).flatMap groupBytes
  obtain ⟨out, hout, eout⟩ := count 3#usize invS id
    (fun (r, o) => serialize_c2_packed_loop0.body h1 h2 r o)
    (alloc.vec.Vec.with_capacity U8 49152#usize)
    (by simp [invS, alloc.vec.Vec.with_capacity])
    (fun g hg o ho => by
      change g.val < 3 at hg
      have ltg : g.val < packed.val.length := by omega
      have hgrp4 : (packed.val[g.val]'ltg).val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      let invIn (s : Nat) (o' : Output) : Prop :=
        o'.val = o.val ++ ((packed.val[g.val]'ltg).val.take s).flatMap arrBytes
      obtain ⟨o1, ho1, eo1⟩ := count 4#usize invIn id
        (fun (r, o') => serialize_c2_packed_loop0_loop0.body h1 h2 g r o') o
        (by simp [invIn])
        (fun s hs o' ho' => by
          change s.val < 4 at hs
          have lts : s.val < (packed.val[g.val]'ltg).val.length := by omega
          have hro : o'.val.length + 4096 ≤ 131072 := by
            rw [ho', List.length_append, ho, flatMap_gb_len, List.length_take, hp3,
              Nat.min_eq_left (by omega), flatMap_arr_len, List.length_take, hgrp4,
              Nat.min_eq_left (by omega)]
            omega
          obtain ⟨o2, ho2, eo2⟩ := serialize_arr_c2 ((packed.val[g.val]'ltg).val[s.val]'lts) o' hro
          refine ⟨o2, ?_, ?_⟩
          · simp only [serialize_c2_packed_loop0_loop0.body, more s 4#usize hs,
              uncurry, bind_ok, hpackCell g s hg hs, ho2]
          · simp only [invIn]
            rw [eo2, ho', list_take_succ_append (packed.val[g.val]'ltg).val s.val lts,
              List.flatMap_append, List.flatMap_singleton, List.append_assoc])
        (fun o' => by simp only [serialize_c2_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
      refine ⟨o1, ?_, ?_⟩
      · simp only [serialize_c2_packed_loop0.body, more g 3#usize hg, uncurry, bind_ok]
        unfold serialize_c2_packed_loop0_loop0
        rw [ho1, bind_ok]; rfl
      · simp only [invS]
        rw [eo1, List.take_of_length_le (by change (packed.val[g.val]'ltg).val.length ≤ 4; omega), ho,
          list_take_succ_append packed.val g.val ltg, List.flatMap_append, List.flatMap_singleton]; rfl)
    (fun o => by simp only [serialize_c2_packed_loop0.body, ended, uncurry, bind_ok]; rfl)
  have hser : serialize_c2_packed h1 h2 = .ok out := by
    unfold serialize_c2_packed serialize_c2_packed_loop0
    simp only [hc2bytes, bind_ok]
    exact hout
  have houtVal : out.val = packed.val.flatMap groupBytes := by
    rw [eout, List.take_of_length_le (by change packed.val.length ≤ 3; omega)]
  have houtLen : out.val.length = 49152 := by rw [houtVal, flatMap_gb_len, hp3]
  have hbyteAt (g s j : Nat) (hg : g < 3) (hs : s < 4) (hj : j < 256) :
      (out.val.drop (16384 * g + 4096 * s + 16 * j)).take 16 =
      m31x4Bytes (((packed.val[g]'(by omega)).val[s]'(by rw [Array.property]; exact hs)).val[j]'(by rw [Array.property]; exact hj)) := by
    rw [houtVal, ← List.drop_drop, ← List.drop_drop, ← arrBytes_take _ j hj,
      ← flatMap_arr_take (packed.val[g]'(by omega)).val s (by rw [Array.property]; exact hs)]
    have h1' := flatMap_gb_take packed.val g (by omega)
    rw [groupBytes] at h1'
    simp only [← h1', List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  refine ⟨out, packed, hser, ?_, hpacked⟩
  unfold deserialize_c2_packed
  have hlenEq : (Slice.len out.deref != 49152#usize) = false := by
    have : Slice.len out.deref = 49152#usize := UScalar.eq_of_val_eq (by
      simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, houtLen]; rfl)
    rw [this]; decide
  simp only [hc2bytes, bind_ok, hlenEq, Bool.false_eq_true, ite_false, M31x4.zero]
  let invD (g : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 3#usize) : Prop :=
    st.1.val = 16384 * g ∧ ∀ g' < g, st.2.val[g']? = packed.val[g']?
  obtain ⟨⟨posF, res⟩, hres, _, hagree⟩ := count 3#usize invD Prod.snd
    (fun (r, p, pk) => deserialize_c2_packed_loop0.body out.deref r p pk)
    (0#usize, Array.repeat 3#usize (Array.repeat 4#usize (Array.repeat 256#usize (Array.repeat 4#usize 0#u32))))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun g hg ⟨pos, pk⟩ ⟨hpos, hpre⟩ => by
      change g.val < 3 at hg; change pos.val = 16384 * g.val at hpos
      let targetG := packed.val[g.val]'(by omega)
      have htg4 : targetG.val.length = 4 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
      let invM (s : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 3#usize) : Prop :=
        st.1.val = 16384 * g.val + 4096 * s ∧
        (∀ g' < g.val, st.2.val[g']? = packed.val[g']?) ∧
        ∀ s' < s, (st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s']? = targetG.val[s']?
      obtain ⟨⟨pM, pkM⟩, hm, hpM, hpreM, hrowM⟩ := count 4#usize invM id
        (fun (r, p, pk') => deserialize_c2_packed_loop0_loop0.body out.deref g r p pk')
        (pos, pk)
        ⟨by omega, hpre, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun s hs ⟨pS, pkS⟩ ⟨hpS, hpgS, hrsS⟩ => by
          change s.val < 4 at hs; change pS.val = 16384 * g.val + 4096 * s.val at hpS
          let targetS := targetG.val[s.val]'(by omega)
          have hts256 : targetS.val.length = 256 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
          let invIn (j : Nat) (st : Usize × Array (Array (Array M31x4 256#usize) 4#usize) 3#usize) : Prop :=
            st.1.val = 16384 * g.val + 4096 * s.val + 16 * j ∧
            (∀ g' < g.val, st.2.val[g']? = packed.val[g']?) ∧
            (∀ s' < s.val, (st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s']? = targetG.val[s']?) ∧
            ∀ j' < j, ((st.2.val[g.val]'(by rw [st.2.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)).val[j']? = targetS.val[j']?
          obtain ⟨⟨pJ, pkJ⟩, hjLoop, hpJ, hpgJ, hrsJ, hrjJ⟩ := count 256#usize invIn id
            (fun (r, p, pk') => deserialize_c2_packed_loop0_loop0_loop0.body out.deref g s r p pk')
            (pS, pkS)
            ⟨by omega, hpgS, hrsS, fun _ h => absurd h (Nat.not_lt_zero _)⟩
            (fun j hj ⟨p', pk'⟩ ⟨hp', hpg', hrs', hrj'⟩ => by
              change j.val < 256 at hj
              change p'.val = 16384 * g.val + 4096 * s.val + 16 * j.val at hp'
              have big : 49152 < UScalar.size UScalarTy.Usize := Nat.lt_trans (by decide) usize_size_gt
              have hadd : (Usize.wrapping_add p' 16#usize).val = p'.val + 16 := by
                rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨sl, hsl, esl⟩ := slice_index_range_eq out.deref p' (Usize.wrapping_add p' 16#usize)
                (by omega) (by simp only [alloc.vec.Vec.deref, Slice.from_val, houtLen]; omega)
              have hread : read_m31x4_le sl = .ok (targetS.val[j.val]'(by omega)) := by
                apply read_m31x4_le_eq
                rw [esl, hadd, show p'.val + 16 - p'.val = 16 by omega, hp']
                simp only [alloc.vec.Vec.deref, Slice.from_val]
                exact hbyteAt g.val s.val j.val hg hs hj
              have hidxG : Array.index_usize pk' g = .ok (pk'.val[g.val]'(by rw [pk'.property]; exact hg)) := by
                simp [Array.index_usize, List.getElem?_eq_getElem (show g.val < pk'.val.length by rw [pk'.property]; exact hg)]
              have hidxS : Array.index_usize (pk'.val[g.val]'(by rw [pk'.property]; exact hg)) s =
                  .ok ((pk'.val[g.val]'(by rw [pk'.property]; exact hg)).val[s.val]'(by rw [Array.property]; exact hs)) := by
                simp [Array.index_usize, List.getElem?_eq_getElem (show s.val < (pk'.val[g.val]'(by rw [pk'.property]; exact hg)).val.length by rw [Array.property]; exact hs)]
              obtain ⟨a1, back1, hmut1, ha1, hback1⟩ := array_index_mut_eq pk' g hg
              obtain ⟨a2, back2, hmut2, ha2, hback2⟩ := array_index_mut_eq a1 s hs
              obtain ⟨a3, hupd, ea3⟩ := array_update_eq a2 j hj (targetS.val[j.val]'(by omega))
              have hset1 : (back1 (back2 a3)).val[g.val]'(by rw [(back1 (back2 a3)).property]; exact hg) = back2 a3 := by
                simp only [hback1, List.getElem_set_self]
              have hset2 : (back2 a3).val[s.val]'(by rw [(back2 a3).property]; exact hs) = a3 := by
                simp only [hback2, List.getElem_set_self]
              refine ⟨(Usize.wrapping_add p' 16#usize, back1 (back2 a3)), ?_, ?_, ?_, ?_, ?_⟩
              · simp only [deserialize_c2_packed_loop0_loop0_loop0.body, more j 256#usize hj,
                  uncurry, lift, bind_ok, hsl, hread, hidxG, hidxS, hmut1, hmut2, hupd]
              · dsimp only; omega
              · intro g' hg'; dsimp only
                rw [hback1, List.getElem?_set_ne (by omega)]; exact hpg' g' hg'
              · intro s' hs'; dsimp only
                rw [hset1, hback2, List.getElem?_set_ne (by omega), ha1]; exact hrs' s' hs'
              · intro j' hj'; dsimp only
                rw [hset1, hset2, ea3]
                by_cases e : j' = j.val
                · subst e
                  rw [List.getElem?_set_self (by rw [a2.property]; exact hj),
                    List.getElem?_eq_getElem (by omega)]
                · rw [List.getElem?_set_ne (Ne.symm e), ha2, ha1]; exact hrj' j' (by omega))
            (fun st => by simp only [deserialize_c2_packed_loop0_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
          refine ⟨(pJ, pkJ), ?_, ?_, ?_, ?_⟩
          · simp only [deserialize_c2_packed_loop0_loop0.body, more s 4#usize hs, uncurry, bind_ok]
            unfold deserialize_c2_packed_loop0_loop0_loop0
            rw [hjLoop, bind_ok]; rfl
          · dsimp only
            have hpJ' : pJ.val = 16384 * g.val + 4096 * s.val + 16 * 256 := hpJ
            rw [hpJ', show 16 * 256 = 4096 by decide, Nat.mul_succ, ← Nat.add_assoc]
          · exact hpgJ
          · intro s' hs'; dsimp only
            by_cases e : s' = s.val
            · subst e
              have hlt1 : s.val < (pkJ.val[g.val]'(by rw [pkJ.property]; exact hg)).val.length := by
                simp only [Array.property, UScalar.ofNatCore_val_eq]; exact hs
              have hlt2 : s.val < (packed.val[g.val]'(by omega)).val.length := by
                simp only [Array.property, UScalar.ofNatCore_val_eq]; exact hs
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
              congr 1
              apply (Array.eq_iff _ _).mpr
              apply List.ext_getElem?
              intro k
              by_cases hk : k < 256
              · exact hrjJ k hk
              · have h1 : ((pkJ.val[g.val]'(by rw [pkJ.property]; exact hg)).val[s.val]'hlt1).val.length = 256 := by
                  simp only [Array.property, UScalar.ofNatCore_val_eq]
                have h2 : ((packed.val[g.val]'(by omega)).val[s.val]'hlt2).val.length = 256 := by
                  simp only [Array.property, UScalar.ofNatCore_val_eq]
                rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            · exact hrsJ s' (by omega))
        (fun st => by simp only [deserialize_c2_packed_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
      refine ⟨(pM, pkM), ?_, ?_, ?_⟩
      · simp only [deserialize_c2_packed_loop0.body, more g 3#usize hg, uncurry, bind_ok]
        unfold deserialize_c2_packed_loop0_loop0
        rw [hm, bind_ok]; rfl
      · dsimp only; change pM.val = 16384 * g.val + 4096 * 4 at hpM; omega
      · intro g' hg'; dsimp only
        by_cases e : g' = g.val
        · subst e
          rw [List.getElem?_eq_getElem (by rw [pkM.property]; exact hg),
            List.getElem?_eq_getElem (by omega)]
          congr 1
          apply (Array.eq_iff _ _).mpr
          apply List.ext_getElem?
          intro s'
          by_cases hs' : s' < 4
          · exact hrowM s' hs'
          · have h1 : (pkM.val[g.val]'(by rw [pkM.property]; exact hg)).val.length = 4 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            have h2 : (packed.val[g.val]'(by omega)).val.length = 4 := by
              simp only [Array.property, UScalar.ofNatCore_val_eq]
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        · exact hpreM g' (by omega))
    (fun st => by simp only [deserialize_c2_packed_loop0.body, ended, uncurry, bind_ok])
  unfold deserialize_c2_packed_loop0
  rw [hres, bind_ok]
  congr 2
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem?
  intro g
  dsimp only
  have hres3 : res.val.length = 3 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
  by_cases hg : g < 3
  · exact hagree g hg
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

#print axioms u32_from_to_le
#print axioms write_m31x4_le_eq
#print axioms read_m31x4_le_eq
#print axioms q1Roundtrip
#print axioms topLeavesRoundtrip
#print axioms c1Roundtrip
#print axioms c2Roundtrip
end V2.ClientProof.Split
