import AspisParserSlices
import AspisParserControl

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
open AspisR1.OraclePortCompactDraft

/-- The two mutable half-slices in the pinned expansion body. -/
def padValue (c o : Slice U8) : Result (Slice U8) := do
  let (s, back) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeToUsizeSlice U8) o { «end» := 16#usize }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s c
  let o1 := back s1
  let (s2, back2) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o1 { start := 16#usize }
  let s3 ← core.slice.Slice.fill core.clone.CloneU8 s2 0#u8
  .ok (back2 s3)

/-- Source helper: arbitrary bytes are copied; no canonicality test occurs. -/
theorem padValue_result (c o : Slice U8)
    (hc : c.val.length = 16) (ho : o.val.length = 32) :
    ∃ v, padValue c o = .ok v ∧ v.val = c.val ++ List.replicate 16 0#u8 := by
  obtain ⟨⟨s,back⟩,hs,hsv,hsl,hback⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := 16#usize } o (by simpa [ho]))
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s c = .ok c := by
    simp [core.slice.Slice.copy_from_slice, Slice.len, Slice.length] at hsl ⊢
    rw [hsl, hc]
  have hlen : (back c).val.length = 32 := by simp [hback, ho]
  obtain ⟨⟨t,back2⟩,ht,htv,htl,hback2⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := 16#usize } (back c) (by simpa [hlen]))
  obtain ⟨z,hz,hzl,hzv⟩ := result_of_spec _ _
    (core.slice.Slice.fill.spec core.clone.CloneU8 t 0#u8 (by simp [core.clone.CloneU8]))
  refine ⟨back2 z, ?_, ?_⟩
  · simp [padValue, hs, hcopy, ht, hz]
  · rw [hback2, hback, hzv]
    have htlen : t.length = 16 := by simpa [Slice.length, hlen] using htl
    rw [htlen]
    simp only [List.setSlice!]
    simp [hc, ho]

/-- Factor the exact pinned loop body into one range write and the half writes. -/
theorem expand_values_body_factor
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8))
    (out : Slice U8) :
    compact.expand_values_loop.body iter out =
      (do let (o,iter1) ← core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorChunksExact U8) iter
          match o with
          | none => .ok (.done out)
          | some (k,c) => do
            let (s,back) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out
              { start := Usize.wrapping_mul 32#usize k,
                «end» := Usize.wrapping_add (Usize.wrapping_mul 32#usize k) 32#usize }
            let s1 ← padValue c s
            .ok (.cont (iter1,back s1))) := by
  unfold compact.expand_values_loop.body
  congr 1
  funext p
  rcases p with ⟨o,iter1⟩
  cases o with
  | none => rfl
  | some p =>
    rcases p with ⟨k,c⟩
    simp [lift, padValue, Bind.bind, Aeneas.Std.bind_assoc]
    congr 1
    funext ⟨s,back⟩
    simp [Bind.bind, Aeneas.Std.bind_assoc]
    congr 1
    funext ⟨t,back1⟩
    simp [Bind.bind, Aeneas.Std.bind_assoc]
    congr 1
    funext t1
    congr 1
    funext ⟨t2,back2⟩
    simp [Bind.bind, Aeneas.Std.bind_assoc]


/-- One bounded output-slice write, including its exact back-propagation. -/
theorem padValue_write (out c : Slice U8) (a z : Usize)
    (hc : c.val.length = 16) (hz : z.val = a.val + 32)
    (hb : z.val ≤ out.val.length) :
    ∃ out1,
      (do let (s,back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) out
            { start := a, «end» := z }
          let s1 ← padValue c s
          .ok (back s1)) = .ok out1 ∧
      out1.val = out.val.setSlice! a.val (c.val ++ List.replicate 16 0#u8) := by
  obtain ⟨⟨s,back⟩,hs,hsv,hsl,hback⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := z } out (by simp [UScalar.le_equiv]; omega)
      (by simpa [Slice.length] using hb))
  obtain ⟨s1,hp,hpv⟩ := padValue_result c s hc (by
    change s.val.length = z.val - a.val at hsl
    simpa [hz] using hsl)
  refine ⟨back s1, ?_, ?_⟩
  · simp [hs,hp]
  · rw [hback]
    simp [hpv]

theorem setSlice_fit {α : Type} (out a : List α) (i : Nat)
    (h : i+a.length ≤ out.length) :
    out.setSlice! i a = out.take i ++ a ++ out.drop (i+a.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (show a.length ≤ out.length-i by omega),
    List.take_length]

/-- Adjacent writes compose, provided the whole replacement fits. -/
theorem setSlice_adjacent {α : Type} (out a b : List α) (i : Nat)
    (h : i + a.length + b.length ≤ out.length) :
    (out.setSlice! i a).setSlice! (i+a.length) b = out.setSlice! i (a++b) := by
  rw [setSlice_fit _ b _ (by simp; omega), setSlice_fit out a i (by omega),
    setSlice_fit out (a++b) i (by simp; omega)]
  simp (disch := omega) [List.take_append, List.drop_append, List.length_take,
    List.length_append, Nat.min_eq_left, List.drop_drop, List.append_assoc]
  rw [List.take_of_length_le (by simp)]
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  simp [Nat.add_assoc]

/-- Byte-level output of the remaining iterator chunks. -/
def paddedChunks (cs : List (Slice U8)) : List U8 :=
  (cs.map (fun c => c.val ++ List.replicate 16 0#u8)).flatten

theorem paddedChunks_length (cs : List (Slice U8))
    (hc : ∀ c ∈ cs, c.val.length = 16) :
    (paddedChunks cs).length = 32*cs.length := by
  induction cs with
  | nil => simp [paddedChunks]
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    change (c.val ++ List.replicate 16 0#u8 ++ paddedChunks cs).length = _
    rw [List.length_append, List.length_append, hc.1, List.length_replicate, ih hc.2]
    simp only [List.length_cons]
    omega

/-- Symbolic no-wrap and slice-write invariant for the pinned expansion loop.
It covers arbitrary initial output contents and arbitrary byte values. -/
theorem expand_values_loop_result (cs : List (Slice U8)) (rem out : Slice U8)
    (k : Usize) (hc : ∀ c ∈ cs, c.val.length = 16)
    (hb : 32*(k.val+cs.length) ≤ out.val.length) :
    ∃ v, compact.expand_values_loop ⟨⟨cs,rem⟩,k⟩ out = .ok v ∧
      v.val = out.val.setSlice! (32*k.val) (paddedChunks cs) := by
  induction cs generalizing k out with
  | nil =>
    refine ⟨out, ?_, ?_⟩
    · unfold compact.expand_values_loop
      rw [loop.eq_1]
      dsimp only
      rw [expand_values_body_factor]
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next]
    · simp [paddedChunks, List.setSlice!]
  | cons c cs ih =>
    have hc0 : c.val.length = 16 := hc c (by simp)
    have hcs : ∀ c ∈ cs, c.val.length = 16 := by
      intro c h; exact hc c (by simp [h])
    have hout := out.property
    have hsize := UScalar.hBounds (Slice.len out)
    change out.val.length < 2 ^ UScalarTy.Usize.numBits at hsize
    have hsz := UScalar.hSize (Slice.len out)
    change out.val.length < UScalar.size .Usize at hsz
    let k1 : Usize := Usize.ofNatCore (k.val+1) (by simp at hb; omega)
    have hk1 : k1.val = k.val+1 := by simp [k1]
    have hnext : (k + 1#usize : Result Usize) = .ok k1 :=
      usize_add_result _ _ _ (by simp [hk1])
    let a := Usize.wrapping_mul 32#usize k
    let z := Usize.wrapping_add a 32#usize
    have ha : a.val = 32*k.val := by
      dsimp [a]
      rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt]
      · rfl
      · simp only [show (32#usize).val = 32 by rfl]; simp at hb; omega
    have hz : z.val = a.val+32 := by
      dsimp [z]
      rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
      · rfl
      · simp only [show (32#usize).val = 32 by rfl]; simp at hb; rw [ha]; omega
    obtain ⟨out1,hw,hwv⟩ := padValue_write out c a z hc0 hz (by
      rw [hz,ha]; simp at hb; omega)
    have hlen : out1.val.length = out.val.length := by simp [hwv]
    obtain ⟨v,hv,hvv⟩ := ih out1 k1 hcs (by rw [hlen,hk1]; simp at hb; omega)
    refine ⟨v, ?_, ?_⟩
    · have hbdy0 :
          compact.expand_values_loop.body ⟨⟨c::cs,rem⟩,k⟩ out =
            .ok (.cont (⟨⟨cs,rem⟩,k1⟩,out1)) := by
        rw [expand_values_body_factor]
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorChunksExact.next, hnext]
        have hbdy :
            (do let (s,back) ← core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) out
                  { start := a, «end» := z }
                let s1 ← padValue c s
                .ok (ControlFlow.cont (⟨⟨cs,rem⟩,k1⟩,back s1) :
              ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) × Slice U8) (Slice U8))) =
              .ok (ControlFlow.cont (⟨⟨cs,rem⟩,k1⟩,out1)) := by
          have hh := congrArg (fun m => Aeneas.Std.bind m
            (fun o => .ok (ControlFlow.cont (⟨⟨cs,rem⟩,k1⟩,o)) :
              Slice U8 → Result (ControlFlow
                (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) × Slice U8)
                (Slice U8)))) hw
          simpa only [Bind.bind, Aeneas.Std.bind_assoc,bind_ok] using hh
        exact hbdy
      unfold compact.expand_values_loop
      rw [loop.eq_1]
      dsimp only
      rw [hbdy0]
      simpa only [bind_ok, compact.expand_values_loop] using hv
    · rw [hvv,hwv,hk1,ha]
      have hplen := paddedChunks_length cs hcs
      rw [show 32*(k.val+1) = 32*k.val+(c.val++List.replicate 16 0#u8).length by
        simp [hc0]; omega]
      rw [setSlice_adjacent _ _ _ _ (by simp [hc0,hplen]; simp at hb; omega)]
      rfl

/-- Exact chunk positions and empty remainder, proved on a symbolic count. -/
theorem chunksExact_positions {α : Type} (n : Nat) (hn : 0 < n)
    (blocks : Nat) (b : List α) (hl : b.length = n*blocks) :
    List.toChunksExact n hn b =
      ((List.range blocks).map (fun j => (b.drop (n*j)).take n), []) := by
  induction blocks generalizing b with
  | zero =>
    have he : b = [] := by simpa using hl
    subst b
    rw [List.toChunksExact]
    simp only [List.length_nil, hn, ↓reduceDIte, List.range_zero, List.map_nil]
  | succ k ih =>
    rw [List.toChunksExact]
    have hge : ¬ b.length < n := by rw [hl, Nat.mul_succ]; omega
    simp only [hge, ↓reduceDIte]
    rw [ih (b.drop n) (by simp [hl, Nat.mul_succ])]
    simp [List.range_succ_eq_map, List.map_map, List.drop_drop, Nat.mul_succ,
      Nat.add_comm]

/-- The caller-visible iterator produced by the pinned library. -/
def valueChunks (encoded : Slice U8) : core.slice.iter.ChunksExact U8 :=
  let p := List.toChunksExact 16 (by decide) encoded.val
  ⟨p.1.attach.map (fun c => Slice.from c.val (by
      have hh := chunksExact_chunk_length 16 (by decide) encoded.val c.val c.property
      rw [hh]; scalar_tac)),
    Slice.from p.2 (by
      have := List.toChunksExact_remainder_length (by decide : 0 < 16) encoded.val
      have := encoded.property
      dsimp only [p]
      omega)⟩

theorem valueChunks_spec (encoded : Slice U8) (blocks : Nat)
    (hl : encoded.val.length = 16*blocks) :
    (valueChunks encoded).chunks.length = blocks ∧
    (∀ c ∈ (valueChunks encoded).chunks, c.val.length = 16) ∧
    (paddedChunks (valueChunks encoded).chunks).map modelByte =
      expand blocks (modelBytes encoded) := by
  have hp := chunksExact_positions 16 (by decide) blocks encoded.val hl
  have hlen : (List.toChunksExact 16 (by decide) encoded.val).1.length = blocks := by
    rw [hp]; simp
  refine ⟨by simpa [valueChunks] using hlen, ?_, ?_⟩
  · simp only [valueChunks, List.forall_mem_map]
    intro c hc
    simpa only [Slice.from_val] using chunksExact_chunk_length 16 (by decide) encoded.val c.val c.property
  · simp only [paddedChunks, valueChunks, List.map_map]
    simp only [List.map_flatten, List.map_map]
    simp only [Function.comp_def, Slice.from_val]
    rw [List.map_attach_eq_pmap]
    simp only [List.pmap_eq_map]
    rw [hp]
    simp [expand, modelBytes, slice, List.map_map, List.map_append,
      List.map_replicate, List.map_drop, List.map_take, modelByte, Function.comp_def]

/-- Refinement of the pinned `expand_values` on its no-wrap length domain.
No range/canonicality premise: every sixteen input bytes are retained verbatim. -/
theorem expand_values_result (encoded out : Slice U8) (blocks : Nat)
    (he : encoded.val.length = 16*blocks)
    (ho : out.val.length = 32*blocks) :
    ∃ v, compact.expand_values encoded out = .ok (.Ok (),v) ∧
      modelBytes v = expand blocks (modelBytes encoded) := by
  obtain ⟨hcl,hcs,hcm⟩ := valueChunks_spec encoded blocks he
  obtain ⟨v,hv,hvv⟩ := expand_values_loop_result
    (valueChunks encoded).chunks (valueChunks encoded).remainder out 0#usize hcs
    (by simp [hcl,ho])
  refine ⟨v, ?_, ?_⟩
  · have hm : Usize.wrapping_mul 2#usize (Slice.len encoded) = Slice.len out :=
      usize_wrapping_mul_eq _ _ _ (by change 2*encoded.val.length = out.val.length; omega)
    obtain ⟨r,hr,hrv⟩ := result_of_spec _ _
      (Usize.rem_spec (Slice.len encoded) (y := 16#usize) (by decide))
    have hr0 : r = 0#usize := by
      apply UScalar.val_eq_imp
      simpa [he] using hrv
    subst r
    have hce : core.slice.Slice.chunks_exact encoded 16#usize = .ok (valueChunks encoded) := by
      unfold core.slice.Slice.chunks_exact
      simp only [show (16#usize).val = 16 by rfl, show (16:Nat)>0 by decide, ↓reduceDIte]
      rfl
    unfold compact.expand_values
    simp [hr, hm, hce, core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, lift, hv]
  · have hpl := paddedChunks_length (valueChunks encoded).chunks hcs
    have hvl : v.val = paddedChunks (valueChunks encoded).chunks := by
      rw [hvv]
      simp only [show (0#usize).val = 0 by rfl, Nat.mul_zero]
      rw [setSlice_fit _ _ _ (by rw [hpl,hcl,ho]; omega)]
      simp [hpl,hcl,ho]
    simpa only [modelBytes,hvl] using hcm

/-- Exact early rejection on the whole emitted slice domain.
The second guard is the pinned wrapping length computation, explicitly shown. -/
theorem expand_values_length_reject (encoded out : Slice U8)
    (h : encoded.val.length % 16 ≠ 0 ∨
      Slice.len out ≠ Usize.wrapping_mul 2#usize (Slice.len encoded)) :
    compact.expand_values encoded out = .ok (.Err compact.CodecError.Length,out) := by
  obtain ⟨r,hr,hrv⟩ := result_of_spec _ _
    (Usize.rem_spec (Slice.len encoded) (y := 16#usize) (by decide))
  change r.val = encoded.val.length % 16 at hrv
  by_cases hz : r = 0#usize
  · have he : encoded.val.length % 16 = 0 := by
      simpa only [hz, show (0#usize).val = 0 by rfl] using hrv.symm
    have ho := h.resolve_left (by simp [he])
    have hov : out.val.length ≠ (Usize.wrapping_mul 2#usize (Slice.len encoded)).val :=
      fun heq => ho (UScalar.val_eq_imp _ _ heq)
    simp only [Usize.wrapping_mul_val_eq] at hov
    simp at hov
    simp [compact.expand_values,hr,hz,lift,hov]
  · have hzv : r.val ≠ 0 := fun he => hz (UScalar.val_eq_imp _ _ he)
    simp [compact.expand_values,hr,hzv]

/-- The pinned decoder succeeds even on a noncanonical compact value.
Canonicality belongs to the later semantic validation, not this expansion. -/
theorem expand_values_noncanonical :
    ∃ encoded out v : Slice U8,
      ¬ canonical (modelBytes encoded) ∧
      compact.expand_values encoded out = .ok (.Ok (),v) ∧
      modelBytes v = expand 1 (modelBytes encoded) := by
  let encoded := Slice.from (List.replicate 16 255#u8) (by simp; scalar_tac)
  let out := Slice.from (List.replicate 32 0#u8) (by simp; scalar_tac)
  obtain ⟨v,hv,hvm⟩ := expand_values_result encoded out 1 (by simp [encoded]) (by simp [out])
  refine ⟨encoded,out,v,?_,hv,hvm⟩
  intro hc
  have h0 := hc.2 0 (by simp [encoded,modelBytes])
  norm_num [encoded,modelBytes,modelByte,slice,little] at h0

#print axioms expand_values_length_reject
#print axioms expand_values_noncanonical
#print axioms chunksExact_positions
#print axioms valueChunks_spec
#print axioms expand_values_result
#print axioms setSlice_fit
#print axioms setSlice_adjacent
#print axioms paddedChunks_length
#print axioms expand_values_loop_result
#print axioms padValue_write
#print axioms padValue_result
#print axioms expand_values_body_factor
end AspisRefine.Parser
