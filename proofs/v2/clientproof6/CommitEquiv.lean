import SerializeRoundtrip
noncomputable section
namespace V2.ClientProof.Interval.Split
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Split (c1Roundtrip c2Roundtrip q1Roundtrip topLeavesRoundtrip)
open V2.ClientProof.Interval (Seed Output inc number more ended returned Total reversals
  c1Start c2Start c1Run c2Run foldedRun c1Success c2Success foldedSuccess
  c1Always c2Always foldedAlways c1Filled c2Filled foldedFilled
  fibres top_leaves_eq subtreeSize blocks groups cutoff)
open V2.ClientProof.Matrix (Range fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option pp.maxSteps 140
set_option linter.unusedSimpArgs false

theorem map_err_ok {T E F O : Type} (inst : core.ops.function.FnOnce F E O) (x : T) (op : F) :
    core.result.Result.map_err inst (core.result.Result.Ok x) op = .ok (core.result.Result.Ok x) := rfl

theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := E) x) =
      .ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

theorem usize_size_gt_2m : 2097152 < UScalar.size UScalarTy.Usize := by
  simp only [UScalar.size, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem top_leaves_bytes_eq : TOP_LEAVES_BYTES_24 = .ok 262144#usize := by
  unfold TOP_LEAVES_BYTES_24
  obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 8192#usize) (y := 32#usize) (by scalar_tac))
  simp only [top_leaves_eq, bind_ok, hz]
  exact congrArg Result.ok (UScalar.eq_of_val_eq ez)

theorem div_2m_1024 : (2097152#usize / 1024#usize : Result Usize) = .ok 2048#usize := by
  obtain ⟨z, hz, ez⟩ := fromSpec (Usize.div_spec (x := 2097152#usize) (y := 1024#usize) (by scalar_tac))
  rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)

theorem q1_packed_bytes_eq : Q1_PACKED_BYTES_24 = .ok 12288#usize := by
  unfold Q1_PACKED_BYTES_24
  have h1 : (3#usize * 256#usize : Result Usize) = .ok 768#usize := by
    obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3#usize) (y := 256#usize) (by scalar_tac))
    rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
  have h2 : (768#usize * 16#usize : Result Usize) = .ok 12288#usize := by
    obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 768#usize) (y := 16#usize) (by scalar_tac))
    rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
  simp only [h1, h2, bind_ok]

theorem filled_top_leaves_len (init : alloc.vec.Vec (Array U8 32#usize))
    (h : aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
      8192#usize (Array.repeat 32#usize 0#u8) = .ok (.Ok init)) :
    init.val.length = 8192 := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, out⟩, _, h⟩ := returned h
  cases r with
  | Err =>
    simp [core.result.Result.map_err,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok _ =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨out1, hres, hok⟩ := returned h
    cases core.result.Result.Ok.inj (Result.ok_injective hok)
    unfold alloc.vec.Vec.resize at hres
    split at hres
    · cases Result.ok_injective hres
      simp [alloc.vec.Vec.from_val, List.resize]; omega
    · obtain ⟨v', _, hres⟩ := returned hres
      cases Result.ok_injective hres
      simp [alloc.vec.Vec.from_val, List.resize]; omega

theorem worker_unpack (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w)) :
    SharedLoPoints.new STREAM_BLOCK = .ok (.Ok w.shared1024) ∧
    w.shared1024.len = 1024#usize ∧
    BlockDomainF5.new 1024#usize = .ok (.Ok w.dom) ∧
    alloc.vec.from_elem core.clone.CloneU8 0#u8 (Usize.wrapping_mul 1024#usize 512#usize) = .ok w.c1_leaf_bufs ∧
    alloc.vec.from_elem core.clone.CloneU8 0#u8 (Usize.wrapping_mul 1024#usize 160#usize) = .ok w.c2_leaf_bufs ∧
    alloc.vec.from_elem core.clone.CloneU8 0#u8 (Usize.wrapping_mul 256#usize 160#usize) = .ok w.folded_leaf_bufs ∧
    (∃ mx v, M31x4.zero = .ok mx ∧
      alloc.vec.from_elem M31x4.Insts.CoreCloneClone mx 1024#usize = .ok v ∧
      w.ch = Array.make 4#usize [v, v, v, v] ∧ w.scratch = v) ∧
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
      (Array.repeat 32#usize 0#u8) 1024#usize = .ok w.block_leaves ∧
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
      (Array.repeat 32#usize 0#u8) 256#usize = .ok w.sub_buf := by
  have hlen := (V2.ClientProof.Workspace.workerTable w hw).2.1
  unfold WorkerScratch24.new at hw
  obtain ⟨s, hs, hw⟩ := returned hw
  cases s with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hw
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hw
    obtain ⟨d, hd, hw⟩ := returned hw
    cases d with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hw
    | Ok d =>
      simp only [bind_ok, lift, V2.ClientProof.Buffer.leaf1, V2.ClientProof.Buffer.leaf2,
        V2.ClientProof.Buffer.foldedWidth, subtreeSize, STREAM_BLOCK] at hw hd
      obtain ⟨u, hu, hw⟩ := returned hw
      obtain ⟨v, hv, hw⟩ := returned hw
      obtain ⟨z, hz, hw⟩ := returned hw
      obtain ⟨mx, hmx, hw⟩ := returned hw
      obtain ⟨a, ha, hw⟩ := returned hw
      obtain ⟨b, hb, hw⟩ := returned hw
      obtain ⟨c, hc, hw⟩ := returned hw
      obtain ⟨e, he, hw⟩ := returned hw
      obtain ⟨sc, hsc, hw⟩ := returned hw
      obtain ⟨bl, hbl, hw⟩ := returned hw
      obtain ⟨sb, hsb, hw⟩ := returned hw
      cases core.result.Result.Ok.inj (Result.ok_injective hw)
      have eb : b = a := Result.ok_injective (hb.symm.trans ha)
      have ec : c = a := Result.ok_injective (hc.symm.trans ha)
      have ee : e = a := Result.ok_injective (he.symm.trans ha)
      have esc : sc = a := Result.ok_injective (hsc.symm.trans ha)
      subst b c e sc
      exact ⟨hs, hlen, hd, hu, hv, hz, ⟨mx, a, hmx, ha, rfl, rfl⟩, hbl, hsb⟩

theorem range_lockstep {A B R : Type} (n : Usize) (proj : B → R)
    (P : Nat → A → B → Prop)
    (f : Range × A → Result (ControlFlow (Range × A) A))
    (g : Range × B → Result (ControlFlow (Range × B) R))
    (step : ∀ i : Usize, i.val < n.val → ∀ a b, P i.val a b →
      ∀ cf, f (⟨i, n⟩, a) = .ok cf →
      ∃ a' b', cf = .cont (⟨inc i, n⟩, a') ∧
        g (⟨i, n⟩, b) = .ok (.cont (⟨inc i, n⟩, b')) ∧ P (i.val + 1) a' b')
    (stopF : ∀ a, f (⟨n, n⟩, a) = .ok (.done a))
    (stopG : ∀ b, g (⟨n, n⟩, b) = .ok (.done (proj b))) :
    ∀ (k : Nat) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      ∀ a b, P i.val a b → ∀ aEnd, loop f (⟨i, n⟩, a) = .ok aEnd →
      ∃ bEnd, loop g (⟨i, n⟩, b) = .ok (proj bEnd) ∧ P n.val aEnd bEnd := by
  intro k
  induction k with
  | zero =>
    intro i hk hi a b hP aEnd hF
    have ein : i = n := UScalar.eq_of_val_eq (by omega)
    subst ein
    rw [loop.eq_1, stopF, bind_ok] at hF
    cases Result.ok_injective hF
    refine ⟨b, ?_, hP⟩
    rw [loop.eq_1, stopG, bind_ok]
  | succ k ih =>
    intro i hk hi a b hP aEnd hF
    have lt : i.val < n.val := by omega
    rw [loop.eq_1] at hF
    obtain ⟨cf, hcf, hrest⟩ := returned hF
    obtain ⟨a', b', rfl, hg, hP'⟩ := step i lt a b hP cf hcf
    dsimp only at hrest
    have hinc : (inc i).val = i.val + 1 := number i n lt
    obtain ⟨bEnd, hbEnd, hPend⟩ := ih (inc i) (by omega) (by omega) a' b' (hinc ▸ hP') aEnd hrest
    refine ⟨bEnd, ?_, hPend⟩
    rw [loop.eq_1, hg, bind_ok]
    exact hbEnd

theorem vec_index_mut_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x back,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (x, back) ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  have hget : v.slice[i]? = some (v.val[i.val]'hi) := List.getElem?_eq_getElem hi
  refine ⟨v.val[i.val]'hi, fun y => { slice := v.slice.set i y }, ?_, fun y => by
    change (v.slice.set i y).val = v.val.set i.val y; simp [Slice.set_val_eq]; rfl⟩
  simp [alloc.vec.Vec.index_mut, Slice.index_mut_usize, Slice.index_usize, hget, Functor.map, bind_ok]

theorem list_clone_u8 (xs : List U8) : List.clone core.clone.CloneU8.clone xs = .ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold List.clone at ih ⊢
    simp [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone, ih, Functor.map, bind_ok]

theorem vec_extend_from_slice_eq (o : Output) (a : Array U8 32#usize)
    (o' : Output)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (Array.to_slice a) = .ok o') :
    o'.val = o.val ++ a.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · rw [list_clone_u8] at h
    simp only [bind_tc_ok] at h
    cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, Array.to_slice]
  · simp at h

theorem flatMap_root_len (xs : List (Array U8 32#usize)) :
    (xs.flatMap (fun a => a.val)).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.val.length = 32 := by simp only [Array.property, UScalar.ofNatCore_val_eq]
    simp [List.flatMap_cons, hx, ih]; omega

theorem flatMap_take_set_append (xs : List (Array U8 32#usize)) (k : Nat) (hk : k < xs.length)
    (root : Array U8 32#usize) :
    ((xs.set k root).take (k + 1)).flatMap (fun a => a.val) =
      (xs.take k).flatMap (fun a => a.val) ++ root.val := by
  have htake : (xs.set k root).take (k + 1) = xs.take k ++ [root] := by
    apply List.ext_getElem?
    intro j
    by_cases h1 : j < k
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take_of_lt h1]
    · by_cases h2 : j = k
      · subst h2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_set_self hk,
          List.getElem?_append_right (by rw [List.length_take]; omega)]
        rw [List.length_take, Nat.min_eq_left (by omega), Nat.sub_self]; rfl
      · rw [List.getElem?_eq_none (by rw [List.length_take, List.length_set]; omega),
          List.getElem?_eq_none (by rw [List.length_append, List.length_take, List.length_singleton]; omega)]
  rw [htake, List.flatMap_append, List.flatMap_singleton]

theorem sid_calc (blk sub : Usize) (hb : blk.val < 2048) (hs : sub.val < 4) :
    (Usize.wrapping_shr
      (Usize.wrapping_add (Usize.wrapping_mul blk 1024#usize) (Usize.wrapping_mul sub 256#usize))
      (UScalar.cast UScalarTy.U32 SUBTREE_BITS)).val = 4 * blk.val + sub.val := by
  have big := usize_size_gt_2m
  have h1 : (Usize.wrapping_mul blk 1024#usize).val = 1024 * blk.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have h2 : (Usize.wrapping_mul sub 256#usize).val = 256 * sub.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have h3 : (Usize.wrapping_add (Usize.wrapping_mul blk 1024#usize) (Usize.wrapping_mul sub 256#usize)).val =
      1024 * blk.val + 256 * sub.val := by
    rw [Usize.wrapping_add_val_eq, h1, h2, Nat.mod_eq_of_lt (by omega)]
  have hcast : (UScalar.cast UScalarTy.U32 SUBTREE_BITS).val = 8 := by
    unfold SUBTREE_BITS
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl
  have hbits : 8 < UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  change (UScalar.wrapping_shr _ _).val = _
  simp only [UScalar.wrapping_shr, UScalar.val]
  change (Usize.wrapping_add (Usize.wrapping_mul blk 1024#usize) (Usize.wrapping_mul sub 256#usize)).val >>>
    ((UScalar.cast UScalarTy.U32 SUBTREE_BITS).val % UScalarTy.Usize.numBits) = 4 * blk.val + sub.val
  rw [h3, hcast, Nat.mod_eq_of_lt hbits, Nat.shiftRight_eq_div_pow]
  omega

theorem c1InnerLockstep (blk : Usize) (hblk : blk.val < 2048)
    (v : alloc.vec.Vec (Array U8 32#usize))
    (sub_buf : alloc.vec.Vec (Array U8 32#usize)) (out : Output)
    (tl : alloc.vec.Vec (Array U8 32#usize)) (htl : tl.val.length = 8192)
    (hout : out.val = (tl.val.take (4 * blk.val)).flatMap (fun a => a.val))
    (sub_buf' : alloc.vec.Vec (Array U8 32#usize)) (out' : Output)
    (hrun : c1_subtrees_range_24_loop0_loop0 256#usize ⟨0#usize, 4#usize⟩ v sub_buf out = .ok (sub_buf', out')) :
    ∃ tl', commit_c1_f5_loop0_loop0 Host.Insts.Aspis_coreDigestDigest32 256#usize
      ⟨0#usize, 4#usize⟩ () true tl v sub_buf (Usize.wrapping_mul blk 1024#usize) = .ok (tl', sub_buf') ∧
      tl'.val.length = 8192 ∧
      out'.val = (tl'.val.take (4 * (blk.val + 1))).flatMap (fun a => a.val) := by
  let P (k : Nat) (a : alloc.vec.Vec (Array U8 32#usize) × Output)
      (b : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
    a.1 = b.2 ∧ b.1.val.length = 8192 ∧
    a.2.val = (b.1.val.take (4 * blk.val + k)).flatMap (fun x => x.val)
  obtain ⟨⟨tl', sb'⟩, hloop, hsb, htl', hout'⟩ := range_lockstep 4#usize id P
    (fun (r, sb, o) => c1_subtrees_range_24_loop0_loop0.body 256#usize v r sb o)
    (fun (r, t, sb) => commit_c1_f5_loop0_loop0.body Host.Insts.Aspis_coreDigestDigest32
      256#usize () true v (Usize.wrapping_mul blk 1024#usize) r t sb)
    (fun sub hsub ⟨sb, o⟩ ⟨t, sb2⟩ ⟨esb, htlen, ho⟩ cf hcf => by
      change sub.val < 4 at hsub
      change sb = sb2 at esb; subst esb
      change t.val.length = 8192 at htlen
      change o.val = (t.val.take (4 * blk.val + sub.val)).flatMap (fun x => x.val) at ho
      simp only [c1_subtrees_range_24_loop0_loop0.body, more sub 4#usize hsub,
        uncurry, lift, bind_ok, alloc.vec.Vec.deref_mut] at hcf
      obtain ⟨s1, hs1, hcf⟩ := returned hcf
      obtain ⟨s2, hs2, hcf⟩ := returned hcf
      obtain ⟨⟨root, s4⟩, hred, hcf⟩ := returned hcf
      obtain ⟨o1, ho1, hcf⟩ := returned hcf
      cases Result.ok_injective hcf
      have eo1 := vec_extend_from_slice_eq o root o1 ho1
      let sid := Usize.wrapping_shr
        (Usize.wrapping_add (Usize.wrapping_mul blk 1024#usize) (Usize.wrapping_mul sub 256#usize))
        (UScalar.cast UScalarTy.U32 SUBTREE_BITS)
      have hsid : sid.val = 4 * blk.val + sub.val := sid_calc blk sub hblk hsub
      obtain ⟨x, back, hmut, hback⟩ := vec_index_mut_usize_eq t sid (by omega)
      refine ⟨(_, o1), (back root, _), rfl, ?_, rfl, ?_, ?_⟩
      · simp only [commit_c1_f5_loop0_loop0.body, more sub 4#usize hsub,
          uncurry, lift, bind_ok, hs1, hs2, hred, alloc.vec.Vec.deref_mut]
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize)) t sid) _ = _
        rw [hmut, bind_ok]; rfl
      · dsimp only; rw [hback, List.length_set]; exact htlen
      · dsimp only; rw [eo1, ho, hback, hsid]
        have hlt : 4 * blk.val + sub.val < t.val.length := by omega
        exact (flatMap_take_set_append t.val (4 * blk.val + sub.val) hlt root).symm)
    (fun ⟨sb, o⟩ => by simp only [c1_subtrees_range_24_loop0_loop0.body, ended, uncurry, bind_ok])
    (fun ⟨t, sb⟩ => by simp only [commit_c1_f5_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
    4 0#usize rfl (Nat.zero_le _) (sub_buf, out) (tl, sub_buf)
    ⟨rfl, htl, by simpa using hout⟩ (sub_buf', out') hrun
  change sub_buf' = sb' at hsb; subst sb'
  exact ⟨tl', hloop, htl', by simpa [Nat.mul_succ] using hout'⟩

theorem c2InnerLockstep (blk : Usize) (hblk : blk.val < 2048)
    (v : alloc.vec.Vec (Array U8 32#usize))
    (sub_buf : alloc.vec.Vec (Array U8 32#usize)) (out : Output)
    (tl : alloc.vec.Vec (Array U8 32#usize)) (htl : tl.val.length = 8192)
    (hout : out.val = (tl.val.take (4 * blk.val)).flatMap (fun a => a.val))
    (sub_buf' : alloc.vec.Vec (Array U8 32#usize)) (out' : Output)
    (hrun : c2_subtrees_range_24_loop0_loop0 256#usize ⟨0#usize, 4#usize⟩ v sub_buf out = .ok (sub_buf', out')) :
    ∃ tl', commit_c2_f5_loop0_loop0 Host.Insts.Aspis_coreDigestDigest32 256#usize
      ⟨0#usize, 4#usize⟩ () true tl v sub_buf (Usize.wrapping_mul blk 1024#usize) = .ok (tl', sub_buf') ∧
      tl'.val.length = 8192 ∧
      out'.val = (tl'.val.take (4 * (blk.val + 1))).flatMap (fun a => a.val) := by
  let P (k : Nat) (a : alloc.vec.Vec (Array U8 32#usize) × Output)
      (b : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
    a.1 = b.2 ∧ b.1.val.length = 8192 ∧
    a.2.val = (b.1.val.take (4 * blk.val + k)).flatMap (fun x => x.val)
  obtain ⟨⟨tl', sb'⟩, hloop, hsb, htl', hout'⟩ := range_lockstep 4#usize id P
    (fun (r, sb, o) => c2_subtrees_range_24_loop0_loop0.body 256#usize v r sb o)
    (fun (r, t, sb) => commit_c2_f5_loop0_loop0.body Host.Insts.Aspis_coreDigestDigest32
      256#usize () true v (Usize.wrapping_mul blk 1024#usize) r t sb)
    (fun sub hsub ⟨sb, o⟩ ⟨t, sb2⟩ ⟨esb, htlen, ho⟩ cf hcf => by
      change sub.val < 4 at hsub
      change sb = sb2 at esb; subst esb
      change t.val.length = 8192 at htlen
      change o.val = (t.val.take (4 * blk.val + sub.val)).flatMap (fun x => x.val) at ho
      simp only [c2_subtrees_range_24_loop0_loop0.body, more sub 4#usize hsub,
        uncurry, lift, bind_ok, alloc.vec.Vec.deref_mut] at hcf
      obtain ⟨s1, hs1, hcf⟩ := returned hcf
      obtain ⟨s2, hs2, hcf⟩ := returned hcf
      obtain ⟨⟨root, s4⟩, hred, hcf⟩ := returned hcf
      obtain ⟨o1, ho1, hcf⟩ := returned hcf
      cases Result.ok_injective hcf
      have eo1 := vec_extend_from_slice_eq o root o1 ho1
      let sid := Usize.wrapping_shr
        (Usize.wrapping_add (Usize.wrapping_mul blk 1024#usize) (Usize.wrapping_mul sub 256#usize))
        (UScalar.cast UScalarTy.U32 SUBTREE_BITS)
      have hsid : sid.val = 4 * blk.val + sub.val := sid_calc blk sub hblk hsub
      obtain ⟨x, back, hmut, hback⟩ := vec_index_mut_usize_eq t sid (by omega)
      refine ⟨(_, o1), (back root, _), rfl, ?_, rfl, ?_, ?_⟩
      · simp only [commit_c2_f5_loop0_loop0.body, more sub 4#usize hsub,
          uncurry, lift, bind_ok, hs1, hs2, hred, alloc.vec.Vec.deref_mut]
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize)) t sid) _ = _
        rw [hmut, bind_ok]; rfl
      · dsimp only; rw [hback, List.length_set]; exact htlen
      · dsimp only; rw [eo1, ho, hback, hsid]
        have hlt : 4 * blk.val + sub.val < t.val.length := by omega
        exact (flatMap_take_set_append t.val (4 * blk.val + sub.val) hlt root).symm)
    (fun ⟨sb, o⟩ => by simp only [c2_subtrees_range_24_loop0_loop0.body, ended, uncurry, bind_ok])
    (fun ⟨t, sb⟩ => by simp only [commit_c2_f5_loop0_loop0.body, ended, uncurry, bind_ok]; rfl)
    4 0#usize rfl (Nat.zero_le _) (sub_buf, out) (tl, sub_buf)
    ⟨rfl, htl, by simpa using hout⟩ (sub_buf', out') hrun
  change sub_buf' = sb' at hsb; subst sb'
  exact ⟨tl', hloop, htl', by simpa [Nat.mul_succ] using hout'⟩

theorem c1_len_of_dec (s : Slice U8) (p : Array (Array (Array M31x4 256#usize) 4#usize) 8#usize)
    (h : deserialize_c1_packed s = .ok (.Ok p)) : s.val.length = 131072 := by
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
  unfold deserialize_c1_packed at h
  simp only [hc1bytes, bind_ok] at h
  split at h
  · simp at h
  · rename_i hne
    simpa [bne] using hne

theorem c2_len_of_dec (s : Slice U8) (p : Array (Array (Array M31x4 256#usize) 4#usize) 3#usize)
    (h : deserialize_c2_packed s = .ok (.Ok p)) : s.val.length = 49152 := by
  have hc2bytes : C2_PACKED_BYTES_24 = .ok 49152#usize := by
    unfold C2_PACKED_BYTES_24
    have h1 : (3#usize * 4#usize : Result Usize) = .ok 12#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3#usize) (y := 4#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h2 : (12#usize * 256#usize : Result Usize) = .ok 3072#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 12#usize) (y := 256#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    have h3 : (3072#usize * 16#usize : Result Usize) = .ok 49152#usize := by
      obtain ⟨z, hz, ez⟩ := fromSpec (Usize.mul_spec (x := 3072#usize) (y := 16#usize) (by scalar_tac))
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq ez)
    simp only [h1, h2, h3, bind_ok]
  unfold deserialize_c2_packed at h
  simp only [hc2bytes, bind_ok] at h
  split at h
  · simp at h
  · rename_i hne
    simpa [bne] using hne

theorem q1_len_of_dec (s : Slice U8) (p : Array (Array M31x4 256#usize) 3#usize)
    (h : deserialize_q1_packed s = .ok (.Ok p)) : s.val.length = 12288 := by
  unfold deserialize_q1_packed at h
  simp only [q1_packed_bytes_eq, bind_ok] at h
  split at h
  · simp at h
  · rename_i hne
    simpa [bne] using hne

theorem c1CommitEquiv (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (b : Decoding.Base) (d : Decoding.Q) (salt : Seed) :
    (do
      let bytes ← serialize_c1_packed b d
      let (res, _) ← c1_subtrees_range_24 w bytes.deref salt 0#usize 2048#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_c1_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 b d salt := by
  obtain ⟨bytes, packed, hser, hdec, hpacked⟩ := c1Roundtrip Host.Insts.Aspis_coreDigestDigest32 b d
  obtain ⟨_, hshLen, hdom, hc1b, _, _, ⟨mx, chv, hmx, hchv, hch, hscr⟩, hbl, hsb⟩ := worker_unpack w hw
  have hsucc := c1Success hash w hw bytes.deref salt
    ⟨c1_len_of_dec _ _ hdec, c1Filled w hw bytes.deref salt calls (c1Always calls w hw bytes.deref salt)⟩ 2048#usize (le_refl _)
  obtain ⟨out, last, hwork, _, _⟩ := hsucc
  have hwork' := hwork
  unfold c1_subtrees_range_24 at hwork'
  have hlo : ¬ (0#usize > 2048#usize) := by decide
  have hhi : ¬ (2048#usize > 2048#usize) := by decide
  simp only [hlo, hhi, ite_false, blocks, bind_ok, hdec,
    core.result.Result.Insts.CoreOpsTry.branch, lift, alloc.vec.Vec.with_capacity,
    subtreeSize, hshLen, groups] at hwork'
  obtain ⟨⟨dE, uE, cE, sE, lE, tE, oE⟩, hloop1, hend1⟩ := returned hwork'
  have eo : oE = out := by
    simp only [uncurry, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hend1
    exact hend1.1
  subst oE
  have hbytesLen : out.val.length = 262144 := by
    have hl := V2.ClientProof.Interval.c1Length 256#usize 1024#usize w.shared1024.lo_pts salt
      packed 1024#usize 4#usize 0#usize 2048#usize (Nat.zero_le _) (c1Start w) _ hloop1
    simpa [c1Start, alloc.vec.Vec.new] using hl
  have hlenNe : (Slice.len out.deref != 262144#usize) = false := by
    have : Slice.len out.deref = 262144#usize := UScalar.eq_of_val_eq (by
      simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, hbytesLen]; rfl)
    rw [this]; decide
  unfold commit_c1_f5
  simp only [hser, hwork, bind_ok, hpacked, top_leaves_eq, uncurry,
    deserialize_top_leaves, top_leaves_bytes_eq, hlenNe, Bool.false_eq_true, ite_false]
  generalize hfill : aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
    8192#usize (Array.repeat 32#usize 0#u8) = fillRes
  cases fillRes with
  | div => simp only [bind_div]
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | ret r =>
    cases r with
    | Err e =>
      simp [core.result.Result.map_err,
        deserialize_top_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok init =>
      have hinitLen := filled_top_leaves_len init hfill
      simp only [map_err_ok, branch_ok, bind_ok,
        subtreeSize, hshLen, groups, fibres, div_2m_1024, hdom,
        V2.ClientProof.Buffer.leaf1, lift, hc1b, hmx, hchv, hbl, hsb]
      let P (k : Nat)
          (a : BlockDomainF5 × Output × Array (alloc.vec.Vec M31x4) 4#usize × alloc.vec.Vec M31x4 ×
            alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize) × Output)
          (b : alloc.vec.Vec (Array U8 32#usize) × BlockDomainF5 × Output ×
            Array (alloc.vec.Vec M31x4) 4#usize × alloc.vec.Vec M31x4 ×
            alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
        a.1 = b.2.1 ∧ a.2.1 = b.2.2.1 ∧ a.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.2.1 ∧
        a.2.2.2.2.1 = b.2.2.2.2.2.1 ∧ a.2.2.2.2.2.1 = b.2.2.2.2.2.2 ∧
        b.1.val.length = 8192 ∧
        a.2.2.2.2.2.2.val = (b.1.val.take (4 * k)).flatMap (fun x => x.val)
      obtain ⟨⟨tlEnd, _, _, _, _, _, _⟩, hloop2, _, _, _, _, _, _, htlLen, htlOut⟩ := range_lockstep 2048#usize Prod.fst P
        (fun (r, bdf, v1, a, v2, v3, v4, o) =>
          c1_subtrees_range_24_loop0.body 256#usize 1024#usize w.shared1024.lo_pts salt packed
            1024#usize 4#usize r bdf v1 a v2 v3 v4 o)
        (fun (r, tl, dom, lb, ch, sc, bl, sb) =>
          commit_c1_f5_loop0.body Host.Insts.Aspis_coreDigestDigest32 256#usize () true
            1024#usize w.shared1024.lo_pts salt packed 1024#usize 4#usize r tl dom lb ch sc bl sb)
        (fun blk hblk ⟨bdf, v1, ch, v2, v3, v4, o⟩ ⟨tl, dom, lb, ch2, sc, bl, sb⟩
            ⟨e1, e2, e3, e4, e5, e6, htlen, ho⟩ cf hcf => by
          change blk.val < 2048 at hblk
          dsimp only at e1 e2 e3 e4 e5 e6 htlen ho
          subst e1 e2 e3 e4 e5 e6
          simp only [c1_subtrees_range_24_loop0.body, more blk 2048#usize hblk,
            uncurry, lift, bind_ok] at hcf
          obtain ⟨⟨bdf1, s3, a1, s4, s5⟩, henc, hcf⟩ := returned hcf
          obtain ⟨⟨v8, o1⟩, hinner, hcf⟩ := returned hcf
          cases Result.ok_injective hcf
          obtain ⟨tl1, hinner2, htl1Len, ho1⟩ :=
            c1InnerLockstep blk hblk _ v4 o tl htlen ho v8 o1 hinner
          refine ⟨_, (tl1, bdf1, (alloc.vec.Vec.deref_mut v1).2 s3, a1,
              (alloc.vec.Vec.deref_mut v2).2 s4, (alloc.vec.Vec.deref_mut v3).2 s5, v8),
            rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, htl1Len, ho1⟩
          simp only [commit_c1_f5_loop0.body, more blk 2048#usize hblk,
            uncurry, lift, bind_ok, henc, hinner2])
        (fun _ => by simp only [c1_subtrees_range_24_loop0.body, ended, uncurry, bind_ok])
        (fun _ => by simp only [commit_c1_f5_loop0.body, ended, uncurry, bind_ok])
        2048 0#usize rfl (Nat.zero_le _)
        (w.dom, w.c1_leaf_bufs, w.ch, w.scratch, w.block_leaves, w.sub_buf, alloc.vec.Vec.new U8)
        (init, w.dom, w.c1_leaf_bufs, w.ch, w.scratch, w.block_leaves, w.sub_buf)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, hinitLen, by simp [alloc.vec.Vec.new]⟩
        (dE, uE, cE, sE, lE, tE, out) hloop1
      change tlEnd.val.length = 8192 at htlLen
      have htlOut' : out.val = tlEnd.val.flatMap (fun x => x.val) := by
        change out.val = (tlEnd.val.take (4 * 2048)).flatMap (fun x => x.val) at htlOut
        rw [htlOut, List.take_of_length_le (by omega)]
      have hrt := topLeavesRoundtrip tlEnd htlLen out htlOut' init hinitLen
      have hloop2' : commit_c1_f5_loop0 Host.Insts.Aspis_coreDigestDigest32 256#usize
          ⟨0#usize, 2048#usize⟩ () true 1024#usize w.shared1024.lo_pts salt packed init
          1024#usize 4#usize w.dom w.c1_leaf_bufs (Array.make 4#usize [chv, chv, chv, chv])
          chv w.block_leaves w.sub_buf = .ok tlEnd := by
        rw [← hch, ← hscr]; exact hloop2
      simp only [hrt, hloop2', bind_ok]; rfl

theorem c2CommitEquiv (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (h1 h2 : Decoding.Q) (salt : Seed) :
    (do
      let bytes ← serialize_c2_packed h1 h2
      let (res, _) ← c2_subtrees_range_24 w bytes.deref salt 0#usize 2048#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_c2_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 h1 h2 salt := by
  obtain ⟨bytes, packed, hser, hdec, hpacked⟩ := c2Roundtrip Host.Insts.Aspis_coreDigestDigest32 h1 h2
  obtain ⟨_, hshLen, hdom, _, hc2b, _, ⟨mx, chv, hmx, hchv, hch, hscr⟩, hbl, hsb⟩ := worker_unpack w hw
  have hsucc := c2Success hash w hw bytes.deref salt
    ⟨c2_len_of_dec _ _ hdec, c2Filled w hw bytes.deref salt calls (c2Always calls w hw bytes.deref salt)⟩ 2048#usize (le_refl _)
  obtain ⟨out, last, hwork, _, _⟩ := hsucc
  have hwork' := hwork
  unfold c2_subtrees_range_24 at hwork'
  have hlo : ¬ (0#usize > 2048#usize) := by decide
  have hhi : ¬ (2048#usize > 2048#usize) := by decide
  simp only [hlo, hhi, ite_false, blocks, bind_ok, hdec,
    core.result.Result.Insts.CoreOpsTry.branch, lift, alloc.vec.Vec.with_capacity,
    subtreeSize, hshLen, groups] at hwork'
  obtain ⟨⟨dE, uE, cE, sE, lE, tE, oE⟩, hloop1, hend1⟩ := returned hwork'
  have eo : oE = out := by
    simp only [uncurry, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hend1
    exact hend1.1
  subst oE
  have hbytesLen : out.val.length = 262144 := by
    have hl := V2.ClientProof.Interval.c2Length 256#usize 1024#usize w.shared1024.lo_pts salt
      packed 1024#usize 4#usize 0#usize 2048#usize (Nat.zero_le _) (c2Start w) _ hloop1
    simpa [c2Start, alloc.vec.Vec.new] using hl
  have hlenNe : (Slice.len out.deref != 262144#usize) = false := by
    have : Slice.len out.deref = 262144#usize := UScalar.eq_of_val_eq (by
      simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, hbytesLen]; rfl)
    rw [this]; decide
  unfold commit_c2_f5
  simp only [hser, hwork, bind_ok, hpacked, top_leaves_eq, uncurry,
    deserialize_top_leaves, top_leaves_bytes_eq, hlenNe, Bool.false_eq_true, ite_false]
  generalize hfill : aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
    8192#usize (Array.repeat 32#usize 0#u8) = fillRes
  cases fillRes with
  | div => simp only [bind_div]
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | ret r =>
    cases r with
    | Err e =>
      simp [core.result.Result.map_err,
        deserialize_top_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok init =>
      have hinitLen := filled_top_leaves_len init hfill
      simp only [map_err_ok, branch_ok, bind_ok,
        subtreeSize, hshLen, groups, fibres, div_2m_1024, hdom,
        V2.ClientProof.Buffer.leaf2, lift, hc2b, hmx, hchv, hbl, hsb]
      let P (k : Nat)
          (a : BlockDomainF5 × Output × Array (alloc.vec.Vec M31x4) 4#usize × alloc.vec.Vec M31x4 ×
            alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize) × Output)
          (b : alloc.vec.Vec (Array U8 32#usize) × BlockDomainF5 × Output ×
            Array (alloc.vec.Vec M31x4) 4#usize × alloc.vec.Vec M31x4 ×
            alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
        a.1 = b.2.1 ∧ a.2.1 = b.2.2.1 ∧ a.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.2.1 ∧
        a.2.2.2.2.1 = b.2.2.2.2.2.1 ∧ a.2.2.2.2.2.1 = b.2.2.2.2.2.2 ∧
        b.1.val.length = 8192 ∧
        a.2.2.2.2.2.2.val = (b.1.val.take (4 * k)).flatMap (fun x => x.val)
      obtain ⟨⟨tlEnd, _, _, _, _, _, _⟩, hloop2, _, _, _, _, _, _, htlLen, htlOut⟩ := range_lockstep 2048#usize Prod.fst P
        (fun (r, bdf, v1, a, v2, v3, v4, o) =>
          c2_subtrees_range_24_loop0.body 256#usize 1024#usize w.shared1024.lo_pts salt packed
            1024#usize 4#usize r bdf v1 a v2 v3 v4 o)
        (fun (r, tl, dom, lb, ch, sc, bl, sb) =>
          commit_c2_f5_loop0.body Host.Insts.Aspis_coreDigestDigest32 256#usize () true
            1024#usize w.shared1024.lo_pts salt packed 1024#usize 4#usize r tl dom lb ch sc bl sb)
        (fun blk hblk ⟨bdf, v1, ch, v2, v3, v4, o⟩ ⟨tl, dom, lb, ch2, sc, bl, sb⟩
            ⟨e1, e2, e3, e4, e5, e6, htlen, ho⟩ cf hcf => by
          change blk.val < 2048 at hblk
          dsimp only at e1 e2 e3 e4 e5 e6 htlen ho
          subst e1 e2 e3 e4 e5 e6
          simp only [c2_subtrees_range_24_loop0.body, more blk 2048#usize hblk,
            uncurry, lift, bind_ok] at hcf
          obtain ⟨⟨bdf1, s3, a1, s4, s5⟩, henc, hcf⟩ := returned hcf
          obtain ⟨⟨v8, o1⟩, hinner, hcf⟩ := returned hcf
          cases Result.ok_injective hcf
          obtain ⟨tl1, hinner2, htl1Len, ho1⟩ :=
            c2InnerLockstep blk hblk _ v4 o tl htlen ho v8 o1 hinner
          refine ⟨_, (tl1, bdf1, (alloc.vec.Vec.deref_mut v1).2 s3, a1,
              (alloc.vec.Vec.deref_mut v2).2 s4, (alloc.vec.Vec.deref_mut v3).2 s5, v8),
            rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, htl1Len, ho1⟩
          simp only [commit_c2_f5_loop0.body, more blk 2048#usize hblk,
            uncurry, lift, bind_ok, henc, hinner2])
        (fun _ => by simp only [c2_subtrees_range_24_loop0.body, ended, uncurry, bind_ok])
        (fun _ => by simp only [commit_c2_f5_loop0.body, ended, uncurry, bind_ok])
        2048 0#usize rfl (Nat.zero_le _)
        (w.dom, w.c2_leaf_bufs, w.ch, w.scratch, w.block_leaves, w.sub_buf, alloc.vec.Vec.new U8)
        (init, w.dom, w.c2_leaf_bufs, w.ch, w.scratch, w.block_leaves, w.sub_buf)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, hinitLen, by simp [alloc.vec.Vec.new]⟩
        (dE, uE, cE, sE, lE, tE, out) hloop1
      change tlEnd.val.length = 8192 at htlLen
      have htlOut' : out.val = tlEnd.val.flatMap (fun x => x.val) := by
        change out.val = (tlEnd.val.take (4 * 2048)).flatMap (fun x => x.val) at htlOut
        rw [htlOut, List.take_of_length_le (by omega)]
      have hrt := topLeavesRoundtrip tlEnd htlLen out htlOut' init hinitLen
      have hloop2' : commit_c2_f5_loop0 Host.Insts.Aspis_coreDigestDigest32 256#usize
          ⟨0#usize, 2048#usize⟩ () true 1024#usize w.shared1024.lo_pts salt packed init
          1024#usize 4#usize w.dom w.c2_leaf_bufs (Array.make 4#usize [chv, chv, chv, chv])
          chv w.block_leaves w.sub_buf = .ok tlEnd := by
        rw [← hch, ← hscr]; exact hloop2
      simp only [hrt, hloop2', bind_ok]; rfl

theorem pack_folded_eq (w0 w1 w2 w3 : alloc.vec.Vec M31x4) (buf : Output) :
    pack_folded (Array.make 4#usize [w0, w1, w2, w3]) buf =
    commit_folded_g_loop0_loop0 160#usize ⟨0#usize, 256#usize⟩ w0 w1 w2 buf := by
  have hinner (k base : Usize) (b0 : Output) :
      pack_folded_loop0_loop0 ⟨0#usize, 4#usize⟩ (Array.make 4#usize [w0, w1, w2, w3]) b0 k base =
      commit_folded_g_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ w0 w1 w2 b0 k base := by
    unfold pack_folded_loop0_loop0 commit_folded_g_loop0_loop0_loop0
    congr 1
    funext ⟨iter, b⟩
    dsimp only
    unfold pack_folded_loop0_loop0.body commit_folded_g_loop0_loop0_loop0.body
    congr 1
    funext ⟨o, iter1⟩
    cases o with
    | none => rfl
    | some s =>
      have hi0 : Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 0#usize = .ok w0 := rfl
      have hi1 : Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 1#usize = .ok w1 := rfl
      have hi2 : Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 2#usize = .ok w2 := rfl
      simp only [lift, bind_ok, hi0, hi1, hi2]
  unfold pack_folded pack_folded_loop0 commit_folded_g_loop0_loop0
  simp only [subtreeSize, bind_ok]
  congr 1
  funext ⟨iter, b⟩
  dsimp only
  unfold pack_folded_loop0.body commit_folded_g_loop0_loop0.body
  congr 1
  funext ⟨o, iter1⟩
  cases o with
  | none => rfl
  | some k =>
    simp only [V2.ClientProof.Buffer.foldedWidth, lift, bind_ok, hinner]

theorem foldedCommitEquiv (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (q1 : Slice aspis_core.field.decic.Decic) (salt : Seed) :
    (do
      let bytes ← serialize_q1_packed q1
      let (res, _) ← folded_subtrees_range_24 w bytes.deref salt 0#usize 8192#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_folded_g Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 q1 salt := by
  unfold serialize_q1_packed commit_folded_g
  generalize hpack : pack_q1_g_coeffs q1 = pkRes
  cases pkRes with
  | div => simp only [bind_div]
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | ret packed =>
    simp only [bind_ok, q1_packed_bytes_eq]
    obtain ⟨bytes, hser, hdec⟩ := q1Roundtrip packed
    obtain ⟨_, hshLen, hdom, _, _, hfb, ⟨mx, chv, hmx, hchv, hch, hscr⟩, _, hsb⟩ := worker_unpack w hw
    have hsucc := foldedSuccess hash w hw bytes.deref salt
      ⟨q1_len_of_dec _ _ hdec, foldedFilled w hw bytes.deref salt calls (foldedAlways calls w hw bytes.deref salt)⟩ 8192#usize (le_refl _)
    obtain ⟨out, last, hwork, _, _⟩ := hsucc
    have hwork' := hwork
    unfold folded_subtrees_range_24 at hwork'
    have hlo : ¬ (0#usize > 8192#usize) := by decide
    have hhi : ¬ (8192#usize > 8192#usize) := by decide
    simp only [hlo, hhi, ite_false, top_leaves_eq, bind_ok, hdec,
      core.result.Result.Insts.CoreOpsTry.branch, lift, alloc.vec.Vec.with_capacity,
      fibres] at hwork'
    obtain ⟨⟨wsE, oE⟩, hloop1, hend1⟩ := returned hwork'
    have eo : oE = out := by
      simp only [uncurry, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hend1
      exact hend1.1
    subst oE
    have hbytesLen : out.val.length = 262144 := by
      have hl := V2.ClientProof.Interval.foldedLength salt packed (cutoff 2097152#usize)
        0#usize 8192#usize (Nat.zero_le _) (w, alloc.vec.Vec.new U8) _ hloop1
      simpa [alloc.vec.Vec.new] using hl
    have hlenNe : (Slice.len out.deref != 262144#usize) = false := by
      have : Slice.len out.deref = 262144#usize := UScalar.eq_of_val_eq (by
        simp only [Slice.len, alloc.vec.Vec.deref, Slice.from_val, hbytesLen]; rfl)
      rw [this]; decide
    simp only [hser, hwork, bind_ok, top_leaves_eq, uncurry,
      deserialize_top_leaves, top_leaves_bytes_eq, hlenNe, Bool.false_eq_true, ite_false]
    generalize hfill : aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
      8192#usize (Array.repeat 32#usize 0#u8) = fillRes
    cases fillRes with
    | div => simp only [bind_div]
    | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
    | ret r =>
      cases r with
      | Err e =>
        simp [core.result.Result.map_err,
          deserialize_top_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok init =>
        have hinitLen := filled_top_leaves_len init hfill
        simp only [map_err_ok, branch_ok, bind_ok,
          fibres, lift, hshLen, hdom, hmx, hchv, subtreeSize,
          V2.ClientProof.Buffer.foldedWidth, hfb, hsb]
        let P (k : Nat) (a : WorkerScratch24 × Output)
            (b : alloc.vec.Vec (Array U8 32#usize) × BlockDomainF5 ×
              alloc.vec.Vec M31x4 × alloc.vec.Vec M31x4 × alloc.vec.Vec M31x4 ×
              alloc.vec.Vec M31x4 × Output × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
          a.1.shared1024 = w.shared1024 ∧
          a.1.dom = b.2.1 ∧
          a.1.ch = Array.make 4#usize [b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, chv] ∧
          a.1.scratch = b.2.2.2.2.2.1 ∧
          a.1.folded_leaf_bufs = b.2.2.2.2.2.2.1 ∧
          a.1.sub_buf = b.2.2.2.2.2.2.2 ∧
          b.1.val.length = 8192 ∧
          a.2.val = (b.1.val.take k).flatMap (fun x => x.val)
        obtain ⟨⟨tlEnd, _, _, _, _, _, _, _⟩, hloop2, _, _, _, _, _, _, htlLen, htlOut⟩ := range_lockstep 8192#usize Prod.fst P
          (fun (r, ws, o) =>
            folded_subtrees_range_24_loop.body salt packed (cutoff 2097152#usize) r ws o)
          (fun (r, tl, dom, w0, w1, w2, sc, lb, sb) =>
            commit_folded_g_loop0.body Host.Insts.Aspis_coreDigestDigest32 256#usize 160#usize
              () true 1024#usize w.shared1024.lo_pts salt packed (cutoff 2097152#usize)
              (Array.repeat 160#usize 0#u8) r tl dom w0 w1 w2 sc lb sb)
          (fun sid hsid ⟨ws, o⟩ ⟨tl, dom, w0, w1, w2, sc, lb, sb⟩
              ⟨esh, edom, ech, esc, elb, esb, htlen, ho⟩ cf hcf => by
            change sid.val < 8192 at hsid
            dsimp only at esh edom ech esc elb esb htlen ho
            simp only [folded_subtrees_range_24_loop.body, more sid 8192#usize hsid,
              uncurry, lift, bind_ok] at hcf
            obtain ⟨x, back, hmut, hback⟩ := vec_index_mut_usize_eq tl sid (by omega)
            obtain ⟨⟨bdfR, vR, aR, v1R, v2R⟩, hbr, hcf⟩ := returned hcf
            obtain ⟨⟨root, sEnd⟩, hred, hcf⟩ := returned (by
              simpa only [uncurry, lift, bind_ok, alloc.vec.Vec.deref_mut] using hcf)
            obtain ⟨o1, ho1, hcf⟩ := returned hcf
            cases Result.ok_injective hcf
            have eo1 := vec_extend_from_slice_eq o root o1 ho1
            by_cases hact : sid < cutoff 2097152#usize
            · simp only [hact, ite_true, edom, esh, ech, esc, elb, esb] at hbr
              obtain ⟨bdf1, hfillB, hbr⟩ := returned hbr
              obtain ⟨a1, ha1, hbr⟩ := returned hbr
              have hm0 : Array.index_mut_usize (Array.make 4#usize [w0, w1, w2, chv]) 0#usize =
                  .ok (w0, fun v => Array.make 4#usize [v, w1, w2, chv]) := by
                simp [Array.index_mut_usize, Array.index_usize]; rfl
              obtain ⟨⟨s2, s3⟩, hev0, hbr⟩ := returned (by
                simpa only [hm0, lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry] using hbr)
              obtain ⟨a2, ha2, hbr⟩ := returned hbr
              have hm1 : Array.index_mut_usize (Array.make 4#usize [⟨s2⟩, w1, w2, chv]) 1#usize =
                  .ok (w1, fun v => Array.make 4#usize [⟨s2⟩, v, w2, chv]) := by
                simp [Array.index_mut_usize, Array.index_usize]; rfl
              obtain ⟨⟨s6, s7⟩, hev1, hbr⟩ := returned (by
                simpa only [hm1, lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry] using hbr)
              obtain ⟨a4, ha4, hbr⟩ := returned hbr
              have hm2 : Array.index_mut_usize (Array.make 4#usize [⟨s2⟩, ⟨s6⟩, w2, chv]) 2#usize =
                  .ok (w2, fun v => Array.make 4#usize [⟨s2⟩, ⟨s6⟩, v, chv]) := by
                simp [Array.index_mut_usize, Array.index_usize]; rfl
              obtain ⟨⟨s10, s11⟩, hev2, hbr⟩ := returned (by
                simpa only [hm2, lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry] using hbr)
              obtain ⟨v11, hpf, hbr⟩ := returned hbr
              obtain ⟨s14, hhash, hbr⟩ := returned hbr
              cases Result.ok_injective hbr
              have hpf2 := (pack_folded_eq ⟨s2⟩ ⟨s6⟩ ⟨s10⟩ chv lb).symm.trans hpf
              refine ⟨_, (back root, bdfR, ⟨s2⟩, ⟨s6⟩, ⟨s10⟩, ⟨s11⟩, vR, ⟨sEnd⟩),
                rfl, ?_, esh, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
              · have hshEq : ({ len := 1024#usize, lo_pts := w.shared1024.lo_pts } : SharedLoPoints) = w.shared1024 := by
                  cases hs : w.shared1024; simp only [hs] at hshLen ⊢; rw [hshLen]
                simp only [commit_folded_g_loop0.body, more sid 8192#usize hsid,
                  uncurry, lift, bind_ok, hact, ite_true, hshEq, hfillB, ha1, hev0,
                  ha2, hev1, ha4, hev2, hpf2, hhash, hred, hmut, alloc.vec.Vec.deref_mut]
              · dsimp only; rw [hback, List.length_set]; exact htlen
              · dsimp only; rw [eo1, ho, hback]
                exact (flatMap_take_set_append tl.val sid.val (by omega) root).symm
            · simp only [hact, ite_false, esb, lift, bind_ok, alloc.vec.Vec.deref_mut] at hbr
              obtain ⟨s1, hhash, hbr⟩ := returned hbr
              cases Result.ok_injective hbr
              refine ⟨_, (back root, dom, w0, w1, w2, sc, lb, ⟨sEnd⟩),
                rfl, ?_, esh, edom, ech, esc, elb, rfl, ?_, ?_⟩
              · simp only [commit_folded_g_loop0.body, more sid 8192#usize hsid,
                  uncurry, lift, bind_ok, hact, ite_false, ite_true, hhash, hred, hmut,
                  alloc.vec.Vec.deref_mut]
              · dsimp only; rw [hback, List.length_set]; exact htlen
              · dsimp only; rw [eo1, ho, hback]
                exact (flatMap_take_set_append tl.val sid.val (by omega) root).symm)
          (fun _ => by simp only [folded_subtrees_range_24_loop.body, ended, uncurry, bind_ok])
          (fun _ => by simp only [commit_folded_g_loop0.body, ended, uncurry, bind_ok])
          8192 0#usize rfl (Nat.zero_le _)
          (w, alloc.vec.Vec.new U8)
          (init, w.dom, chv, chv, chv, chv, w.folded_leaf_bufs, w.sub_buf)
          ⟨rfl, rfl, hch, hscr, rfl, rfl, hinitLen, by simp [alloc.vec.Vec.new]⟩
          (wsE, out) hloop1
        change tlEnd.val.length = 8192 at htlLen
        have htlOut' : out.val = tlEnd.val.flatMap (fun x => x.val) := by
          change out.val = (tlEnd.val.take 8192).flatMap (fun x => x.val) at htlOut
          rw [htlOut, List.take_of_length_le (by omega)]
        have hrt := topLeavesRoundtrip tlEnd htlLen out htlOut' init hinitLen
        have hloop2' : commit_folded_g_loop0 Host.Insts.Aspis_coreDigestDigest32 256#usize 160#usize
            ⟨0#usize, 8192#usize⟩ () true 1024#usize w.shared1024.lo_pts salt packed init
            (Usize.wrapping_shr (Usize.wrapping_shr 2097152#usize 2#u32) (UScalar.cast UScalarTy.U32 SUBTREE_BITS))
            w.dom chv chv chv chv w.folded_leaf_bufs w.sub_buf
            (Array.repeat 160#usize 0#u8) = .ok tlEnd := hloop2
        simp only [hrt, hloop2', bind_ok]; rfl

#print axioms c1CommitEquiv
#print axioms c2CommitEquiv
#print axioms foldedCommitEquiv
end V2.ClientProof.Interval.Split
