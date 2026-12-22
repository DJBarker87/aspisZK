import Length
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev RangeCall := WorkerScratch24 → Slice U8 → Seed → Usize → Usize →
  Result ((core.result.Result Output verifier.Error) × WorkerScratch24)

private theorem four (n i units : Usize) (len : n = 1024#usize)
    (hi : SUBTREE_LEAVES = .ok i) (hu : n / i = Result.ok units) : units.val = 4 := by
  have size : SUBTREE_LEAVES = .ok 256#usize := by
    unfold SUBTREE_LEAVES SUBTREE_BITS
    simp only [lift,bind_ok]
    have hcast : (UScalar.cast .U32 8#usize).val = 8 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
    change UScalar.shiftLeft 1#usize (UScalar.cast .U32 8#usize) = .ok 256#usize
    unfold UScalar.shiftLeft
    have lt : (UScalar.cast .U32 8#usize).val < UScalarTy.Usize.numBits := by
      rw [hcast]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    simp only [lt,↓reduceIte,Result.ok.injEq]
    apply UScalar.val_eq_imp
    change ((1#usize).bv <<< (UScalar.cast .U32 8#usize).val).toNat = 256
    rw [hcast,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    change 256 < 2 ^ System.Platform.numBits
    cases System.Platform.numBits_eq <;> simp_all
  have eq := Result.ok_injective (hi.symm.trans size)
  rw [len,eq] at hu
  obtain ⟨z,hz,val⟩ := UScalar.div_spec 1024#usize (y := 256#usize) (by decide)
  rw [Result.ok_injective (hu.symm.trans hz),val]
  rfl

def Joins (call : RangeCall) (stride : Nat) := ∀ ws bytes seed (a m b : Usize),
  a.val ≤ m.val → m.val ≤ b.val → ∀ out last,
  call ws bytes seed a b = .ok (.Ok out, last) →
  ∃ mid left right, call ws bytes seed a m = .ok (.Ok left, mid) ∧
    call mid bytes seed m b = .ok (.Ok right, last) ∧ out.val = left.val ++ right.val ∧
    (ws.shared1024.len = 1024#usize → left.val.length = (m.val-a.val)*stride)

theorem c1Join : Joins c1_subtrees_range_24 128 := by
  intro ws bytes seed a m b l r out last run
  unfold c1_subtrees_range_24 at run
  rw [ite_eq_right (show ¬a > b from Nat.not_lt.mpr (Nat.le_trans l r))] at run
  obtain ⟨lim,hlim,run⟩ := returned run
  split at run
  · simp at run
  rename_i okB
  obtain ⟨job,decode,run⟩ := returned run
  cases job with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok job =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      alloc.vec.Vec.with_capacity] at run
    obtain ⟨i,hi,run⟩ := returned run
    obtain ⟨units,hu,run⟩ := returned run
    obtain ⟨z,hz,hend⟩ := returned run
    let n := ws.shared1024.len
    let v := ws.shared1024.lo_pts
    let initial : Block := (ws.dom,ws.c1_leaf_bufs,ws.ch,ws.scratch,ws.block_leaves,
      ws.sub_buf,alloc.vec.Vec.new U8)
    change c1Run i n v seed job n units a b initial = .ok z at hz
    rw [c1Split _ _ _ _ _ _ _ a m b l r] at hz
    obtain ⟨⟨d,u,c,s,w,t,left⟩,first,rest⟩ := returned hz
    obtain ⟨⟨d',u',c',s',w',t',right⟩,second,eq⟩ :=
      c1Pad i n v seed job n units left.val m b r (d,u,c,s,w,t,left)
        (d,u,c,s,w,t,alloc.vec.Vec.new U8)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,by change left.val = left.val ++ []; simp⟩ z rest
    obtain ⟨d2,u2,c2,s2,w2,t2,o⟩ := z
    simp only [blockPad,paired,pad] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,cat⟩ := eq
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    refine ⟨{ ws with dom := d, c1_leaf_bufs := u, ch := c, scratch := s, block_leaves := w, sub_buf := t },left,right,?_,?_,cat,?_⟩
    case refine_3 =>
      intro len
      have e := c1Length _ _ _ _ _ _ _ _ _ l _ _ first
      change left.val.length = 0 + (m.val-a.val)*(units.val*32) at e
      rw [four _ _ _ len hi hu,Nat.zero_add] at e
      exact e
    all_goals
      have okM : ¬m > lim := Nat.not_lt.mpr (Nat.le_trans r (Nat.le_of_not_lt okB))
      have am : ¬a > m := Nat.not_lt.mpr l
      have mb : ¬m > b := Nat.not_lt.mpr r
      simp only [c1_subtrees_range_24,am,mb,okM,okB,ite_false,hlim,bind_ok,decode,
        core.result.Result.Insts.CoreOpsTry.branch,hi,lift,alloc.vec.Vec.with_capacity,
        hu]
      simp only [c1Run,initial,n,v] at first second
      simp only [first,second,bind_ok,uncurry]

#print axioms c1Join

theorem c2Join : Joins c2_subtrees_range_24 128 := by
  intro ws bytes seed a m b l r out last run
  unfold c2_subtrees_range_24 at run
  rw [ite_eq_right (show ¬a > b from Nat.not_lt.mpr (Nat.le_trans l r))] at run
  obtain ⟨lim,hlim,run⟩ := returned run
  split at run
  · simp at run
  rename_i okB
  obtain ⟨job,decode,run⟩ := returned run
  cases job with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok job =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      alloc.vec.Vec.with_capacity] at run
    obtain ⟨i,hi,run⟩ := returned run
    obtain ⟨units,hu,run⟩ := returned run
    obtain ⟨z,hz,hend⟩ := returned run
    let n := ws.shared1024.len
    let v := ws.shared1024.lo_pts
    let initial : Block := (ws.dom,ws.c2_leaf_bufs,ws.ch,ws.scratch,ws.block_leaves,
      ws.sub_buf,alloc.vec.Vec.new U8)
    change c2Run i n v seed job n units a b initial = .ok z at hz
    rw [c2Split _ _ _ _ _ _ _ a m b l r] at hz
    obtain ⟨⟨d,u,c,s,w,t,left⟩,first,rest⟩ := returned hz
    obtain ⟨⟨d',u',c',s',w',t',right⟩,second,eq⟩ :=
      c2Pad i n v seed job n units left.val m b r (d,u,c,s,w,t,left)
        (d,u,c,s,w,t,alloc.vec.Vec.new U8)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,by change left.val = left.val ++ []; simp⟩ z rest
    obtain ⟨d2,u2,c2,s2,w2,t2,o⟩ := z
    simp only [blockPad,paired,pad] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,cat⟩ := eq
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    refine ⟨{ ws with dom := d, c2_leaf_bufs := u, ch := c, scratch := s, block_leaves := w, sub_buf := t },left,right,?_,?_,cat,?_⟩
    case refine_3 =>
      intro len
      have e := c2Length _ _ _ _ _ _ _ _ _ l _ _ first
      change left.val.length = 0 + (m.val-a.val)*(units.val*32) at e
      rw [four _ _ _ len hi hu,Nat.zero_add] at e
      exact e
    all_goals
      have okM : ¬m > lim := Nat.not_lt.mpr (Nat.le_trans r (Nat.le_of_not_lt okB))
      have am : ¬a > m := Nat.not_lt.mpr l
      have mb : ¬m > b := Nat.not_lt.mpr r
      simp only [c2_subtrees_range_24,am,mb,okM,okB,ite_false,hlim,bind_ok,decode,
        core.result.Result.Insts.CoreOpsTry.branch,hi,lift,alloc.vec.Vec.with_capacity,
        hu]
      simp only [c2Run,initial,n,v] at first second
      simp only [first,second,bind_ok,uncurry]

#print axioms c2Join

theorem foldedJoin : Joins folded_subtrees_range_24 32 := by
  intro ws bytes seed a m b l r out last run
  unfold folded_subtrees_range_24 at run
  rw [ite_eq_right (show ¬a > b from Nat.not_lt.mpr (Nat.le_trans l r))] at run
  obtain ⟨lim,hlim,run⟩ := returned run
  split at run
  · simp at run
  rename_i okB
  obtain ⟨job,decode,run⟩ := returned run
  cases job with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok job =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      alloc.vec.Vec.with_capacity] at run
    obtain ⟨fib,hf,run⟩ := returned run
    obtain ⟨⟨final,o⟩,hz,hend⟩ := returned run
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    let active := Usize.wrapping_shr (Usize.wrapping_shr fib 2#u32) (UScalar.cast .U32 SUBTREE_BITS)
    change foldedRun seed job active a b (ws,alloc.vec.Vec.new U8) = .ok (final,o) at hz
    rw [foldedSplit _ _ _ a m b l r] at hz
    obtain ⟨⟨mid,left⟩,first,rest⟩ := returned hz
    obtain ⟨⟨last',right⟩,second,eq⟩ :=
      foldedPad seed job active left.val m b r (mid,left) (mid,alloc.vec.Vec.new U8)
        ⟨rfl,by change left.val = left.val ++ []; simp⟩ _ rest
    simp only [paired,pad] at eq
    obtain ⟨rfl,cat⟩ := eq
    refine ⟨mid,left,right,?_,?_,cat,?_⟩
    case refine_3 =>
      intro _
      have e := foldedLength _ _ _ _ _ l _ _ first
      change left.val.length = 0 + (m.val-a.val)*32 at e
      rwa [Nat.zero_add] at e
    all_goals
      have okM : ¬m > lim := Nat.not_lt.mpr (Nat.le_trans r (Nat.le_of_not_lt okB))
      have am : ¬a > m := Nat.not_lt.mpr l
      have mb : ¬m > b := Nat.not_lt.mpr r
      simp only [foldedRun,active] at first second
      simp only [folded_subtrees_range_24,am,mb,okM,okB,ite_false,hlim,bind_ok,decode,
        core.result.Result.Insts.CoreOpsTry.branch,hf,lift,alloc.vec.Vec.with_capacity,
        first,second,uncurry]

#print axioms foldedJoin
end V2.ClientProof.Interval
