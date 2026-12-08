import R2LAttemptCGuard4Family

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

abbrev FoldVector := Array aspis_core.field.M31 256#usize
abbrev FoldBasisTable := Array FoldVector 88#usize

def foldBasisInnerAction (node : aspis_core.field.M31) (n : Usize)
    (v : FoldVector) (k : Usize) : Result FoldVector := do
  let m ← Array.index_usize v k
  let m1 ← aspis_core.field.M31.mul m node
  Array.update v (Usize.wrapping_add n k) m1

theorem guard4_fold_basis_inner_body_spec (node : aspis_core.field.M31)
    (n : Usize) (v : FoldVector) (k : Usize) :
    prover.guard4.fold_basis_loop0_loop0.body node n v k =
      indexedStep n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (foldBasisInnerAction node n) v k := by
  by_cases entered : k < n
  · simp only [prover.guard4.fold_basis_loop0_loop0.body, indexedStep,
      foldBasisInnerAction, entered, show k.val < n.val from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard4.fold_basis_loop0_loop0.body, indexedStep,
      entered, show ¬k.val < n.val from entered, ite_false]

theorem guard4_fold_basis_inner_loop_spec (platform : I1.PlatformWord64)
    (node : aspis_core.field.M31) (v : FoldVector) (n : Usize) (hn : n.val ≤ 65535) (k : Usize) :
    prover.guard4.fold_basis_loop0_loop0 node v n k =
      indexedModel n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (foldBasisInnerAction node n) (n.val - k.val) v k := by
  unfold prover.guard4.fold_basis_loop0_loop0
  simp only [guard4_fold_basis_inner_body_spec]
  exact indexed_loop_spec n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (foldBasisInnerAction node n) (indexed_usize_progress platform n.val hn) v k

def foldBasisOuterAction (node : aspis_core.field.M31) (v : FoldVector) (n : Usize) :
    Result (aspis_core.field.M31 × FoldVector) := do
  let v1 ← indexedModel n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (foldBasisInnerAction node n) n.val v 0#usize
  let m ← aspis_core.field.M31.mul node node
  let m1 ← aspis_core.field.M31.double m
  let node1 ← aspis_core.field.M31.sub m1 aspis_core.field.M31.ONE
  ok (node1, v1)

theorem guard4_fold_basis_outer_body_spec (platform : I1.PlatformWord64)
    (node : aspis_core.field.M31) (v : FoldVector) (n : Usize) :
    prover.guard4.fold_basis_loop0.body node v n =
      if n.val < 256 then do
        let (node1, v1) ← foldBasisOuterAction node v n
        ok (ControlFlow.cont (node1, v1, Usize.wrapping_mul n 2#usize))
      else ok (ControlFlow.done v) := by
  by_cases entered : n < 256#usize
  · have hn : n.val ≤ 65535 := by
      have hlt : n.val < 256 := entered
      omega
    simp only [prover.guard4.fold_basis_loop0.body, foldBasisOuterAction,
      entered, show n.val < 256 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    rw [guard4_fold_basis_inner_loop_spec platform node v n hn 0#usize]
    simp only [show n.val - (0#usize).val = n.val from by change n.val - 0 = n.val; omega]
    apply congrArg (fun f => indexedModel n.val (fun i : Usize => i.val)
      (fun i => Usize.wrapping_add i 1#usize) (foldBasisInnerAction node n) n.val v 0#usize >>= f)
    funext v1
    apply congrArg (fun f => aspis_core.field.M31.mul node node >>= f)
    funext m
    apply congrArg (fun f => aspis_core.field.M31.double m >>= f)
    funext m1
    apply congrArg (fun f => aspis_core.field.M31.sub m1 aspis_core.field.M31.ONE >>= f)
    funext node1
    rfl
  · simp only [prover.guard4.fold_basis_loop0.body,
      entered, show ¬n.val < 256 from entered, ite_false]

def foldBasisOuterModel : Nat → aspis_core.field.M31 → FoldVector → Usize → Result FoldVector
  | 0, _, v, _ => ok v
  | fuel + 1, node, v, n =>
    if n.val < 256 then do
      let (node1, v1) ← foldBasisOuterAction node v n
      foldBasisOuterModel fuel node1 v1 (Usize.wrapping_mul n 2#usize)
    else ok v

theorem fold_basis_outer_loop_step (platform : I1.PlatformWord64)
    (node : aspis_core.field.M31) (v : FoldVector) (n : Usize) :
    prover.guard4.fold_basis_loop0 node v n =
      if n.val < 256 then do
        let (node1, v1) ← foldBasisOuterAction node v n
        prover.guard4.fold_basis_loop0 node1 v1 (Usize.wrapping_mul n 2#usize)
      else ok v := by
  unfold prover.guard4.fold_basis_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_fold_basis_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => foldBasisOuterAction node v n >>= f)
    funext pair
    rcases pair with ⟨node1, v1⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem fold_basis_outer_loop_fuel (platform : I1.PlatformWord64)
    (fuel : Nat) (node : aspis_core.field.M31) (v : FoldVector) (n : Usize)
    (hn_pos : 0 < n.val) (budget : 256 ≤ n.val + fuel) :
    prover.guard4.fold_basis_loop0 node v n =
      foldBasisOuterModel fuel node v n := by
  induction fuel generalizing node v n with
  | zero =>
    rw [fold_basis_outer_loop_step platform]
    simp only [foldBasisOuterModel, show ¬n.val < 256 from by omega, ite_false]
  | succ fuel ih =>
    rw [fold_basis_outer_loop_step platform, foldBasisOuterModel]
    by_cases entered : n.val < 256
    · simp only [entered]
      apply congrArg (fun f => foldBasisOuterAction node v n >>= f)
      funext pair
      have hmul : (Usize.wrapping_mul n 2#usize).val = n.val * 2 := by
        simpa only [show (2#usize).val = 2 from rfl] using
          I2.wrap_mul_small platform n 2#usize (by change n.val * 2 < 65536; omega)
      apply ih
      · omega
      · omega
    · simp only [entered, ite_false]

theorem guard4_fold_basis_loop0_spec (platform : I1.PlatformWord64)
    (node : aspis_core.field.M31) (v : FoldVector) (n : Usize) (hn_pos : 0 < n.val) :
    prover.guard4.fold_basis_loop0 node v n =
      foldBasisOuterModel (256 - n.val) node v n := by
  exact fold_basis_outer_loop_fuel platform _ node v n hn_pos (by omega)

theorem guard4_fold_basis_spec (platform : I1.PlatformWord64) (index : Usize) :
    prover.guard4.fold_basis index = (do
      let r ← aspis_core.r0.domain.FibreIndex.new index
      match r with
      | core.result.Result.Ok v =>
        let node ← fast_domain.line_node v
        let v1 := Array.repeat 256#usize aspis_core.field.M31.ZERO
        let v2 ← foldBasisOuterModel 255 node (v1.set 0#usize aspis_core.field.M31.ONE) 1#usize
        ok (core.result.Result.Ok v2)
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err verifier.Error.Rejected)) := by
  unfold prover.guard4.fold_basis
  apply congrArg (fun f => aspis_core.r0.domain.FibreIndex.new index >>= f)
  funext r
  cases r with
  | Err _ => rfl
  | Ok v =>
    dsimp only
    apply congrArg (fun f => fast_domain.line_node v >>= f)
    funext node
    rw [guard_update_ok (Array.repeat 256#usize aspis_core.field.M31.ZERO) 0#usize
      aspis_core.field.M31.ONE (by decide), bind_ok,
      guard4_fold_basis_loop0_spec platform node _ 1#usize (by decide)]
    rfl

def foldBasesAction (_platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (out : FoldBasisTable) (i : Usize) (ok1 : Bool) :
    Result (FoldBasisTable × Bool) := do
  let i1 ← i / 4#usize
  let i2 ← Array.index_usize queries i1
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i3 / 4#usize
  let i5 := Usize.wrapping_mul 4#usize i4
  let i6 ← i % 4#usize
  let index := Usize.wrapping_add i5 i6
  let r ← (do
    let rf ← aspis_core.r0.domain.FibreIndex.new index
    match rf with
    | core.result.Result.Ok v =>
      let node ← fast_domain.line_node v
      let v1 := Array.repeat 256#usize aspis_core.field.M31.ZERO
      let v2 ← foldBasisOuterModel 255 node (v1.set 0#usize aspis_core.field.M31.ONE) 1#usize
      ok (core.result.Result.Ok v2)
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err verifier.Error.Rejected))
  match r with
  | core.result.Result.Ok v => ok (out.set i v, ok1)
  | core.result.Result.Err _ => ok (out, false)

theorem guard4_fold_bases_body_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (out : FoldBasisTable) (i : Usize) (ok1 : Bool) :
    prover.guard4.fold_bases_loop.body queries out i ok1 =
      if i.val < 88 then do
        let (out1, ok2) ← foldBasesAction platform queries out i ok1
        ok (ControlFlow.cont (out1, Usize.wrapping_add i 1#usize, ok2))
      else ok (ControlFlow.done (out, ok1)) := by
  by_cases entered : i < 88#usize
  · simp only [prover.guard4.fold_bases_loop.body, foldBasesAction,
      entered, show i.val < 88 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    apply congrArg (fun f => i / 4#usize >>= f)
    funext i1
    apply congrArg (fun f => Array.index_usize queries i1 >>= f)
    funext i2
    apply congrArg (fun f => (UScalar.cast .Usize i2 : Usize) / 4#usize >>= f)
    funext i4
    apply congrArg (fun f => i % 4#usize >>= f)
    funext i6
    rw [guard4_fold_basis_spec platform]
    simp only [Std.bind_assoc]
    apply congrArg (fun f => aspis_core.r0.domain.FibreIndex.new
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i4) i6) >>= f)
    funext rf
    cases rf with
    | Err _ => simp only [bind_ok]
    | Ok v =>
      simp only [Std.bind_assoc]
      apply congrArg (fun f => fast_domain.line_node v >>= f)
      funext node
      apply congrArg (fun f => foldBasisOuterModel 255 node
        ((Array.repeat 256#usize aspis_core.field.M31.ZERO).set 0#usize aspis_core.field.M31.ONE)
        1#usize >>= f)
      funext v2
      simp only [bind_ok]
      rw [guard_update_ok out i v2 entered, bind_ok, bind_ok]
  · simp only [prover.guard4.fold_bases_loop.body,
      entered, show ¬i.val < 88 from entered, ite_false]

def foldBasesModel (platform : I1.PlatformWord64) (queries : Array U32 22#usize) :
    Nat → FoldBasisTable → Usize → Bool → Result (FoldBasisTable × Bool)
  | 0, out, _, ok1 => ok (out, ok1)
  | fuel + 1, out, i, ok1 =>
    if i.val < 88 then do
      let (out1, ok2) ← foldBasesAction platform queries out i ok1
      foldBasesModel platform queries fuel out1 (Usize.wrapping_add i 1#usize) ok2
    else ok (out, ok1)

theorem fold_bases_loop_step (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (out : FoldBasisTable) (i : Usize) (ok1 : Bool) :
    prover.guard4.fold_bases_loop queries out i ok1 =
      if i.val < 88 then do
        let (out1, ok2) ← foldBasesAction platform queries out i ok1
        prover.guard4.fold_bases_loop queries out1 (Usize.wrapping_add i 1#usize) ok2
      else ok (out, ok1) := by
  unfold prover.guard4.fold_bases_loop
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_fold_bases_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => foldBasesAction platform queries out i ok1 >>= f)
    funext pair
    rcases pair with ⟨out1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem fold_bases_loop_fuel (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fuel : Nat) (out : FoldBasisTable) (i : Usize)
    (ok1 : Bool) (budget : 88 ≤ i.val + fuel) :
    prover.guard4.fold_bases_loop queries out i ok1 =
      foldBasesModel platform queries fuel out i ok1 := by
  induction fuel generalizing out i ok1 with
  | zero =>
    rw [fold_bases_loop_step platform]
    simp only [foldBasesModel, show ¬i.val < 88 from by omega, ite_false]
  | succ fuel ih =>
    rw [fold_bases_loop_step platform, foldBasesModel]
    by_cases entered : i.val < 88
    · simp only [entered]
      apply congrArg (fun f => foldBasesAction platform queries out i ok1 >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 88 (by decide) i entered]
      omega
    · simp only [entered, ite_false]

theorem guard4_fold_bases_loop_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (out : FoldBasisTable) (i : Usize) (ok1 : Bool) :
    prover.guard4.fold_bases_loop queries out i ok1 =
      foldBasesModel platform queries (88 - i.val) out i ok1 := by
  exact fold_bases_loop_fuel platform queries _ out i ok1 (by omega)

theorem guard4_fold_bases_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) :
    prover.guard4.fold_bases queries = (do
      let out0 := Array.repeat 88#usize (Array.repeat 256#usize aspis_core.field.M31.ZERO)
      let (out1, ok1) ← foldBasesModel platform queries 88 out0 0#usize true
      if ok1 then ok (core.result.Result.Ok out1)
      else ok (core.result.Result.Err verifier.Error.Rejected)) := by
  unfold prover.guard4.fold_bases
  dsimp! only
  rw [guard4_fold_bases_loop_spec platform]
  rfl

def aggregateRank0Action (raw : RawTrace) (w : weights.Weights)
    (public_weights : Slice aspis_core.field.wide_exact.WideExact)
    (w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (j : Usize) : Result TailTable := do
  let s := alloc.vec.Vec.deref w1
  let a ← prover.guard4.tail_column raw w public_weights s a0 j
  Array.update table j a

theorem guard4_aggregate_rank_loop0_body_spec (raw : RawTrace) (w : weights.Weights)
    (public_weights : Slice aspis_core.field.wide_exact.WideExact)
    (w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (j : Usize) :
    prover.guard4.aggregate_rank_loop0.body raw w public_weights w1 a0 table j =
      indexedStep 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (aggregateRank0Action raw w public_weights w1 a0) table j := by
  by_cases entered : j < 1024#usize
  · simp only [prover.guard4.aggregate_rank_loop0.body, indexedStep,
      aggregateRank0Action, entered, show j.val < 1024 from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard4.aggregate_rank_loop0.body, indexedStep,
      entered, show ¬j.val < 1024 from entered, ite_false]

theorem guard4_aggregate_rank_loop0_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (w : weights.Weights)
    (public_weights : Slice aspis_core.field.wide_exact.WideExact)
    (w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (j : Usize) :
    prover.guard4.aggregate_rank_loop0 raw w public_weights w1 a0 table j =
      indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (aggregateRank0Action raw w public_weights w1 a0) (1024 - j.val) table j := by
  unfold prover.guard4.aggregate_rank_loop0
  simp only [guard4_aggregate_rank_loop0_body_spec]
  exact indexed_loop_spec 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (aggregateRank0Action raw w public_weights w1 a0)
    (indexed_usize_progress platform 1024 (by decide)) table j

def aggregateRankInnerAction (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Usize) (result : prover.guard4.TailBasis)
    (channel : Usize) : Result (prover.guard4.TailBasis × Bool) := do
  let scale ← if family = 0#usize then Array.index_usize a0 channel else Array.index_usize a1 channel
  let (ok2, result1) ← prover.guard4.family_rank table fb queries family channel scale result
  ok (result1, ok2)

theorem guard4_aggregate_rank_inner_body_spec (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Usize) (result : prover.guard4.TailBasis)
    (ok1 : Bool) (channel : Usize) :
    prover.guard4.aggregate_rank_loop1_loop0.body queries fb a0 a1 table family result ok1 channel =
      if channel.val < 4 ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ←
          aggregateRankInnerAction queries fb a0 a1 table family result channel
        ok (ControlFlow.cont (result1, ok2, Usize.wrapping_add channel 1#usize))
      else ok (ControlFlow.done (result, ok1)) := by
  by_cases hc : channel < 4#usize
  · by_cases hr : result.rank < 18#usize
    · cases ok1 with
      | false =>
        simp only [prover.guard4.aggregate_rank_loop1_loop0.body, hc, hr, ite_true,
          Bool.false_eq_true, and_false, ite_false]
      | true =>
        simp only [prover.guard4.aggregate_rank_loop1_loop0.body, aggregateRankInnerAction,
          hc, show channel.val < 4 from hc, hr, show result.rank.val < 18 from hr,
          and_self, ite_true, lift, bind_ok, Std.bind_assoc]
        apply congrArg (fun f => (if family = 0#usize then Array.index_usize a0 channel
          else Array.index_usize a1 channel) >>= f)
        funext scale
        apply congrArg (fun f => prover.guard4.family_rank table fb queries family channel scale result >>= f)
        funext pair
        rcases pair with ⟨ok2, result1⟩
        dsimp! only
        rw [bind_ok]
        rfl
    · simp only [prover.guard4.aggregate_rank_loop1_loop0.body, hc, hr, ite_true,
        show ¬result.rank.val < 18 from hr, false_and, and_false, ite_false]
  · simp only [prover.guard4.aggregate_rank_loop1_loop0.body, hc,
      show ¬channel.val < 4 from hc, false_and, ite_false]

def aggregateRankInnerModel (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Usize) :
    Nat → prover.guard4.TailBasis → Bool → Usize → Result (prover.guard4.TailBasis × Bool)
  | 0, result, ok1, _ => ok (result, ok1)
  | fuel + 1, result, ok1, channel =>
    if channel.val < 4 ∧ result.rank.val < 18 ∧ ok1 = true then do
      let (result1, ok2) ← aggregateRankInnerAction queries fb a0 a1 table family result channel
      aggregateRankInnerModel queries fb a0 a1 table family fuel result1 ok2
        (Usize.wrapping_add channel 1#usize)
    else ok (result, ok1)

theorem aggregate_rank_inner_loop_step (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (result : prover.guard4.TailBasis) (family : Usize)
    (ok1 : Bool) (channel : Usize) :
    prover.guard4.aggregate_rank_loop1_loop0 queries fb a0 a1 table result family ok1 channel =
      if channel.val < 4 ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ←
          aggregateRankInnerAction queries fb a0 a1 table family result channel
        prover.guard4.aggregate_rank_loop1_loop0 queries fb a0 a1 table result1 family ok2
          (Usize.wrapping_add channel 1#usize)
      else ok (result, ok1) := by
  unfold prover.guard4.aggregate_rank_loop1_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_aggregate_rank_inner_body_spec]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => aggregateRankInnerAction queries fb a0 a1 table family result channel >>= f)
    funext pair
    rcases pair with ⟨result1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem aggregate_rank_inner_loop_fuel (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Usize) (fuel : Nat)
    (result : prover.guard4.TailBasis) (ok1 : Bool) (channel : Usize)
    (budget : 4 ≤ channel.val + fuel) :
    prover.guard4.aggregate_rank_loop1_loop0 queries fb a0 a1 table result family ok1 channel =
      aggregateRankInnerModel queries fb a0 a1 table family fuel result ok1 channel := by
  induction fuel generalizing result ok1 channel with
  | zero =>
    rw [aggregate_rank_inner_loop_step]
    simp only [aggregateRankInnerModel, show ¬channel.val < 4 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [aggregate_rank_inner_loop_step, aggregateRankInnerModel]
    by_cases entered : channel.val < 4 ∧ result.rank.val < 18 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => aggregateRankInnerAction queries fb a0 a1 table family result channel >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 4 (by decide) channel entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_aggregate_rank_inner_loop_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (result : prover.guard4.TailBasis) (family : Usize)
    (ok1 : Bool) (channel : Usize) :
    prover.guard4.aggregate_rank_loop1_loop0 queries fb a0 a1 table result family ok1 channel =
      aggregateRankInnerModel queries fb a0 a1 table family (4 - channel.val) result ok1 channel := by
  exact aggregate_rank_inner_loop_fuel platform queries fb a0 a1 table family _ result ok1 channel (by omega)

theorem guard4_aggregate_rank_outer_body_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (result : prover.guard4.TailBasis) (family : Usize) (ok1 : Bool) :
    prover.guard4.aggregate_rank_loop1.body queries fb a0 a1 table result family ok1 =
      if family.val < 2 ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ←
          aggregateRankInnerModel queries fb a0 a1 table family 3 result true 1#usize
        ok (ControlFlow.cont (result1, Usize.wrapping_add family 1#usize, ok2))
      else ok (ControlFlow.done (result, ok1)) := by
  by_cases hf : family < 2#usize
  · by_cases hr : result.rank < 18#usize
    · cases ok1 with
      | false =>
        simp only [prover.guard4.aggregate_rank_loop1.body, hf, hr, ite_true,
          Bool.false_eq_true, and_false, ite_false]
      | true =>
        simp only [prover.guard4.aggregate_rank_loop1.body, hf, show family.val < 2 from hf,
          hr, show result.rank.val < 18 from hr, and_self, ite_true, lift, bind_ok]
        rw [guard4_aggregate_rank_inner_loop_spec platform queries fb a0 a1 table result family true 1#usize]
        rfl
    · simp only [prover.guard4.aggregate_rank_loop1.body, hf, hr, ite_true,
        show ¬result.rank.val < 18 from hr, false_and, and_false, ite_false]
  · simp only [prover.guard4.aggregate_rank_loop1.body, hf,
      show ¬family.val < 2 from hf, false_and, ite_false]

def aggregateRankOuterModel (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize) (table : TailTable) :
    Nat → prover.guard4.TailBasis → Usize → Bool → Result (prover.guard4.TailBasis × Bool)
  | 0, result, _, ok1 => ok (result, ok1)
  | fuel + 1, result, family, ok1 =>
    if family.val < 2 ∧ result.rank.val < 18 ∧ ok1 = true then do
      let (result1, ok2) ←
        aggregateRankInnerModel queries fb a0 a1 table family 3 result true 1#usize
      aggregateRankOuterModel queries fb a0 a1 table fuel result1
        (Usize.wrapping_add family 1#usize) ok2
    else ok (result, ok1)

theorem aggregate_rank_outer_loop_step (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (result : prover.guard4.TailBasis) (family : Usize) (ok1 : Bool) :
    prover.guard4.aggregate_rank_loop1 queries fb a0 a1 table result family ok1 =
      if family.val < 2 ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ←
          aggregateRankInnerModel queries fb a0 a1 table family 3 result true 1#usize
        prover.guard4.aggregate_rank_loop1 queries fb a0 a1 table result1
          (Usize.wrapping_add family 1#usize) ok2
      else ok (result, ok1) := by
  unfold prover.guard4.aggregate_rank_loop1
  rw [loop.eq_1]
  dsimp only
  rw [guard4_aggregate_rank_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => aggregateRankInnerModel queries fb a0 a1 table family 3 result true 1#usize >>= f)
    funext pair
    rcases pair with ⟨result1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem aggregate_rank_outer_loop_fuel (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (fuel : Nat)
    (result : prover.guard4.TailBasis) (family : Usize) (ok1 : Bool)
    (budget : 2 ≤ family.val + fuel) :
    prover.guard4.aggregate_rank_loop1 queries fb a0 a1 table result family ok1 =
      aggregateRankOuterModel queries fb a0 a1 table fuel result family ok1 := by
  induction fuel generalizing result family ok1 with
  | zero =>
    rw [aggregate_rank_outer_loop_step platform]
    simp only [aggregateRankOuterModel, show ¬family.val < 2 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [aggregate_rank_outer_loop_step platform, aggregateRankOuterModel]
    by_cases entered : family.val < 2 ∧ result.rank.val < 18 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => aggregateRankInnerModel queries fb a0 a1 table family 3 result true 1#usize >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 2 (by decide) family entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_aggregate_rank_loop1_spec (platform : I1.PlatformWord64)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (result : prover.guard4.TailBasis) (family : Usize) (ok1 : Bool) :
    prover.guard4.aggregate_rank_loop1 queries fb a0 a1 table result family ok1 =
      aggregateRankOuterModel queries fb a0 a1 table (2 - family.val) result family ok1 := by
  exact aggregate_rank_outer_loop_fuel platform queries fb a0 a1 table _ result family ok1 (by omega)

theorem guard4_aggregate_rank_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (_active : Array U16 64#usize) (w : weights.Weights)
    (public_weights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    prover.guard4.aggregate_rank raw _active w public_weights alpha0 alpha1 queries = (do
      let out0 := Array.repeat 88#usize (Array.repeat 256#usize aspis_core.field.M31.ZERO)
      let (out1, okb) ← foldBasesModel platform queries 88 out0 0#usize true
      if okb then do
        let w1 ← prover.fold public_weights alpha0 true
        let a0 ← weights.powers 4#usize alpha0
        let a1 ← weights.powers 4#usize alpha1
        let table0 := Array.repeat 1024#usize
          (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)
        let table1 ← indexedModel 1024 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize)
          (aggregateRank0Action raw w public_weights w1 a0) 1024 table0 0#usize
        let basis0 : prover.guard4.TailBasis :=
          { columns := Array.repeat 21#usize
              (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO),
            used := Array.repeat 21#usize false,
            rank := 0#usize }
        let (result, ok1) ←
          aggregateRankOuterModel queries out1 a0 a1 table1 2 basis0 0#usize true
        if ok1 then
          if result.rank = 18#usize then Array.index_usize result.used 0#usize
          else ok false
        else ok false
      else ok false) := by
  unfold prover.guard4.aggregate_rank
  rw [guard4_fold_bases_spec platform]
  dsimp only
  simp only [Std.bind_assoc]
  apply congrArg (fun f => foldBasesModel platform queries 88 _ 0#usize true >>= f)
  funext pair
  rcases pair with ⟨out1, okb⟩
  cases okb with
  | false =>
    change (ok (core.result.Result.Err verifier.Error.Rejected) >>= _) = ok false
    rw [bind_tc_eq, bind_ok]
  | true =>
    change (ok (core.result.Result.Ok out1) >>= _) =
      (prover.fold public_weights alpha0 true >>= _)
    rw [bind_tc_eq, bind_ok]
    dsimp only
    congr 1
    funext w1
    congr 1
    funext a0
    congr 1
    funext a1
    rw [guard4_aggregate_rank_loop0_spec platform]
    congr 1
    funext table1
    rw [guard4_aggregate_rank_loop1_spec platform]
    rfl

#print axioms guard4_fold_basis_inner_body_spec
#print axioms guard4_fold_basis_inner_loop_spec
#print axioms guard4_fold_basis_outer_body_spec
#print axioms guard4_fold_basis_loop0_spec
#print axioms guard4_fold_basis_spec
#print axioms guard4_fold_bases_body_spec
#print axioms guard4_fold_bases_loop_spec
#print axioms guard4_fold_bases_spec
#print axioms guard4_aggregate_rank_loop0_body_spec
#print axioms guard4_aggregate_rank_loop0_spec
#print axioms guard4_aggregate_rank_inner_body_spec
#print axioms guard4_aggregate_rank_inner_loop_spec
#print axioms guard4_aggregate_rank_outer_body_spec
#print axioms guard4_aggregate_rank_loop1_spec
#print axioms guard4_aggregate_rank_spec
end PTOP.R2L.C
end
