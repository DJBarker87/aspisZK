import MaskMaterialRefine
import FieldValues
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_core.field alloc.vec aspis_statement.state_only_poseidon
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.trace_v4
open V2.Coupling.Route
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Generic Legacy Mask Material Refinement (`ArithMasks`)

Lifts the concrete withdrawal-only proof of `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref`
(`prover8/{Material8,Expansion8,Fill8,Balance8,Padding8,Build8}`) to arbitrary hash oracles
`(inst, hash, O, hO)`, arbitrary public statements/salts/entropies, and arbitrary rejection-sampling
streams passing `Coupling.Route.consecutive 21345`. -/

private theorem usize_lt_pow_m (n : ℕ) (h : n ≤ 65536) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (65536 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem range_next_lt_m (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_m (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

/-- Word stream produced by `SeedExpander` for oracle `O` and `seed : Block`. -/
def expanderStream (O : Bytes → Block) (seed : Block) : Route.Stream := fun pos =>
  let blk := maskExpanderBlockSpec O seed (UScalar.ofNatCore ((pos / 8) % 2 ^ 64) (Nat.mod_lt _ (by decide)))
  blockLowWords blk ⟨pos % 8, Nat.mod_lt _ (by decide)⟩

/-- Position invariant relating a `SeedExpander H` state to logical word offset `pos`. -/
structure AtPos {H : Type} (O : Bytes → Block) (hash : H) (seed : Block)
    (pos : ℕ) (s : SeedExpander H) : Prop where
  hhash : s.hash = hash
  hseed : s.seed = seed
  hpos : pos < 8 * 2 ^ 63
  hstate :
    if s.word = 8#usize then
      s.counter.val = pos / 8 ∧ pos % 8 = 0
    else
      s.word.val < 8 ∧ s.counter.val = pos / 8 + 1 ∧ s.word.val = pos % 8 ∧
      s.block = maskExpanderBlockSpec O seed (UScalar.ofNatCore (pos / 8) (by change pos / 8 < 2 ^ 64; omega))

theorem atPos_new {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (seed : Block) :
    ∃ s, SeedExpander.new inst hash seed = Result.ok s ∧ AtPos O hash seed 0 s := by
  refine ⟨_, seed_expander_new_eq inst hash seed, rfl, rfl, by decide, ?_⟩
  simp

private theorem next_word_atPos {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (pos : ℕ) (hpos1 : pos + 1 < 8 * 2 ^ 63)
    (s : SeedExpander H) (hp : AtPos O hash seed pos s) :
    ∃ w s', SeedExpander.next_word inst s = Result.ok (w, s') ∧
      AtPos O hash seed (pos + 1) s' ∧
      (w &&& 2147483647#u32).val = (expanderStream O seed pos).val := by
  let blk := maskExpanderBlockSpec O seed (UScalar.ofNatCore (pos / 8) (by change pos / 8 < 2 ^ 64; omega))
  let i : Usize := UScalar.ofNatCore (pos % 8) (usize_lt_pow_m (pos % 8) (by omega))
  let c' : U64 := UScalar.ofNatCore (pos / 8 + 1) (by change pos / 8 + 1 < 2 ^ 64; omega)
  have hilt : i.val < 8 := Nat.mod_lt _ (by decide)
  have hstep :
      (if s.word = 8#usize then
        (core.num.U64.wrapping_add s.counter 1#u64, maskExpanderBlockSpec O s.seed s.counter, 0#usize)
      else (s.counter, s.block, s.word)) = (c', blk, i) := by
    by_cases hw : s.word = 8#usize
    · rw [ite_eq_left hw]
      have hst := hp.hstate; rw [ite_eq_left hw] at hst
      have hsc : s.counter = UScalar.ofNatCore (pos / 8) (by change pos / 8 < 2 ^ 64; omega) :=
        UScalar.val_eq_imp _ _ hst.1
      have hc' : core.num.U64.wrapping_add s.counter 1#u64 = c' := by
        apply UScalar.val_eq_imp
        change (U64.wrapping_add s.counter 1#u64).val = c'.val
        rw [U64.wrapping_add_val_eq, UScalar.size_def, hst.1]
        exact Nat.mod_eq_of_lt (by change pos / 8 + 1 < 2 ^ 64; omega)
      have hi0 : (0#usize : Usize) = i := UScalar.val_eq_imp _ _ hst.2.symm
      rw [hc', hp.hseed, hsc, hi0]
    · rw [ite_eq_right hw]
      have hst := hp.hstate; rw [ite_eq_right hw] at hst
      refine Prod.ext (UScalar.val_eq_imp _ _ hst.2.1) (Prod.ext hst.2.2.2 (UScalar.val_eq_imp _ _ hst.2.2.1))
  have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_m (4 * i.val) (by omega))
  have h4i4 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 4#usize).val = 4 * i.val + 4 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
    exact Nat.mod_eq_of_lt (usize_lt_pow_m (4 * i.val + 4) (by omega))
  let lo := Usize.wrapping_mul 4#usize i
  let hi' := Usize.wrapping_add lo 4#usize
  obtain ⟨a, ha_ok, ha_val⟩ := slice_range_try_from (m := 4#usize) blk lo hi'
    (by rw [show lo.val = 4 * i.val from h4i, show hi'.val = 4 * i.val + 4 from h4i4]; omega)
    (by change hi'.val ≤ 32; rw [show hi'.val = 4 * i.val + 4 from h4i4]; omega)
    (by change hi'.val - lo.val = 4; rw [show lo.val = 4 * i.val from h4i, show hi'.val = 4 * i.val + 4 from h4i4]; omega)
  have ha_word : (core.num.U32.from_le_bytes a).val = Payload.word (ProverRefine2.bytes blk.val) (4 * i.val) := by
    rw [codec_u32_from_le_bytes, ha_val, h4i, show (4#usize).val = 4 from rfl]
    have hba : ProverRefine2.bytes ((blk.val.drop (4 * i.val)).take 4) =
        ((ProverRefine2.bytes blk.val).drop (4 * i.val)).take 4 := by
      simp [ProverRefine2.bytes, List.map_take, List.map_drop]
    rw [hba]; unfold Payload.word
    simp only [List.getElem?_take_of_lt (show 0 < 4 by omega),
      List.getElem?_take_of_lt (show 1 < 4 by omega),
      List.getElem?_take_of_lt (show 2 < 4 by omega),
      List.getElem?_take_of_lt (show 3 < 4 by omega),
      List.getElem?_drop, Nat.add_zero]
  let s' : SeedExpander H := { s with counter := c', block := blk, word := Usize.wrapping_add i 1#usize }
  have hw_next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_m (i.val + 1) (by omega))
  refine ⟨core.num.U32.from_le_bytes a, s', ?_, ?_, ?_⟩
  · rw [seed_expander_next_word_refines inst hash O hO s hp.hhash]
    unfold maskExpanderNextWordSpec
    dsimp only
    rw [hstep]
    change (do
      let p ← (do
        let z ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) blk { start := lo, «end» := hi' }
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
        let x ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes x, (⟨s.seed, c', blk, Usize.wrapping_add i 1#usize⟩ : MaskExpanderState)))
      Result.ok (p.1, { s with counter := p.2.counter, block := p.2.block, word := p.2.word })) = _
    have hunpack : (do
        let z ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) blk { start := lo, «end» := hi' }
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
        let x ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes x, (⟨s.seed, c', blk, Usize.wrapping_add i 1#usize⟩ : MaskExpanderState))) =
      (do
        let x ← (do
          let z ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) blk { start := lo, «end» := hi' }
          let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
          core.result.Result.unwrap core.fmt.DebugTryFromSliceError r)
        Result.ok (core.num.U32.from_le_bytes x, (⟨s.seed, c', blk, Usize.wrapping_add i 1#usize⟩ : MaskExpanderState))) := by
      simp; rfl
    rw [hunpack, ha_ok]; simp [s']
  · refine ⟨hp.hhash, hp.hseed, hpos1, ?_⟩
    dsimp only [s']
    by_cases h8 : Usize.wrapping_add i 1#usize = 8#usize
    · rw [ite_eq_left h8]
      have h8v : i.val + 1 = 8 := by rw [← hw_next, h8]; rfl
      have hpm : pos % 8 = 7 := by change i.val = 7; omega
      exact ⟨by change pos / 8 + 1 = (pos + 1) / 8; omega, by omega⟩
    · rw [ite_eq_right h8]
      have hne8 : i.val + 1 ≠ 8 := by
        intro he; exact h8 (UScalar.val_eq_imp _ _ (by rw [hw_next, he]; rfl))
      have hlt8 : i.val + 1 < 8 := by omega
      have hiv : i.val = pos % 8 := rfl
      have hdiv : (pos + 1) / 8 = pos / 8 := by omega
      have hmod : (pos + 1) % 8 = i.val + 1 := by omega
      refine ⟨by omega, by change pos / 8 + 1 = (pos + 1) / 8 + 1; omega, by omega, ?_⟩
      dsimp only [blk]; congr 1; apply UScalar.val_eq_imp; exact hdiv.symm
  · rw [UScalar.val_and, ha_word, show (2147483647#u32).val = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    unfold expanderStream
    have hmod64 : (pos / 8) % 2 ^ 64 = pos / 8 := Nat.mod_eq_of_lt (by omega)
    have hblk : maskExpanderBlockSpec O seed (UScalar.ofNatCore ((pos / 8) % 2 ^ 64) (Nat.mod_lt _ (by decide))) = blk := by
      dsimp only [blk]; congr 1; exact UScalar.val_eq_imp _ _ hmod64
    rw [hblk]; rfl

/-- Generic `Reads` predicate: `n` successful calls to `SeedExpander.m31 inst`. -/
def Reads {H : Type} (inst : aspis_core.digest.Digest32 H) :
    ℕ → SeedExpander H → SeedExpander H → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ w u, SeedExpander.m31 inst s = Result.ok (.Ok w, u) ∧ Reads inst n u t

theorem splitReads {H : Type} {inst : aspis_core.digest.Digest32 H} (n m : ℕ) {s t : SeedExpander H}
    (h : Reads inst (n + m) s t) :
    ∃ u, Reads inst n s u ∧ Reads inst m u t := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add] at h; exact ⟨s, rfl, h⟩
  | succ n ih =>
    rw [Nat.succ_add, Reads] at h
    obtain ⟨w, v, hv, tail⟩ := h
    obtain ⟨u, h1, h2⟩ := ih tail
    exact ⟨u, by rw [Reads]; exact ⟨w, v, hv, h1⟩, h2⟩

theorem m31_loop_of_seek {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (k : ℕ) (iter : Usize) (hk : iter.val + k = 16)
    (pos : ℕ) (hpos : pos + k < 8 * 2 ^ 63)
    (s : SeedExpander H) (hp : AtPos O hash seed pos s)
    (m : M) (rest : Route.Stream)
    (hseek : Route.seek k (fun j => expanderStream O seed (pos + j)) = some (m, rest)) :
    ∃ w s' pos',
      SeedExpander.m31_loop inst { start := iter, «end» := 16#usize } s = Result.ok (.Ok w, s') ∧
      AtPos O hash seed pos' s' ∧ pos' ≤ pos + k ∧
      rest = (fun j => expanderStream O seed (pos' + j)) := by
  induction k generalizing iter pos s with
  | zero => simp [Route.seek] at hseek
  | succ k ih =>
    obtain ⟨iter1, hnext, hiter1⟩ := range_next_lt_m iter 16#usize (by change iter.val < 16; omega) (by decide)
    obtain ⟨w, s1, hnw, hp1, hval⟩ := next_word_atPos inst hash O hO seed pos (by omega) s hp
    have hlim : 2147483648 - 2147483648 % p = p := by decide
    have hlt_iff : ((w &&& 2147483647#u32) < aspis_core.field.P) ↔
        (Route.sample (expanderStream O seed pos)).isSome = true := by
      change (w &&& 2147483647#u32).val < aspis_core.field.P.val ↔ _
      rw [hval, emitted_P_val]
      simp [Route.sample, V2.ZK3.draw, hlim]
    unfold Route.seek at hseek
    simp only [Nat.add_zero] at hseek
    cases hsamp : Route.sample (expanderStream O seed pos) with
    | some m0 =>
      rw [hsamp] at hseek
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hseek)
      have hlt : (w &&& 2147483647#u32) < aspis_core.field.P := hlt_iff.mpr (by rw [hsamp]; rfl)
      refine ⟨w &&& 2147483647#u32, s1, pos + 1, ?_, hp1, by omega, ?_⟩
      · unfold SeedExpander.m31_loop
        rw [loop]
        dsimp only [SeedExpander.m31_loop.body]
        rw [hnext, prod_bind_ok]
        dsimp only
        rw [hnw, prod_bind_ok, bind_lift, ite_eq_left hlt, bind_ok]
      · funext j; simp only [Route.tail]; congr 1; omega
    | none =>
      rw [hsamp] at hseek
      have hnlt : ¬ ((w &&& 2147483647#u32) < aspis_core.field.P) := by
        intro h; have := hlt_iff.mp h; rw [hsamp] at this; cases this
      have htail : Route.tail (fun j => expanderStream O seed (pos + j)) =
          fun j => expanderStream O seed (pos + 1 + j) := by
        funext j; simp only [Route.tail]; congr 1; omega
      rw [htail] at hseek
      obtain ⟨w', s', pos', hloop, hp', hle, hrest⟩ :=
        ih iter1 (by omega) (pos + 1) (by omega) s1 hp1 hseek
      refine ⟨w', s', pos', ?_, hp', by omega, hrest⟩
      unfold SeedExpander.m31_loop
      rw [loop]
      dsimp only [SeedExpander.m31_loop.body]
      rw [hnext, prod_bind_ok]
      dsimp only
      rw [hnw, prod_bind_ok, bind_lift, ite_eq_right hnlt, bind_ok]
      exact hloop

theorem reads_of_consecutive {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (n pos : ℕ) (hpos : pos + 16 * n < 8 * 2 ^ 63)
    (s : SeedExpander H) (hp : AtPos O hash seed pos s)
    (v : Fin n → M)
    (hcons : Route.consecutive n (fun j => expanderStream O seed (pos + j)) = some v) :
    ∃ t, Reads inst n s t := by
  induction n generalizing pos s with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    rw [Route.consecutive] at hcons
    cases hsk : Route.seek 16 (fun j => expanderStream O seed (pos + j)) with
    | none => rw [hsk] at hcons; cases hcons
    | some p0 =>
      rw [hsk, Option.bind_some] at hcons
      cases hrem : Route.consecutive n p0.2 with
      | none => rw [hrem] at hcons; cases hcons
      | some v' =>
        obtain ⟨w, s1, pos1, hm31, hp1, hle1, hrest⟩ :=
          m31_loop_of_seek inst hash O hO seed 16 0#usize rfl pos (by omega) s hp p0.1 p0.2 hsk
        rw [hrest] at hrem
        obtain ⟨t, ht⟩ := ih pos1 (by omega) s1 hp1 v' hrem
        refine ⟨t, ?_⟩
        rw [Reads]
        exact ⟨w, s1, by unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT; exact hm31, ht⟩

/-! ### Generic balancing and layout loops (`sample_mask_cells`, `columns`, `g`, `padding`) -/

abbrev Flags := Array Bool 1024#usize
def Inactive (a : Flags) (d : Usize) := Array.index_usize a d = Result.ok false ∧ d.val < 1024
def cost (b : Bool) (i d : Usize) := if b then 0 else if i != d then 4 else 0

def budget (a : Flags) (d : Usize) : ℕ → Usize → ℕ
  | 0, _ => 0
  | n + 1, i => cost (a.val[i.val]?.getD false) i d + budget a d n (i.wrapping_add 1#usize)

private theorem inc_m (i : Usize) (hi : i.val < 30000) : (i.wrapping_add 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, show (1#usize).val = 1 from rfl]
  exact Nat.mod_eq_of_lt (usize_lt_pow_m _ (by omega))

private theorem push_m {T : Type} (v : Vec T) (x : T) (h : v.val.length < 30000) :
    ∃ w, Vec.push v x = Result.ok w ∧ w.val.length = v.val.length + 1 := by
  have hlt : v.length < Usize.max := by
    have := usize_max_ge_big 30000 (by decide)
    change v.val.length < Usize.max; omega
  refine ⟨Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  simp [Vec.push, hlt]

private theorem br_m {T : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch
    (core.result.Result.Ok (E := StateOnlyMaskBuildError) x) =
    Result.ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

private theorem flag_m (a : Flags) (i : Usize) (hi : i.val < 1024) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have h : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem h]

private theorem trace_rows_m : STATE_ONLY_POSEIDON_TRACE_ROWS = Result.ok 1024#usize := by
  unfold STATE_ONLY_POSEIDON_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = _
  have lt : (10#i32).toNat < UScalarTy.Usize.numBits := by
    change 10 < UScalarTy.Usize.numBits
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [UScalar.shiftLeft_IScalar, ite_eq_left (by decide), UScalar.shiftLeft, ite_eq_left lt]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (10 : ℕ)).toNat = 1024
  rw [BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt (usize_lt_pow_m 1024 (by decide))

private theorem slice_update_m {α : Type} (s : Slice α) (i : Usize) (x : α) (hi : i.val < s.val.length) :
    ∃ s' : Slice α, Slice.update s i x = Result.ok s' ∧ s'.val = s.val.set i.val x :=
  ⟨Slice.from (s.val.set i.val x) (by rw [List.length_set]; exact s.property),
    by simp [Slice.update, List.getElem?_eq_getElem hi], by simp⟩

private theorem m31_add_m (x y : M31) : ∃ z, M31.add x y = Result.ok z := by
  unfold M31.add; simp only [bind_lift]; split <;> exact ⟨_, rfl⟩
private theorem m31_sub_m (x y : M31) : ∃ z, M31.sub x y = Result.ok z := by
  unfold M31.sub; simp only [bind_lift]; split <;> exact ⟨_, rfl⟩
private theorem cm31_add_m (x y : CM31) : ∃ z, CM31.add x y = Result.ok z := by
  obtain ⟨_, e⟩ := m31_add_m x.a y.a; obtain ⟨_, f⟩ := m31_add_m x.b y.b
  unfold CM31.add; rw [e, bind_ok, f, bind_ok]; exact ⟨_, rfl⟩
private theorem cm31_sub_m (x y : CM31) : ∃ z, CM31.sub x y = Result.ok z := by
  obtain ⟨_, e⟩ := m31_sub_m x.a y.a; obtain ⟨_, f⟩ := m31_sub_m x.b y.b
  unfold CM31.sub; rw [e, bind_ok, f, bind_ok]; exact ⟨_, rfl⟩
private theorem qm31_add_m (x y : QM31) : ∃ z, QM31.add x y = Result.ok z := by
  obtain ⟨_, e⟩ := cm31_add_m x.c0 y.c0; obtain ⟨_, f⟩ := cm31_add_m x.c1 y.c1
  unfold QM31.add; rw [e, bind_ok, f, bind_ok]; exact ⟨_, rfl⟩
private theorem qm31_sub_m (x y : QM31) : ∃ z, QM31.sub x y = Result.ok z := by
  obtain ⟨_, e⟩ := cm31_sub_m x.c0 y.c0; obtain ⟨_, f⟩ := cm31_sub_m x.c1 y.c1
  unfold QM31.sub; rw [e, bind_ok, f, bind_ok]; exact ⟨_, rfl⟩

private theorem balance_m31_m (v : Slice M31) {a : Flags} {d : Usize} (h : Inactive a d)
    (len : v.val.length = 1024) :
    ∃ w, balance_m31_copy_inactive v d a = Result.ok (.Ok (), w) := by
  have hsum : ∀ (n : ℕ) (i : Usize) (x : M31), i.val + n = 1024 →
      ∃ y, inactive_m31_sum_except_loop v a d x i = Result.ok y := by
    intro n; induction n with
    | zero =>
      intro i x hb; unfold inactive_m31_sum_except_loop; rw [loop]
      dsimp only [inactive_m31_sum_except_loop.body]
      rw [trace_rows_m, bind_ok, ite_eq_right (show ¬ i < 1024#usize from by change ¬ i.val < 1024; omega), bind_ok]
      exact ⟨_, rfl⟩
    | succ n ih =>
      intro i x hb
      have hi : i.val < 1024 := by omega
      have hi' := inc_m i (by omega)
      have hstep : ∃ y, inactive_m31_sum_except_step x (a.val[i.val]'(by rw [a.property]; exact hi)) i d v = Result.ok y := by
        unfold inactive_m31_sum_except_step
        split
        · exact ⟨_, rfl⟩
        · split
          · have he : Slice.index_usize v i = Result.ok (v.val[i.val]'(by omega)) := by
              simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : i.val < v.val.length)]
            rw [he, bind_ok]; exact m31_add_m _ _
          · exact ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := hstep
      unfold inactive_m31_sum_except_loop; rw [loop]
      dsimp only [inactive_m31_sum_except_loop.body]
      rw [trace_rows_m, bind_ok, ite_eq_left (show i < 1024#usize from hi), flag_m a i hi, bind_ok,
        hy, bind_ok, bind_lift, bind_ok, ← trace_rows_m]
      exact ih (i.wrapping_add 1#usize) y (by omega)
  have hl : Slice.len v = 1024#usize := UScalar.val_eq_imp _ _ len
  obtain ⟨x, hx⟩ := hsum 1024 0#usize M31.ZERO rfl
  obtain ⟨y, hy⟩ := m31_sub_m M31.ZERO x
  obtain ⟨w, hw, _⟩ := slice_update_m v d y (by rw [len]; exact h.2)
  refine ⟨w, ?_⟩
  unfold balance_m31_copy_inactive inactive_m31_sum_except
  rw [trace_rows_m, bind_ok, hl, ite_eq_right (by decide), h.1, bind_ok, ite_eq_right (by decide),
    hx, bind_ok, hy, bind_ok, hw, bind_ok]

private theorem balance_qm31_m (v : Slice QM31) {a : Flags} {d : Usize} (h : Inactive a d)
    (len : v.val.length = 1024) :
    ∃ w, balance_qm31_copy_inactive v d a = Result.ok (.Ok (), w) := by
  have hsum : ∀ (n : ℕ) (i : Usize) (x : QM31), i.val + n = 1024 →
      ∃ y, inactive_qm31_sum_except_loop v a d x i = Result.ok y := by
    intro n; induction n with
    | zero =>
      intro i x hb; unfold inactive_qm31_sum_except_loop; rw [loop]
      dsimp only [inactive_qm31_sum_except_loop.body]
      rw [trace_rows_m, bind_ok, ite_eq_right (show ¬ i < 1024#usize from by change ¬ i.val < 1024; omega), bind_ok]
      exact ⟨_, rfl⟩
    | succ n ih =>
      intro i x hb
      have hi : i.val < 1024 := by omega
      have hi' := inc_m i (by omega)
      have hstep : ∃ y, inactive_qm31_sum_except_step x (a.val[i.val]'(by rw [a.property]; exact hi)) i d v = Result.ok y := by
        unfold inactive_qm31_sum_except_step
        split
        · exact ⟨_, rfl⟩
        · split
          · have he : Slice.index_usize v i = Result.ok (v.val[i.val]'(by omega)) := by
              simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : i.val < v.val.length)]
            rw [he, bind_ok]; exact qm31_add_m _ _
          · exact ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := hstep
      unfold inactive_qm31_sum_except_loop; rw [loop]
      dsimp only [inactive_qm31_sum_except_loop.body]
      rw [trace_rows_m, bind_ok, ite_eq_left (show i < 1024#usize from hi), flag_m a i hi, bind_ok,
        hy, bind_ok, bind_lift, bind_ok, ← trace_rows_m]
      exact ih (i.wrapping_add 1#usize) y (by omega)
  have hl : Slice.len v = 1024#usize := UScalar.val_eq_imp _ _ len
  obtain ⟨x, hx⟩ := hsum 1024 0#usize QM31.ZERO rfl
  obtain ⟨y, hy⟩ := qm31_sub_m QM31.ZERO x
  obtain ⟨w, hw, _⟩ := slice_update_m v d y (by rw [len]; exact h.2)
  refine ⟨w, ?_⟩
  unfold balance_qm31_copy_inactive inactive_qm31_sum_except
  rw [trace_rows_m, bind_ok, hl, ite_eq_right (by decide), h.1, bind_ok, ite_eq_right (by decide),
    hx, bind_ok, hy, bind_ok, hw, bind_ok]

private theorem scalar_m {H : Type} {inst : aspis_core.digest.Digest32 H} {s t : SeedExpander H}
    (h : Reads inst 1 s t) : ∃ w, SeedExpander.m31 inst s = Result.ok (.Ok w, t) := by
  rw [Reads] at h; obtain ⟨w, u, hu, tail⟩ := h; rw [Reads] at tail; exact ⟨w, tail ▸ hu⟩

private theorem four_m {H : Type} {inst : aspis_core.digest.Digest32 H} {s t : SeedExpander H}
    (h : Reads inst 4 s t) : ∃ q, SeedExpander.qm31 inst s = Result.ok (.Ok q, t) := by
  simp only [Reads] at h
  obtain ⟨a, u, ha, b, v, hb, c, z, hc, d, w, hd, rfl⟩ := h
  unfold SeedExpander.qm31
  rw [ha, prod_bind_ok, br_m, bind_ok]; dsimp only
  rw [hb, prod_bind_ok, br_m, bind_ok]; dsimp only
  rw [CM31.new, bind_ok, hc, prod_bind_ok, br_m, bind_ok]; dsimp only
  rw [hd, prod_bind_ok, br_m, bind_ok]; dsimp only
  rw [CM31.new, bind_ok]; exact ⟨_, rfl⟩

private theorem fill_m31_m {H : Type} (inst : aspis_core.digest.Digest32 H)
    (n : ℕ) (s t : SeedExpander H) (v : Vec M31) (count i : Usize)
    (len : v.val.length = i.val) (endAt : i.val + n = count.val)
    (bound : count.val ≤ 30000) (h : Reads inst n s t) :
    ∃ w, sample_m31_into_loop inst s v count i = Result.ok (.Ok (), t, w) ∧ w.val.length = count.val := by
  induction n generalizing s v i with
  | zero =>
    rw [Reads] at h; subst t; refine ⟨v, ?_, by omega⟩
    unfold sample_m31_into_loop; rw [loop]; dsimp only [sample_m31_into_loop.body]
    rw [ite_eq_right (show ¬ i < count from Nat.not_lt.mpr (by omega)), bind_ok]
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega] at h
    obtain ⟨u, front, tail⟩ := splitReads 1 n h
    obtain ⟨x, hx⟩ := scalar_m front
    obtain ⟨v', hp, lp⟩ := push_m v x (by omega)
    have hi := inc_m i (by omega)
    obtain ⟨w, hw, lw⟩ := ih u v' (i.wrapping_add 1#usize) (by omega) (by omega) tail
    refine ⟨w, ?_, lw⟩
    unfold sample_m31_into_loop; rw [loop]; dsimp only [sample_m31_into_loop.body]
    rw [ite_eq_left (show i < count from by change i.val < count.val; omega), hx, prod_bind_ok, br_m, bind_ok]
    dsimp only; rw [hp, bind_ok, bind_lift, bind_ok]; exact hw

private theorem fill_qm31_m {H : Type} (inst : aspis_core.digest.Digest32 H)
    (n : ℕ) (s t : SeedExpander H) (v : Vec QM31) (count i : Usize)
    (len : v.val.length = i.val) (endAt : i.val + n = count.val)
    (bound : count.val ≤ 30000) (h : Reads inst (4 * n) s t) :
    ∃ w, sample_qm31_into_loop inst s v count i = Result.ok (.Ok (), t, w) ∧ w.val.length = count.val := by
  induction n generalizing s v i with
  | zero =>
    simp only [Nat.mul_zero, Reads] at h; subst t; refine ⟨v, ?_, by omega⟩
    unfold sample_qm31_into_loop; rw [loop]; dsimp only [sample_qm31_into_loop.body]
    rw [ite_eq_right (show ¬ i < count from Nat.not_lt.mpr (by omega)), bind_ok]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega] at h
    obtain ⟨u, front, tail⟩ := splitReads 4 (4 * n) h
    obtain ⟨x, hx⟩ := four_m front
    obtain ⟨v', hp, lp⟩ := push_m v x (by omega)
    have hi := inc_m i (by omega)
    obtain ⟨w, hw, lw⟩ := ih u v' (i.wrapping_add 1#usize) (by omega) (by omega) tail
    refine ⟨w, ?_, lw⟩
    unfold sample_qm31_into_loop; rw [loop]; dsimp only [sample_qm31_into_loop.body]
    rw [ite_eq_left (show i < count from by change i.val < count.val; omega), hx, prod_bind_ok, br_m, bind_ok]
    dsimp only; rw [hp, bind_ok, bind_lift, bind_ok]; exact hw

private theorem triple_m {A B C D : Type} (a : A) (b : B) (c : C) (f : A → B → C → Result D) :
    (do let (x, y, z) ← Result.ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

private theorem pad_row_m {H : Type} (inst : aspis_core.digest.Digest32 H)
    {s t : SeedExpander H} (b : Bool) (i d : Usize) (h : Reads inst (cost b i d) s t) :
    ∃ w, sample_mask_h1_padding_row inst s i b d = Result.ok (.Ok w, t) := by
  unfold sample_mask_h1_padding_row; unfold cost at h
  split
  · rename_i hb; rw [ite_eq_left hb, Reads] at h; exact ⟨_, by rw [h]⟩
  · rename_i hb; rw [ite_eq_right hb] at h
    split
    · rename_i hi; rw [ite_eq_left hi] at h; exact four_m h
    · rename_i hi; rw [ite_eq_right hi, Reads] at h; exact ⟨_, by rw [h]⟩

private theorem pad_m {H : Type} (inst : aspis_core.digest.Digest32 H)
    (a : Flags) (d : Usize) (n : ℕ) (s t : SeedExpander H) (v : Vec QM31) (i : Usize)
    (len : v.val.length = i.val) (endAt : i.val + n = 1024) (h : Reads inst (budget a d n i) s t) :
    ∃ w, sample_mask_h1_padding_from inst s v i a d = Result.ok (.Ok w, t) ∧ w.val.length = 1024 := by
  induction n generalizing s v i with
  | zero =>
    rw [budget, Reads] at h; subst t; refine ⟨v, ?_, by omega⟩
    rw [sample_mask_h1_padding_from, trace_rows_m, bind_ok,
      ite_eq_left (show i ≥ 1024#usize from by change 1024 ≤ i.val; omega)]
  | succ n ih =>
    have hi : i.val < 1024 := by omega
    have hi' := inc_m i (by omega)
    have lt : i.val < a.val.length := by rw [a.property]; exact hi
    rw [budget, List.getElem?_eq_getElem lt, Option.getD_some] at h
    obtain ⟨u, f, g⟩ := splitReads _ _ h
    obtain ⟨x, hx⟩ := pad_row_m inst _ _ _ f
    obtain ⟨v', hv, hv'⟩ := push_m v x (by omega)
    obtain ⟨w, hw, lw⟩ := ih u v' (i.wrapping_add 1#usize) (by omega) (by omega) g
    refine ⟨w, ?_, lw⟩
    rw [sample_mask_h1_padding_from, trace_rows_m, bind_ok,
      ite_eq_right (show ¬ i ≥ 1024#usize from Nat.not_le.mpr hi), flag_m a i hi, bind_ok,
      hx, prod_bind_ok, br_m, bind_ok]
    dsimp only; rw [hv, bind_ok, bind_lift, hw]

attribute [local irreducible] budget Reads

/-- Payment-independent layout count for the legacy state-only mask builder
(`3773 + 10240 + 4096 + 3236 = 21345`). -/
def LegacyGeometry : Prop :=
  ∃ (c : Vec TraceCell) (a : Flags) (d : Usize),
    pool_v1_pair_forest_relation_free_mask_cells_v1 = Result.ok (.Ok c) ∧
    pool_v1_pair_forest_copy_active_rows = Result.ok (.Ok a) ∧
    first_inactive_row a = Result.ok d ∧ Inactive a d ∧
    c.val.length + (10240 + (4096 + budget a d 1024 0#usize)) = 21345

/-- Generic refinement of `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref`
for ANY oracle `(inst, hash, O, hO)`, ANY `(binding, stmt_digest, mask_nonce, field_entropy)`
with `field_entropy ≠ zeroBlk`, and ANY stream passing `Route.consecutive 21345`. -/
theorem build_mask_material_generic {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (binding stmt_digest mask_nonce field_entropy : Block)
    (hnz : field_entropy ≠ zeroBlk)
    (hgeom : LegacyGeometry)
    (enc : Array U8 81#usize)
    (henc : aspis_core.state_only_hiding.StateOnlyHidingContext.encode (attemptContext stmt_digest mask_nonce) = Result.ok enc)
    (v : Fin 21345 → M)
    (hcons :
      let mask_seed := O (keyBytes (Array.to_slice (Array.make 4#usize [
        MASK_SEED_DOMAIN, Array.to_slice binding, Array.to_slice enc, Array.to_slice field_entropy ])))
      Route.consecutive 21345 (expanderStream O mask_seed) = some v) :
    ∃ m, build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      hash binding (attemptContext stmt_digest mask_nonce) field_entropy
      { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
      Result.ok (.Ok m, { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := true }) := by
  obtain ⟨c, a, d, hc, ha, hfirst, hd, hcount⟩ := hgeom
  let mask_seed := O (keyBytes (Array.to_slice (Array.make 4#usize [
    MASK_SEED_DOMAIN, Array.to_slice binding, Array.to_slice enc, Array.to_slice field_entropy ])))
  obtain ⟨s0, hs0, hp0⟩ := atPos_new inst hash O mask_seed
  have hcons0 : Route.consecutive 21345 (fun j => expanderStream O mask_seed (0 + j)) = some v := by
    simpa [Nat.zero_add] using hcons
  obtain ⟨sEnd, hreads⟩ := reads_of_consecutive inst hash O hO mask_seed 21345 0 (by decide) s0 hp0 v hcons0
  have hcount' : (Slice.len (Vec.deref c)).val + (10240 + (4096 + budget a d 1024 0#usize)) = 21345 := by
    simpa [Slice.len, Vec.deref] using hcount
  rw [← hcount'] at hreads
  obtain ⟨s1, h0, r1⟩ := splitReads _ _ hreads
  obtain ⟨s2, h1, r2⟩ := splitReads _ _ r1
  obtain ⟨s3, h2, h3⟩ := splitReads _ _ r2
  -- Cells
  have hcells : ∃ w, sample_mask_cells inst s0 (Slice.len (Vec.deref c)) = Result.ok (.Ok w, s1) := by
    obtain ⟨v0, hv0, _⟩ := fill_m31_m inst (Slice.len (Vec.deref c)).val s0 s1
      (Vec.with_capacity M31 (Slice.len (Vec.deref c))) (Slice.len (Vec.deref c)) 0#usize rfl (Nat.zero_add _) (by omega) h0
    unfold sample_mask_cells sample_m31_into; dsimp only
    rw [hv0, triple_m, br_m, bind_ok]; exact ⟨_, rfl⟩
  -- Column helper
  have hcol : ∀ {sa sb : SeedExpander H}, Reads inst 1024 sa sb →
      ∃ w, sample_mask_column inst sa a d = Result.ok (.Ok w, sb) := by
    intro sa sb hcr
    obtain ⟨v0, hv0, len0⟩ := fill_m31_m inst 1024 sa sb (Vec.with_capacity M31 1024#usize) 1024#usize 0#usize rfl rfl (by decide) hcr
    obtain ⟨w, hw⟩ := balance_m31_m (Vec.deref_mut v0).1 hd len0
    unfold sample_mask_column sample_m31_into
    rw [trace_rows_m, bind_ok]; dsimp only
    rw [hv0, triple_m, br_m, bind_ok]; dsimp only
    rw [show lift (Vec.deref_mut v0) = Result.ok ((Vec.deref_mut v0).1, (Vec.deref_mut v0).2) from rfl, prod_bind_ok]
    rw [hw, prod_bind_ok, br_m, bind_ok]; exact ⟨_, rfl⟩
  -- Ten columns
  have hten : ∃ w, sample_mask_columns inst s1 a d = Result.ok (.Ok w, s2) := by
    unfold sample_mask_columns
    obtain ⟨_, h', h1⟩ := splitReads 1024 9216 h1; obtain ⟨_, hc0⟩ := hcol h'; rw [hc0, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 8192 h1; obtain ⟨_, hc1⟩ := hcol h'; rw [hc1, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 7168 h1; obtain ⟨_, hc2⟩ := hcol h'; rw [hc2, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 6144 h1; obtain ⟨_, hc3⟩ := hcol h'; rw [hc3, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 5120 h1; obtain ⟨_, hc4⟩ := hcol h'; rw [hc4, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 4096 h1; obtain ⟨_, hc5⟩ := hcol h'; rw [hc5, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 3072 h1; obtain ⟨_, hc6⟩ := hcol h'; rw [hc6, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 2048 h1; obtain ⟨_, hc7⟩ := hcol h'; rw [hc7, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, h', h1⟩ := splitReads 1024 1024 h1; obtain ⟨_, hc8⟩ := hcol h'; rw [hc8, prod_bind_ok, br_m, bind_ok]; dsimp only
    obtain ⟨_, hc9⟩ := hcol h1; rw [hc9, prod_bind_ok, br_m, bind_ok]; exact ⟨_, rfl⟩
  -- G column
  have hg : ∃ w, sample_mask_g inst s2 a d = Result.ok (.Ok w, s3) := by
    obtain ⟨v0, hv0, len0⟩ := fill_qm31_m inst 1024 s2 s3 (Vec.with_capacity QM31 1024#usize) 1024#usize 0#usize rfl rfl (by decide) h2
    obtain ⟨w, hw⟩ := balance_qm31_m (Vec.deref_mut v0).1 hd len0
    unfold sample_mask_g sample_qm31_into
    rw [trace_rows_m, bind_ok]; dsimp only
    rw [hv0, triple_m, br_m, bind_ok]; dsimp only
    rw [show lift (Vec.deref_mut v0) = Result.ok ((Vec.deref_mut v0).1, (Vec.deref_mut v0).2) from rfl, prod_bind_ok]
    rw [hw, prod_bind_ok, br_m, bind_ok]; exact ⟨_, rfl⟩
  -- Padding
  have hpad : ∃ w, sample_mask_h1_padding inst s3 a d = Result.ok (.Ok w, sEnd) := by
    obtain ⟨v0, hv0, len0⟩ := pad_m inst a d 1024 s3 sEnd (Vec.with_capacity QM31 1024#usize) 0#usize rfl rfl h3
    obtain ⟨w, hw⟩ := balance_qm31_m (Vec.deref_mut v0).1 hd len0
    unfold sample_mask_h1_padding
    rw [trace_rows_m, bind_ok]; dsimp only
    rw [hv0, prod_bind_ok, br_m, bind_ok]; dsimp only
    rw [show lift (Vec.deref_mut v0) = Result.ok ((Vec.deref_mut v0).1, (Vec.deref_mut v0).2) from rfl, prod_bind_ok]
    rw [hw, prod_bind_ok, br_m, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨_, hcells⟩ := hcells
  obtain ⟨_, hten⟩ := hten
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, hpad⟩ := hpad
  have hseed := derive_mask_seed_refines inst hash O hO binding (attemptContext stmt_digest mask_nonce) enc henc field_entropy hnz
  have hres := pre_reserved_nonce_reserve_ok stmt_digest mask_nonce
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref build_mask_material_for_layout
  rw [ite_eq_right (by simp [attemptContext]), ite_eq_right (by simp [attemptContext]), hc]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ha]
  simp only [attemptContext] at hres hseed ⊢
  rw [hres, prod_bind_ok, ite_eq_left rfl, hseed, bind_ok]
  dsimp only; rw [bind_ok]; dsimp only
  rw [hs0, bind_ok, hfirst, bind_ok, hcells, prod_bind_ok]
  dsimp only; rw [bind_ok]; dsimp only
  rw [hten, prod_bind_ok]
  dsimp only; rw [bind_ok]; dsimp only
  rw [hg, prod_bind_ok]
  dsimp only; rw [bind_ok]; dsimp only
  rw [hpad, prod_bind_ok]
  dsimp only; rw [bind_ok]; dsimp only
  exact ⟨_, rfl⟩

#print axioms atPos_new
#print axioms m31_loop_of_seek
#print axioms reads_of_consecutive
#print axioms build_mask_material_generic
end V2.Coupling.Fifteen.Arith
