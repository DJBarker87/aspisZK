import funds11.RuntimeLinks
import funds11.Poseidon24Ref
import compose.Security
import model.Bridge.Spend

/-!
# Byte-Level Pool Poseidon2-24 Operation Refinements (`V2-PIN-5`)

Proves byte-level refinement of the three width-24 Pool operations listed open in
`docs/v2-128/REFEREE-FUNDS13.md` §4 on pinned `V2-PIN-5` `AspisV2Pool/Funs.lean` (`5b6689ea`):

1. **`compute_deposit_append_w24_refines_model`** (and `load_deposit_inputs_24_canonical_bounds`):
   proves that `pair_forest_w24.compute_deposit_append_w24` derives the exact model deposit salt
   `v2FaerieSaltSpec.depositSalt`, computes the exact model note commitment
   `modelPoseidon24Ops.noteCommitment` bound to `owner_key`, `amount`, `asset_id`, and `salt`,
   applies Option B3 `pair_leaf_compress_24_pool ... zero false` matching
   `pairLeafCompress24 modelPoseidon24Ops ... zeroDigest24 false`, preserves `TreeFrontierInv24`
   through `append_one_24_pool` with canonical `next_root` (`DigestM31Match` to `subtreeAt ...`),
   and encodes the updated 928-byte `PairForestLaneState24`.
2. **`read_checkpoint_lanes_w24_refines_model`**:
   proves that `pair_forest_w24.read_checkpoint_lanes_w24` reads the eight Pool-owned lane
   accounts (`a[1..9)`), decodes each `PairForestLaneState24` from physical state `sCur`, and
   computes a canonical `global_root` satisfying
   `DigestM31Match global_root (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes)`
   whenever the eight physical lane roots satisfy `CheckpointLanesRootMatch24`.
3. **`verify_return_data_w24_refines_model`** and **`verify_return_data_w24_preserves_frontier`**:
   proves with zero proposed rows (using `AspisV2Pool`'s defined `CoreCmpPartialEqOption.eq`)
   that `pair_forest_w24.verify_return_data_w24` decodes `PairForestTerminalResult24` with a
   canonical `next_root`, checks `binding_hash = binding_24(...)` against `PaymentPublic24.encode`,
   enforces the exact checked increment `lane.tree.next_leaf_index.val + 1 = nextIdx.val`,
   encodes the updated 928-byte `PairForestLaneState24`, and preserves `TreeFrontierInv24`
   whenever `res.afterstate` matches the verifier's 20-level Poseidon2-24 append chain.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace V2.Funds11

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Compose
open V2Model V2Model.Bridge
open V2.Funds11.EmptyRoots24 V2.Funds11.Poseidon24Ref

/-! ## 1. Monadic Unfolding & Canonicality Helpers -/

private theorem bind_ok_inv' {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let x ← m; f x) = Result.ok b) : ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
  cases hm : m.match with
  | ok a =>
    have hm' : m = .ok a := Result.match.isOk.mp hm
    exact ⟨a, hm', by rw [hm', Aeneas.Std.bind_ok] at h; exact h⟩
  | vis e k =>
    have hm' : m = .vis e k := Result.match.isVis.mp hm
    rw [hm', Aeneas.Std.bind_vis] at h; simp at h
  | div =>
    have hm' : m = .div := Result.match.isDiv.mp hm
    rw [hm', Aeneas.Std.bind_div] at h; simp at h

private theorem ok_err_ne_ok' {α ε : Type} {e : ε} {a : α}
    (h : (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) =
      Result.ok (core.result.Result.Ok a)) : False := by
  cases Result.ok_injective h

private theorem from_residual_ne_ok' {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst (.Err e) ≠
      Result.ok (core.result.Result.Ok a) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  intro h
  obtain ⟨_, _, h2⟩ := bind_ok_inv' h
  exact ok_err_ne_ok' h2

private theorem try_branch_cases' {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = core.result.Result.Ok a ∧ cf = core.ops.control_flow.ControlFlow.Continue a) ∨
    (∃ err, r = core.result.Result.Err err ∧
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err)) := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨err, rfl, (Result.ok_injective h).symm⟩

private theorem map_err_ok_of_try' {α ε₁ ε₂ F : Type}
    {inst : core.ops.function.FnOnce F ε₁ ε₂} {f : F}
    {r : core.result.Result α ε₁} {a : α}
    (h : core.result.Result.map_err inst r f = Result.ok (core.result.Result.Ok a)) :
    r = .Ok a := by
  cases r with
  | Ok x =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv' h
    exact False.elim (ok_err_ne_ok' h2)

private theorem if_prop_direct_err_inv' {α ε : Type} {P : Prop} [Decidable P] {err : ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if P then ok (.Err err) else rest) = .ok (.Ok v)) :
    ¬ P ∧ rest = .ok (.Ok v) := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; exact False.elim (ok_err_ne_ok' h)
  · rw [ite_eq_right hP] at h; exact ⟨hP, h⟩

private theorem if_prop_err_inv' {α ε : Type} {P : Prop} [Decidable P] {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if P then (do let pe ← peCall; ok (.Err pe)) else rest) = .ok (.Ok v)) :
    ¬ P ∧ rest = .ok (.Ok v) := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    exact False.elim (ok_err_ne_ok' h)
  · rw [ite_eq_right hP] at h
    exact ⟨hP, h⟩

private theorem if_bool_direct_err_inv' {α ε : Type} {b : Bool} {err : ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then ok (.Err err) else rest) = .ok (.Ok v)) :
    b = false ∧ rest = .ok (.Ok v) := by
  cases b with
  | true => simp only [↓reduceIte] at h; exact False.elim (ok_err_ne_ok' h)
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ⟨rfl, h⟩

private theorem if_bool_err_inv' {α ε : Type} {b : Bool} {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then (do let pe ← peCall; ok (.Err pe)) else rest) = .ok (.Ok v)) :
    b = false ∧ rest = .ok (.Ok v) := by
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    exact False.elim (ok_err_ne_ok' h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨rfl, h⟩

private theorem if_bool_ok_inv' {α ε : Type} {b : Bool} {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then rest else (do let pe ← peCall; ok (.Err pe))) = .ok (.Ok v)) :
    b = true ∧ rest = .ok (.Ok v) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    exact False.elim (ok_err_ne_ok' h)
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨rfl, h⟩

macro "stepTry'" h:ident val:ident hOk:ident : tactic => `(tactic| (
  obtain ⟨cf__, hBr__, $h:ident⟩ := bind_ok_inv' $h:ident
  rcases try_branch_cases' hBr__ with ⟨$val:ident, $hOk:ident, hCf__⟩ | ⟨err__, _, hCf__⟩
  swap
  · rw [hCf__] at $h:ident
    dsimp only at $h:ident
    exact False.elim (from_residual_ne_ok' _ err__ _ $h:ident)
  rw [hCf__] at $h:ident
  dsimp only at $h:ident))

private theorem field_P_val : aspis_core.field.P.val = P24 := by
  unfold aspis_core.field.P P24; rfl

private theorem digest_elems_val : aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
  unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS; rfl

private theorem value_limit_spec : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
  unfold aspis_statement.spend.VALUE_LIMIT
  have hGe : (0 : Int) ≤ (30#i32).val := by decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, hGe, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((1#u32).bv <<< (30#i32).val.toNat).toNat = 1073741824
  decide

private theorem lane_count_24_val : aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24.val = 8 := by
  unfold aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24; rfl

private theorem pair_capacity_24_spec' :
    aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
  unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  have hLt : (20#usize).val < (UScalarTy.U64).numBits := by
    rw [UScalarTy.U64_numBits_eq]; decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((1#u64).bv <<< (20#usize).val).toNat = 1048576
  decide

private theorem array_index_usize_ok'' {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

private theorem array_update_ok'' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i v = .ok a' ∧ a'.val = a.val.set i.val v := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

private theorem usize_wadd_1_small {i : Usize} (hi : i.val < 100) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]
    | inr h64 => rw [h64]; decide
  change (i.val + 1) % UScalar.size .Usize = i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

/-- `digest24_canonical d = .ok true` whenever `DigestCanonical d`. -/
theorem digest24_canonical_eq_true_of_canonical
    (d : Array aspis_core.field.M31 10#usize) (hCan : DigestCanonical d) :
    aspis_statement.poseidon24.digest24_canonical d = .ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
    aspis_statement.poseidon24.digest24_canonical_loop
  let P : Nat → Usize → Prop := fun rem i => i.val + rem = 10
  have hLoop := aeneas_loop_spec
    (fun i => aspis_statement.poseidon24.digest24_canonical_loop.body d i)
    P (fun b => b = true) ?_ ?_ 10 0#usize rfl
  · obtain ⟨b, hb, rfl⟩ := hLoop
    exact hb
  · intro rem i hi
    have hLt10 : i.val < 10 := by omega
    have hCond : i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
      show i.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val
      rw [digest_elems_val]; exact hLt10
    unfold aspis_statement.poseidon24.digest24_canonical_loop.body
    simp only [hCond, ↓reduceIte]
    have hIdx := array_index_usize_ok'' d i (by change i.val < 10; exact hLt10)
    rw [hIdx, bind_ok]
    have hNotGe : ¬ (d.val[i.val]'(by have hp := d.property; change d.val.length = 10 at hp; omega) ≥
        aspis_core.field.P) := by
      intro hGe
      have h1 : aspis_core.field.P.val ≤
          (d.val[i.val]'(by have hp := d.property; change d.val.length = 10 at hp; omega)).val := hGe
      rw [field_P_val] at h1
      have h2 := hCan ⟨i.val, hLt10⟩
      dsimp only at h2
      omega
    simp only [hNotGe, ↓reduceIte, lift, bind_ok]
    refine ⟨Usize.wrapping_add i 1#usize, rfl, ?_⟩
    have hAdd := usize_wadd_1_small (i := i) (by omega)
    dsimp only [P]; omega
  · intro i hi
    have hNotLt : ¬ (i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
      show ¬ (i.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val)
      rw [digest_elems_val]; omega
    unfold aspis_statement.poseidon24.digest24_canonical_loop.body
    simp only [hNotLt, ↓reduceIte]
    exact ⟨true, rfl, rfl⟩

/-- `decode_digest24_canonical` returns a canonical 10-limb digest (`DigestCanonical d`). -/
theorem decode_digest24_canonical_canonical
    (bytes : Array U8 40#usize) (d : Array aspis_core.field.M31 10#usize)
    (h : aspis_statement.poseidon24.decode_digest24_canonical bytes = .ok (.Ok d)) :
    DigestCanonical d := by
  have hLoop : ∀ (rem : Nat) (out : Array aspis_core.field.M31 10#usize) (i : Usize),
      i.val + rem = 10 →
      (∀ (j : Fin 10), j.val < i.val →
        (out.val[j.val]'(by have hp := out.property; change out.val.length = 10 at hp; omega)).val < P24) →
      aspis_statement.poseidon24.decode_digest24_canonical_loop bytes out i = .ok (.Ok d) →
      DigestCanonical d := by
    intro rem
    induction rem with
    | zero =>
      intro out i hi hPrev hOk
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop at hOk
      rw [loop.eq_1] at hOk
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body at hOk
      have hNotLt : ¬ (i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        show ¬ (i.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val)
        rw [digest_elems_val]; omega
      simp only [hNotLt, ↓reduceIte, bind_ok] at hOk
      cases core.result.Result.Ok.inj (Result.ok_injective hOk)
      intro j
      exact hPrev j (by omega)
    | succ rem ih =>
      intro out i hi hPrev hOk
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop at hOk
      rw [loop.eq_1] at hOk
      obtain ⟨cf, hBody, hCont⟩ := bind_ok_inv' hOk
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body at hBody
      have hLt10 : i.val < 10 := by omega
      have hCond : i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
        show i.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val
        rw [digest_elems_val]; exact hLt10
      simp only [hCond, ↓reduceIte, lift, bind_ok] at hBody
      obtain ⟨b0, _, hBody⟩ := bind_ok_inv' hBody
      obtain ⟨b1, _, hBody⟩ := bind_ok_inv' hBody
      obtain ⟨b2, _, hBody⟩ := bind_ok_inv' hBody
      obtain ⟨b3, _, hBody⟩ := bind_ok_inv' hBody
      set word := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
      by_cases hGe : word ≥ aspis_core.field.P
      · simp only [hGe, ↓reduceIte] at hBody
        cases Result.ok_injective hBody
        exact False.elim (ok_err_ne_ok' hCont)
      · simp only [hGe, ↓reduceIte] at hBody
        have hWordLt : word.val < P24 := by
          have hNot : ¬ (aspis_core.field.P.val ≤ word.val) := hGe
          rw [field_P_val] at hNot; omega
        obtain ⟨out', hUpd, hUpdVal⟩ := array_update_ok'' out i word (by change i.val < 10; exact hLt10)
        rw [hUpd, bind_ok] at hBody
        cases Result.ok_injective hBody
        have hAdd := usize_wadd_1_small (i := i) (by omega)
        apply ih out' (Usize.wrapping_add i 1#usize) (by omega) ?_ hCont
        intro j hj
        rw [hAdd] at hj
        simp only [hUpdVal]
        by_cases hje : j.val = i.val
        · simp only [hje, List.getElem_set_self]; exact hWordLt
        · rw [List.getElem_set_ne (Ne.symm hje)]
          exact hPrev j (by omega)
  unfold aspis_statement.poseidon24.decode_digest24_canonical at h
  exact hLoop 10 (Array.repeat 10#usize aspis_core.field.M31.ZERO) 0#usize rfl (fun _ hj => by simp at hj) h

/-- Exact bounds and owner-key canonicality from `decode_pair_forest_deposit_w24_instruction`. -/
theorem decode_pair_forest_deposit_w24_bounds
    {bytes : Bytes} {dep : pair_forest_w24.PairForestDepositW24Request}
    (h : pair_forest_w24.decode_pair_forest_deposit_w24_instruction bytes = .ok (.Ok dep)) :
    DigestCanonical dep.owner_key ∧
    0 < dep.amount.val ∧
    dep.amount.val < 2 ^ 30 ∧
    dep.lane_id.val < 8 ∧
    dep.expected_leaf_index.val < 2 ^ 20 := by
  unfold pair_forest_w24.decode_pair_forest_deposit_w24_instruction at h
  obtain ⟨_, h⟩ := if_prop_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_prop_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_prop_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨a, _, h⟩ := bind_ok_inv' h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv' h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv' h
  stepTry' h owner hOwnerOk
  have hOwnerDec : aspis_statement.poseidon24.decode_digest24_canonical a = .ok (.Ok owner) := by
    have hMap := map_err_ok_of_try' (hOwnerOk ▸ hr2)
    rw [hMap] at hr1; exact hr1
  have hOwnerCan : DigestCanonical owner := decode_digest24_canonical_canonical a owner hOwnerDec
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨amount, _, h⟩ := bind_ok_inv' h
  obtain ⟨hAmtNe0, h⟩ := if_prop_err_inv' h
  obtain ⟨vlim, hvlim, h⟩ := bind_ok_inv' h
  cases Result.ok_injective (value_limit_spec.symm.trans hvlim)
  obtain ⟨hAmtNotGe, h⟩ := if_prop_err_inv' h
  obtain ⟨laneId, _, h⟩ := bind_ok_inv' h
  obtain ⟨laneUsize, hLaneUsize, h⟩ := bind_ok_inv' h
  obtain ⟨hLaneNotGe, h⟩ := if_prop_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨expIdx, _, h⟩ := bind_ok_inv' h
  obtain ⟨cap, hcap, h⟩ := bind_ok_inv' h
  cases Result.ok_injective (pair_capacity_24_spec'.symm.trans hcap)
  obtain ⟨hIdxNotGe, h⟩ := if_prop_direct_err_inv' h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have hAmtPos : 0 < amount.val := by
    by_contra hLe
    apply hAmtNe0
    apply UScalar.eq_of_val_eq
    change amount.val = 0; omega
  have hAmtLt : amount.val < 2 ^ 30 := by
    have h1 : ¬ (1073741824 ≤ amount.val) := fun hle =>
      hAmtNotGe ((UScalar.le_equiv 1073741824#u32 amount).mpr hle)
    omega
  have hLaneVal : laneUsize.val = laneId.val := by
    have hEq := Result.ok_injective hLaneUsize
    subst hEq
    unfold core.convert.num.FromUsizeU8.from
    have hBits : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h32 | h64 <;> omega
    change (BitVec.setWidth System.Platform.numBits laneId.bv).toNat = laneId.bv.toNat
    rw [BitVec.toNat_setWidth]
    have h8 : laneId.bv.toNat < 2 ^ 8 := laneId.bv.isLt
    have hPow : 2 ^ 8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le h8 hPow)
  have hLaneLt : laneId.val < 8 := by
    have h1 : ¬ (aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24.val ≤ laneUsize.val) := fun hle =>
      hLaneNotGe ((UScalar.le_equiv _ _).mpr hle)
    rw [lane_count_24_val, hLaneVal] at h1; omega
  have hIdxLt : expIdx.val < 2 ^ 20 := by
    have h1 : ¬ (1048576 ≤ expIdx.val) := fun hle =>
      hIdxNotGe ((UScalar.le_equiv 1048576#u64 expIdx).mpr hle)
    omega
  exact ⟨hOwnerCan, hAmtPos, hAmtLt, hLaneLt, hIdxLt⟩

/-- `decode_pool_identity_v1` enforces `id.asset_id.val < P24`. -/
theorem decode_pool_identity_v1_asset_can
    {bytes : Bytes} {id : aspis_statement.pool_v1.format.PoolIdentityV1}
    (h : aspis_statement.pool_v1.format.decode_pool_identity_v1 bytes = .ok (.Ok id)) :
    id.asset_id.val < P24 := by
  unfold aspis_statement.pool_v1.format.decode_pool_identity_v1 at h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨rawAsset, _, h⟩ := bind_ok_inv' h
  obtain ⟨hNotGe, h⟩ := if_prop_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have h1 : ¬ (aspis_core.field.P.val ≤ rawAsset.val) := fun hle =>
    hNotGe ((UScalar.le_equiv _ _).mpr hle)
  rw [field_P_val] at h1
  dsimp only; omega

/-- `decode_pool_v1_pair_forest_master_v1` enforces `master.identity.asset_id.val < P24`. -/
theorem decode_pool_v1_pair_forest_master_v1_asset_can
    {bytes : Bytes} {m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 bytes =
      .ok (.Ok m)) :
    m.identity.asset_id.val < P24 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨i5, _, h⟩ := bind_ok_inv' h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨s7, _, h⟩ := bind_ok_inv' h
    obtain ⟨r, hr, h⟩ := bind_ok_inv' h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv' h
    stepTry' h val hValOk
    have hIdDec : aspis_statement.pool_v1.format.decode_pool_identity_v1 s7 = .ok (.Ok val) := by
      have hMap := map_err_ok_of_try' (hValOk ▸ hr1)
      rw [hMap] at hr; exact hr
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    stepTry' h _v1 _hv1
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    stepTry' h _v2 _hv2
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact decode_pool_identity_v1_asset_can hIdDec
  · obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨s7, _, h⟩ := bind_ok_inv' h
    obtain ⟨r, hr, h⟩ := bind_ok_inv' h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv' h
    stepTry' h val hValOk
    have hIdDec : aspis_statement.pool_v1.format.decode_pool_identity_v1 s7 = .ok (.Ok val) := by
      have hMap := map_err_ok_of_try' (hValOk ▸ hr1)
      rw [hMap] at hr; exact hr
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    stepTry' h _v1 _hv1
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    obtain ⟨_, _, h⟩ := bind_ok_inv' h
    stepTry' h _v2 _hv2
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact decode_pool_identity_v1_asset_can hIdDec
  · exact False.elim (ok_err_ne_ok' h)

/-- `load_deposit_inputs_24` guarantees `inputs.master.identity.asset_id.val < P24`. -/
theorem load_deposit_inputs_24_asset_can
    {p : PK} {a : Slice AI} {ix : Bytes} {inputs : pair_forest_w24.DepositInputs24}
    (hLoad : load_deposit_inputs_24 p a ix = .ok (.Ok inputs)) :
    inputs.master.identity.asset_id.val < P24 := by
  unfold load_deposit_inputs_24 at hLoad
  obtain ⟨r, _, hLoad⟩ := bind_ok_inv' hLoad
  stepTry' hLoad _dep _hDepOk
  obtain ⟨_, hLoad⟩ := if_prop_direct_err_inv' hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
  stepTry' hLoad _v1 _h1
  obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv' hLoad
  obtain ⟨⟨r2, _⟩, _, hLoad⟩ := bind_ok_inv' hLoad
  cases r2 with
  | Err _ => exact False.elim (ok_err_ne_ok' hLoad)
  | Ok _ =>
    obtain ⟨s, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨r3, hr3, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨r4, hr4, hLoad⟩ := bind_ok_inv' hLoad
    stepTry' hLoad val1 hVal1
    have hMasterDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok val1) := by
      have hMap := map_err_ok_of_try' (hVal1 ▸ hr4)
      rw [hMap] at hr3; exact hr3
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, hLoad⟩ := if_bool_ok_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    obtain ⟨_, hLoad⟩ := if_bool_err_inv' hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
    stepTry' hLoad _v5 _h5
    obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv' hLoad
    obtain ⟨⟨r6, _⟩, _, hLoad⟩ := bind_ok_inv' hLoad
    cases r6 with
    | Err _ => exact False.elim (ok_err_ne_ok' hLoad)
    | Ok _ =>
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      stepTry' hLoad _v2 _hv2
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_bool_ok_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv' hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv' hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv' hLoad
      stepTry' hLoad val3 _hVal3
      obtain ⟨_, _, _⟩ := val3
      cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
      exact decode_pool_v1_pair_forest_master_v1_asset_can hMasterDec

private theorem append_one_24_pool_lt_cap_and_next_seq
    {tree tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    {leaf : Array aspis_core.field.M31 10#usize}
    (hOk : pair_forest_w24.append_one_24_pool tree leaf = .ok (.Ok tree')) :
    tree.next_leaf_index.val < 2 ^ 20 ∧
    tree'.next_leaf_index.val = tree.next_leaf_index.val + 1 := by
  unfold pair_forest_w24.append_one_24_pool at hOk
  rw [pair_capacity_24_spec', bind_ok] at hOk
  obtain ⟨hNotGe, hOk⟩ := if_prop_err_inv' hOk
  have hLtCap : tree.next_leaf_index.val < 2 ^ 20 := by
    have h1 : ¬ (1048576 ≤ tree.next_leaf_index.val) := fun hle =>
      hNotGe ((UScalar.le_equiv 1048576#u64 tree.next_leaf_index).mpr hle)
    omega
  obtain ⟨b, _, hOk⟩ := bind_ok_inv' hOk
  obtain ⟨_, hOk⟩ := if_bool_ok_inv' hOk
  obtain ⟨⟨_, _⟩, _, hOk⟩ := bind_ok_inv' hOk
  simp only [lift, bind_ok] at hOk
  cases core.result.Result.Ok.inj (Result.ok_injective hOk)
  have hAdd : (U64.wrapping_add tree.next_leaf_index 1#u64).val = tree.next_leaf_index.val + 1 := by
    rw [U64.wrapping_add_val_eq,
      show UScalar.size .U64 = 2 ^ 64 by simp [UScalar.size_def, UScalarTy.U64_numBits_eq]]
    change (tree.next_leaf_index.val + 1) % 2 ^ 64 = tree.next_leaf_index.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hLtCap, hAdd⟩

/-! ## 2. Headline Theorem 1: Byte-Level Refinement of `compute_deposit_append_w24` -/

/-- **Byte-Level Refinement of `AspisV2Pool.pair_forest_w24.compute_deposit_append_w24`**
(`V2-PIN-5`, `REFEREE-FUNDS13.md` §4):
on any accepted `compute_deposit_append_w24 masterKey lane laneId ownerKey amount assetId =
.ok (.Ok (nextSeq, nextRoot, laneImage))` with canonical `amount` and `assetId`:
1. `lane.tree.next_leaf_index.val < 2^20` and `nextSeq.val = lane.tree.next_leaf_index.val + 1`;
2. `derive_deposit_salt_24_pool` produces a canonical digest matching
   `v2FaerieSaltSpec.depositSalt laneId.val lane.tree.next_leaf_index.val`;
3. `note_commitment_24_pool` produces a canonical digest matching
   `modelPoseidon24Ops.noteCommitment (digest24OfArray ownerKey) (amount.val : M24) (assetId.val : M24) modelSalt`;
4. Option B3 `pair_leaf_compress_24_pool commitment zero false` produces a canonical digest matching
   `pairLeafCompress24 modelPoseidon24Ops modelCm zeroDigest24 false`;
5. `append_one_24_pool` returns `tree'` with canonical `nextRoot = tree'.root`, `nextSeq = tree'.next_leaf_index`,
   preserving `TreeFrontierInv24` on every pre-state `leaves` (and yielding
   `DigestM31Match nextRoot (subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [modelLeaf]))`);
6. `PairForestLaneState24.encode` serialises `{ lane with master := masterBytes, lane_id := laneId, tree := tree' }`
   into the 928-byte `laneImage`. -/
theorem compute_deposit_append_w24_refines_model
    {masterKey : PK}
    {lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {laneId : U8}
    {ownerKey : Array aspis_core.field.M31 10#usize}
    {amount : U32}
    {assetId : aspis_core.field.M31}
    {nextSeq : U64}
    {nextRoot : Array aspis_core.field.M31 10#usize}
    {laneImage : Array U8 928#usize}
    (hAmtCan : amount.val < P24)
    (hAssetCan : assetId.val < P24)
    (hApp : pair_forest_w24.compute_deposit_append_w24 masterKey lane laneId ownerKey
      amount assetId = .ok (.Ok (nextSeq, nextRoot, laneImage))) :
    let modelSalt : Digest24 := v2FaerieSaltSpec.depositSalt laneId.val lane.tree.next_leaf_index.val
    let modelCm : Digest24 :=
      modelPoseidon24Ops.noteCommitment (digest24OfArray ownerKey) (amount.val : M24)
        (assetId.val : M24) modelSalt
    let modelLeaf : Digest24 := pairLeafCompress24 modelPoseidon24Ops modelCm zeroDigest24 false
    lane.tree.next_leaf_index.val < 2 ^ 20 ∧
    nextSeq.val = lane.tree.next_leaf_index.val + 1 ∧
    DigestCanonical nextRoot ∧
    ∃ (salt commitment leafDigest : Array aspis_core.field.M31 10#usize)
      (tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24)
      (masterBytes : Array U8 32#usize),
      pair_forest_w24.derive_deposit_salt_24_pool laneId lane.tree.next_leaf_index = .ok salt ∧
      V2.Refine.OnlineProof.DigestM31Match salt modelSalt ∧
      pair_forest_w24.note_commitment_24_pool ownerKey amount assetId salt = .ok commitment ∧
      V2.Refine.OnlineProof.DigestM31Match commitment modelCm ∧
      pair_forest_w24.pair_leaf_compress_24_pool commitment
        (Array.repeat 10#usize aspis_core.field.M31.ZERO) false = .ok leafDigest ∧
      V2.Refine.OnlineProof.DigestM31Match leafDigest modelLeaf ∧
      pair_forest_w24.append_one_24_pool lane.tree leafDigest = .ok (.Ok tree') ∧
      tree'.next_leaf_index = nextSeq ∧
      tree'.root = nextRoot ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok masterBytes ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
        { lane with master := masterBytes, lane_id := laneId, tree := tree' } = .ok laneImage ∧
      (∀ leaves, TreeFrontierInv24 leaves lane.tree →
        TreeFrontierInv24 (leaves ++ [modelLeaf]) tree' ∧
        V2.Refine.OnlineProof.DigestM31Match nextRoot
          (subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [modelLeaf]))) := by
  dsimp only
  unfold pair_forest_w24.compute_deposit_append_w24 at hApp
  obtain ⟨salt, hSaltOk, hApp⟩ := bind_ok_inv' hApp
  obtain ⟨commitment, hCmOk, hApp⟩ := bind_ok_inv' hApp
  obtain ⟨bCan, _, hApp⟩ := bind_ok_inv' hApp
  obtain ⟨_, hApp⟩ := if_bool_ok_inv' hApp
  obtain ⟨leafDigest, hLeafOk, hApp⟩ := bind_ok_inv' hApp
  obtain ⟨rTree, hrTree, hApp⟩ := bind_ok_inv' hApp
  stepTry' hApp tree' hTreeOk
  have hAppendOk : pair_forest_w24.append_one_24_pool lane.tree leafDigest = .ok (.Ok tree') :=
    hTreeOk ▸ hrTree
  obtain ⟨masterBytes, hMasterBytes, hApp⟩ := bind_ok_inv' hApp
  obtain ⟨encBytes, hEnc, hApp⟩ := bind_ok_inv' hApp
  have hTup := core.result.Result.Ok.inj (Result.ok_injective hApp)
  have hSeqEq : tree'.next_leaf_index = nextSeq := congrArg Prod.fst hTup
  have hRootEq : tree'.root = nextRoot := congrArg (fun p => p.2.1) hTup
  have hImgEq : encBytes = laneImage := congrArg (fun p => p.2.2) hTup
  subst hImgEq
  obtain ⟨hLtCap, hNextSeqVal⟩ := append_one_24_pool_lt_cap_and_next_seq hAppendOk
  have hRootCan : DigestCanonical nextRoot := by
    rw [← hRootEq]
    exact append_one_24_pool_root_canonical lane.tree tree' leafDigest hAppendOk
  obtain ⟨salt', hSaltSpec, hSaltCan, hSaltEq⟩ :=
    derive_deposit_salt_24_pool_spec laneId lane.tree.next_leaf_index hLtCap
  cases Result.ok_injective (hSaltOk.symm.trans hSaltSpec)
  obtain ⟨cm', hCmSpec, hCmCan, hCmEq⟩ :=
    note_commitment_24_pool_spec ownerKey amount assetId salt hAmtCan hAssetCan hSaltCan
  cases Result.ok_injective (hCmOk.symm.trans hCmSpec)
  rw [hSaltEq] at hCmEq
  obtain ⟨lf', hLfSpec, hLfCan, hLfEq⟩ :=
    pair_leaf_compress_24_pool_spec commitment (Array.repeat 10#usize aspis_core.field.M31.ZERO) false
  cases Result.ok_injective (hLeafOk.symm.trans hLfSpec)
  rw [hCmEq, digest24OfArray_zero] at hLfEq
  refine ⟨hLtCap, by rw [← hSeqEq]; exact hNextSeqVal, hRootCan,
    salt, commitment, leafDigest, tree', masterBytes,
    hSaltOk, digestM31Match_of_canonical hSaltCan hSaltEq,
    hCmOk, digestM31Match_of_canonical hCmCan hCmEq,
    hLeafOk, digestM31Match_of_canonical hLfCan hLfEq,
    hAppendOk, hSeqEq, hRootEq, hMasterBytes, hEnc, ?_⟩
  intro leaves hInv
  have hInv' := append_one_24_pool_preserves_invariant leaves lane.tree tree' leafDigest hInv hAppendOk
  rw [hLfEq] at hInv'
  refine ⟨hInv', ?_⟩
  apply digestM31Match_of_canonical hRootCan
  rw [← hRootEq]
  exact hInv'.2.2.1

/-! ## 3. Headline Theorem 2: Byte-Level Refinement of `read_checkpoint_lanes_w24` -/

/-- Physical-state-to-model lane-root predicate for the eight lane accounts in `lanesSlice`
(`a[1..9)`): in physical state `sCur`, every decoded `PairForestLaneState24` at slot `l : Fin 8`
carries `tree.root` equal (as a width-24 digest) to the model Merkle root
`subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (lanes l)` of lane `l`. -/
def CheckpointLanesRootMatch24 (sCur : State) (lanesSlice : Slice AI)
    (lanes : Fin 8 → List Digest24) : Prop :=
  ∀ (l : Fin 8) (idx : Usize) (ai : AI) (s : Slice U8)
    (st : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
    idx.val = l.val →
    Slice.index_usize lanesSlice idx = .ok ai →
    s.val = (sCur ai.key).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok st) →
    digest24OfArray st.tree.root =
      subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (lanes l)

/-- `AccountsMatchState24` restricts directly to any valid contiguous subslice `a[lo..hi)`. -/
theorem accountsMatchState24_subslice {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {sCur : State} {a sub : Slice AI} {lo hi : Usize}
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hSub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := lo, «end» := hi } = .ok sub) :
    AccountsMatchState24 cb cl sCur sub := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at hSub
  dsimp only at hSub
  split at hSub
  · rename_i hCond
    cases Result.ok_injective hSub
    intro idx hIdx
    have hLoHi : lo.val ≤ hi.val := (UScalar.le_equiv lo hi).mp hCond.1
    have hHiLen : hi.val ≤ a.val.length := hCond.2
    have hSubLen : (List.slice lo.val hi.val a.val).length = hi.val - lo.val := by
      simp only [List.slice, List.length_drop, List.length_take]
      omega
    have hIdxLt : idx < hi.val - lo.val := by
      simp only [Slice.from_val, hSubLen] at hIdx; exact hIdx
    have hElem : (Slice.from (List.slice lo.val hi.val a.val) _).val[idx]'hIdx =
        a.val[lo.val + idx]'(by omega) := by
      simp only [Slice.from_val, List.slice, List.getElem_drop, List.getElem_take]
    rw [hElem]
    exact hEntry (lo.val + idx) (by omega)
  · simp at hSub

private theorem require_program_account_owner' {ai : AI} {p : PK} {wr : Bool}
    (hEq : PoolPubkeyEqRow)
    (h : history.require_program_account ai p wr = .ok (.Ok ())) :
    ai.owner = p := by
  unfold history.require_program_account at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv' h
  obtain ⟨hbFalse, _⟩ := if_bool_direct_err_inv' h
  rw [hbFalse] at hb
  unfold core.cmp.impls.PartialEqShared.ne at hb
  dsimp only [solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey] at hb
  unfold core.cmp.PartialEq.ne.default at hb
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv' hb
  have hEqFalse : (!eqB) = false := Result.ok_injective hNot
  have hEqTrue : eqB = true := by cases eqB <;> simp at hEqFalse ⊢
  obtain ⟨r, hr, hIff⟩ := hEq ai.owner p
  cases Result.ok_injective (hr.symm.trans hEqB)
  exact hIff.mp hEqTrue

private theorem array_ext_of_val_eq' {α : Type} {n : Usize} {a1 a2 : Array α n}
    (h : a1.val = a2.val) : a1 = a2 := by
  cases a1 with
  | mk l1 =>
    cases a2 with
    | mk l2 =>
      congr 1
      have aux : ∀ {m : Nat} (x y : Data.ListN.ListN α m), x.toList = y.toList → x = y := by
        intro m x y hxy
        induction m with
        | zero => cases x; cases y; rfl
        | succ k ih =>
          cases x with
          | cons hx tx =>
            cases y with
            | cons hy ty =>
              have hcons : hx :: tx.toList = hy :: ty.toList := hxy
              cases List.cons.inj hcons with
              | intro h1 h2 => subst h1; rw [ih tx ty h2]
      exact aux l1 l2 h

private theorem u8_ne_spec (a b : U8) :
    liftFun2 core.cmp.impls.PartialEqU8.ne a b = Result.ok (decide (a ≠ b)) := by
  unfold liftFun2 core.cmp.impls.PartialEqU8.ne
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    List.allM (fun x : U8 × U8 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEqU8.ne a b
        ok (decide ¬r = true)) (xs.zip ys) = Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons]
      have hne : liftFun2 core.cmp.impls.PartialEqU8.ne a b = Result.ok (decide (a ≠ b)) := u8_ne_spec a b
      rw [hne, Aeneas.Std.bind_ok]
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true,
          decide_true, List.cons.injEq, true_and, bind_tc_ok, ↓reduceIte]
        exact ih ys h
      · simp only [ne_eq, hab, not_false_eq_true, decide_true, not_true_eq_false, decide_false,
          List.cons.injEq, false_and, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, Pure.pure]

private theorem array_u8_ne_false_imp_eq {n : Usize} {a b : Array U8 n}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv' h
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hlen : a.length = b.length := by
      change a.val.length = b.val.length; rw [a.property, b.property]
    rw [ite_eq_left hlen]
    exact all_eq_u8 a.val b.val (by rw [a.property, b.property])
  rw [heq] at hEqB
  cases Result.ok_injective hEqB
  have hDec : decide (¬ decide (a.val = b.val) = true) = false := Result.ok_injective hNot
  have hVal : a.val = b.val := by
    by_contra hne; simp [hne] at hDec
  exact array_ext_of_val_eq' hVal

/-- Unfold `decode_checkpoint_lane_one_24` against physical state `sCur`: proves the lane account
is owned by `p` in `sCur` and its physical bytes `(sCur laneAI.key).copied_data` decode as a
`PairForestLaneState24` `st` with `Pubkey.to_bytes masterKey = .ok st.master`,
`st.lane_id = expectedLaneId`, `st.tree.root = root`, and `st.tree.next_leaf_index = seq`. -/
theorem decode_checkpoint_lane_one_24_extract
    {p sys cb rb cl sCur lanesSlice masterKey expectedLaneId idx laneAI root seq}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur lanesSlice)
    (hAt : Slice.index_usize lanesSlice idx = .ok laneAI)
    (hDec : pair_forest_w24.decode_checkpoint_lane_one_24 p masterKey laneAI expectedLaneId =
      .ok (.Ok (root, seq))) :
    (sCur laneAI.key).copied_owner = p ∧
    ∃ (s : Slice U8) (st : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
      s.val = (sCur laneAI.key).copied_data.val ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok st) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok st.master ∧
      st.lane_id = expectedLaneId ∧
      st.tree.root = root ∧
      st.tree.next_leaf_index = seq := by
  unfold pair_forest_w24.decode_checkpoint_lane_one_24 at hDec
  obtain ⟨r, hr, hDec⟩ := bind_ok_inv' hDec
  stepTry' hDec _vr hrOk
  have hOwnAI : laneAI.owner = p := require_program_account_owner' sdk.pubkeyEq (hrOk ▸ hr)
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv' hDec
  obtain ⟨⟨r1, back1⟩, hr1, hDec⟩ := bind_ok_inv' hDec
  cases r1 with
  | Err _ => exact False.elim (ok_err_ne_ok' hDec)
  | Ok v =>
    obtain ⟨s, hs, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨r2, hr2, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨r3, hr3, hDec⟩ := bind_ok_inv' hDec
    stepTry' hDec st hStOk
    have hStDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok st) := by
      have hMap := map_err_ok_of_try' (hStOk ▸ hr3)
      rw [hMap] at hr2; exact hr2
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨_, hDec⟩ := if_bool_ok_inv' hDec
    obtain ⟨aMaster, hMasterBytes, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨b1, hb1, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨hb1False, hDec⟩ := if_bool_err_inv' hDec
    have hMasterEq : st.master = aMaster := array_u8_ne_false_imp_eq (hb1False ▸ hb1)
    obtain ⟨hLaneBne, hDec⟩ := if_bool_err_inv' hDec
    have hPair := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hDec))
    have hMatch := indexed_match hEntry hAt
    have hRefEq : rb v = cb laneAI.data := sdk.borrowCarried.1 laneAI v back1 hr1
    have hSliceEq : s = cb laneAI.data := (sdk.borrowCarried.2.1 v s hs).trans hRefEq
    have hDataEq : s.val = (sCur laneAI.key).copied_data.val := by
      rw [hSliceEq]; exact hMatch.2.2
    exact ⟨hMatch.1.symm.trans hOwnAI, s, st, hDataEq, hStDec,
      hMasterEq.symm ▸ hMasterBytes, bne_eq_false_iff_eq.mp hLaneBne, hPair.1, hPair.2⟩

/-- **Byte-Level Refinement of `AspisV2Pool.pair_forest_w24.read_checkpoint_lanes_w24`**
(`V2-PIN-5`, `REFEREE-FUNDS13.md` §4):
from an accepted `read_checkpoint_lanes_w24 p masterKey master lanesSlice = .ok (.Ok (globalRoot, seqs))`
on physical state `sCur` satisfying `AccountsMatchState24 cb cl sCur lanesSlice` and
`CheckpointLanesRootMatch24 sCur lanesSlice lanes`, PROVES directly through
`pair_forest_global_root_24_pool_match` (symbolic width-24 Poseidon2 refinement) that
`globalRoot` is canonical and satisfies
`DigestM31Match globalRoot (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes)`. -/
theorem read_checkpoint_lanes_w24_refines_model
    {p sys cb rb cl sCur masterKey master lanesSlice globalRoot seqs}
    {lanes : Fin 8 → List Digest24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur lanesSlice)
    (hRead : pair_forest_w24.read_checkpoint_lanes_w24 p masterKey master lanesSlice =
      .ok (.Ok (globalRoot, seqs)))
    (hLanes : CheckpointLanesRootMatch24 sCur lanesSlice lanes) :
    V2.Refine.OnlineProof.DigestM31Match globalRoot
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes) := by
  have hOne : ∀ (k : Fin 8) (idx : Usize) (ai : AI) (root : Array aspis_core.field.M31 10#usize)
      (seq : U64) (expected : U8),
      idx.val = k.val →
      Slice.index_usize lanesSlice idx = .ok ai →
      pair_forest_w24.decode_checkpoint_lane_one_24 p masterKey ai expected = .ok (.Ok (root, seq)) →
      digest24OfArray root = subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (lanes k) := by
    intro k idx ai root seq expected hIdxVal hAt hDec
    obtain ⟨_, s, st, hDataEq, hStDec, _, _, hRootEq, _⟩ :=
      decode_checkpoint_lane_one_24_extract sdk hEntry hAt hDec
    rw [← hRootEq]
    exact hLanes k idx ai s st hIdxVal hAt hDataEq hStDec
  unfold pair_forest_w24.read_checkpoint_lanes_w24 at hRead
  obtain ⟨ai0, hAt0, hRead⟩ := bind_ok_inv' hRead
  obtain ⟨r0Res, hr0Res, hRead⟩ := bind_ok_inv' hRead
  cases r0Res with
  | Err _ => exact False.elim (ok_err_ne_ok' hRead)
  | Ok v0 =>
    obtain ⟨r0, s0⟩ := v0
    obtain ⟨ai1, hAt1, hRead⟩ := bind_ok_inv' hRead
    obtain ⟨r1Res, hr1Res, hRead⟩ := bind_ok_inv' hRead
    cases r1Res with
    | Err _ => exact False.elim (ok_err_ne_ok' hRead)
    | Ok v1 =>
      obtain ⟨r1, s1⟩ := v1
      obtain ⟨ai2, hAt2, hRead⟩ := bind_ok_inv' hRead
      obtain ⟨r2Res, hr2Res, hRead⟩ := bind_ok_inv' hRead
      cases r2Res with
      | Err _ => exact False.elim (ok_err_ne_ok' hRead)
      | Ok v2 =>
        obtain ⟨r2, s2⟩ := v2
        obtain ⟨ai3, hAt3, hRead⟩ := bind_ok_inv' hRead
        obtain ⟨r3Res, hr3Res, hRead⟩ := bind_ok_inv' hRead
        cases r3Res with
        | Err _ => exact False.elim (ok_err_ne_ok' hRead)
        | Ok v3 =>
          obtain ⟨r3, s3⟩ := v3
          obtain ⟨ai4, hAt4, hRead⟩ := bind_ok_inv' hRead
          obtain ⟨r4Res, hr4Res, hRead⟩ := bind_ok_inv' hRead
          cases r4Res with
          | Err _ => exact False.elim (ok_err_ne_ok' hRead)
          | Ok v4 =>
            obtain ⟨r4, s4⟩ := v4
            obtain ⟨ai5, hAt5, hRead⟩ := bind_ok_inv' hRead
            obtain ⟨r5Res, hr5Res, hRead⟩ := bind_ok_inv' hRead
            cases r5Res with
            | Err _ => exact False.elim (ok_err_ne_ok' hRead)
            | Ok v5 =>
              obtain ⟨r5, s5⟩ := v5
              obtain ⟨ai6, hAt6, hRead⟩ := bind_ok_inv' hRead
              obtain ⟨r6Res, hr6Res, hRead⟩ := bind_ok_inv' hRead
              cases r6Res with
              | Err _ => exact False.elim (ok_err_ne_ok' hRead)
              | Ok v6 =>
                obtain ⟨r6, s6⟩ := v6
                obtain ⟨ai7, hAt7, hRead⟩ := bind_ok_inv' hRead
                obtain ⟨r7Res, hr7Res, hRead⟩ := bind_ok_inv' hRead
                cases r7Res with
                | Err _ => exact False.elim (ok_err_ne_ok' hRead)
                | Ok v7 =>
                  obtain ⟨r7, s7⟩ := v7
                  have hM0 := hOne ⟨0, by decide⟩ 0#usize ai0 r0 s0 0#u8 rfl hAt0 hr0Res
                  have hM1 := hOne ⟨1, by decide⟩ 1#usize ai1 r1 s1 1#u8 rfl hAt1 hr1Res
                  have hM2 := hOne ⟨2, by decide⟩ 2#usize ai2 r2 s2 2#u8 rfl hAt2 hr2Res
                  have hM3 := hOne ⟨3, by decide⟩ 3#usize ai3 r3 s3 3#u8 rfl hAt3 hr3Res
                  have hM4 := hOne ⟨4, by decide⟩ 4#usize ai4 r4 s4 4#u8 rfl hAt4 hr4Res
                  have hM5 := hOne ⟨5, by decide⟩ 5#usize ai5 r5 s5 5#u8 rfl hAt5 hr5Res
                  have hM6 := hOne ⟨6, by decide⟩ 6#usize ai6 r6 s6 6#u8 rfl hAt6 hr6Res
                  have hM7 := hOne ⟨7, by decide⟩ 7#usize ai7 r7 s7 7#u8 rfl hAt7 hr7Res
                  let arr : Array (Array aspis_core.field.M31 10#usize) 8#usize :=
                    Array.make 8#usize [r0, r1, r2, r3, r4, r5, r6, r7]
                  have hGlobalSpec : ∀ g,
                      pair_forest_w24.pair_forest_global_root_24_pool arr = .ok g →
                      V2.Refine.OnlineProof.DigestM31Match g
                        (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes) := by
                    intro g hG
                    obtain ⟨g', hG', hMatch⟩ := pair_forest_global_root_24_pool_match arr
                    cases Result.ok_injective (hG.symm.trans hG')
                    have hFunEq : (fun l : Fin 8 =>
                        digest24OfArray (arr.val[l.val]'(by
                          have h := arr.property; change arr.val.length = 8 at h; omega))) =
                        (fun l : Fin 8 =>
                          subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (lanes l)) := by
                      funext l
                      fin_cases l
                      · exact hM0
                      · exact hM1
                      · exact hM2
                      · exact hM3
                      · exact hM4
                      · exact hM5
                      · exact hM6
                      · exact hM7
                    unfold forestGlobalRoot
                    rwa [hFunEq] at hMatch
                  dsimp only at hRead
                  cases hHas : master.has_checkpoint with
                  | true =>
                    rw [hHas] at hRead
                    simp only [↓reduceIte] at hRead
                    obtain ⟨_, _, hRead⟩ := bind_ok_inv' hRead
                    obtain ⟨_, hRead⟩ := if_bool_err_inv' hRead
                    obtain ⟨g, hG, hRead⟩ := bind_ok_inv' hRead
                    obtain ⟨_, _, hRead⟩ := bind_ok_inv' hRead
                    obtain ⟨_, hRead⟩ := if_bool_ok_inv' hRead
                    have hPair := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hRead))
                    rw [← hPair.1]
                    exact hGlobalSpec g hG
                  | false =>
                    rw [hHas] at hRead
                    simp only [Bool.false_eq_true, ↓reduceIte] at hRead
                    obtain ⟨g, hG, hRead⟩ := bind_ok_inv' hRead
                    obtain ⟨_, _, hRead⟩ := bind_ok_inv' hRead
                    obtain ⟨_, hRead⟩ := if_bool_ok_inv' hRead
                    have hPair := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hRead))
                    rw [← hPair.1]
                    exact hGlobalSpec g hG

/-! ## 4. Headline Theorem 3: Byte-Level Refinement of `verify_return_data_w24` (Zero Proposed Rows) -/

/-- `IncrementalMerkleTree24.decode` guarantees `DigestCanonical tree.root`. -/
theorem incrementalMerkleTree24_decode_root_canonical
    {bytes : Slice U8} {tree : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (h : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode bytes = .ok (.Ok tree)) :
    DigestCanonical tree.root := by
  unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode at h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  stepTry' h _v0 _hv0
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  stepTry' h rootBytes _hRootBytes
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv' h
  stepTry' h root hRootOk
  have hRootCan : DigestCanonical root :=
    decode_digest24_canonical_canonical rootBytes root (hRootOk ▸ hr4)
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  stepTry' h _fr _hFr
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  stepTry' h _val _hVal
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  exact hRootCan

/-- `PairForestTerminalResult24.decode` guarantees `DigestCanonical res.afterstate.next_root`. -/
theorem pairForestTerminalResult24_decode_root_canonical
    {bytes : Slice U8} {res : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode bytes = .ok (.Ok res)) :
    DigestCanonical res.afterstate.next_root := by
  unfold aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode at h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  stepTry' h _v0 _hv0
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨_, _, h⟩ := bind_ok_inv' h
  obtain ⟨s2, _, h⟩ := bind_ok_inv' h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv' h
  stepTry' h aft hAftOk
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have hAft : aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode s2 = .ok (.Ok aft) :=
    hAftOk ▸ hr2
  unfold aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode at hAft
  obtain ⟨rt, hrt, hAft⟩ := bind_ok_inv' hAft
  stepTry' hAft tree hTreeOk
  cases core.result.Result.Ok.inj (Result.ok_injective hAft)
  exact incrementalMerkleTree24_decode_root_canonical (hTreeOk ▸ hrt)

/-- Pure stdlib proof (ZERO proposed rows, using `AspisV2Pool`'s defined `CoreCmpPartialEqOption.eq`):
`Option.ne o (some x) = .ok false` implies `o = some x`. -/
private theorem option_u64_ne_false_imp_eq {o : Option U64} {x : U64}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some x) = .ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  dsimp only [core.option.Option.Insts.CoreCmpPartialEqOption] at h
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases o with
  | none =>
    simp only [bind_tc_ok] at h
    have := Result.ok_injective h; cases this
  | some y =>
    dsimp only at h
    unfold liftFun2 core.cmp.impls.PartialEqU64.eq at h
    simp only [bind_tc_ok] at h
    have hF : decide (¬ decide (y = x) = true) = false := Result.ok_injective h
    have hT : decide (y = x) = true := by cases h1 : decide (y = x) <;> simp [h1] at hF ⊢
    exact congrArg some (of_decide_eq_true hT)

private theorem u64_checked_add_one_val {idx nextIdx : U64}
    (h : U64.checked_add idx 1#u64 = some nextIdx) :
    nextIdx.val = idx.val + 1 := by
  have hSpec := U64.checked_add_bv_spec idx 1#u64
  rw [h] at hSpec
  exact hSpec.2.1

/-- **Byte-Level Refinement of `AspisV2Pool.pair_forest_w24.verify_return_data_w24`**
(`V2-PIN-5`, `REFEREE-FUNDS13.md` §4, **zero proposed rows**):
from `verify_return_data_w24 req masterKey lane retBytes = .ok (.Ok (laneBytes, nextRoot, nextIdx))`,
proves:
1. `retBytes` decodes via `PairForestTerminalResult24.decode` to `res` with canonical `nextRoot`;
2. `req.payment` encodes via `PaymentPublic24.encode` to 316-byte `payBytes`, and
   `res.binding_hash` equals `binding_24 req.verifier_profile req.verifier_release req.pool dom
   req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payBytes.to_slice`;
3. `nextIdx = res.afterstate.next_pair_index` satisfies the exact checked increment
   `nextIdx.val = lane.tree.next_leaf_index.val + 1`;
4. `laneBytes` is the exact 928-byte `PairForestLaneState24.encode` of the updated lane state
   with `tree := { next_leaf_index := nextIdx, root := nextRoot, frontier := res.afterstate.next_frontier }`. -/
theorem verify_return_data_w24_refines_model
    {req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {masterKey : PK}
    {lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {retBytes : Slice U8}
    {laneBytes : Array U8 928#usize}
    {nextRoot : Array aspis_core.field.M31 10#usize}
    {nextIdx : U64}
    (hVer : pair_forest_w24.verify_return_data_w24 req masterKey lane retBytes =
      .ok (.Ok (laneBytes, nextRoot, nextIdx))) :
    ∃ (res : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
      (payBytes : Array U8 316#usize)
      (dom : Array U8 32#usize)
      (expectedBinding : Array U8 32#usize)
      (masterBytes : Array U8 32#usize),
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode retBytes = .ok (.Ok res) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode req.payment = .ok (.Ok payBytes) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment = .ok dom ∧
      pair_forest_w24.binding_24 req.verifier_profile req.verifier_release req.pool dom
        req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index (Array.to_slice payBytes) =
        .ok expectedBinding ∧
      res.binding_hash = expectedBinding ∧
      res.afterstate.next_root = nextRoot ∧
      res.afterstate.next_pair_index = nextIdx ∧
      nextIdx.val = lane.tree.next_leaf_index.val + 1 ∧
      DigestCanonical nextRoot ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok masterBytes ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
        { lane with
          master := masterBytes,
          lane_id := req.output_lane,
          tree :=
            { next_leaf_index := nextIdx,
              root := nextRoot,
              frontier := res.afterstate.next_frontier } } = .ok laneBytes := by
  unfold pair_forest_w24.verify_return_data_w24 at hVer
  obtain ⟨r, hr, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨r1, hr1, hVer⟩ := bind_ok_inv' hVer
  stepTry' hVer res hResOk
  have hResDec : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode retBytes =
      .ok (.Ok res) := by
    have hMap := map_err_ok_of_try' (hResOk ▸ hr1)
    rw [hMap] at hr; exact hr
  have hRootCan : DigestCanonical res.afterstate.next_root :=
    pairForestTerminalResult24_decode_root_canonical hResDec
  obtain ⟨r2, hr2, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨r3, hr3, hVer⟩ := bind_ok_inv' hVer
  stepTry' hVer payBytes hPayOk
  have hPayEnc : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode req.payment =
      .ok (.Ok payBytes) := by
    have hMap := map_err_ok_of_try' (hPayOk ▸ hr3)
    rw [hMap] at hr2; exact hr2
  obtain ⟨dom, hDom, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨s, hs, hVer⟩ := bind_ok_inv' hVer
  have hsEq : s = Array.to_slice payBytes := (Result.ok_injective hs).symm
  subst hsEq
  obtain ⟨expectedBinding, hBind, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨b0, hb0, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨hb0False, hVer⟩ := if_bool_err_inv' hVer
  have hBindEq : res.binding_hash = expectedBinding :=
    array_u8_ne_false_imp_eq (hb0False ▸ hb0)
  obtain ⟨o, ho, hVer⟩ := bind_ok_inv' hVer
  have hoEq : o = U64.checked_add lane.tree.next_leaf_index 1#u64 := (Result.ok_injective ho).symm
  subst hoEq
  obtain ⟨b1, hb1, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨hb1False, hVer⟩ := if_bool_err_inv' hVer
  have hChecked : U64.checked_add lane.tree.next_leaf_index 1#u64 = some res.afterstate.next_pair_index :=
    option_u64_ne_false_imp_eq (hb1False ▸ hb1)
  have hNextVal : res.afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 :=
    u64_checked_add_one_val hChecked
  obtain ⟨masterBytes, hMasterBytes, hVer⟩ := bind_ok_inv' hVer
  obtain ⟨encBytes, hEnc, hVer⟩ := bind_ok_inv' hVer
  have hTup := core.result.Result.Ok.inj (Result.ok_injective hVer)
  have hImgEq : encBytes = laneBytes := congrArg Prod.fst hTup
  have hRootEq : res.afterstate.next_root = nextRoot := congrArg (fun p => p.2.1) hTup
  have hIdxEq : res.afterstate.next_pair_index = nextIdx := congrArg (fun p => p.2.2) hTup
  subst hImgEq
  refine ⟨res, payBytes, dom, expectedBinding, masterBytes,
    hResDec, hPayEnc, hDom, hBind, hBindEq, hRootEq, hIdxEq,
    by rw [← hIdxEq]; exact hNextVal,
    by rw [← hRootEq]; exact hRootCan,
    hMasterBytes, by rw [← hRootEq, ← hIdxEq]; exact hEnc⟩

/-! ## 5. Unconditional `D1AirRelation` Append-Chain & Cross-Crate `Asq2VerifierCpiRow24` Discharge -/

private theorem append_edges_match_d1 (k : Fin 20) :
    V2.Sound.IOP.Payment.edgeD1 ⟨20 + 2 * k.val, by omega⟩ =
      ⟨3, k.val, ⟨16 * (33 + k.val) + 11, 0, 0, 10⟩, ⟨16 * (34 + k.val) + 12, 0, 0, 10⟩⟩ ∧
    V2.Sound.IOP.Payment.edgeD1 ⟨21 + 2 * k.val, by omega⟩ =
      ⟨4, k.val, ⟨16 * (33 + k.val) + 11, 1, 0, 10⟩, ⟨16 * (34 + k.val), 0, 10, 10⟩⟩ := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

/-- Canonical Option B3 pair-leaf digest determined by a validated verifier statement `s`:
`pairLeafCompress24 s.recipient s.change true` on transfer, `pairLeafCompress24 s.change zeroDigest24 false`
on withdrawal. -/
noncomputable def statementPairLeaf24 (s : V2.Sound.IOP.Payment.Statement) : Digest24 :=
  if s.transfer then pairLeafCompress24 modelPoseidon24Ops s.recipient s.change true
  else pairLeafCompress24 modelPoseidon24Ops s.change zeroDigest24 false

/-- **Discharging `hNextRoot` and `hAtCarry` from the D1 AIR relation**:
on any valid D1 AIR witness `w` (`Valid (baseD1 s v2Geometry) w`, i.e. `air.1` from `E.extracted`),
blocks `33..53` compute the exact 20-level Poseidon2-24 `appendChain` starting from
`statementPairLeaf24 s`, pinning `s.nextRoot` at block `53` and `s.after (carry s)` at
block `33 + carry s` (whenever `carry s < 20`). -/
theorem d1AirRelation_appendChain
    {s : V2.Sound.IOP.Payment.Statement}
    {w : V2.Sound.IOP.Witness V2.Sound.M}
    (hValid : V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.baseD1 s V2.Sound.Geom.v2Geometry) w) :
    s.nextRoot =
      appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier
        (statementPairLeaf24 s) 20 ∧
    (V2.Sound.IOP.Payment.carry s < 20 →
      s.after (V2.Sound.IOP.Payment.carry s) =
        appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier
          (statementPairLeaf24 s) (V2.Sound.IOP.Payment.carry s)) := by
  have hBase : rowDigest w 539 0 = statementPairLeaf24 s := by
    have hPL := pairLeaf_block_spec_33 V2.Sound.Geom.v2Geometry w hValid
    change rowDigest w 539 0 = pairLeafCompress24 modelPoseidon24Ops
      (rowDigest w 540 0) (rowDigest w 528 10) s.transfer at hPL
    unfold statementPairLeaf24
    cases ht : s.transfer with
    | true =>
      rw [ht] at hPL
      simp only [↓reduceIte]
      have hL : rowDigest w 540 0 = s.recipient := by
        have hConn : rowDigest w 459 0 = rowDigest w 540 0 := by
          funext j
          have hc := connectedM V2.Sound.Geom.v2Geometry w hValid ⟨17, by decide⟩
            (by unfold V2.Sound.IOP.Payment.enabledD1; simp [V2.Sound.IOP.Payment.edgeD1, V2.Sound.IOP.Payment.edgesD1, ht])
            j.val j.isLt j.isLt
          exact hc
        rw [← hConn]
        exact pin_recipient V2.Sound.Geom.v2Geometry w hValid ht
      have hR : rowDigest w 528 10 = s.change := by
        have hConn : rowDigest w 507 0 = rowDigest w 528 10 := by
          funext j
          have hc := connectedM V2.Sound.Geom.v2Geometry w hValid ⟨19, by decide⟩
            (by unfold V2.Sound.IOP.Payment.enabledD1; simp [V2.Sound.IOP.Payment.edgeD1, V2.Sound.IOP.Payment.edgesD1, ht])
            j.val j.isLt j.isLt
          exact hc
        rw [← hConn]
        exact pin_change V2.Sound.Geom.v2Geometry w hValid
      rw [hPL, hL, hR]
    | false =>
      rw [ht] at hPL
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hL : rowDigest w 540 0 = s.change := by
        have hConn : rowDigest w 507 0 = rowDigest w 540 0 := by
          funext j
          have hc := connectedM V2.Sound.Geom.v2Geometry w hValid ⟨18, by decide⟩
            (by unfold V2.Sound.IOP.Payment.enabledD1; simp [V2.Sound.IOP.Payment.edgeD1, V2.Sound.IOP.Payment.edgesD1, ht])
            j.val j.isLt j.isLt
          exact hc
        rw [← hConn]
        exact pin_change V2.Sound.Geom.v2Geometry w hValid
      have hR : rowDigest w 528 10 = zeroDigest24 := by
        funext j
        have hInit := initial_zero_eq V2.Sound.Geom.v2Geometry w hValid 33 (by decide) (10 + j.val) (by omega)
        have hn33 : V2.Sound.IOP.Payment.node 33 := by unfold V2.Sound.IOP.Payment.node; omega
        simp only [V2.Sound.IOP.Payment.initialD1, hn33, show (33 : Nat) ≠ 4 by decide,
          show 10 ≤ 10 + j.val ∧ 10 + j.val < 20 by omega, and_self, ht, Bool.false_eq_true, ↓reduceIte] at hInit
        rw [cell_ordered_eq_lift] at hInit
        unfold rowDigest zeroDigest24
        exact liftM24_injective (by change liftM24 (cellM w (16 * 33) (10 + j.val)) = liftM24 0; rw [hInit]; exact (map_zero _).symm)
      rw [hPL, hL, hR]
  have hChain : ∀ k : Nat, k ≤ 20 →
      rowDigest w (16 * (33 + k) + 11) 0 =
        appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier
          (statementPairLeaf24 s) k := by
    intro k
    induction k with
    | zero =>
      intro _; simpa [appendChain] using hBase
    | succ k ih =>
      intro hk
      have hk20 : k < 20 := by omega
      have hPrev := ih (by omega)
      have hNode : V2.Sound.IOP.Payment.node (34 + k) := by
        unfold V2.Sound.IOP.Payment.node; omega
      have hBlk := node_block_spec V2.Sound.Geom.v2Geometry w hValid (34 + k) (by omega) hNode
        (by omega) (by omega)
      have hBlk' : rowDigest w (16 * (33 + (k + 1)) + 11) 0 =
          modelPoseidon24Ops.nodeCompress (rowDigest w (16 * (34 + k) + 12) 0)
            (rowDigest w (16 * (34 + k)) 10) := by
        simpa [show 33 + (k + 1) = 34 + k by omega] using hBlk
      obtain ⟨hEdge3, hEdge4⟩ := append_edges_match_d1 ⟨k, hk20⟩
      rw [hBlk']
      simp only [appendChain]
      cases hBit : s.appendIndex.testBit k with
      | true =>
        simp only [↓reduceIte]
        have hLeft : rowDigest w (16 * (34 + k) + 12) 0 = s.frontier k := by
          funext j
          have hz := payment_zero V2.Sound.Geom.v2Geometry w hValid (16 * (34 + k) + 12) (by omega)
            (84 + j.val) (by omega)
          simp only [V2.Sound.IOP.Payment.paymentD1,
            show ¬ (84 + j.val < 24) by omega, show ¬ (84 + j.val < 48) by omega,
            show ¬ (84 + j.val < 84) by omega, show 84 + j.val < 94 by omega,
            ↓reduceDIte, ↓reduceIte, V2.Sound.IOP.Payment.digests,
            show (16 * (34 + k) + 12) / 16 = 34 + k by omega,
            show (16 * (34 + k) + 12) % 16 = 12 by omega,
            show ¬ (12 = 11) by decide,
            show 34 ≤ 34 + k ∧ 34 + k < 54 by omega,
            show 34 + k - 34 = k by omega,
            show 84 + j.val - 84 = j.val by omega, hBit] at hz
          rw [cell_ordered_eq_lift] at hz
          unfold rowDigest; rw [Nat.zero_add]
          exact liftM24_injective (sub_eq_zero.mp hz)
        have hRight : rowDigest w (16 * (34 + k)) 10 = rowDigest w (16 * (33 + k) + 11) 0 := by
          funext j
          have hc := connectedM V2.Sound.Geom.v2Geometry w hValid ⟨21 + 2 * k, by omega⟩
            (by unfold V2.Sound.IOP.Payment.enabledD1; rw [hEdge4]; simp [hBit])
            j.val (by rw [hEdge4]; exact j.isLt) (by rw [hEdge4]; exact j.isLt)
          rw [hEdge4] at hc
          exact hc.symm
        rw [hLeft, hRight, hPrev]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hLeft : rowDigest w (16 * (34 + k) + 12) 0 = rowDigest w (16 * (33 + k) + 11) 0 := by
          funext j
          have hc := connectedM V2.Sound.Geom.v2Geometry w hValid ⟨20 + 2 * k, by omega⟩
            (by unfold V2.Sound.IOP.Payment.enabledD1; rw [hEdge3]; simp [hBit])
            j.val (by rw [hEdge3]; exact j.isLt) (by rw [hEdge3]; exact j.isLt)
          rw [hEdge3] at hc
          exact hc.symm
        have hRight : rowDigest w (16 * (34 + k)) 10 =
            emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 k := by
          rw [← emptyAt_eq_emptyNode k (by omega)]
          funext j
          have hz := payment_zero V2.Sound.Geom.v2Geometry w hValid (16 * (34 + k)) (by omega)
            (84 + j.val) (by omega)
          simp only [V2.Sound.IOP.Payment.paymentD1,
            show ¬ (84 + j.val < 24) by omega, show ¬ (84 + j.val < 48) by omega,
            show ¬ (84 + j.val < 84) by omega, show 84 + j.val < 94 by omega,
            ↓reduceDIte, ↓reduceIte, V2.Sound.IOP.Payment.digests,
            show (16 * (34 + k)) / 16 = 34 + k by omega,
            show (16 * (34 + k)) % 16 = 0 by omega,
            show ¬ (0 = 11) by decide,
            show 34 ≤ 34 + k ∧ 34 + k < 54 by omega,
            show 34 + k - 34 = k by omega,
            show 84 + j.val - 84 = j.val by omega, hBit, Bool.false_eq_true] at hz
          rw [cell_ordered_eq_lift] at hz
          unfold rowDigest V2.Sound.IOP.Payment.emptyAt
          exact liftM24_injective ((sub_eq_zero.mp hz).trans (liftM24_natCast _).symm)
        rw [hLeft, hRight, hPrev]
  refine ⟨?_, ?_⟩
  · have hPin53 : rowDigest w (16 * 53 + 11) 0 = s.nextRoot := by
      funext j
      have h1 := digest_pin_11 V2.Sound.Geom.v2Geometry w hValid 53 (by decide) j
      have hNc : ¬ (V2.Sound.IOP.Payment.carry s < 20 ∧ 53 = 33 + V2.Sound.IOP.Payment.carry s) := by omega
      simp only [↓reduceIte, hNc, show (53 : Nat) ≠ 56 by decide, show (53 : Nat) ≠ 26 by decide,
        show (53 : Nat) ≠ 28 by decide, show (53 : Nat) ≠ 31 by decide, false_and, add_zero, zero_add] at h1
      rw [cell_ordered_eq_lift] at h1
      unfold rowDigest; rw [Nat.zero_add]
      exact liftM24_injective (sub_eq_zero.mp h1)
    rw [← hPin53]
    exact hChain 20 (le_refl 20)
  · intro hCarry
    have hPinC : rowDigest w (16 * (33 + V2.Sound.IOP.Payment.carry s) + 11) 0 =
        s.after (V2.Sound.IOP.Payment.carry s) := by
      funext j
      have h1 := digest_pin_11 V2.Sound.Geom.v2Geometry w hValid (33 + V2.Sound.IOP.Payment.carry s)
        (by omega) j
      simp only [↓reduceIte, hCarry, and_self,
        show 33 + V2.Sound.IOP.Payment.carry s ≠ 56 by omega,
        show 33 + V2.Sound.IOP.Payment.carry s ≠ 26 by omega,
        show 33 + V2.Sound.IOP.Payment.carry s ≠ 28 by omega,
        show 33 + V2.Sound.IOP.Payment.carry s ≠ 31 by omega,
        show 33 + V2.Sound.IOP.Payment.carry s ≠ 53 by omega,
        false_and, add_zero, zero_add] at h1
      rw [cell_ordered_eq_lift] at h1
      unfold rowDigest; rw [Nat.zero_add]
      exact liftM24_injective (sub_eq_zero.mp h1)
    rw [← hPinC]
    exact hChain (V2.Sound.IOP.Payment.carry s) (by omega)

/-- Pure cross-crate equality of `decode_digest24_canonical` between `AspisV2Pool` and `AspisV2`. -/
private theorem decode_digest24_canonical_pool_eq_verifier' (b : Array U8 40#usize) :
    AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical b =
      AspisV2.aspis_statement.poseidon24.decode_digest24_canonical b := by
  unfold AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical
    AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical_loop
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop
  have hZero : (AspisV2Pool.aspis_core.field.M31.ZERO : U32) =
      (AspisV2.aspis_core.field.M31.ZERO : U32) := by
    unfold AspisV2Pool.aspis_core.field.M31.ZERO AspisV2.aspis_core.field.M31.ZERO; rfl
  change loop _ (Array.repeat 10#usize (AspisV2Pool.aspis_core.field.M31.ZERO : U32), 0#usize) =
    loop _ (Array.repeat 10#usize (AspisV2.aspis_core.field.M31.ZERO : U32), 0#usize)
  rw [hZero]
  congr 1
  funext ⟨out, i⟩
  unfold AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical_loop.body
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop.body
    AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
    AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
    AspisV2Pool.aspis_core.field.P AspisV2.aspis_core.field.P
  rfl

/-- Pure cross-crate equality of `decode_frontier` between `AspisV2Pool` and `AspisV2`. -/
private theorem decode_frontier_pool_eq_verifier (bytes : Slice U8) :
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.decode_frontier bytes =
      AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier bytes := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.decode_frontier
    AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop
    AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2Pool.aspis_core.field.M31.ZERO AspisV2.aspis_core.field.M31.ZERO
  have hBody :
      (fun (p : Array (Array U32 10#usize) 20#usize × Usize) => match p with
        | (frontier1, l1) => AspisV2Pool.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body bytes frontier1 l1) =
      (fun (p : Array (Array U32 10#usize) 20#usize × Usize) => match p with
        | (frontier1, l1) => AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body bytes frontier1 l1) := by
    funext ⟨fr, l⟩
    unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body
      AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    simp only [decode_digest24_canonical_pool_eq_verifier']
    rfl
  rw [hBody]

/-- Pure cross-crate agreement of `IncrementalMerkleTree24.decode` between `AspisV2Pool` and
`AspisV2` on identical bytes. -/
theorem pool_verifier_tree_decode_agree {bytes : Slice U8}
    {tP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    {tV : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode bytes = .ok (.Ok tP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode bytes = .ok (.Ok tV)) :
    tP.next_leaf_index = tV.next_leaf_index ∧ tP.root = tV.root ∧ tP.frontier = tV.frontier := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode at hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨s0P, hs0P, hP⟩ := bind_ok_inv' hP; obtain ⟨s0V, hs0V, hV⟩ := bind_ok_inv' hV
  cases Result.ok_injective (hs0P.symm.trans hs0V)
  obtain ⟨r0P, hr0P, hP⟩ := bind_ok_inv' hP; obtain ⟨r0V, hr0V, hV⟩ := bind_ok_inv' hV
  cases Result.ok_injective (hr0P.symm.trans hr0V)
  obtain ⟨r1P, hr1P, hP⟩ := bind_ok_inv' hP; stepTry' hP v0P hv0P
  obtain ⟨r1V, hr1V, hV⟩ := bind_ok_inv' hV; stepTry' hV v0V hv0V
  have hv0Eq : v0P = v0V := by
    have h1 := map_err_ok_of_try' (hv0P ▸ hr1P)
    have h2 := map_err_ok_of_try' (hv0V ▸ hr1V)
    exact core.result.Result.Ok.inj (h1.symm.trans h2)
  subst hv0Eq
  obtain ⟨nP, hnP, hP⟩ := bind_ok_inv' hP; obtain ⟨nV, hnV, hV⟩ := bind_ok_inv' hV
  cases Result.ok_injective (hnP.symm.trans hnV)
  obtain ⟨s1P, hs1P, hP⟩ := bind_ok_inv' hP; obtain ⟨s1V, hs1V, hV⟩ := bind_ok_inv' hV
  cases Result.ok_injective (hs1P.symm.trans hs1V)
  obtain ⟨r2P, hr2P, hP⟩ := bind_ok_inv' hP; obtain ⟨r2V, hr2V, hV⟩ := bind_ok_inv' hV
  cases Result.ok_injective (hr2P.symm.trans hr2V)
  obtain ⟨r3P, hr3P, hP⟩ := bind_ok_inv' hP; stepTry' hP v1P hv1P
  obtain ⟨r3V, hr3V, hV⟩ := bind_ok_inv' hV; stepTry' hV v1V hv1V
  have hv1Eq : v1P = v1V := by
    have h1 := map_err_ok_of_try' (hv1P ▸ hr3P)
    have h2 := map_err_ok_of_try' (hv1V ▸ hr3V)
    exact core.result.Result.Ok.inj (h1.symm.trans h2)
  subst hv1Eq
  obtain ⟨r4P, hr4P, hP⟩ := bind_ok_inv' hP; stepTry' hP v2P hv2P
  obtain ⟨r4V, hr4V, hV⟩ := bind_ok_inv' hV; stepTry' hV v2V hv2V
  rw [decode_digest24_canonical_pool_eq_verifier'] at hr4P
  cases Result.ok_injective (hr4P.symm.trans hr4V)
  cases core.result.Result.Ok.inj (hv2P.symm.trans hv2V)
  obtain ⟨r5P, hr5P, hP⟩ := bind_ok_inv' hP; stepTry' hP v3P hv3P
  obtain ⟨r5V, hr5V, hV⟩ := bind_ok_inv' hV; stepTry' hV v3V hv3V
  rw [decode_frontier_pool_eq_verifier] at hr5P
  cases Result.ok_injective (hr5P.symm.trans hr5V)
  cases core.result.Result.Ok.inj (hv3P.symm.trans hv3V)
  obtain ⟨r6P, _, hP⟩ := bind_ok_inv' hP; stepTry' hP _v4P _hv4P
  obtain ⟨r6V, _, hV⟩ := bind_ok_inv' hV; stepTry' hV _v4V _hv4V
  cases core.result.Result.Ok.inj (Result.ok_injective hP)
  cases core.result.Result.Ok.inj (Result.ok_injective hV)
  exact ⟨rfl, rfl, rfl⟩

/-- Pure cross-crate agreement of `PairVerifiedAfterstate24.decode`. -/
theorem pool_verifier_afterstate_decode_agree {bytes : Slice U8}
    {aP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24}
    {aV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode bytes = .ok (.Ok aP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode bytes = .ok (.Ok aV)) :
    aP.next_pair_index = aV.next_pair_index ∧
    aP.next_root = aV.next_root ∧
    aP.next_frontier = aV.next_frontier := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode at hV
  obtain ⟨rP, hrP, hP⟩ := bind_ok_inv' hP; stepTry' hP tP htP
  obtain ⟨rV, hrV, hV⟩ := bind_ok_inv' hV; stepTry' hV tV htV
  cases core.result.Result.Ok.inj (Result.ok_injective hP)
  cases core.result.Result.Ok.inj (Result.ok_injective hV)
  exact pool_verifier_tree_decode_agree (htP ▸ hrP) (htV ▸ hrV)

/-- Pure cross-crate agreement of `PairForestLaneState24.decode` on the embedded tree fields. -/
theorem pool_verifier_lane_decode_agree {bytes : Slice U8}
    {lP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {lV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode bytes = .ok (.Ok lP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode bytes = .ok (.Ok lV)) :
    lP.tree.next_leaf_index = lV.tree.next_leaf_index ∧
    lP.tree.root = lV.tree.root ∧
    lP.tree.frontier = lV.tree.frontier := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_prop_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_prop_direct_err_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  stepTry' hP _mP _hmP; stepTry' hV _mV _hmV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  obtain ⟨_, hP⟩ := if_bool_direct_err_inv' hP; obtain ⟨_, hV⟩ := if_bool_direct_err_inv' hV
  obtain ⟨s4P, hs4P, hP⟩ := bind_ok_inv' hP; obtain ⟨s4V, hs4V, hV⟩ := bind_ok_inv' hV
  have hHdrEq : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES =
      AspisV2.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES := by
    unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES
      AspisV2.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES; rfl
  rw [hHdrEq] at hs4P
  cases Result.ok_injective (hs4P.symm.trans hs4V)
  obtain ⟨r2P, hr2P, hP⟩ := bind_ok_inv' hP; stepTry' hP tP htP
  obtain ⟨r2V, hr2V, hV⟩ := bind_ok_inv' hV; stepTry' hV tV htV
  cases core.result.Result.Ok.inj (Result.ok_injective hP)
  cases core.result.Result.Ok.inj (Result.ok_injective hV)
  exact pool_verifier_tree_decode_agree (htP ▸ hr2P) (htV ▸ hr2V)

private theorem vec_index_mut_range_copy_slice {v : alloc.vec.Vec U8} {s s2 src : Slice U8}
    {back : Slice U8 → alloc.vec.Vec U8} {st en : Usize}
    (hIdx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      v { start := st, «end» := en } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    (back s2).val.length = v.val.length ∧
    st.val ≤ en.val ∧ en.val ≤ v.val.length ∧ src.val.length = en.val - st.val ∧
    (back s2).val.slice st.val en.val = src.val := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hIdx
  dsimp only at hIdx
  split at hIdx
  · rename_i hCond
    simp only [bind_tc_ok, Pure.pure] at hIdx
    have hPair := Result.ok_injective hIdx
    have hsEq := (Prod.mk.inj hPair).1
    have hBackEq := (Prod.mk.inj hPair).2
    unfold core.slice.Slice.copy_from_slice at hCopy
    split at hCopy
    · rename_i hLenEq
      have hs2Eq : s2 = src := (Result.ok_injective hCopy).symm
      rw [hs2Eq, ← hBackEq]
      have hStEn : st.val ≤ en.val := hCond.1
      have hVSlice : v.slice.val = v.val := rfl
      have hEnLe : en.val ≤ v.val.length := by
        have h := hCond.2
        change en.val ≤ v.slice.val.length at h
        rw [hVSlice] at h; exact h
      have hSrcLen : src.val.length = en.val - st.val := by
        have h1 : s.len.val = src.len.val := congrArg UScalar.val hLenEq
        rw [← hsEq] at h1
        simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice, List.length_take,
          List.length_drop, hVSlice] at h1
        omega
      refine ⟨?_, hStEn, hEnLe, hSrcLen, ?_⟩
      · change (Slice.from ((v.slice.val).setSlice! st.val src.val) _).val.length = v.val.length
        rw [Slice.from_val, List.length_setSlice!, hVSlice]
      · change (Slice.from ((v.slice.val).setSlice! st.val src.val) _).val.slice st.val en.val = src.val
        rw [Slice.from_val, hVSlice]
        unfold List.slice List.setSlice!
        dsimp only
        have hMin : min src.val.length (v.val.length - st.val) = src.val.length :=
          Nat.min_eq_left (by omega)
        rw [hMin, List.take_of_length_le (le_refl _)]
        have hTakeLen : (v.val.take st.val).length = st.val := by rw [List.length_take]; omega
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by rw [hTakeLen]), List.nil_append,
          List.take_append_of_le_length (by omega),
          show en.val - st.val = src.val.length by omega, List.take_of_length_le (le_refl _)]
    · simp at hCopy
  · exfalso
    obtain ⟨_, hFail, _⟩ := bind_ok_inv' hIdx
    simp at hFail

/-- `encode_result_w24` copies `afterstate_bytes` verbatim to bytes `40..40+TREE_STATE_24_BYTES`
of `retVec`, so `PairForestTerminalResult24.decode retVec.deref` decodes `afterstate_bytes` directly. -/
theorem encode_result_w24_afterstate_decode
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {live_seq : U64} {payArr : Array U8 316#usize} {afterstate_bytes : Slice U8}
    {retVec : alloc.vec.Vec U8}
    {res : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24}
    (hEnc : AspisV2.r1_pool_adapter_w24.encode_result_w24 req live_seq payArr afterstate_bytes =
      .ok (.Ok retVec))
    (hDec : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode
      (alloc.vec.Vec.deref retVec) = .ok (.Ok res)) :
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode
      afterstate_bytes = .ok (.Ok res.afterstate) := by
  unfold AspisV2.r1_pool_adapter_w24.encode_result_w24 at hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨⟨_, _⟩, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨⟨_, _⟩, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨i1V, hi1V, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨i2V, hi2V, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨⟨s6, back2⟩, hIdx2, hEnc⟩ := bind_ok_inv' hEnc
  obtain ⟨s7, hCopy2, hEnc⟩ := bind_ok_inv' hEnc
  have hRetEq : back2 s7 = retVec := core.result.Result.Ok.inj (Result.ok_injective hEnc)
  obtain ⟨_, _, _, _, hSliceEq⟩ := vec_index_mut_range_copy_slice hIdx2 hCopy2
  rw [hRetEq] at hSliceEq
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode at hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv' hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv' hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  stepTry' hDec _bh _hbh
  obtain ⟨i1P, hi1P, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨i2P, hi2P, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨s2, hs2, hDec⟩ := bind_ok_inv' hDec
  obtain ⟨r2, hr2, hDec⟩ := bind_ok_inv' hDec
  stepTry' hDec aft hAftOk
  have hResEq := core.result.Result.Ok.inj (Result.ok_injective hDec)
  have hTreeEq : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES =
      AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES := by
    unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
      AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
      AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
    rfl
  rw [hTreeEq] at hi1P
  cases Result.ok_injective (hi1P.symm.trans hi1V)
  cases Result.ok_injective (hi2P.symm.trans hi2V)
  have hs2Val : s2.val = afterstate_bytes.val := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index at hs2
    dsimp only at hs2
    split at hs2
    · rw [← Result.ok_injective hs2, Slice.from_val]
      have hDerefVal : (alloc.vec.Vec.deref retVec).val = retVec.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hDerefVal]; exact hSliceEq
    · simp at hs2
  have hs2Eq : s2 = afterstate_bytes := by
    cases s2 with
    | mk len1 list1 h1 =>
      cases afterstate_bytes with
      | mk len2 list2 h2 =>
        have hLenOf : ∀ {m : Nat} (x : Data.ListN.ListN U8 m), x.toList.length = m := by
          intro m x; induction x with
          | nil => rfl
          | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
        have hList : list1.toList = list2.toList := hs2Val
        have hLen : len1 = len2 := by
          have := congrArg List.length hList
          rw [hLenOf list1, hLenOf list2] at this
          exact this
        subst hLen
        have hLN : ∀ {m : Nat} (x y : Data.ListN.ListN U8 m), x.toList = y.toList → x = y := by
          intro m x y hxy
          induction m with
          | zero => cases x; cases y; rfl
          | succ k ih =>
            cases x with
            | cons hx tx =>
              cases y with
              | cons hy ty =>
                cases List.cons.inj hxy with
                | intro ha hb => subst ha; rw [ih tx ty hb]
        cases hLN list1 list2 hList
        rfl
  rw [← hResEq, ← hs2Eq]
  exact hAftOk ▸ hr2

/-- Unfolding `AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24`: exposes the decoded verifier
`PairForestLaneState24` (`sLane`) and `PairVerifiedAfterstate24` (`afterstate_bytes = sBuf[0..treeBytes)`),
binding `stmt.transition.live_snapshot` and `stmt.transition.candidate_afterstate` directly. -/
theorem build_stmt_boxed_w24_lane_and_afterstate
    {poolKey masterKey : _root_.solana_pubkey.Pubkey}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {dom : Array U8 32#usize}
    {laneAcct : AspisV2.solana_account_info.AccountInfo}
    {sLane sBuf afterstate_bytes : Slice U8} {treeBytes : Usize}
    {stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    {live_seq : U64}
    (hTreeBytes : AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = .ok treeBytes)
    (hAfterSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      sBuf { «end» := treeBytes } = .ok afterstate_bytes)
    (hBuild : AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 poolKey req masterKey dom
      laneAcct sLane sBuf = .ok (.Ok (stmt, live_seq))) :
    ∃ (laneV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
      (aftV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24),
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLane = .ok (.Ok laneV) ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode afterstate_bytes = .ok (.Ok aftV) ∧
      stmt.transition.live_snapshot.next_pair_index = laneV.tree.next_leaf_index ∧
      stmt.transition.live_snapshot.frontier = laneV.tree.frontier ∧
      stmt.transition.candidate_afterstate = aftV := by
  unfold AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 at hBuild
  obtain ⟨rLane, hDecLane, hBuild⟩ := bind_ok_inv' hBuild
  stepTry' hBuild laneV hLaneOk
  obtain ⟨rAft, hDecAft, hBuild⟩ := bind_ok_inv' hBuild
  stepTry' hBuild aftV hAftOk
  obtain ⟨_, _, hBuild⟩ := bind_ok_inv' hBuild
  obtain ⟨_, hBuild⟩ := if_prop_direct_err_inv' hBuild
  obtain ⟨_, _, hBuild⟩ := bind_ok_inv' hBuild
  obtain ⟨_, _, hBuild⟩ := bind_ok_inv' hBuild
  obtain ⟨_, hBuild⟩ := if_bool_direct_err_inv' hBuild
  obtain ⟨_, _, hBuild⟩ := bind_ok_inv' hBuild
  have hPair := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hBuild))
  have hLaneBox : AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 poolKey masterKey
      req.output_lane laneAcct sLane = .ok (.Ok laneV) := hLaneOk ▸ hDecLane
  have hLaneDec : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLane =
      .ok (.Ok laneV) := by
    unfold AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 at hLaneBox
    obtain ⟨r0, hr0, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨r1, hr1, hLaneBox⟩ := bind_ok_inv' hLaneBox
    stepTry' hLaneBox val hVal
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    stepTry' hLaneBox _v1 _hv1
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, hLaneBox⟩ := if_bool_direct_err_inv' hLaneBox
    obtain ⟨_, hLaneBox⟩ := if_bool_direct_err_inv' hLaneBox
    obtain ⟨_, _, hLaneBox⟩ := bind_ok_inv' hLaneBox
    obtain ⟨_, hLaneBox⟩ := if_bool_direct_err_inv' hLaneBox
    cases core.result.Result.Ok.inj (Result.ok_injective hLaneBox)
    have hMap := map_err_ok_of_try' (hVal ▸ hr1)
    rw [hMap] at hr0; exact hr0
  have hAftBox : AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 sBuf = .ok (.Ok aftV) :=
    hAftOk ▸ hDecAft
  have hAftDec : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode
      afterstate_bytes = .ok (.Ok aftV) := by
    unfold AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 at hAftBox
    obtain ⟨i1, hi1, hAftBox⟩ := bind_ok_inv' hAftBox
    cases Result.ok_injective (hi1.symm.trans hTreeBytes)
    obtain ⟨_, _, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨_, _, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨_, hAftBox⟩ := if_bool_direct_err_inv' hAftBox
    obtain ⟨_, _, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨_, _, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨_, _, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨_, hAftBox⟩ := if_bool_direct_err_inv' hAftBox
    obtain ⟨asb, hAsb, hAftBox⟩ := bind_ok_inv' hAftBox
    cases Result.ok_injective (hAsb.symm.trans hAfterSlice)
    obtain ⟨r0, hr0, hAftBox⟩ := bind_ok_inv' hAftBox
    obtain ⟨r1, hr1, hAftBox⟩ := bind_ok_inv' hAftBox
    stepTry' hAftBox val hVal
    cases core.result.Result.Ok.inj (Result.ok_injective hAftBox)
    have hMap := map_err_ok_of_try' (hVal ▸ hr1)
    rw [hMap] at hr0; exact hr0
  refine ⟨laneV, aftV, hLaneDec, hAftDec, ?_, ?_, ?_⟩
  · rw [← hPair.1]
  · rw [← hPair.1]
  · rw [← hPair.1]

private theorem digest24OfArray_of_digestM31Match {a : Array U32 10#usize} {d : Digest24}
    (h : V2.Refine.OnlineProof.DigestM31Match a d) :
    digest24OfArray a = d := by
  funext k
  obtain ⟨m, hm, _, hEq⟩ := h k
  have h10 : a.val.length = 10 := a.property
  have hElem : a.val[k.val]'(by omega) = m :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hm)
  unfold digest24OfArray
  rw [hElem, ← hEq]
  rfl

/-- **Unconditional `verify_return_data_w24_preserves_frontier`** (discharging `hIdx`, `hCur`,
`hFr`, `hNextRoot`, `hAtCarry`, and `hMatchAfter` via the 23 Dec adopted `Asq2VerifierCpiRow24`
and `D1AirRelation`):
from an accepted `verify_return_data_w24`, `Asq2VerifierCpiRow24`, `TerminalVerifierCpiReturn24`,
the Pool's live lane decode (`hLaneAt`, `hLaneBorrow`, `hLaneDeref`, `hLaneDec`), pre-state
`TreeFrontierInv24 leaves lane.tree`, and any validated statement `(u, s, w)` matching the
verified CPI call (`StatementMatch c.pub s`, `D1AirRelation s v2Geometry w`), PROVES
UNCONDITIONALLY that the updated tree installed by `verify_return_data_w24` satisfies
`TreeFrontierInv24 (leaves ++ [statementPairLeaf24 s])` and
`DigestM31Match nextRoot (subtreeAt ... (leaves ++ [statementPairLeaf24 s]))`. -/
theorem verify_return_data_w24_preserves_frontier
    {req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {masterKey : PK}
    {lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {a : Slice AI} {layout : SpendLayout24} {reqBytes retBytes : Bytes}
    {laneAI : AI} {vP : core.cell.Ref (Slice U8)}
    {bP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit}
    {sLaneP : Slice U8}
    {laneBytes : Array U8 928#usize}
    {nextRoot : Array aspis_core.field.M31 10#usize}
    {nextIdx : U64}
    (hVer : pair_forest_w24.verify_return_data_w24 req masterKey lane retBytes =
      .ok (.Ok (laneBytes, nextRoot, nextIdx)))
    (hCpi : Asq2VerifierCpiRow24 a layout reqBytes retBytes)
    (hRet : TerminalVerifierCpiReturn24 a reqBytes layout retBytes)
    (hLaneAt : Slice.index_usize a 2#usize = .ok laneAI)
    (hLaneBorrow : AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data laneAI =
      .ok (.Ok vP, bP))
    (hLaneDeref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vP = .ok sLaneP)
    (hLaneDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLaneP =
      .ok (.Ok lane))
    (u : V2.Sound.IOP.Payment.Public) (s : V2.Sound.IOP.Payment.Statement)
    (w : V2.Sound.IOP.Witness V2.Sound.M)
    (hVal : V2.Sound.IOP.Payment.validate u = some s)
    (hAir : V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.baseD1 s V2.Sound.Geom.v2Geometry) w)
    (leaves : List Digest24)
    (hPre : TreeFrontierInv24 leaves lane.tree)
    (hStmt : ∀ (verifier : AI)
      (accounts : Slice AspisV2.solana_account_info.AccountInfo)
      (vec : alloc.vec.Vec U8) (c : V2.Compose.Call),
      Slice.index_usize a layout.verifier_index = .ok verifier →
      Forwarded a layout accounts →
      ForwardedLaneBorrowAgree24 a accounts →
      AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts reqBytes = .ok (.Ok vec) →
      alloc.vec.Vec.deref vec = retBytes →
      V2.Compose.VerifiedAt c verifier.key accounts reqBytes vec →
      c.actual →
      V2.Refine.OnlineProof.StatementMatch c.pub s) :
    ∃ (res : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24),
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode retBytes = .ok (.Ok res) ∧
      TreeFrontierInv24 (leaves ++ [statementPairLeaf24 s])
        (aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.mk
          nextIdx nextRoot res.afterstate.next_frontier) ∧
      V2.Refine.OnlineProof.DigestM31Match nextRoot
        (subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0
          (leaves ++ [statementPairLeaf24 s])) := by
  obtain ⟨res, _, _, _, _, hResDec, _, _, _, _, hRootEq, hIdxEq, hNextVal, hRootCan, _, _⟩ :=
    verify_return_data_w24_refines_model hVer
  obtain ⟨verifier, accounts, vec, hVerIdx, hFwd, hLaneAgree, hRun, _, hDeref⟩ :=
    asq2_return_data_attribution hCpi hRet
  have hVerif := V2.Funds5P.Pin5VerifierCpi.pin5_process_w24_sound verifier.key accounts reqBytes vec hRun
  obtain ⟨c, hVerAt, hAct⟩ := call_of_verified hVerif
  have hSm := hStmt verifier accounts vec c hVerIdx hFwd hLaneAgree hRun hDeref hVerAt hAct
  obtain ⟨_, _, _, _, ai3, _, _, _, reqV, _, _, _, _, _, v3, _, b3, sLaneV, sBuf, stmt, live_seq,
    _, payArr, treeBytes, _, _, afterstate_bytes, _,
    _, _, _, hAi3, _, _, _, _, _, _, _, _, _, _, _, _, hBorrow3, hDeref3, _, hBuild,
    _, _, _, hTreeBytes, hAfterSlice, _, _, _, hEncRes, hcEq⟩ := hVerAt
  have hPubEq : c.pub = stmt := by rw [hcEq]
  rw [hPubEq] at hSm
  have hSLaneEq : sLaneV = sLaneP :=
    hLaneAgree laneAI ai3 v3 b3 sLaneV vP bP sLaneP hLaneAt hAi3 hBorrow3 hDeref3 hLaneBorrow hLaneDeref
  obtain ⟨laneV, aftV, hLaneDecV, hAftDecV, hSnapIdx, hSnapFr, hCandEq⟩ :=
    build_stmt_boxed_w24_lane_and_afterstate hTreeBytes hAfterSlice hBuild
  rw [hSLaneEq] at hLaneDecV
  obtain ⟨hTreeIdxEq, _, hTreeFrEq⟩ := pool_verifier_lane_decode_agree hLaneDec hLaneDecV
  have hResDecDeref : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode
      (alloc.vec.Vec.deref vec) = .ok (.Ok res) := by rw [hDeref]; exact hResDec
  have hAftDecP := encode_result_w24_afterstate_decode hEncRes hResDecDeref
  obtain ⟨_, hAftRootEq, hAftFrEq⟩ := pool_verifier_afterstate_decode_agree hAftDecP hAftDecV
  have hIdx : s.appendIndex = lane.tree.next_leaf_index.val := by
    rw [← hSm.append_index, hSnapIdx, ← hTreeIdxEq]
  have hFrEq : ∀ j < 20, s.frontier j = treeFrontier24 lane.tree j := by
    intro j hj
    obtain ⟨dArr, hdArr, hMatchJ⟩ := hSm.frontier ⟨j, hj⟩
    rw [hSnapFr, ← hTreeFrEq] at hdArr
    have hLen20 : lane.tree.frontier.val.length = 20 := lane.tree.frontier.property
    have hElem : lane.tree.frontier.val[j]'(by omega) = dArr :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdArr)
    unfold treeFrontier24
    simp only [hj, ↓reduceDIte, hElem]
    exact (digest24OfArray_of_digestM31Match hMatchJ).symm
  have hNextRootMatch : digest24OfArray res.afterstate.next_root = s.nextRoot := by
    have h1 := hSm.next_root
    rw [hCandEq, ← hAftRootEq] at h1
    exact digest24OfArray_of_digestM31Match h1
  have hAfterFrMatch : ∀ j < 20,
      treeFrontier24 (aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.mk
        res.afterstate.next_pair_index res.afterstate.next_root res.afterstate.next_frontier) j =
      s.after j := by
    intro j hj
    obtain ⟨dArr, hdArr, hMatchJ⟩ := hSm.after ⟨j, hj⟩
    rw [hCandEq, ← hAftFrEq] at hdArr
    have hLen20 : res.afterstate.next_frontier.val.length = 20 := res.afterstate.next_frontier.property
    have hElem : res.afterstate.next_frontier.val[j]'(by omega) = dArr :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdArr)
    unfold treeFrontier24
    simp only [hj, ↓reduceDIte, hElem]
    exact digest24OfArray_of_digestM31Match hMatchJ
  obtain ⟨hNextRoot, hAtCarry⟩ := d1AirRelation_appendChain hAir
  obtain ⟨⟨_, hTrans, _, _⟩, hSto⟩ := (V2.Sound.IOP.Payment.validated u s).mp hVal
  have hIdxL : leaves.length = s.appendIndex := by rw [hIdx, hPre.1]
  have hLtCap : leaves.length < 2 ^ 20 := by rw [hIdxL, ← hSto]; exact hTrans.2.2.2.1
  have hPreS : FrontierInv modelPoseidon24Ops.nodeCompress zeroDigest24 leaves
      (digest24OfArray lane.tree.root) s.frontier :=
    ⟨hPre.2.1, hPre.2.2.1, fun j hj => by rw [hFrEq j hj]; exact hPre.2.2.2 j hj⟩
  have hStep := frontierInv_append_step modelPoseidon24Ops.nodeCompress zeroDigest24
    leaves (digest24OfArray lane.tree.root) s.frontier (statementPairLeaf24 s) hPreS hLtCap
  have hCarryEq : V2.Sound.IOP.Payment.carry s = carryOf s.appendIndex := rfl
  have hPostF : FrontierInv modelPoseidon24Ops.nodeCompress zeroDigest24
      (leaves ++ [statementPairLeaf24 s]) s.nextRoot s.after := by
    refine ⟨hStep.1, ?_, ?_⟩
    · rw [hNextRoot, ← hIdxL]; exact hStep.2.1
    · intro j hj
      have hAfterJ := V2.Sound.IOP.Payment.frontier u hVal
        (appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier
          (statementPairLeaf24 s) (V2.Sound.IOP.Payment.carry s))
        hAtCarry j hj
      rw [← hStep.2.2 j hj, hAfterJ]
      unfold updatedFrontier
      dsimp only
      rw [hIdxL, ← hCarryEq]
      by_cases hEq : j = V2.Sound.IOP.Payment.carry s
      · subst hEq; simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
      · by_cases hLt : j < V2.Sound.IOP.Payment.carry s
        · simp only [hEq, hLt, true_or, ↓reduceIte]
          exact emptyAt_eq_emptyNode j (by omega)
        · simp only [hEq, hLt, false_or, ↓reduceIte]
          cases hBit : s.appendIndex.testBit j with
          | false =>
            simp only [↓reduceIte]
            have hPreJ := hPreS.2.2 j hj
            rw [hIdxL, hBit] at hPreJ
            simp only [Bool.false_eq_true, ↓reduceIte] at hPreJ
            rw [hPreJ]
            exact emptyAt_eq_emptyNode j (by omega)
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]; rfl
  refine ⟨res, hResDec, ?_, ?_⟩
  · refine ⟨by simp [hNextVal, hPre.1], hPostF.1, ?_, ?_⟩
    · dsimp only
      rw [← hRootEq, hNextRootMatch]
      exact hPostF.2.1
    · intro j hj
      have hFrJ := hAfterFrMatch j hj
      rw [hRootEq, hIdxEq] at hFrJ
      rw [hFrJ]
      exact hPostF.2.2 j hj
  · apply digestM31Match_of_canonical hRootCan
    rw [← hRootEq, hNextRootMatch]
    exact hPostF.2.1

#print axioms digest24_canonical_eq_true_of_canonical
#print axioms decode_digest24_canonical_canonical
#print axioms decode_pair_forest_deposit_w24_bounds
#print axioms decode_pool_identity_v1_asset_can
#print axioms decode_pool_v1_pair_forest_master_v1_asset_can
#print axioms load_deposit_inputs_24_asset_can
#print axioms compute_deposit_append_w24_refines_model
#print axioms decode_checkpoint_lane_one_24_extract
#print axioms read_checkpoint_lanes_w24_refines_model
#print axioms incrementalMerkleTree24_decode_root_canonical
#print axioms pairForestTerminalResult24_decode_root_canonical
#print axioms verify_return_data_w24_refines_model
#print axioms d1AirRelation_appendChain
#print axioms pool_verifier_tree_decode_agree
#print axioms pool_verifier_afterstate_decode_agree
#print axioms pool_verifier_lane_decode_agree
#print axioms encode_result_w24_afterstate_decode
#print axioms build_stmt_boxed_w24_lane_and_afterstate
#print axioms verify_return_data_w24_preserves_frontier

end V2.Funds11
