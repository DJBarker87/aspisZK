import rev.RevFormat
import fwd8.Interleave8
import StdSemantics

/-!
# Interface and Oracle Reconciliation Bridge (`iff.InterfaceBridge`)

Reconciles the caller, encoding, operational, and oracle interfaces separating
`fwd8` (`REFINE8.md`) and `rev` (`REVERSE.md`) on the pinned `V2-PIN-3` verifier
(`AspisV2/Funs.lean`, SHA-256 `fe9969cc...`, verifier ELF `682fb573`):

1. **`StatementValid pub` from `terminal_f5w24`**: proves that any successful
   call `terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val)` implies
   `StatementValid pub` (without assuming it as a premise).
2. **`InputBytesMatch` vs `PublicMatch`**: proves the exact unconditional
   equivalence
   `InputBytesMatch pub o data ↔ PublicMatch pub o data ∧ (o = none → ∃ v, encode_public_bytes pub = Result.ok (.Ok v))`,
   proves that `PaymentPublic24.validate pub.payment = Result.ok (.Ok ())`
   (and hence `StatementValid pub`) guarantees that `encode_public_bytes pub`
   succeeds, and concludes `InputBytesMatch pub o data ↔ PublicMatch pub o data`
   under `StatementValid pub`.
3. **Oracle & operational bridge (`recordedHandler`/`Explicit.*` ↔
   `oracle H`/`SHA H`/`byteRun`/`Code.*`)**: proves for every consistent trace
   `z` and every total oracle `H` satisfying `TraceSound H z` (in particular
   `H = completion z` on `byteRun u Q [] y`) that
   `verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ())`
   holds if and only if
   `verify_unobserved_with_slices (dispatch (oracle H)) pub o b s = Result.ok (.Ok ()) ∧ TraceContains z (value ∘ H) (Requests pub o b s H)`,
   and connects `LogsWith H (Explicit.*)` to `Visits H (Code.*)` and
   `Executes (Code.*)`.
4. **Unified trace-hygiene predicate `CleanTrace Q z`**: packages
   `TraceConsistent z`, `OrderedStates z Q`, `Uncontested basisF z Q`, and
   `LeafInjective z`, with constructors from both a clean `Exchange.Lift` of
   `byteRun` and `TraceConditions` + `LeafInjective` on `Refine.history H ks`.
-/

namespace V2.Refine.Iff
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_terminal aspis_statement.poseidon24
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ### 1. `StatementValid pub` from `terminal_f5w24` -/

/-- Any successful call to `terminal_f5w24` implies `StatementValid pub`. -/
theorem statementValid_of_terminal {pub : PairForestTerminalStatement24}
    {claims : Array (Array Quintic 30#usize) 3#usize}
    {alpha : Samples10} {wide : Samples17} {val : Quintic}
    (h : terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val)) :
    StatementValid pub := by
  unfold terminal_f5w24 at h
  obtain ⟨r, hr, h⟩ := bind_result h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_result h
    obtain ⟨a1, ha1, h⟩ := bind_result h
    obtain ⟨r1, hr1, h⟩ := bind_result h
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u1 =>
      cases u1
      exact ⟨hr, a, a1, ha, ha1, hr1⟩

/-! ### 2. Totality of `encode_public_bytes` under `PaymentPublic24.validate` -/

private theorem index_mut_copy_total {N : Usize} (out : Array U8 N) (start «end» : Usize)
    (src : Slice U8) (hle : start.val ≤ «end».val) (hbd : «end».val ≤ N.val)
    (hlen : «end».val - start.val = src.val.length) :
    ∃ s back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := start, «end» := «end» } = Result.ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src := by
  have hlen_out : out.val.length = N.val := out.property
  have hle' : start ≤ «end» := hle
  have hsub : ∃ p, core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      { start := start, «end» := «end» } (Array.to_slice out) = Result.ok p ∧
      p.1.val.length = «end».val - start.val := by
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    simp only [Slice.length, Array.val_to_slice, hlen_out, hle', hbd, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.from_val, List.slice, List.length_take, List.length_drop, hlen_out]
    omega
  obtain ⟨⟨s, back⟩, hsub_eq, hslen⟩ := hsub
  have hlen_eq : s.len = src.len := UScalar.eq_of_val_eq (by
    change s.val.length = src.val.length; exact hslen.trans hlen)
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src := by
    unfold core.slice.Slice.copy_from_slice
    rw [ite_eq_left hlen_eq]
  refine ⟨s, fun o => out.from_slice (back o), ?_, hcopy⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, hsub_eq, bind_tc_ok]

private theorem encode_digest24_canonical_loop_total (d : Array aspis_core.field.M31 10#usize) :
    ∀ (k : ℕ) (out : Array U8 40#usize) (i : Usize),
      i.val + k = 10 →
      ∃ res, encode_digest24_canonical_loop d out i = Result.ok res := by
  intro k
  induction k with
  | zero =>
    intro out i hi
    have hge : ¬ (i < POSEIDON24_DIGEST_ELEMS) := by
      unfold POSEIDON24_DIGEST_ELEMS
      intro hlt
      have : i.val < (10#usize).val := hlt
      rw [UScalar.ofNatCore_val_eq] at this
      omega
    refine ⟨out, ?_⟩
    unfold encode_digest24_canonical_loop
    rw [loop]
    simp [encode_digest24_canonical_loop.body, hge]
  | succ k ih =>
    intro out i hi
    have hlt : i < POSEIDON24_DIGEST_ELEMS := by
      unfold POSEIDON24_DIGEST_ELEMS
      show i.val < (10#usize).val
      rw [UScalar.ofNatCore_val_eq]
      omega
    have hdi : i.val < d.val.length := by rw [d.property]; change i.val < 10; omega
    have hget : ∃ m, Array.index_usize d i = Result.ok m := by
      simp [Array.index_usize, List.getElem?_eq_getElem hdi]
    obtain ⟨m, hm⟩ := hget
    let bs := core.num.U32.to_le_bytes m
    have hb0 : 0 < bs.val.length := by rw [bs.property]; decide
    have hb1 : 1 < bs.val.length := by rw [bs.property]; decide
    have hb2 : 2 < bs.val.length := by rw [bs.property]; decide
    have hb3 : 3 < bs.val.length := by rw [bs.property]; decide
    have hsz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
    have hm4 : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have ha1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, hm4, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have ha2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
      rw [Usize.wrapping_add_val_eq, hm4, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have ha3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
      rw [Usize.wrapping_add_val_eq, hm4, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hu0 : ∃ out1, Array.update out (Usize.wrapping_mul 4#usize i) (bs.val[0]'hb0) = Result.ok out1 := by
      simp [Array.update, out.property, hm4, show 4 * i.val < 40 by omega]
    obtain ⟨out1, hout1⟩ := hu0
    have hu1 : ∃ out2, Array.update out1 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) (bs.val[1]'hb1) = Result.ok out2 := by
      simp [Array.update, out1.property, ha1, show 4 * i.val + 1 < 40 by omega]
    obtain ⟨out2, hout2⟩ := hu1
    have hu2 : ∃ out3, Array.update out2 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) (bs.val[2]'hb2) = Result.ok out3 := by
      simp [Array.update, out2.property, ha2, show 4 * i.val + 2 < 40 by omega]
    obtain ⟨out3, hout3⟩ := hu2
    have hu3 : ∃ a, Array.update out3 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) (bs.val[3]'hb3) = Result.ok a := by
      simp [Array.update, out3.property, ha3, show 4 * i.val + 3 < 40 by omega]
    obtain ⟨a, ha⟩ := hu3
    obtain ⟨res, hres⟩ := ih a (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨res, ?_⟩
    have hidx0 : Array.index_usize bs 0#usize = Result.ok (bs.val[0]'hb0) := by
      simp [Array.index_usize]
    have hidx1 : Array.index_usize bs 1#usize = Result.ok (bs.val[1]'hb1) := by
      simp [Array.index_usize]
    have hidx2 : Array.index_usize bs 2#usize = Result.ok (bs.val[2]'hb2) := by
      simp [Array.index_usize]
    have hidx3 : Array.index_usize bs 3#usize = Result.ok (bs.val[3]'hb3) := by
      simp [Array.index_usize]
    have hbody : encode_digest24_canonical_loop.body d out i =
        Result.ok (ControlFlow.cont (a, Usize.wrapping_add i 1#usize)) := by
      unfold encode_digest24_canonical_loop.body
      simp only [hlt, ↓reduceIte, hm, bind_ok, bind_lift]
      change (do
        let i1 ← Array.index_usize bs 0#usize
        let out1 ← Array.update out (Usize.wrapping_mul 4#usize i) i1
        let i3 ← Array.index_usize bs 1#usize
        let out2 ← Array.update out1 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) i3
        let i6 ← Array.index_usize bs 2#usize
        let out3 ← Array.update out2 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) i6
        let i9 ← Array.index_usize bs 3#usize
        let a ← Array.update out3 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) i9
        Result.ok (ControlFlow.cont (a, Usize.wrapping_add i 1#usize))) = _
      rw [hidx0, bind_tc_ok, hout1, bind_tc_ok, hidx1, bind_tc_ok, hout2, bind_tc_ok,
        hidx2, bind_tc_ok, hout3, bind_tc_ok, hidx3, bind_tc_ok, ha, bind_tc_ok]
    unfold encode_digest24_canonical_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact hres

theorem encode_digest24_canonical_total (d : Array aspis_core.field.M31 10#usize) :
    ∃ res, encode_digest24_canonical d = Result.ok res :=
  encode_digest24_canonical_loop_total d 10 (Array.repeat 40#usize 0#u8) 0#usize rfl

private theorem incremental_encode_loop_total
    (a : Array (Array aspis_core.field.M31 10#usize) 20#usize) :
    ∀ (k : ℕ) (out : Array U8 848#usize) (l : Usize),
      l.val + k = 20 →
      ∃ res, IncrementalMerkleTree24.encode_loop a out l = Result.ok res := by
  intro k
  induction k with
  | zero =>
    intro out l hl
    have hge : ¬ (l < TREE_DEPTH_24) := by
      unfold TREE_DEPTH_24
      intro hlt
      have : l.val < (20#usize).val := hlt
      rw [UScalar.ofNatCore_val_eq] at this
      omega
    refine ⟨out, ?_⟩
    unfold IncrementalMerkleTree24.encode_loop
    rw [loop]
    simp [IncrementalMerkleTree24.encode_loop.body, hge]
  | succ k ih =>
    intro out l hl
    have hlt : l < TREE_DEPTH_24 := by
      unfold TREE_DEPTH_24
      show l.val < (20#usize).val
      rw [UScalar.ofNatCore_val_eq]
      omega
    have hsz : 848 < UScalar.size .Usize := UScalar.hSize 848#usize
    have hmul : (Usize.wrapping_mul 40#usize l).val = 40 * l.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hs : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)).val = 48 + 40 * l.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, hmul, Nat.mod_eq_of_lt (by omega)]
    have hi1 : (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) 40#usize).val =
        48 + 40 * l.val + 40 := by
      rw [Usize.wrapping_add_val_eq, hs, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hal : l.val < a.val.length := by rw [a.property]; change l.val < 20; omega
    have hget : ∃ a1, Array.index_usize a l = Result.ok a1 := by
      simp [Array.index_usize, List.getElem?_eq_getElem hal]
    obtain ⟨a1, ha1⟩ := hget
    obtain ⟨a2, ha2⟩ := encode_digest24_canonical_total a1
    obtain ⟨s1, back, hs1, hs3⟩ := index_mut_copy_total out
      (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l))
      (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) 40#usize)
      (Array.to_slice a2) (by omega) (by change _ ≤ 848; omega)
      (by rw [Array.val_to_slice, a2.property]; change _ = 40; omega)
    obtain ⟨res, hres⟩ := ih (back (Array.to_slice a2)) (Usize.wrapping_add l 1#usize) (by omega)
    refine ⟨res, ?_⟩
    have hbody : IncrementalMerkleTree24.encode_loop.body a out l =
        Result.ok (ControlFlow.cont (back (Array.to_slice a2), Usize.wrapping_add l 1#usize)) := by
      unfold IncrementalMerkleTree24.encode_loop.body
      simp only [hlt, ↓reduceIte, bind_lift, hs1, bind_ok, Aeneas.Std.uncurry, ha1, ha2, hs3]
    unfold IncrementalMerkleTree24.encode_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact hres

theorem incremental_encode_total (t : IncrementalMerkleTree24) :
    ∃ res, IncrementalMerkleTree24.encode t = Result.ok res := by
  unfold IncrementalMerkleTree24.encode
  obtain ⟨s, back, hs, hs2⟩ := index_mut_copy_total (Array.repeat 848#usize 0#u8) 0#usize 8#usize
    (Array.to_slice (core.num.U64.to_le_bytes t.next_leaf_index))
    (by decide) (by decide) (by simp)
  obtain ⟨a1, ha1⟩ := encode_digest24_canonical_total t.root
  obtain ⟨s3, back1, hs3, hs5⟩ := index_mut_copy_total
    (back (Array.to_slice (core.num.U64.to_le_bytes t.next_leaf_index))) 8#usize 48#usize (Array.to_slice a1)
    (by decide) (by decide) (by simp)
  obtain ⟨res, hres⟩ := incremental_encode_loop_total t.frontier 20 (back1 (Array.to_slice a1)) 0#usize rfl
  refine ⟨res, ?_⟩
  simp only [hs, bind_ok, bind_lift, Aeneas.Std.uncurry, hs2, hs3, ha1, hs5]
  exact hres

theorem afterstate_encode_total (a : PairVerifiedAfterstate24) :
    ∃ res, PairVerifiedAfterstate24.encode a = Result.ok res :=
  incremental_encode_total _

private theorem copy_step_ok {N M : Usize} {α : Type} (out : Array U8 N) (start «end» : Usize)
    (src : Array U8 M)
    (k : (Slice U8 → Array U8 N) → Slice U8 → Result (core.result.Result α Unit))
    (hle : start.val ≤ «end».val) (hbd : «end».val ≤ N.val) (hlen : «end».val - start.val = M.val)
    (hk : ∀ back : Slice U8 → Array U8 N, ∃ r, k back (Array.to_slice src) = Result.ok (.Ok r)) :
    ∃ r,
      (do
        let (s, back) ← core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
          out { start := start, «end» := «end» }
        let s' ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src)
        k back s') = Result.ok (.Ok r) := by
  obtain ⟨s, back, hs, hcp⟩ := index_mut_copy_total out start «end» (Array.to_slice src)
    hle hbd (by rw [Array.val_to_slice, src.property]; exact hlen)
  obtain ⟨r, hr⟩ := hk back
  exact ⟨r, by simp only [hs, bind_ok, Aeneas.Std.uncurry, hcp, hr]⟩

/-- Whenever `PaymentPublic24.validate self = Result.ok (.Ok ())`,
`PaymentPublic24.encode self` succeeds with an encoded 316-byte array. -/
theorem payment_encode_of_validate {self : PaymentPublic24}
    (hv : PaymentPublic24.validate self = Result.ok (.Ok ())) :
    ∃ arr, PaymentPublic24.encode self = Result.ok (.Ok arr) := by
  unfold PaymentPublic24.encode
  simp only [hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases self with
  | PrivateTransfer p =>
    dsimp only
    obtain ⟨a2, ha2⟩ := encode_digest24_canonical_total p.anchor_root
    obtain ⟨a3, ha3⟩ := encode_digest24_canonical_total p.nullifier
    obtain ⟨a4, ha4⟩ := encode_digest24_canonical_total p.recipient_commitment
    obtain ⟨a5, ha5⟩ := encode_digest24_canonical_total p.change_commitment
    simp only [ha2, ha3, ha4, ha5, bind_ok, bind_lift]
    repeat (refine copy_step_ok _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ => ?_))
    exact ⟨_, rfl⟩
  | Withdrawal p =>
    dsimp only
    obtain ⟨a2, ha2⟩ := encode_digest24_canonical_total p.anchor_root
    obtain ⟨a3, ha3⟩ := encode_digest24_canonical_total p.nullifier
    obtain ⟨a5, ha5⟩ := encode_digest24_canonical_total p.change_commitment
    simp only [ha2, ha3, ha5, bind_ok, bind_lift]
    repeat (refine copy_step_ok _ _ _ _ _ (by simp) (by simp) (by simp) (fun _ => ?_))
    exact ⟨_, rfl⟩

private theorem clone_u8_list (l : List U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) l = Result.ok ⟨l, rfl⟩ := by
  unfold List.clone
  have id : liftFun1 core.clone.impls.CloneU8.clone = fun x => Result.ok x := rfl
  rw [id]
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_with_length, ih, pure]

private theorem extend_total {v : alloc.vec.Vec U8} {s : Slice U8}
    (hfit : v.length + s.length ≤ Usize.max) :
    ∃ u, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok u ∧
      u.val.length = v.val.length + s.val.length := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hfit]
  simp only [clone_u8_list, bind_tc_ok]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val]⟩

private theorem push_total {v : alloc.vec.Vec U8} {a : U8}
    (hfit : v.val.length + 1 ≤ Usize.max) :
    ∃ u, alloc.vec.Vec.push v a = Result.ok u ∧ u.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [hfit]
  dsimp only
  rw [dite_eq_left hcond]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val]⟩

/-- Whenever `PaymentPublic24.validate pub.payment = Result.ok (.Ok ())`,
`PairForestTerminalStatement24.encode_public_bytes pub` succeeds. -/
theorem encode_public_bytes_of_paymentValid {pub : PairForestTerminalStatement24}
    (hv : PaymentPublic24.validate pub.payment = Result.ok (.Ok ())) :
    ∃ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) := by
  obtain ⟨pay, hpay⟩ := payment_encode_of_validate hv
  obtain ⟨live, hlive⟩ := incremental_encode_total
    { next_leaf_index := pub.transition.live_snapshot.next_pair_index,
      root := pub.transition.live_snapshot.current_root,
      frontier := pub.transition.live_snapshot.frontier }
  obtain ⟨after, hafter⟩ := afterstate_encode_total pub.transition.candidate_afterstate
  have hmax : 2037 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have htree : TREE_STATE_24_BYTES = Result.ok 848#usize := by
    unfold TREE_STATE_24_BYTES TREE_DEPTH_24 POSEIDON24_DIGEST_BYTES
    have h1 : (1#usize + 20#usize : Result Usize) = Result.ok 21#usize :=
      usize_add_result 1#usize 20#usize 21#usize rfl
    have h2 : (40#usize * 21#usize : Result Usize) = Result.ok 840#usize :=
      usize_mul_result 40#usize 21#usize 840#usize (by simp)
    have h3 : (8#usize + 840#usize : Result Usize) = Result.ok 848#usize :=
      usize_add_result 8#usize 840#usize 848#usize rfl
    simp [h1, h2, h3, bind_ok]
  let out0 := alloc.vec.Vec.with_capacity U8
    (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_add
      (Usize.wrapping_add 8#usize PAYMENT_STATEMENT_24_BYTES) 1#usize) 8#usize) 8#usize)
      (Usize.wrapping_mul 2#usize 848#usize))
  have hl0 : out0.val.length = 0 := by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out1, e1, hl1⟩ := extend_total (v := out0)
    (s := Array.to_slice (Array.make 8#usize [65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8]))
    (by change out0.val.length + _ ≤ Usize.max; simp [hl0]; omega)
  obtain ⟨out2, e2, hl2⟩ := extend_total (v := out1) (s := Array.to_slice pay)
    (by change out1.val.length + _ ≤ Usize.max; simp [hl1, hl0]; omega)
  obtain ⟨out3, e3, hl3⟩ := push_total (v := out2) (a := pub.transition.output_lane)
    (by simp [hl2, hl1, hl0]; omega)
  obtain ⟨out4, e4, hl4⟩ := extend_total (v := out3)
    (s := Array.to_slice (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence))
    (by change out3.val.length + _ ≤ Usize.max; simp [hl3, hl2, hl1, hl0]; omega)
  obtain ⟨out5, e5, hl5⟩ := extend_total (v := out4)
    (s := Array.to_slice (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence))
    (by change out4.val.length + _ ≤ Usize.max; simp [hl4, hl3, hl2, hl1, hl0]; omega)
  obtain ⟨out6, e6, hl6⟩ := extend_total (v := out5) (s := Array.to_slice live)
    (by change out5.val.length + _ ≤ Usize.max; simp [hl5, hl4, hl3, hl2, hl1, hl0]; omega)
  obtain ⟨out7, e7, _⟩ := extend_total (v := out6) (s := Array.to_slice after)
    (by change out6.val.length + _ ≤ Usize.max; simp [hl6, hl5, hl4, hl3, hl2, hl1, hl0]; omega)
  refine ⟨out7, ?_⟩
  unfold PairForestTerminalStatement24.encode_public_bytes
  simp only [hpay, core.result.Result.Insts.CoreOpsTry.branch, hlive, hafter, htree,
    bind_ok, bind_lift]
  change (do
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out0 _
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 (Array.to_slice pay)
    let out3 ← alloc.vec.Vec.push out2 pub.transition.output_lane
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 _
    let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 _
    let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 (Array.to_slice live)
    let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 (Array.to_slice after)
    Result.ok (core.result.Result.Ok out7)) = Result.ok (core.result.Result.Ok out7)
  simp only [e1, e2, e3, e4, e5, e6, e7, bind_ok]

theorem encode_public_bytes_of_statementValid {pub : PairForestTerminalStatement24}
    (hv : StatementValid pub) :
    ∃ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) :=
  encode_public_bytes_of_paymentValid hv.1

/-! ### 3. Exact relation between `InputBytesMatch` and `PublicMatch` -/

/-- `InputBytesMatch` unconditionally implies `PublicMatch`. -/
theorem inputBytesMatch_implies_publicMatch {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {data : Bytes}
    (h : InputBytesMatch pub o data) :
    PublicMatch pub o data := by
  cases o with
  | none =>
    obtain ⟨v, hv, rfl⟩ := h
    intro v' hv'
    rw [hv, Result.ok.injEq, core.result.Result.Ok.injEq] at hv'
    rw [hv']
  | some c =>
    exact ⟨h.1, h.2.symm⟩

/-- Exact unconditional equivalence between `InputBytesMatch` and `PublicMatch`. -/
theorem inputBytesMatch_iff_publicMatch_and_encode (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (data : Bytes) :
    InputBytesMatch pub o data ↔
      PublicMatch pub o data ∧
      (o = none → ∃ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v)) := by
  constructor
  · intro h
    refine ⟨inputBytesMatch_implies_publicMatch h, ?_⟩
    intro ho; subst ho
    obtain ⟨v, hv, _⟩ := h
    exact ⟨v, hv⟩
  · rintro ⟨hpub, henc⟩
    cases o with
    | none =>
      obtain ⟨v, hv⟩ := henc rfl
      exact ⟨v, hv, (hpub v hv).symm⟩
    | some c =>
      exact ⟨hpub.1, hpub.2.symm⟩

/-- Under `StatementValid pub`, `InputBytesMatch` and `PublicMatch` are equivalent. -/
theorem inputBytesMatch_iff_publicMatch_of_valid {pub : PairForestTerminalStatement24}
    (hv : StatementValid pub) (o : Option CanonicalPublicSlices) (data : Bytes) :
    InputBytesMatch pub o data ↔ PublicMatch pub o data := by
  rw [inputBytesMatch_iff_publicMatch_and_encode]
  exact and_iff_left (fun _ => encode_public_bytes_of_statementValid hv)

/-! ### 4. Operational and oracle bridge (`recordedHandler`/`Explicit.*` ↔ `oracle H`/`SHA H`/`byteRun`/`Code.*`) -/

/-- `Explicit.verify_unobserved_with_slices` and `Code.*.verify_unobserved_with_slices`
are definitionally identical. -/
theorem explicit_eq_code (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) :
    Explicit.verify_unobserved_with_slices pub o b s =
      Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s :=
  rfl

theorem executes_explicit_iff_code (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts) (r : Result (core.result.Result Unit verifier.Error)) :
    Executes (Explicit.verify_unobserved_with_slices pub o b s) ps r ↔
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s) ps r :=
  Iff.rfl

theorem logsWith_explicit_iff_code (H : Bytes → Block) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts) (r : Result (core.result.Result Unit verifier.Error)) :
    LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps r ↔
      LogsWith H (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s) ps r :=
  Iff.rfl

/-- Every key-consistent trace `z` satisfies `TraceSound (completion z) z`. -/
theorem traceSound_completion {z : Exchange.Trace} (hc : TraceConsistent z) :
    TraceSound (completion z) z := by
  intro k d hmem
  have hlu : z.lookup k = some d := lookup_eq_some_of_mem_consistent hc hmem
  rw [completion, hlu, Option.getD_some, fromDigest_value]

/-- `LogsWith` depends only on the oracle's values at the queried keys. -/
theorem logsWith_congr {H₁ H₂ : Bytes → Block} {α : Type} {x : Program α}
    {ps : List Parts} {r : Result α}
    (hlog : LogsWith H₁ x ps r)
    (hagree : ∀ p ∈ ps, H₁ (keyBytes p) = H₂ (keyBytes p)) :
    LogsWith H₂ x ps r := by
  induction hlog with
  | silent live => exact .silent live
  | digest p =>
    rw [hagree p List.mem_cons_self]
    exact .digest p
  | seq _ _ ih1 ih2 =>
    exact .seq (ih1 (fun p hp => hagree p (List.mem_append_left _ hp)))
      (ih2 (fun p hp => hagree p (List.mem_append_right _ hp)))
  | abort _ ih => exact .abort (ih hagree)
  | done _ ih => exact .done (ih hagree)
  | cont _ _ ih1 ih2 =>
    exact .cont (ih1 (fun p hp => hagree p (List.mem_append_left _ hp)))
      (ih2 (fun p hp => hagree p (List.mem_append_right _ hp)))
  | error _ ih => exact .error (ih hagree)

/-- Every `LogsWith H` derivation yields a `Visits H` derivation on `ps.map keyBytes`. -/
theorem logsWith_to_visits {H : Bytes → Block} {α : Type} {x : Program α}
    {ps : List Parts} {r : Result α}
    (hlog : LogsWith H x ps r) :
    Visits H x (ps.map keyBytes) r := by
  induction hlog with
  | silent live => exact .silent live
  | digest p => exact .digest p
  | seq _ _ ih1 ih2 =>
    rw [List.map_append]
    exact .seq ih1 ih2
  | abort _ ih => exact .abort ih
  | done _ ih => exact .done ih
  | cont _ _ ih1 ih2 =>
    rw [List.map_append]
    exact .cont ih1 ih2
  | error _ ih => exact .error ih

open Aeneas.Data.Coinductive Lean.Order in
private def FiniteLog (H : Bytes → Block) {α : Type} (x : Program α) (r : Result α) : Prop :=
  r ≠ .div → ∃ ps, LogsWith H x ps r

open Aeneas.Data.Coinductive Lean.Order in
unseal Result in
private theorem finiteLog_adm (H : Bytes → Block) {α : Type} (x : Program α) :
    admissible (FiniteLog H x) := by
  intro c hc all live
  generalize eq : CCPO.csup hc = r at live ⊢
  cases r with
  | div => contradiction
  | ret a => exact all _ (ITree.csup_ret_mem (E := RustEffect) (R := α)
      (c := c) (value := a) hc eq) live
  | vis i k =>
    obtain ⟨k', hk'⟩ := ITree.csup_vis_mem (E := RustEffect) (R := α)
      (c := c) (i := i) (k := k) hc eq
    have same : k' = k := by cases i; funext y; exact y.elim
    subst k'
    exact all _ hk' live

open Aeneas.Data.Coinductive Lean.Order in
private theorem finiteLog_loop (H : Bytes → Block) {α β : Type}
    (f : α → Program (ControlFlow α β))
    (body : ∀ a, FiniteLog H (f a) ((f a).run (oracle H))) :
    ∀ a, FiniteLog H (.iter f a) (loop (fun x => (f x).run (oracle H)) a) := by
  refine loop.fixpoint_induct (fun x => (f x).run (oracle H))
    (fun recFun => ∀ a, FiniteLog H (.iter f a) (recFun a)) ?_ ?_
  · apply admissible_pi
    intro a
    exact admissible_apply (fun a r => FiniteLog H (.iter f a) r) a (finiteLog_adm H _)
  intro recFun ih a live
  dsimp only at live ⊢
  have run := body a
  rcases outcome ((f a).run (oracle H)) with e | ⟨err, e⟩ | ⟨b, e⟩
  · exact (live (by rw [e, bind_div])).elim
  · rw [e] at run
    rw [e, bind_fail]
    obtain ⟨ps, step⟩ := run fail_not_div
    exact ⟨ps, .error step⟩
  · rw [e] at run
    rw [e, bind_ok] at live ⊢
    obtain ⟨ps, step⟩ := run ok_not_div
    cases b with
    | done b => exact ⟨ps, .done step⟩
    | cont a' =>
      obtain ⟨qs, rest⟩ := ih a' live
      exact ⟨_, .cont step rest⟩

private theorem logsWith_of_oracle_run_aux {H : Bytes → Block} {α : Type} (x : Program α) :
    FiniteLog H x (x.run (oracle H)) := by
  induction x with
  | silent r =>
    rw [Program.run]
    exact fun hlive => ⟨[], .silent hlive⟩
  | digest p =>
    rw [Program.run]
    exact fun _ => ⟨[p], .digest p⟩
  | seq x f ih jh =>
    rw [Program.run]
    intro hlive
    rcases outcome (x.run (oracle H)) with e | ⟨err, e⟩ | ⟨b, e⟩
    · exact (hlive (by rw [e, bind_div])).elim
    · rw [e] at ih
      rw [e, bind_fail]
      obtain ⟨ps, step⟩ := ih fail_not_div
      exact ⟨ps, .abort step⟩
    · rw [e] at ih
      rw [e, bind_ok] at hlive ⊢
      obtain ⟨ps, step⟩ := ih ok_not_div
      obtain ⟨qs, rest⟩ := jh b hlive
      exact ⟨_, .seq step rest⟩
  | iter f a ih =>
    rw [Program.run]
    exact finiteLog_loop H f ih a

/-- Every terminating run under `oracle H` produces a `LogsWith H` call log. -/
theorem logsWith_of_oracle_run {H : Bytes → Block} {α : Type} (x : Program α)
    (live : x.run (oracle H) ≠ .div) :
    ∃ ps, LogsWith H x ps (x.run (oracle H)) :=
  logsWith_of_oracle_run_aux x live

/-- `recordedHandler z` acceptance is equivalent to `oracle H` acceptance plus
trace containment of `Requests pub o b s H`, for every consistent trace `z`
and every total oracle `H` agreeing with `z`. -/
theorem recordedHandler_iff_oracle_contains {z : Exchange.Trace} {H : Bytes → Block}
    (hc : TraceConsistent z) (ht : TraceSound H z)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} :
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      verify_unobserved_with_slices (dispatch (oracle H)) pub o b s = Result.ok (.Ok ()) ∧
      TraceContains z (value ∘ H) (Requests pub o b s H) := by
  constructor
  · intro ok
    obtain ⟨ps, hlog, hsub⟩ := recorded_acceptance ok
    have hagree : ∀ p ∈ ps, completion z (keyBytes p) = H (keyBytes p) := by
      intro p hp
      have hmem : (keyBytes p, value (completion z (keyBytes p))) ∈ z :=
        hsub (keyBytes p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact value_inj (ht (keyBytes p) _ hmem)
    have hlogH : LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) :=
      logsWith_congr hlog hagree
    have hvis : Visits H (Explicit.verify_unobserved_with_slices pub o b s) (ps.map keyBytes) (.ok (.Ok ())) :=
      logsWith_to_visits hlogH
    have hrun : verify_unobserved_with_slices (dispatch (oracle H)) pub o b s = Result.ok (.Ok ()) := by
      rw [← dispatch_verify_unobserved_with_slices, ← Explicit.exact_verify_unobserved_with_slices]
      exact replay_visits hvis (oracle H) (fun _ _ => rfl)
    have hcalls : Requests pub o b s H = ps.map keyBytes := by
      have hc := hvis.calls
      rw [Explicit.exact_verify_unobserved_with_slices, obs_verify_unobserved_with_slices] at hc
      exact hc
    refine ⟨hrun, ?_⟩
    rw [hcalls]
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have hmem := hsub (keyBytes p) hk
    simpa only [Function.comp_apply, hagree p hp] using hmem
  · rintro ⟨ok, hsub⟩
    have hrun := visit (Explicit.verify_unobserved_with_slices pub o b s) H
    rw [Explicit.exact_verify_unobserved_with_slices, dispatch_verify_unobserved_with_slices, ok] at hrun
    obtain ⟨ks, ev⟩ := hrun ok_not_div
    have hcalls := ev.calls
    rw [obs_verify_unobserved_with_slices] at hcalls
    have hks : Requests pub o b s H = ks := hcalls
    rw [hks] at hsub
    rw [← dispatch_verify_unobserved_with_slices]
    apply replay_visits ev
    intro p hp
    have hmem : (keyBytes p, value (H (keyBytes p))) ∈ z := hsub (keyBytes p) hp
    have hseen := lookup_eq_some_of_mem_consistent hc hmem
    have hback : fromDigest (value (H (keyBytes p))) = H (keyBytes p) :=
      value_inj (fromDigest_value _)
    simp only [recordedHandler, hseen, hback, oracle]

/-- Full bridge under `SHA H`: links `recordedHandler z` acceptance, host `sha`
acceptance + `TraceContains`, `Executes (Code.*)`, and `LogsWith H (Explicit.*)`. -/
theorem recordedHandler_iff_sha_contains {z : Exchange.Trace} {H : Bytes → Block}
    (h : SHA H) (hc : TraceConsistent z) (ht : TraceSound H z)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} :
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
      TraceContains z (value ∘ H) (Requests pub o b s H) ∧
      ∃ ps,
        Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s)
          ps (.ok (.Ok ())) ∧
        LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
        ps.map keyBytes = Requests pub o b s H := by
  rw [recordedHandler_iff_oracle_contains hc ht, ← sha_dispatch h]
  constructor
  · rintro ⟨ok, hsub⟩
    obtain ⟨ps, ev, eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨ok, ok_not_div, rfl⟩
    have hlog : LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) :=
      (executes_iff_logsWith h).mp (by rwa [Explicit.exact_verify_unobserved_with_slices])
    exact ⟨ok, hsub, ps, ev, hlog, eq⟩
  · rintro ⟨ok, hsub, _⟩
    exact ⟨ok, hsub⟩

/-- Specialisation to any adaptive `byteRun u Q [] y` log using its completion. -/
theorem recordedHandler_byteRun_iff_completion {Q : ℕ} (u : Exchange.User) (y : Words Q)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} :
    let z := byteRun u Q [] y
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      verify_unobserved_with_slices (dispatch (oracle (completion z))) pub o b s = Result.ok (.Ok ()) ∧
      TraceContains z (value ∘ completion z) (Requests pub o b s (completion z)) :=
  recordedHandler_iff_oracle_contains (byteRun_consistent u Q y)
    (traceSound_completion (byteRun_consistent u Q y))

/-! ### 5. Unified trace-hygiene predicate `CleanTrace` -/

/-- Common trace-hygiene conditions on a PIN-3 oracle log `z` of length `Q` sufficient
for both forward and reverse verifier refinement (stating model-side ordering,
uncontestedness, and leaf injectivity on the header-relabelled trace `Pin3Wire.mapTrace z`). -/
structure CleanTrace (Q : ℕ) (z : Exchange.Trace) : Prop where
  consistent : TraceConsistent z
  ordered : OrderedStates (Pin3Wire.mapTrace z) Q
  uncontested : Uncontested basisF (Pin3Wire.mapTrace z) Q
  leafInjective : LeafInjective (Pin3Wire.mapTrace z)

theorem CleanTrace.consistent_mapTrace {Q : ℕ} {z : Exchange.Trace} (h : CleanTrace Q z) :
    TraceConsistent (Pin3Wire.mapTrace z) := by
  intro k d₁ d₂ h₁ h₂
  obtain ⟨⟨k₁, d₁'⟩, hm₁, he₁⟩ := List.mem_map.mp h₁
  obtain ⟨⟨k₂, d₂'⟩, hm₂, he₂⟩ := List.mem_map.mp h₂
  have hk₁ : Pin3Wire.swapHeader k₁ = k := (Prod.mk.inj he₁).1
  have hd₁ : d₁' = d₁ := (Prod.mk.inj he₁).2
  have hk₂ : Pin3Wire.swapHeader k₂ = k := (Prod.mk.inj he₂).1
  have hd₂ : d₂' = d₂ := (Prod.mk.inj he₂).2
  subst hd₁; subst hd₂
  have hk : k₁ = k₂ := Pin3Wire.swapHeader_injective (hk₁.trans hk₂.symm)
  subst hk
  exact h.consistent hm₁ hm₂

/-- Any clean `Exchange.Lift` of `Pin3Wire.mapTrace z` satisfies `CleanTrace Q z`. -/
theorem cleanTrace_of_clean_lift {Q : ℕ} {u : Exchange.User} {z : Exchange.Trace}
    {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (Pin3Wire.mapTrace z) logL)
    (okL : Clean (fun _ _ _ => False) logL) :
    CleanTrace Q z where
  consistent := fun {k d₁ d₂} h₁ h₂ =>
    lift_consistent v
      (List.mem_map.mpr ⟨(k, d₁), h₁, rfl⟩)
      (List.mem_map.mpr ⟨(k, d₂), h₂, rfl⟩)
  ordered := orderedStates_of_clean_lift v okL
  uncontested := by
    rw [basisF_eq_v2EquivFDec]
    exact uncontested_of_clean_lift v
  leafInjective := leafInjective_of_clean_lift v okL

/-- Any `Refine.history H ks` whose relabelled PIN-3 history satisfies `TraceConditions`
and `LeafInjective` satisfies `CleanTrace ks.reverse.length (Refine.history H ks)`. -/
theorem cleanTrace_of_traceConditions (H : Bytes → Block) (ks : List Bytes)
    (hTrace : TraceConditions (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (hLeaf : LeafInjective (Refine.history (pin3H H) (pin3Ks ks))) :
    CleanTrace ks.reverse.length (Refine.history H ks) where
  consistent := by
    intro k d₁ d₂ h₁ h₂
    have ht := history_traceSound H ks
    exact (ht k d₁ h₁).trans (ht k d₂ h₂).symm
  ordered := by
    rw [mapTrace_history]
    have hlen : (pin3Ks ks).reverse.length = ks.reverse.length := by simp [pin3Ks]
    rw [← hlen]
    exact ordered_history hTrace
  uncontested := by
    rw [mapTrace_history]
    have hlen : (pin3Ks ks).reverse.length = ks.reverse.length := by simp [pin3Ks]
    rw [← hlen]
    exact hTrace.unique
  leafInjective := by
    rw [mapTrace_history]
    exact hLeaf

#print axioms statementValid_of_terminal
#print axioms encode_digest24_canonical_total
#print axioms incremental_encode_total
#print axioms afterstate_encode_total
#print axioms payment_encode_of_validate
#print axioms encode_public_bytes_of_paymentValid
#print axioms encode_public_bytes_of_statementValid
#print axioms inputBytesMatch_implies_publicMatch
#print axioms inputBytesMatch_iff_publicMatch_and_encode
#print axioms inputBytesMatch_iff_publicMatch_of_valid
#print axioms explicit_eq_code
#print axioms traceSound_completion
#print axioms logsWith_congr
#print axioms logsWith_to_visits
#print axioms logsWith_of_oracle_run
#print axioms recordedHandler_iff_oracle_contains
#print axioms recordedHandler_iff_sha_contains
#print axioms recordedHandler_byteRun_iff_completion
#print axioms cleanTrace_of_clean_lift
#print axioms cleanTrace_of_traceConditions

end
end V2.Refine.Iff
