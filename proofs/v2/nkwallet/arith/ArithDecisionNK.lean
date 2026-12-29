import nkwallet.arith.ArithGeneraliseNK
import nkwallet.arith.ArithPublicBytesNK
import ArithStdLib
import Client15

/-!
# V2-PIN-8 Arithmetic Decision and OpenHash Coupling (`ArithDecisionNK`)

Ports `docs/v2-128/arith/ArithDecision.lean` onto the V2-PIN-8 prover translation
`AspisV2ProverPin8` (`4c82b27d`) without importing the superseded PIN-7 `ArithDecision`
module (keeping single-file peak RSS below 6 GiB):

1. `HonestDeviceAllocationsNK`: explicit named allocation-success premise covering the 3
   heap allocation contracts (`FreshBTreeSetInsertSpec`, `BoxArray27InitSpec`,
   `TryReserveExactSpec`) and both `AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new`
   table constructions (`1024` and `256`). Allocation success stays an explicit premise and
   is never adopted as an axiom.
2. `openPinnedAt11_of_alloc_nk`: discharges `_root_.OpenHash.V2.Prover11.PinnedAt11` for any
   random oracle `H : MultiRho3.Hash` directly from `HonestDeviceAllocationsNK lo hi` and
   the 13 value-only Rust stdlib contracts proved in `ArithStdLib.lean`.
3. `shared_lo_points_inv_of_new_nk`: establishes `SharedLoPointsInv 1024 lo ∧ SharedLoPointsInv 256 hi`
   from `AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new`.
4. `trace24WF_and_rawRows_of_client_nk`: proves `Trace24WF u.trace`, `rawRows u.trace = rows`,
   and `809`-row `inactivePhysNK` balance of `cleanRowsNK (rawRows u.trace)`.
5. `terminalNK` and `terminal_f5w24_nk_spec_of_ok`: connects `AspisV2ProverPin8`'s split-key
   `terminal_f5w24` to `V2Model.NK.Copy.atPointNK` and `V2Model.NK.Copy.activeAtNK`.
6. `attempt_nk_open_refines_wire`: instantiates
   `_root_.OpenHash.V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_wire` at `(host H, fast H)`
   for any random oracle `H : MultiRho3.Hash` using `HonestDeviceAllocationsNK`, `ArithStdLib`,
   `openOraclePairNK`, and `ArithPublicBytesNK`, yielding the exact abort-or-65,372-byte wire
   refinement for `_root_.OpenHash.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt (host H) (fast H)`.
-/

noncomputable section

namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Prover8.Term
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fourteen V2.Coupling.Fourteen.Worker V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith V2.Helper3 V2.MultiRho3
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Oracle-parameterized Rust stdlib library record matching `V2.Prover7.pinned` on every
non-hash operation and substituting `fast` for `speed_kernels.sha256_fast.sha256` (zero
references to `host_hashv` or `sha256_fast.sha256`). -/
def openPinnedNK (fast : Slice U8 → Result Block) :
    V2.Prover7.Library (alloc.collections.btree.set.BTreeSet (Block × Block) alloc.alloc.Global)
      (zeroize.Zeroizing Block) alloc.collections.TryReserveError where
  sha := fast
  lt := Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64
  contains := core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
    core.cmp.PartialOrdUsize
  empty := alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default _
  insert := alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8))
  wrap := zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  deref := zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  asRef := zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    (Array.Insts.CoreConvertAsRefSlice U8 32#usize) (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  wipe := zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  box := alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
  convert := BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize
  reserve := fun v n => alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n
  truncate := fun v n => alloc.vec.Vec.truncate alloc.alloc.Global v n
  clear := fun v => alloc.vec.Vec.clear alloc.alloc.Global v
  isErr := fun r => core.result.Result.is_err r
  sort := core.slice.Slice.sort_unstable core.cmp.OrdU32
  dedup := alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32
  rev32 := core.num.U32.reverse_bits
  rev8 := core.num.U8.reverse_bits

/-- Explicit honest-device allocation premise for the V2-PIN-8 prover (`AspisV2ProverPin8`).
Covers only the three heap-allocation contracts (`FreshBTreeSetInsertSpec`,
`BoxArray27InitSpec`, and the 262,144-byte `ReserveElemSize`-restricted `TryReserveExactSpec`)
and the two `AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new` calls (`1024` and `256`).
All 13 value-only Rust stdlib contracts are proved unconditionally in `ArithStdLib.lean`. -/
structure HonestDeviceAllocationsNK (lo hi : SharedLoPoints) : Prop where
  fresh_eq : FreshBTreeSetInsertSpec
  box_eq : BoxArray27InitSpec
  reserve_eq : TryReserveExactSpec
  shared_lo_1024 : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = Result.ok (.Ok lo)
  shared_lo_256 : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = Result.ok (.Ok hi)

/-- Every random oracle `H : MultiRho3.Hash` satisfies the oracle-parameterized `AllAt11`
contract under `(host H, fast H)` from `HonestDeviceAllocationsNK` alone (all 13 value-only
Rust standard-library contracts are discharged by `ArithStdLib.lean`). -/
theorem openPinnedAt11_of_alloc_nk {lo hi : SharedLoPoints}
    (halloc : HonestDeviceAllocationsNK lo hi) (H : MultiRho3.Hash) :
    V2.Prover11.AllAt11 (V2.Coupling.block ∘ H) (openPinnedNK (V2.Coupling.fast H))
      (V2.Coupling.host H) (@core.iter.traits.iterator.Iterator.any.default)
      (@core.slice.Slice.sort_unstable) (@alloc.vec.Vec.dedup) :=
  ⟨⟨⟨fun _ => rfl⟩, ⟨arrayLess_proved⟩, ⟨contains_proved⟩, ⟨halloc.fresh_eq⟩,
    ⟨zeroizing_proved⟩, ⟨halloc.box_eq⟩, ⟨halloc.reserve_eq⟩, ⟨truncate_proved⟩, ⟨clear_proved⟩,
    ⟨isErr_proved⟩, ⟨sort32_proved⟩, ⟨dedup32_proved⟩, ⟨reverse32_proved⟩, ⟨reverse8_proved⟩,
    ⟨fun _ => rfl⟩, iteratorAny_proved⟩,
   sliceSortUnstableU16_proved, vecDedup16_proved⟩

/-- Both precomputed `SharedLoPoints` tables constructed by
`AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new` satisfy their algebraic invariants. -/
theorem shared_lo_points_inv_of_new_nk {lo hi : SharedLoPoints}
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = Result.ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = Result.ok (.Ok hi)) :
    SharedLoPointsInv 1024 lo ∧ SharedLoPointsInv 256 hi := by
  rw [eq_f5w24_prover_SharedLoPoints_new] at large small
  obtain ⟨lo', hlo', hinv_lo⟩ := shared_lo_points_new_refines reverse32_proved 1024#usize (.inr rfl)
  obtain ⟨hi', hhi', hinv_hi⟩ := shared_lo_points_new_refines reverse32_proved 256#usize (.inl rfl)
  have e1 : lo = lo' := core.result.Result.Ok.inj (Result.ok_injective (large.symm.trans hlo'))
  have e2 : hi = hi' := core.result.Result.Ok.inj (Result.ok_injective (small.symm.trans hhi'))
  exact ⟨e1 ▸ hinv_lo, e2 ▸ hinv_hi⟩

/-- Client witness column specification implies `Trace24WF u.trace`, exact raw-row equality
`rawRows u.trace = rows`, and `809`-row `inactivePhysNK` balance of `cleanRowsNK (rawRows u.trace)`. -/
theorem trace24WF_and_rawRows_of_client_nk (u : V2.Coupling.InputPair) (rows : TraceRows)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = rows c r) :
    Trace24WF u.trace ∧ rawRows u.trace = rows ∧
    ∀ c : Fin 27, (∑ r : Fin 1024, if inactivePhysNK r then cleanRowsNK (rawRows u.trace) c r else 0) = 0 := by
  have hcol_st : ∀ c (hc : c < 24),
      Client.column u ⟨c, Nat.lt_trans hc (by decide)⟩ =
        u.trace.state.val[c]'(by rw [u.trace.state.property]; exact hc) := fun c hc => by
    unfold Client.column; exact dite_eq_left hc
  have hcol_aux : ∀ c (hc : c < 3),
      Client.column u ⟨24 + c, by omega⟩ =
        u.trace.aux.val[c]'(by rw [u.trace.aux.property]; exact hc) := fun c hc => by
    unfold Client.column
    rw [dite_eq_right (show ¬ (24 + c < 24) by omega)]
    congr 1; simp
  have htc : ∀ (c : Fin 27) (r : Fin 1024),
      ∃ x, (Client.column u c).val[r.val]? = some x ∧
        traceCell u.trace c.val r.val = x ∧ x.val < 2147483647 ∧ (x.val : M) = rows c r := by
    intro c r
    obtain ⟨x, hx, hlt, hval⟩ := (hcols c).2 r
    refine ⟨x, hx, ?_, hlt, hval⟩
    unfold traceCell
    by_cases hc : c.val < 24
    · rw [dite_eq_left hc]; dsimp only
      have hce : Client.column u c = u.trace.state.val[c.val]'(by rw [u.trace.state.property]; exact hc) := by
        simpa using hcol_st c.val hc
      rw [← hce, hx]; rfl
    · rw [dite_eq_right hc, dite_eq_left c.isLt]; dsimp only
      have hc3 : c.val - 24 < 3 := by omega
      have hce : Client.column u c = u.trace.aux.val[c.val - 24]'(by rw [u.trace.aux.property]; exact hc3) := by
        have h1 := hcol_aux (c.val - 24) hc3
        have hfin : (⟨24 + (c.val - 24), by omega⟩ : Fin 27) = c := Fin.ext (by dsimp only; omega)
        rw [hfin] at h1; exact h1
      rw [← hce, hx]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun c => cleanRowsNK_balance (rawRows u.trace) c⟩
  · intro c hc; rw [← hcol_st c hc]; exact (hcols ⟨c, Nat.lt_trans hc (by decide)⟩).1
  · intro c hc; rw [← hcol_aux c hc]; exact (hcols ⟨24 + c, by omega⟩).1
  · intro c r hc hr
    obtain ⟨x, _, htx, hlt, _⟩ := htc ⟨c, hc⟩ ⟨r, hr⟩
    rw [htx]; exact hlt
  · funext c r
    obtain ⟨x, _, htx, _, hval⟩ := htc c r
    unfold rawRows absM31
    rw [htx]; exact hval

/-- Mathematical V2-PIN-8 split-key terminal polynomial (`V2.Sound.IOP.Payment.NKCopy.atPointNK`
and `V2.Sound.IOP.Payment.NKCopy.activeAtNK`). -/
def terminalNK (s : Payment.Statement)
    (claims : Fin 3 → Fin 30 → F) (x : Fin 10 → F) (wide : Fin 17 → F) : F :=
  let a : Payment.Opening := V2.Prover7.extend claims
  let z : Challenges F := V2.Prover7.copyCoins wide
  let y : Fin 10 → F := fun i => wide ⟨i.val, by omega⟩
  let mu : F := wide 10
  let theta : F := wide 12
  (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
    (Polynomial.ofFn 33 (V2.Sound.IOP.Payment.NKCopy.atPointNK s z x a)).eval theta +
  (mu + mu ^ 2 * (1 - V2.Sound.IOP.Payment.NKCopy.activeAtNK x)) * (a 0 27 + mu ^ 2 * a 0 28)

/-- Forward-soundness specialization of `ProverCopyNK.terminal_f5w24_nk_refines`: whenever
`AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24` returns `Ok val`
on canonical inputs, `val` is canonical and evaluates to `terminalNK pay.toStatement`. -/
theorem terminal_f5w24_nk_spec_of_ok
    (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (claims : Array (Array AspisV2Prover.aspis_core.field.quintic.Quintic 30#usize) 3#usize)
    (pt : Array AspisV2Prover.aspis_core.field.quintic.Quintic 10#usize)
    (wide : Array AspisV2Prover.aspis_core.field.quintic.Quintic 17#usize)
    (val : AspisV2Prover.aspis_core.field.quintic.Quintic)
    (hrun : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims pt wide =
      Result.ok (core.result.Result.Ok val))
    (hc : ∀ (p : Fin 3) (l : Fin 30),
      CanonF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by
        rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt)))
    (hpt : ∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt)))
    (hw : ∀ j : Fin 17, CanonF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))) :
    CanonF val ∧
    absF val = terminalNK pay.toStatement
      (fun p l => absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by
        rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt)))
      (fun i => absF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt)))
      (fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))) := by
  let cf : Fin 3 → Fin 30 → F :=
    fun p l => absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by
      rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt))
  let xf : Fin 10 → F := fun i => absF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt))
  let wf : Fin 17 → F := fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))
  let a : Payment.Opening := V2.Prover7.extend cf
  let z : Challenges F := V2.Prover7.copyCoins wf
  let y : Fin 10 → F := fun i => wf ⟨i.val, by omega⟩
  have hclaims : ∀ (k : Fin 3) (c : Fin 30), ∃ row q,
      claims.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
      CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c := by
    intro k c
    refine ⟨claims.val[k.val]'(by rw [claims.property]; exact k.isLt),
      (claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).val[c.val]'(by
        rw [(claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).property]; exact c.isLt),
      List.getElem?_eq_getElem (by rw [claims.property]; exact k.isLt),
      List.getElem?_eq_getElem (by rw [(claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).property]; exact c.isLt),
      hc k c, ?_⟩
    simp only [a, V2.Prover7.extend, k.isLt, dite_eq_left, cf]
  have halpha : ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧ absF q = xf i := fun i =>
    ⟨pt.val[i.val]'(by rw [pt.property]; exact i.isLt),
     List.getElem?_eq_getElem (by rw [pt.property]; exact i.isLt), hpt i, rfl⟩
  have hy : ∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i := fun i =>
    ⟨wide.val[i.val]'(by rw [wide.property]; exact Nat.lt_trans i.isLt (by decide)),
     List.getElem?_eq_getElem (by rw [wide.property]; exact Nat.lt_trans i.isLt (by decide)), hw ⟨i.val, by omega⟩, rfl⟩
  have hmu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = wf 10 :=
    ⟨wide.val[10]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 10, rfl⟩
  have htheta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = wf 12 :=
    ⟨wide.val[12]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 12, rfl⟩
  have hcc : ∃ q0 q1 q2 q3,
      wide.val[13]? = some q0 ∧ CanonF q0 ∧ absF q0 = z.1.1 ∧
      wide.val[14]? = some q1 ∧ CanonF q1 ∧ absF q1 = z.1.2 ∧
      wide.val[15]? = some q2 ∧ CanonF q2 ∧ absF q2 = z.2.1 ∧
      wide.val[16]? = some q3 ∧ CanonF q3 ∧ absF q3 = z.2.2 :=
    ⟨wide.val[13]'(by rw [wide.property]; decide),
     wide.val[14]'(by rw [wide.property]; decide),
     wide.val[15]'(by rw [wide.property]; decide),
     wide.val[16]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 13, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 14, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 15, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 16, rfl⟩
  unfold terminalNK
  dsimp only
  exact V2.NKWallet.Arith.ProverCopy.terminal_f5w24_nk_refines pub pay hStmt claims pt wide val
    z (wf 12) y (wf 10) xf a hrun hclaims halpha hy hmu htheta hcc

/-- **Headline `OpenHash` single-attempt V2-PIN-8 prover arithmetic theorem**:
for ANY random oracle `H : MultiRho3.Hash` and named allocation premise
`HonestDeviceAllocationsNK lo hi`, all 13 value-only Rust stdlib specs are discharged
unconditionally via `ArithStdLib.lean`, the 3 heap allocation specs and both `SharedLoPoints`
invariants are discharged from `halloc`, and `prove_f5w24_attempt` on `AspisV2ProverPin8`
either cleanly aborts (`Err Rejected` or `Err Transcript`) or emits the exact 65,372-byte
wire encoding (`AttemptWireOk`) under `pin8DomainTagBytes`, `139` copy links, `809` inactive
rows, `D` balancing row `960`, `fourNK (blocksNK (toPoints5 p))`, and `rank12NK`. -/
theorem attempt_nk_open_refines_wire
    (H : MultiRho3.Hash)
    (lo hi : SharedLoPoints)
    (halloc : HonestDeviceAllocationsNK lo hi)
    (pub : PairForestTerminalStatement24)
    (pay : Wire.PublicPayment)
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_eq : PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes))
    (hpub_b : ProverRefine2.bytes pub_bytes.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (t : IOP.Witness M) (x : V2.ZK3.V M 8246)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24SpecNK pub termFn)
    (trace : Trace24) (hwf : Trace24WF trace)
    (seed : Block)
    (stmt_digest mask_nonce leaf_seed field_entropy : Block)
    (hstmt : stmt_digest = (V2.Coupling.block ∘ H) (ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val))
    (hmn : mask_nonce = (V2.Coupling.block ∘ H) (ProverRefine2.bytes fixtureMaskNonceDom.val ++ ProverRefine2.bytes seed.val ++ ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hls : leaf_seed = (V2.Coupling.block ∘ H) (ProverRefine2.bytes fixtureLeafSeedDom.val ++ ProverRefine2.bytes seed.val ++ ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hfe : field_entropy = (V2.Coupling.block ∘ H) (ProverRefine2.bytes fixtureFieldEntropyDom.val ++ ProverRefine2.bytes seed.val ++ ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (ctxBytes : Bytes)
    (hctx : ctxBytes = [1] ++ octets (value stmt_digest) ++ (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints))
    (binding : Block)
    (hbind : binding = (V2.Coupling.block ∘ H) (ProverRefine2.bytes privateAttemptDom.val ++ ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes))
    (salt_root c1_salt c2_salt fold_salt : Block)
    (hsr : salt_root = modelLeafSalt (V2.Coupling.block ∘ H) binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)
    (hc1s : c1_salt = (V2.Coupling.block ∘ H) (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [ProverRefine2.byte AspisV2Prover.aspis_core.r0.merkle.C1_TAG]))
    (hc2s : c2_salt = (V2.Coupling.block ∘ H) (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [ProverRefine2.byte AspisV2Prover.aspis_core.r0.merkle.C2_TAG]))
    (hfs : fold_salt = (V2.Coupling.block ∘ H) (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [ProverRefine2.byte 114#u8]))
    (hn1 : mask_nonce ≠ zeroBlk) (hn2 : field_entropy ≠ zeroBlk) (hn3 : leaf_seed ≠ zeroBlk)
    (mat : AspisV2Prover.aspis_prover.state_only_hiding.StateOnlyMaskMaterial)
    (pr : AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce)
    (hmat_run :
      AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        (pureDigest32 (V2.Coupling.block ∘ H))
        AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        () binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr))
    (hpr_cons : pr.consumed = true)
    (ms : List M) (cnt_end : ℕ)
    (hseq : rustRunningSeq (V2.Coupling.block ∘ H)
      (modelLeafSalt (V2.Coupling.block ∘ H) binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8246 0 =
        some (ms, cnt_end))
    (hd_ok :
      let helper_seed := modelLeafSalt (V2.Coupling.block ∘ H) binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw (V2.Coupling.block ∘ H) ((V2.Coupling.block ∘ H) (ProverRefine2.bytes maskDDomain.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh1_ok :
      let helper_seed := modelLeafSalt (V2.Coupling.block ∘ H) binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw (V2.Coupling.block ∘ H) ((V2.Coupling.block ∘ H) (ProverRefine2.bytes h1PadDom.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh2_ok :
      let helper_seed := modelLeafSalt (V2.Coupling.block ∘ H) binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw (V2.Coupling.block ∘ H) ((V2.Coupling.block ∘ H) (ProverRefine2.bytes h2PadDom.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (htr_ref : ∀ u,
      _root_.OpenHash.AspisV2ProverPin8.beforeHelpersNK (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) pub trace lo hi () seed =
        Result.ok (core.result.Result.Ok u) →
      TraceStateRefines u.noised.state (IOP.Payment.base (realTraceNK t x)))
    (hsum_zero : SumAt termFn (continueAt
      (_root_.OpenHash.AspisV2ProverPin8.beforeHelpersNK (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) pub trace lo hi () seed)
      (_root_.OpenHash.V2.NKWallet.Arith.sumInputNK (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) () pub lo hi)))
    (hrep : ReplayAtNK (pureDigest32 (V2.Coupling.block ∘ H)) pub () (continueAt
      (_root_.OpenHash.AspisV2ProverPin8.beforeHelpersNK (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) pub trace lo hi () seed)
      (_root_.OpenHash.V2.NKWallet.Arith.replayInputNK (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) () pub lo hi))) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) AspisV2Prover.verifier.Error),
      _root_.OpenHash.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt (V2.Coupling.host H) (V2.Coupling.fast H)
        (pureDigest32 (V2.Coupling.block ∘ H)) pub trace lo hi () seed = Result.ok res ∧
      (res = core.result.Result.Err AspisV2Prover.verifier.Error.Rejected ∨
       res = core.result.Result.Err AspisV2Prover.verifier.Error.Transcript ∨
       ∃ (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize)
         (base_coeffs : Array (Array M31 1024#usize) 27#usize)
         (d_coeffs h1_coeffs h2_coeffs : Array AspisV2Prover.aspis_core.field.quintic.Quintic 1024#usize)
         (sem_bytes : alloc.vec.Vec U8)
         (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
         (folded_root : Block)
         (q1 : alloc.vec.Vec AspisV2Prover.aspis_core.field.decic.Decic) (hq1_l : q1.val.length = 256)
         (is : Fin 21 → Line₁),
         res = core.result.Result.Ok (proof, ranks) ∧
         AttemptWireOk (V2.Coupling.block ∘ H) c1_salt c2_salt fold_salt proof base_coeffs d_coeffs h1_coeffs h2_coeffs
           sem_bytes ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is) := by
  have hpub_eq8 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes) := by
    rw [eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes]
    exact hpub_eq
  obtain ⟨hvalid_pub, hmatch⟩ := public_bytes_decode_nk pub pay pub_bytes hpub_eq8 hpub_b
  have hpub_len : pub_bytes.val.length = 2037 := by
    have h1 := congrArg List.length hpub_b
    rw [ProverRefine2.bytes, List.length_map, List.length_ofFn] at h1
    exact h1
  have hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf (Wire.statement pay).statement = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf (Wire.statement pay).statement = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal := by
    have hv := hmatch.payment_variant
    cases hp : pub.payment with
    | PrivateTransfer p => rw [hp] at hv; unfold rustVariantOf; simp [hv.1]
    | Withdrawal w => rw [hp] at hv; unfold rustVariantOf; simp [hv.1]
  have happ : (Wire.statement pay).statement.appendIndex = pub.transition.live_snapshot.next_pair_index.val :=
    hmatch.append_index.symm
  obtain ⟨hlo, hhi⟩ := shared_lo_points_inv_of_new_nk halloc.shared_lo_1024 halloc.shared_lo_256
  exact _root_.OpenHash.V2.NKWallet.Arith.prove_f5w24_attempt_nk_refines_wire
    (V2.Coupling.host H) (V2.Coupling.fast H)
    (pureDigest32 (V2.Coupling.block ∘ H)) () (V2.Coupling.block ∘ H) (openOraclePairNK H)
    arrayLess_proved contains_proved halloc.fresh_eq zeroizing_proved halloc.box_eq
    halloc.reserve_eq truncate_proved clear_proved isErr_proved sort32_proved dedup32_proved
    reverse32_proved reverse8_proved
    pub hvalid_pub (Wire.statement pay).statement t x hvar happ termFn hterm
    trace hwf lo hi hlo hhi seed pub_bytes hpub_eq hpub_len
    stmt_digest mask_nonce leaf_seed field_entropy hstmt hmn hls hfe
    ctxBytes hctx binding hbind salt_root c1_salt c2_salt fold_salt hsr hc1s hc2s hfs
    hn1 hn2 hn3 mat pr hmat_run hpr_cons ms cnt_end hseq hd_ok hh1_ok hh2_ok
    htr_ref hsum_zero hrep

#print axioms openPinnedAt11_of_alloc_nk
#print axioms shared_lo_points_inv_of_new_nk
#print axioms trace24WF_and_rawRows_of_client_nk
#print axioms terminal_f5w24_nk_spec_of_ok
#print axioms attempt_nk_open_refines_wire

end V2.NKWallet.Arith
