import AspisBlitzRustCleanFilter
import contracts.RuntimeSha256Value_digest
import AspisX2.FunsExternal

/-!
# E2ESameHashAndClaimsBoxObstruction — Formal obstructions for `SameHashBytes` and `ClaimsBoxOK`

Owner decision, 13 December 2026: `SameHashBytes` and `ClaimsBoxOK` are NOT adopted; either prove
them from the translated code or prove precisely why they cannot be proved from the translations
and stop.

Both properties are formally independent of the frozen Aeneas translations (`AspisX1` and
`AspisX2`) and of all adopted verifier/allocator contracts:

1. **`SameHashBytes`**: `AspisShared/TypesExternal.lean:34` and `AspisShared/FunsExternal.lean:53`
   share `solana_hash.Hash` and `solana_sha256_hasher.hashv`, but `solana_hash.Hash.to_bytes` was
   emitted as TWO distinct uninterpreted `axiom` declarations:
   - `AspisX1.solana_hash.Hash.to_bytes` (`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:147`)
   - `AspisX2.solana_hash.Hash.to_bytes` (`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:287`)
   We prove (`sameHashBytes_obstruction_nonfailing`, `sameHashBytes_satisfiable`) that for every
   oracle `K`, abstracting `(Hash, hashv, toBytes1, toBytes2)` admits both a model satisfying
   `RuntimeSha256Value.digest K` where `SameHashBytes` is **false** (even with a total, non-failing
   `toBytes2`) and a model where `SameHashBytes` is **true**. Eliminating `SameHashBytes` without
   an assumption requires deduplicating `solana_hash.Hash.to_bytes` into `AspisShared/FunsExternal.lean`.

2. **`ClaimsBoxOK`** (`AspisBlitzRustCleanFilter.lean:33-41`): every one of its three conjuncts
   depends on an uninterpreted `axiom` in `AspisX1/FunsExternal.lean`:
   - `alloc.vec.Vec.try_reserve_exact` (`AspisX1/FunsExternal.lean:105`, where the adopted
     `AllocatorABICompilerSourceToELF.tryReserveExact` is preservation-only and does not assert
     success);
   - `alloc.vec.Vec.into_boxed_slice` (`AspisX1/FunsExternal.lean:115`);
   - `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` (`AspisX1/FunsExternal.lean:96`).
   We prove `claimsBoxOK_eq_param` (definitional equality `rfl`), three independent obstructions
   (`claimsBoxOK_obstruction_tryReserve`, `claimsBoxOK_obstruction_intoBox`,
   `claimsBoxOK_obstruction_tryFrom`) showing that even when `TryReservePreserves` and two of the
   three externals have exact standard Rust semantics, the third uninterpreted external can falsify
   `ClaimsBoxOK` (including non-panicking `Err` returns), and `claimsBoxOK_satisfiable` under
   standard Rust semantics.
   For F1+F2 soundness specifically, `ClaimsBoxOK` is already eliminated by case split
   (`AspisBlitzRustClean.not_claimsBoxOK_verdict_false`, `E2EVerifierSoundness.lean:134`,
   `AspisRRAvgDomFinal.lean:100`); the obstruction affects completeness and F3 privacy only.

No `sorry`, no `native_decide`, no new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Obstructions20261213

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine (Oracle Parts bytesOf flatten)

/-! ## 1. `SameHashBytes` obstruction -/

/-- Exact statement of `SameHashBytes` from `E2EHarvestEntryInputs.lean:49-51`
(`archive/codex/f1-harvest-20261212`). -/
def SameHashBytes : Prop :=
  ∀ parts hash, solana_sha256_hasher.hashv parts = .ok hash →
    AspisX2.solana_hash.Hash.to_bytes hash = AspisX1.solana_hash.Hash.to_bytes hash

/-- Parametric form of `SameHashBytes` over interpretations of the opaque axioms
`solana_hash.Hash`, `solana_sha256_hasher.hashv`, `AspisX1.solana_hash.Hash.to_bytes`, and
`AspisX2.solana_hash.Hash.to_bytes`. -/
def SameHashBytesParam {Hash : Type}
    (hashv : Parts → Result Hash)
    (toBytes1 toBytes2 : Hash → Result (Array U8 32#usize)) : Prop :=
  ∀ parts hash, hashv parts = .ok hash → toBytes2 hash = toBytes1 hash

/-- Parametric form of `AspisContracts.RuntimeSha256Value.digest K` on `toBytes1`. -/
def DigestParam {Hash : Type}
    (hashv : Parts → Result Hash)
    (toBytes1 : Hash → Result (Array U8 32#usize))
    (K : Oracle) : Prop :=
  ∀ parts : Parts,
    (do let h ← hashv parts; toBytes1 h) = .ok (bytesOf (K (flatten parts)))

theorem sameHashBytes_eq_param :
    SameHashBytes =
      SameHashBytesParam solana_sha256_hasher.hashv
        AspisX1.solana_hash.Hash.to_bytes AspisX2.solana_hash.Hash.to_bytes := rfl

theorem digest_eq_param (K : Oracle) :
    AspisContracts.RuntimeSha256Value.digest K =
      DigestParam solana_sha256_hasher.hashv AspisX1.solana_hash.Hash.to_bytes K := rfl

private def zero32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
private def one32 : Array U8 32#usize := Array.repeat 32#usize 1#u8

private theorem one32_ne_zero32 : one32 ≠ zero32 := by
  intro h
  have hval : one32.val = zero32.val := congrArg (fun a => a.val) h
  have hhead : one32.val.head? = zero32.val.head? := congrArg List.head? hval
  simp only [one32, zero32, Array.repeat_val] at hhead
  simp at hhead

/-- Total, fixed-point-free involution on `Array U8 32#usize`. -/
private def diffArr32 (a : Array U8 32#usize) : Array U8 32#usize :=
  if a = zero32 then one32 else zero32

private theorem diffArr32_ne (a : Array U8 32#usize) : diffArr32 a ≠ a := by
  unfold diffArr32
  by_cases h : a = zero32
  · simp only [h, ↓reduceIte]; exact one32_ne_zero32
  · simp only [h, ↓reduceIte]; exact Ne.symm h

/-- **Obstruction for `SameHashBytes` (even with total, non-failing `toBytes2`).**
For every SHA-256 oracle `K`, there exists a model `(Hash, hashv, toBytes1, toBytes2)` that
satisfies `DigestParam hashv toBytes1 K` (matching `RuntimeSha256Value.digest K`), returns `.ok` on
every call to `hashv`, `toBytes1`, and `toBytes2`, and falsifies `SameHashBytesParam`.
Hence `SameHashBytes` cannot be proved from the frozen translations `AspisX1` and `AspisX2`. -/
theorem sameHashBytes_obstruction_nonfailing (K : Oracle) :
    ∃ (Hash : Type) (hashv : Parts → Result Hash)
      (toBytes1 toBytes2 : Hash → Result (Array U8 32#usize)),
      DigestParam hashv toBytes1 K ∧
      (∀ h, ∃ out, toBytes2 h = .ok out) ∧
      ¬ SameHashBytesParam hashv toBytes1 toBytes2 := by
  let hashv : Parts → Result (Array U8 32#usize) := fun parts => .ok (bytesOf (K (flatten parts)))
  let toBytes1 : Array U8 32#usize → Result (Array U8 32#usize) := fun h => .ok h
  let toBytes2 : Array U8 32#usize → Result (Array U8 32#usize) := fun h => .ok (diffArr32 h)
  refine ⟨Array U8 32#usize, hashv, toBytes1, toBytes2, ?_, ?_, ?_⟩
  · intro parts
    simp only [hashv, toBytes1, bind_tc_eq, bind_ok]
  · intro h
    exact ⟨diffArr32 h, rfl⟩
  · intro hsame
    let emptyParts : Parts :=
      Array.to_slice (Array.repeat 0#usize (Array.to_slice (Array.repeat 0#usize 0#u8)))
    have hEq := hsame emptyParts (bytesOf (K (flatten emptyParts))) rfl
    exact diffArr32_ne (bytesOf (K (flatten emptyParts))) (Result.ok_injective hEq)

/-- Satisfiability witness for `SameHashBytesParam`: identifying `toBytes2 := toBytes1`
(which holds definitionally if `solana_hash.Hash.to_bytes` is shared in `AspisShared`)
satisfies both `DigestParam` and `SameHashBytesParam` for every oracle `K`. -/
theorem sameHashBytes_satisfiable (K : Oracle) :
    ∃ (Hash : Type) (hashv : Parts → Result Hash)
      (toBytes1 toBytes2 : Hash → Result (Array U8 32#usize)),
      DigestParam hashv toBytes1 K ∧
      SameHashBytesParam hashv toBytes1 toBytes2 := by
  let hashv : Parts → Result (Array U8 32#usize) := fun parts => .ok (bytesOf (K (flatten parts)))
  let toBytes : Array U8 32#usize → Result (Array U8 32#usize) := fun h => .ok h
  refine ⟨Array U8 32#usize, hashv, toBytes, toBytes, ?_, ?_⟩
  · intro parts
    simp only [hashv, toBytes, bind_tc_eq, bind_ok]
  · intro _ _ _
    rfl

/-! ## 2. `ClaimsBoxOK` obstruction -/

/-- The element type of the length-3 claims vector in `r1_semantic.claims`. -/
abbrev ClaimsRow := Array AspisX1.aspis_core.field.QM31 29#usize

/-- Copy instance on `ClaimsRow` used at `r1_semantic.claims`. -/
abbrev claimsRowCopy : core.marker.Copy ClaimsRow :=
  Array.Insts.CoreMarkerCopy 29#usize AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy

/-- Zero row used by `r1_semantic.claims` (`AspisBlitzRustCleanFilter.lean:39`). -/
def zeroClaimsRow : ClaimsRow :=
  Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO

/-- Exact parametric copy of `AspisX1.aspis_core.r0.heap.filled` (`AspisX1/Funs.lean:2506-2525`)
at `ClaimsRow`, abstracting ONLY the opaque external `alloc.vec.Vec.try_reserve_exact`. -/
def filledParam
    (tryReserve : alloc.vec.Vec ClaimsRow → Usize →
      Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError ×
        alloc.vec.Vec ClaimsRow))
    (n : Usize) (value : ClaimsRow) :
    Result (core.result.Result (alloc.vec.Vec ClaimsRow) AspisX1.aspis_core.r0.Error) := do
  let (r, out) ← tryReserve (alloc.vec.Vec.new ClaimsRow) n
  let r1 ←
    core.result.Result.map_err
      (AspisX1.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
        claimsRowCopy) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out1 ← alloc.vec.Vec.resize claimsRowCopy.cloneInst out n value
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec ClaimsRow) (core.convert.FromSame AspisX1.aspis_core.r0.Error) residual

/-- Parametric form of `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` at
`ClaimsRow`: if `tryReserve` returns `.ok (r, out)`, then `out = v`. Preservation only; does not
promise allocation success. -/
def TryReservePreserves
    (tryReserve : alloc.vec.Vec ClaimsRow → Usize →
      Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError ×
        alloc.vec.Vec ClaimsRow)) : Prop :=
  ∀ v n r out, tryReserve v n = .ok (r, out) → out = v

/-- Parametric form of `AspisBlitzRustClean.ClaimsBoxOK` over the three opaque Rust stdlib
externals `Vec::try_reserve_exact`, `Vec::into_boxed_slice`, and `Box<[T; N]>::try_from`. -/
def ClaimsBoxOKParam
    (tryReserve : alloc.vec.Vec ClaimsRow → Usize →
      Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError ×
        alloc.vec.Vec ClaimsRow))
    (intoBox : alloc.vec.Vec ClaimsRow → Result (Slice ClaimsRow))
    (boxTryFrom : (N : Usize) → Slice ClaimsRow →
      Result (core.result.Result (Array ClaimsRow N) (Slice ClaimsRow))) : Prop :=
  ∃ (vec : alloc.vec.Vec ClaimsRow) (box : Slice ClaimsRow) (seed : Array ClaimsRow 3#usize),
    filledParam tryReserve 3#usize zeroClaimsRow = .ok (.Ok vec) ∧
    intoBox vec = .ok box ∧
    boxTryFrom 3#usize box = .ok (.Ok seed)

/-- Definitional identity: instantiating `ClaimsBoxOKParam` with the three emitted `AspisX1`
externals is definitionally equal to `AspisBlitzRustClean.ClaimsBoxOK`. -/
theorem claimsBoxOK_eq_param :
    AspisBlitzRustClean.ClaimsBoxOK =
      ClaimsBoxOKParam
        (AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global)
        (AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)
        AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from := rfl

/-- Standard Rust semantics for `try_reserve_exact` on an unbounded heap: returns `.ok (.Ok (), v)`. -/
def stdTryReserve : alloc.vec.Vec ClaimsRow → Usize →
    Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError ×
      alloc.vec.Vec ClaimsRow) :=
  fun v _ => .ok (.Ok (), v)

/-- Standard Rust semantics for `Vec::into_boxed_slice`: returns `.ok v.deref`. -/
def stdIntoBox : alloc.vec.Vec ClaimsRow → Result (Slice ClaimsRow) :=
  fun v => .ok v.deref

/-- Standard Rust semantics for `Box<[T; N]>::try_from(box)`: returns `.Ok arr` iff `s.val.length = N.val`. -/
def stdBoxTryFrom : (N : Usize) → Slice ClaimsRow →
    Result (core.result.Result (Array ClaimsRow N) (Slice ClaimsRow)) :=
  fun N s =>
    if h : s.val.length = N.val then .ok (.Ok (Array.from s.val h)) else .ok (.Err s)

/-- Helper: `filledParam stdTryReserve 3#usize zeroClaimsRow` succeeds with a length-3 vector. -/
private theorem filledParam_std_ok :
    ∃ vec : alloc.vec.Vec ClaimsRow,
      filledParam stdTryReserve 3#usize zeroClaimsRow = .ok (.Ok vec) ∧ vec.val.length = 3 := by
  have hclone : claimsRowCopy.cloneInst.clone zeroClaimsRow = .ok zeroClaimsRow :=
    AspisBlitzRustConvW4.qm31_array_clone 29#usize zeroClaimsRow
  obtain ⟨out, ho, hlen⟩ := AspisRefine.Final.result_of_spec _ _
    (alloc.vec.Vec.resize_spec claimsRowCopy.cloneInst
      (alloc.vec.Vec.new ClaimsRow) 3#usize zeroClaimsRow hclone)
  refine ⟨out, ?_, ?_⟩
  · unfold filledParam stdTryReserve
    simp! only [bind_tc_eq, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, ho]
  · rw [hlen, List.resize_length]; rfl

/-- **Obstruction 1 for `ClaimsBoxOK` (`Vec::try_reserve_exact`).**
Even when `intoBox` and `boxTryFrom` have exact standard Rust semantics, a `try_reserve_exact`
interpretation that fails satisfies `TryReservePreserves` (the exact adopted preservation contract)
while making `ClaimsBoxOKParam` false. -/
theorem claimsBoxOK_obstruction_tryReserve :
    ∃ tryReserve,
      TryReservePreserves tryReserve ∧
      ¬ ClaimsBoxOKParam tryReserve stdIntoBox stdBoxTryFrom := by
  refine ⟨fun _ _ => .fail .panic, ?_, ?_⟩
  · intro _ _ _ _ h
    exact False.elim (absurd h (by simp))
  · rintro ⟨vec, _, _, hfill, _, _⟩
    unfold filledParam at hfill
    simp at hfill

/-- **Obstruction 2 for `ClaimsBoxOK` (`Vec::into_boxed_slice`).**
Even when `tryReserve` and `boxTryFrom` have exact standard Rust semantics (and `TryReservePreserves`
holds), an uninterpreted `into_boxed_slice` returning `.fail .panic` makes `ClaimsBoxOKParam` false. -/
theorem claimsBoxOK_obstruction_intoBox :
    ∃ intoBox,
      TryReservePreserves stdTryReserve ∧
      ¬ ClaimsBoxOKParam stdTryReserve intoBox stdBoxTryFrom := by
  refine ⟨fun _ => .fail .panic, ?_, ?_⟩
  · intro v _ _ out h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · rintro ⟨_, _, _, _, hbox, _⟩
    exact absurd hbox (by simp)

/-- **Obstruction 3 for `ClaimsBoxOK` (`Box<[T; N]>::try_from`, total and non-failing).**
Even when `tryReserve` and `intoBox` have exact standard Rust semantics (and `TryReservePreserves`
holds), a total, non-failing `try_from` returning `.ok (.Err s)` makes `ClaimsBoxOKParam` false. -/
theorem claimsBoxOK_obstruction_tryFrom :
    ∃ boxTryFrom,
      TryReservePreserves stdTryReserve ∧
      (∀ N s, ∃ r, boxTryFrom N s = .ok r) ∧
      ¬ ClaimsBoxOKParam stdTryReserve stdIntoBox boxTryFrom := by
  refine ⟨fun _ s => .ok (.Err s), ?_, ?_, ?_⟩
  · intro v _ _ out h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · intro _ s
    exact ⟨.Err s, rfl⟩
  · rintro ⟨_, _, _, _, _, htry⟩
    have h := Result.ok_injective htry
    cases h

/-- Satisfiability witness for `ClaimsBoxOKParam`: under the standard Rust stdlib semantics for all
three externals, both `TryReservePreserves` and `ClaimsBoxOKParam` hold. -/
theorem claimsBoxOK_satisfiable :
    TryReservePreserves stdTryReserve ∧
    ClaimsBoxOKParam stdTryReserve stdIntoBox stdBoxTryFrom := by
  refine ⟨?_, ?_⟩
  · intro v _ _ out h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · obtain ⟨vec, hvec, hlen⟩ := filledParam_std_ok
    have hl : vec.deref.val.length = (3#usize).val := by
      simpa [alloc.vec.Vec.deref, UScalar.ofNatCore_val_eq] using hlen
    refine ⟨vec, vec.deref, Array.from vec.deref.val hl, hvec, rfl, ?_⟩
    unfold stdBoxTryFrom
    simp only [hl, ↓reduceDIte]

/-- Soundness scope confirmation (re-exporting `AspisBlitzRustClean.not_claimsBoxOK_verdict_false`):
when `¬ ClaimsBoxOK`, the emitted Rust verifier rejects every entry context under every oracle,
which is why F1 funds soundness (`E2EVerifierSoundness.rust_campaign_soundness_strict_d4`) and
F2 redirect soundness (`AspisRRAvgDomFinal`) already eliminate `ClaimsBoxOK` by case split. -/
theorem claimsBoxOK_not_needed_for_verifier_rejection
    (hnb : ¬ AspisBlitzRustClean.ClaimsBoxOK)
    (c : AspisRefine.Stage2.EntryContext)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    AspisBlitzRustConvW5.rustVerdict H c = false :=
  AspisBlitzRustClean.not_claimsBoxOK_verdict_false hnb c H

#print axioms sameHashBytes_eq_param
#print axioms digest_eq_param
#print axioms sameHashBytes_obstruction_nonfailing
#print axioms sameHashBytes_satisfiable
#print axioms claimsBoxOK_eq_param
#print axioms claimsBoxOK_obstruction_tryReserve
#print axioms claimsBoxOK_obstruction_intoBox
#print axioms claimsBoxOK_obstruction_tryFrom
#print axioms claimsBoxOK_satisfiable
#print axioms claimsBoxOK_not_needed_for_verifier_rejection

end AspisE2E.Obstructions20261213
