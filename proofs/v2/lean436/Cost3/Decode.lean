import Referee.XCost2Probe

/-!
# Pinned-length leaf decoders and the scaled leaf table (`Cost3/Decode.lean`)

This module closes scope limits 1 and 2 of `REFEREE-XCOST2.md` at the level of the leaf
decoders.

1. The pinned C1 leaf has `546` bytes: the tag `[0x10, 0x71]` (bytes `0, 1`), four lanes of
   `128` payload bytes (bytes `2 .. 513`) and a `32`-byte salt (bytes `514 .. 545`).  The pinned
   C2 and folded leaves have `194` bytes: a tag, `160` payload bytes (bytes `2 .. 161`) and a
   salt (bytes `162 .. 193`).  `Cost2/Decode.lean` read the salt at `514 - 32 + k` and
   `162 - 32 + k`, which are payload bytes.  The decoders below read the salt at `514 + k`
   and `162 + k` and return it, and `decodeC1LeafM3_eq_strict`, `decodeC2LeafM3_eq_strict` and
   `decodeFoldLeafM3_eq_strict` prove that on every leaf accepted by the strict decoders of
   `GeomDec/Decoder.lean` the metered decoders return the same lane values and the same salt.
   The operation counts are unchanged (`546` and `194` byte reads per leaf, as before).
2. `decodeLeavesV3M` decodes the C1 and C2 leaves into the cleared coordinates of
   `V2.Sound.Geom.v2Geometry` by multiplying every lane by the stereographic factor
   `d_s(u) = (1 + tNode (u, s)^2)^512`.  `decodeLeavesV3M_eq_v2ScaledLayout` proves pointwise
   agreement with `GeomDec.v2ScaledLayout` by reduction to the referee's agreement probe
   `Referee.decodeLeavesV2ScaledM_eq_v2ScaledLayout`.
-/

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Salt offsets fixed by the pinned wire format -/

/-- First salt byte of a pinned C1 leaf: `2` tag bytes and `4 * 128` payload bytes precede it. -/
def c1SaltOff : ℕ := 514

/-- First salt byte of a pinned C2 or folded leaf: `2` tag bytes and `4 * 40` payload bytes. -/
def c2SaltOff : ℕ := 162

theorem c1SaltOff_eq : c1SaltOff = 2 + 4 * 128 := rfl
theorem c2SaltOff_eq : c2SaltOff = 2 + 4 * 40 := rfl

/-- Metered read of the `32` salt bytes starting at `off`. -/
def readSaltM (x : Exchange.Bytes) (off : ℕ) : CostM (List UInt8) := do
  let s ← tabM fun k : Fin 32 => readByteM x (off + k.val)
  CostM.pure (List.ofFn s)

theorem readSaltM_cost (x : Exchange.Bytes) (off : ℕ) :
    (readSaltM x off).cost = OpCost.ofRead 32 := by
  simp only [readSaltM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost, sumFin_const]
  rfl

theorem readSaltM_val (x : Exchange.Bytes) (off : ℕ) :
    (readSaltM x off).val = List.ofFn (fun k : Fin 32 => x[off + k.val]?.getD 0) := by
  simp only [readSaltM, bind_val, mk_pure_val, tabM_val, readByteM]

/-- On a buffer of length `off + 32` the salt read is the suffix `x.drop off`. -/
theorem readSaltM_eq_drop (x : Exchange.Bytes) (off : ℕ) (h : x.length = off + 32) :
    (readSaltM x off).val = x.drop off := by
  rw [readSaltM_val]
  apply List.ext_getElem
  · simp [h]
  · intro n h1 h2
    have hn : off + n < x.length := by
      simp only [List.length_drop] at h2; omega
    rw [List.getElem_ofFn, List.getElem_drop, List.getElem?_eq_getElem hn, Option.getD_some]

/-! ### Metered leaf decoders with pinned salt offsets -/

/-- Metered decoding of one pinned `546`-byte C1 leaf. Returns the four lanes and the salt
read at bytes `514 .. 545`. -/
def decodeC1LeafM3 (x : Exchange.Bytes) : CostM ((Lane → (Fin 27 → M) × F5) × List UInt8) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane => do
    let baseOff := 2 + 128 * s.val
    let b ← tabM fun j : Fin 27 => decodeM31M x (baseOff + 4 * j.val)
    let mk ← decodeF5M x (baseOff + 108)
    CostM.pure (b, mk)
  let salt ← readSaltM x c1SaltOff
  CostM.pure (lanes, salt)

/-- Metered decoding of one pinned `194`-byte C2 leaf; salt at bytes `162 .. 193`. -/
def decodeC2LeafM3 (x : Exchange.Bytes) : CostM ((Lane → Fin 2 → F5) × List UInt8) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane =>
    tabM fun h : Fin 2 => decodeF5M x (2 + 40 * s.val + 20 * h.val)
  let salt ← readSaltM x c2SaltOff
  CostM.pure (lanes, salt)

/-- Metered decoding of one pinned `194`-byte folded leaf; salt at bytes `162 .. 193`. -/
def decodeFoldLeafM3 (x : Exchange.Bytes) : CostM ((Lane → G10) × List UInt8) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane => decodeG10M x (2 + 40 * s.val)
  let salt ← readSaltM x c2SaltOff
  CostM.pure (lanes, salt)

theorem decodeC1LeafM3_cost (x : Exchange.Bytes) :
    (decodeC1LeafM3 x).cost = decodeC1LeafCost := by
  simp only [decodeC1LeafM3, readSaltM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeM31M_cost, decodeF5M_cost, sumFin_const]
  rfl

theorem decodeC2LeafM3_cost (x : Exchange.Bytes) :
    (decodeC2LeafM3 x).cost = decodeC2LeafCost := by
  simp only [decodeC2LeafM3, readSaltM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeF5M_cost, sumFin_const]
  rfl

theorem decodeFoldLeafM3_cost (x : Exchange.Bytes) :
    (decodeFoldLeafM3 x).cost = decodeFoldLeafCost := by
  simp only [decodeFoldLeafM3, readSaltM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeG10M_cost, sumFin_const]
  rfl

/-- The pinned C1 leaf costs `546` byte reads plus `384` field operations, as before. -/
theorem decodeC1LeafCost_exact :
    decodeC1LeafCost = ⟨384, 384, 0, 0, 546, 0⟩ ∧ decodeC2LeafCost = ⟨120, 120, 0, 0, 194, 0⟩ ∧
      decodeFoldLeafCost = ⟨120, 120, 0, 0, 194, 0⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem decodeC1LeafM3_lanes (x : Exchange.Bytes) :
    (decodeC1LeafM3 x).val.1 = (decodeC1LeafM x).val := by
  simp only [decodeC1LeafM3, decodeC1LeafM, bind_val, mk_pure_val]

theorem decodeC2LeafM3_lanes (x : Exchange.Bytes) :
    (decodeC2LeafM3 x).val.1 = (decodeC2LeafM x).val := by
  simp only [decodeC2LeafM3, decodeC2LeafM, bind_val, mk_pure_val]

theorem decodeFoldLeafM3_lanes (x : Exchange.Bytes) :
    (decodeFoldLeafM3 x).val.1 = (decodeFoldLeafM x).val := by
  simp only [decodeFoldLeafM3, decodeFoldLeafM, bind_val, mk_pure_val]

theorem decodeC1LeafM3_salt (x : Exchange.Bytes) :
    (decodeC1LeafM3 x).val.2 = (readSaltM x c1SaltOff).val := by
  simp only [decodeC1LeafM3, bind_val, mk_pure_val]

theorem decodeC2LeafM3_salt (x : Exchange.Bytes) :
    (decodeC2LeafM3 x).val.2 = (readSaltM x c2SaltOff).val := by
  simp only [decodeC2LeafM3, bind_val, mk_pure_val]

theorem decodeFoldLeafM3_salt (x : Exchange.Bytes) :
    (decodeFoldLeafM3 x).val.2 = (readSaltM x c2SaltOff).val := by
  simp only [decodeFoldLeafM3, bind_val, mk_pure_val]

private theorem decodeF5M_toVec (x : Exchange.Bytes) (off : ℕ) :
    (decodeF5M x off).val.toVec = fun k : Fin 5 => (u32Le x (off + 4 * k.val) : M) := by
  funext k
  fin_cases k <;> rfl

/-! ### Agreement with the strict decoders of `GeomDec/Decoder.lean` -/

/-- On every C1 leaf accepted by `GeomDec.decodeC1LeafStrict` (length `546`, tag, canonical
words), the metered decoder returns the same `27` base words and quintic mask per lane, and
the salt it reads is the salt returned by the strict decoder. -/
theorem decodeC1LeafM3_eq_strict (x : Exchange.Bytes)
    (v : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Exchange.Bytes)
    (h : decodeC1LeafStrict x = some (v, salt)) :
    (∀ s j, ((decodeC1LeafM3 x).val.1 s).1 j = (v s).1 j) ∧
    (∀ s, ((decodeC1LeafM3 x).val.1 s).2.toVec = (v s).2) ∧
    (decodeC1LeafM3 x).val.2 = salt ∧ salt.length = 32 := by
  unfold decodeC1LeafStrict at h
  split_ifs at h with hc
  obtain ⟨hlen, -, -, -⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun s j => ?_, fun s => ?_, ?_, ?_⟩
  · rw [decodeC1LeafM3_lanes]
    simp only [decodeC1LeafM, readByteM, bind_val, mk_pure_val, tabM_val, decodeM31M_val]
    rfl
  · rw [decodeC1LeafM3_lanes]
    simp only [decodeC1LeafM, readByteM, bind_val, mk_pure_val, tabM_val]
    exact decodeF5M_toVec x _
  · rw [decodeC1LeafM3_salt, readSaltM_eq_drop x c1SaltOff (by unfold c1SaltOff; omega)]
    rfl
  · simp only [List.length_drop, hlen]

/-- On every C2 leaf accepted by `GeomDec.decodeC2LeafStrict` (length `194`), the metered
decoder returns the same helper coordinates and the same salt. -/
theorem decodeC2LeafM3_eq_strict (x : Exchange.Bytes)
    (v : Lane → Fin 2 → Fin 5 → M) (salt : Exchange.Bytes)
    (h : decodeC2LeafStrict x = some (v, salt)) :
    (∀ s hh, ((decodeC2LeafM3 x).val.1 s hh).toVec = v s hh) ∧
    (decodeC2LeafM3 x).val.2 = salt ∧ salt.length = 32 := by
  unfold decodeC2LeafStrict at h
  split_ifs at h with hc
  obtain ⟨hlen, -, -⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun s hh => ?_, ?_, ?_⟩
  · rw [decodeC2LeafM3_lanes]
    simp only [decodeC2LeafM, readByteM, bind_val, mk_pure_val, tabM_val]
    exact decodeF5M_toVec x _
  · rw [decodeC2LeafM3_salt, readSaltM_eq_drop x c2SaltOff (by unfold c2SaltOff; omega)]
    rfl
  · simp only [List.length_drop, hlen]

/-- On every folded leaf accepted by `GeomDec.decodeFoldLeafStrict` (length `194`), the
metered decoder returns the same decic coordinates and the same salt. -/
theorem decodeFoldLeafM3_eq_strict (x : Exchange.Bytes)
    (v : Lane → Fin 2 → Fin 5 → M) (salt : Exchange.Bytes)
    (h : decodeFoldLeafStrict x = some (v, salt)) :
    (∀ s, ((decodeFoldLeafM3 x).val.1 s).lo.toVec = v s 0) ∧
    (∀ s, ((decodeFoldLeafM3 x).val.1 s).hi.toVec = v s 1) ∧
    (decodeFoldLeafM3 x).val.2 = salt ∧ salt.length = 32 := by
  unfold decodeFoldLeafStrict at h
  split_ifs at h with hc
  obtain ⟨hlen, -, -⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [decodeFoldLeafM3_lanes]
    simp only [decodeFoldLeafM, readByteM, bind_val, mk_pure_val, tabM_val, decodeG10M]
    rw [decodeF5M_toVec]
    funext k
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
  · rw [decodeFoldLeafM3_lanes]
    simp only [decodeFoldLeafM, readByteM, bind_val, mk_pure_val, tabM_val, decodeG10M]
    rw [decodeF5M_toVec]
    funext k
    simp only [Fin.val_one, Nat.mul_one, Nat.add_assoc]
  · rw [decodeFoldLeafM3_salt, readSaltM_eq_drop x c2SaltOff (by unfold c2SaltOff; omega)]
    rfl
  · simp only [List.length_drop, hlen]

/-! ### Scaled leaf table with pinned-length decoders -/

/-- C1 decoding into cleared coordinates: every lane is multiplied by `d01` (lanes `0, 1`) or
`d23` (lanes `2, 3`). -/
def decodeC1LeafScaledM3 (d01 d23 : M) (x : Exchange.Bytes) :
    CostM (Lane → (Fin 27 → M) × F5) := do
  let raw ← decodeC1LeafM3 x
  tabM fun s : Lane => do
    let d := if s.val < 2 then d01 else d23
    let b ← tabM fun j : Fin 27 => mMul d ((raw.1 s).1 j)
    let mk ← F5.mulMM d (raw.1 s).2
    CostM.pure (b, mk)

/-- C2 decoding into cleared coordinates. -/
def decodeC2LeafScaledM3 (d01 d23 : M) (x : Exchange.Bytes) : CostM (Lane → Fin 2 → F5) := do
  let raw ← decodeC2LeafM3 x
  tabM fun s : Lane => do
    let d := if s.val < 2 then d01 else d23
    tabM fun h : Fin 2 => F5.mulMM d (raw.1 s h)

/-- Folded leaves carry no stereographic factor; only the lanes are kept. -/
def decodeFoldLanesM3 (x : Exchange.Bytes) : CostM (Lane → G10) := do
  let r ← decodeFoldLeafM3 x
  CostM.pure r.1

/-- Metered decoding of all `2^21 + 2^21 + 2^19` pinned leaves into the cleared coordinates of
`v2Geometry`, with the stereographic factors computed once per fibre. -/
def decodeLeavesV3M (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) : CostM DecodedLeaves := do
  let ds ← gridM fun u : Line₁ => stereoScaleM tableA tableB u
  let c1 ← gridM fun u : Line₁ => decodeC1LeafScaledM3 (ds u).1 (ds u).2 (leaves.first u)
  let c2 ← gridM fun u : Line₁ => decodeC2LeafScaledM3 (ds u).1 (ds u).2 (leaves.second u)
  let fld ← tabM fun v : Line₂ => decodeFoldLanesM3 (leaves.folded v)
  CostM.pure {
    baseWord   := fun c => (c1 c.1 c.2).1
    maskWord   := fun c => (c1 c.1 c.2).2
    helperWord := fun c => c2 c.1 c.2
    Vword      := fun u => fld u.1 u.2
  }

theorem decodeLeavesV3M_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV3M tableA tableB leaves).cost = decodeLeavesV2ScaledCost := by
  simp only [decodeLeavesV3M, decodeC1LeafScaledM3, decodeC2LeafScaledM3, decodeFoldLanesM3,
    bind_cost, mk_pure_cost, OpCost.add_zero, gridM_cost, tabM_cost, stereoScaleM_cost,
    decodeC1LeafM3_cost, decodeC2LeafM3_cost, decodeFoldLeafM3_cost, mMul, F5.mulMM_cost,
    sumFin_const]
  rfl

theorem decodeLeavesV3Cost_exact :
    decodeLeavesV2ScaledCost = ⟨1128267776, 1522532352, 4194304, 0, 1657798656, 0⟩ ∧
    decodeLeavesV2ScaledCost.total = 4312793088 :=
  ⟨rfl, rfl⟩

private theorem decodeC1LeafScaledM3_val (d01 d23 : M) (x : Exchange.Bytes) (s : Lane) :
    (decodeC1LeafScaledM3 d01 d23 x).val s =
      let d := if s.val < 2 then d01 else d23
      (fun j => d * ((decodeC1LeafM x).val s).1 j,
       (F5.mulMM d ((decodeC1LeafM x).val s).2).val) := by
  rw [decodeC1LeafScaledM3, bind_val, tabM_val]
  dsimp only
  rw [bind_val, tabM_val, bind_val, mk_pure_val, decodeC1LeafM3_lanes]
  rfl

private theorem decodeC2LeafScaledM3_val (d01 d23 : M) (x : Exchange.Bytes) (s : Lane) (h : Fin 2) :
    (decodeC2LeafScaledM3 d01 d23 x).val s h =
      let d := if s.val < 2 then d01 else d23
      (F5.mulMM d ((decodeC2LeafM x).val s h)).val := by
  rw [decodeC2LeafScaledM3, bind_val, tabM_val]
  dsimp only
  rw [tabM_val, decodeC2LeafM3_lanes]

private theorem decodeFoldLanesM3_val (x : Exchange.Bytes) :
    (decodeFoldLanesM3 x).val = (decodeFoldLeafM x).val := by
  rw [decodeFoldLanesM3, bind_val, mk_pure_val, decodeFoldLeafM3_lanes]

/-- Explicit value of the pinned-length scaled table, obtained by rewriting only (no kernel
evaluation of the `2^21`-entry tables). -/
theorem decodeLeavesV3M_val (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV3M tableA tableB leaves).val = {
      baseWord   := fun c => ((decodeC1LeafScaledM3 (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.first c.1)).val c.2).1
      maskWord   := fun c => ((decodeC1LeafScaledM3 (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.first c.1)).val c.2).2
      helperWord := fun c => (decodeC2LeafScaledM3 (stereoScaleM tableA tableB c.1).val.1
        (stereoScaleM tableA tableB c.1).val.2 (leaves.second c.1)).val c.2
      Vword      := fun u => (decodeFoldLanesM3 (leaves.folded u.1)).val u.2
    } := by
  rw [decodeLeavesV3M, bind_val, gridM_val, bind_val, gridM_val, bind_val, gridM_val,
    bind_val, tabM_val, mk_pure_val]

private theorem decodeLeavesV2M_val3 (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2M leaves).val = {
      baseWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).1
      maskWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).2
      helperWord := fun c => (decodeC2LeafM (leaves.second c.1)).val c.2
      Vword      := fun u => (decodeFoldLeafM (leaves.folded u.1)).val u.2
    } := by
  rw [decodeLeavesV2M, bind_val, gridM_val, bind_val, gridM_val, bind_val, tabM_val, mk_pure_val]

/-- **Agreement with `GeomDec.v2ScaledLayout`.** On every raw leaf table, `decodeLeavesV3M
v2TableA v2TableB` returns exactly the scaled values of `v2ScaledLayout` used by `scaledFill`. -/
theorem decodeLeavesV3M_eq_v2ScaledLayout (leaves : Leaves Exchange.Bytes) :
    let dl := (decodeLeavesV3M v2TableA v2TableB leaves).val
    (∀ (c : Circle) (j : Fin 27),
      dl.baseWord c j = (v2ScaledLayout.c1 c.1 (leaves.first c.1) c.2).1 j) ∧
    (∀ (c : Circle),
      (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (leaves.first c.1) c.2).2) ∧
    (∀ (c : Circle) (h : Fin 2),
      (dl.helperWord c h).toF = v2ScaledLayout.c2 c.1 (leaves.second c.1) c.2 h) ∧
    (∀ (u : Line₁),
      (dl.Vword u).toG = v2ScaledLayout.fold u.1 (leaves.folded u.1) u.2) := by
  have hdec := decodeLeavesV2M_matches_v2Layout leaves
  rw [decodeLeavesV2M_val3] at hdec
  dsimp only at hdec ⊢
  rw [decodeLeavesV3M_val]
  refine ⟨fun c j => ?_, fun c => ?_, fun c h => ?_, fun u => ?_⟩
  · dsimp only [v2ScaledLayout]
    rw [decodeC1LeafScaledM3_val, Referee.stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (dFactor c.1 c.2 * ·) (hdec.1 c j)
  · dsimp only [v2ScaledLayout]
    rw [decodeC1LeafScaledM3_val, F5.toF_mulMM, Referee.stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (bHom (dFactor c.1 c.2) * ·) (hdec.2.1 c)
  · dsimp only [v2ScaledLayout]
    rw [decodeC2LeafScaledM3_val, F5.toF_mulMM, Referee.stereoScaleM_eq_geomDec_dFactor c.1 c.2]
    exact congrArg (bHom (dFactor c.1 c.2) * ·) (hdec.2.2.1 c h)
  · dsimp only
    rw [decodeFoldLanesM3_val]
    exact hdec.2.2.2 u

#print axioms readSaltM_eq_drop
#print axioms decodeC1LeafM3_cost
#print axioms decodeC2LeafM3_cost
#print axioms decodeFoldLeafM3_cost
#print axioms decodeC1LeafCost_exact
#print axioms decodeC1LeafM3_eq_strict
#print axioms decodeC2LeafM3_eq_strict
#print axioms decodeFoldLeafM3_eq_strict
#print axioms decodeLeavesV3M_cost
#print axioms decodeLeavesV3Cost_exact
#print axioms decodeLeavesV3M_val
#print axioms decodeLeavesV3M_eq_v2ScaledLayout

end V2.Cost3
