import R2LS57Trace
import R2LX8ActivePoleGuard
import CompilerRowAgreeCopy27
import CompilerRowColumnsAgree23

/-!
# Pure Stage 5–7 Model Definitions, Canonical Bijections & Allocation Requirements (`R2LS57ModelDef`)

Defines:
1. `Stage57AllocationRequirements`: exact finite `try_reserve_exact` calls reached in Stages 5–6
   (`host_commitment.Commitment.build`, `commitment_lanes`, `EncodingDomain.encode`,
   `EncodingDomain.evaluate`, `heap.filled`).
2. Exact canonical bijections `f4ToM31` / `q4ToQM31` / `q4ListToArray1024` / `q4ListToArray10` /
   `circle4ToPoint` and `m31ToE5` / `qm31ToE5` / `q4ToE5` with roundtrip lemmas.
3. Pure oracle-free model callbacks (`s57Helper`, `s57EncodeC2`, `s57MaskSumOfHs`, `s57MaskSum`,
   `s57ColumnsModel`, `s57Arith4`, `s57WireTag`, `s57PriorRecords`, `s57SemanticPayloadOf`)
   so that the final theorem defines `(m5, o, semState, columnsModel, payload, s15)` purely BY
   DEFINITION from the privacy model functions (`treeCode`, `semanticCode`, `sumcheckCode`,
   `circleCode`, `finishSum4`/`finishCircle4`, `Result6`, `Material5`, `rootData8`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.Facts PTOP.R2L.X8

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Exact Finite Allocation Requirements for Stages 5–7 -/

/-- Exact `try_reserve_exact` calls reached in Stages 5–6 (`host_commitment.Commitment.build`,
`commitment_lanes`, `EncodingDomain.encode`, `EncodingDomain.evaluate`, `heap.filled`).
Zero `try_reserve_exact` calls occur in `r1_wire`, `host_semantic`, `host_sumcheck`, or `logup`. -/
def Stage57AllocationRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = Usize ∧ HEq v (alloc.vec.Vec.new Usize) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = host_commitment.Word ∧
        HEq v (alloc.vec.Vec.new host_commitment.Word) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array aspis_core.field.wide_exact.WideExact 1024#usize ∧
        HEq v (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) ∧
        (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) ∧ n = 4#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.QM31)) ∧ n = 4#usize) ∨
     (T = aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.M31) ∧ n.val ≤ 1048576) ∨
     (T = aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.QM31) ∧ n.val ≤ 1048576))
  intoBoxedSlice := fun _ _ _ => False

/-! ## 2. Exact Canonical Bijection `Q4 ↔ { q : QM31 // CanonQM31 q }` & `E5` Lifts -/

def f4ToM31 (f : F4) : aspis_core.field.M31 :=
  UScalar.ofNatCore f.val (by change f.val < 2 ^ 32; have := f.isLt; omega)

def q4ToQM31 (q : Q4) : aspis_core.field.QM31 :=
  { c0 := { a := f4ToM31 (q 0), b := f4ToM31 (q 1) }
    c1 := { a := f4ToM31 (q 2), b := f4ToM31 (q 3) } }

def q4ListToArray1024 (hs : List Q4) : Array aspis_core.field.QM31 1024#usize :=
  Array.from ((List.range 1024).map fun i => q4ToQM31 (hs.getD i Semantic.zero)) (by simp)

def q4ListToArray10 (alpha : List Q4) : Array aspis_core.field.QM31 10#usize :=
  Array.from ((List.range 10).map fun i => q4ToQM31 (alpha.getD i Semantic.zero)) (by simp)

def wideExactToQ4 (w : aspis_core.field.wide_exact.WideExact) : Q4 := fun i =>
  f4 (PTOP.R2L.Facts.wideExactLimb w ⟨i.val, by omega⟩).val

def m31ToE5 (m : aspis_core.field.M31) : E5 := fun k =>
  if k.val = 0 then f4 m.val else 0

def qm31ToE5 (q : aspis_core.field.QM31) : E5 := fun k =>
  match k.val with
  | 0 => f4 q.c0.a.val
  | 1 => f4 q.c0.b.val
  | 2 => f4 q.c1.a.val
  | 3 => f4 q.c1.b.val
  | _ => 0

def q4ToE5 (q : Q4) : E5 := fun k =>
  if h : k.val < 4 then q ⟨k.val, h⟩ else 0

theorem f4ToM31_val (f : F4) : (f4ToM31 f).val = f.val := by
  simp [f4ToM31]

theorem q4ToQM31_canon (q : Q4) : PVQM31.CanonQM31 (q4ToQM31 q) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [q4ToQM31, PVQM31.CanonM31, f4ToM31_val, (q _).isLt]

theorem qm31ToQ4_q4ToQM31 (q : Q4) : qm31ToQ4 (q4ToQM31 q) = q := by
  funext i
  fin_cases i <;>
    apply Fin.ext <;>
    simp [qm31ToQ4, q4ToQM31, f4, f4ToM31_val, Nat.mod_eq_of_lt (q _).isLt]

theorem q4ToQM31_qm31ToQ4_of_canon {q : aspis_core.field.QM31} (hq : PVQM31.CanonQM31 q) :
    q4ToQM31 (qm31ToQ4 q) = q := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have ha : a.val < 2147483647 := hq.1.1
  have hb : b.val < 2147483647 := hq.1.2
  have hc : c.val < 2147483647 := hq.2.1
  have hd : d.val < 2147483647 := hq.2.2
  unfold q4ToQM31 qm31ToQ4
  congr 1
  · congr 1 <;> apply UScalar.eq_of_val_eq <;>
      simp [f4ToM31_val, f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · congr 1 <;> apply UScalar.eq_of_val_eq <;>
      simp [f4ToM31_val, f4, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

theorem q4ToQM31_of_qm31EqQ4 {q : aspis_core.field.QM31} {m : Q4}
    (hq : PVQM31.CanonQM31 q) (heq : qm31EqQ4 q m) :
    q4ToQM31 m = q := by
  have hm : qm31ToQ4 q = m := by
    funext i
    fin_cases i
    · exact Fin.ext (by simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hq.1.1, heq.1])
    · exact Fin.ext (by simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hq.1.2, heq.2.1])
    · exact Fin.ext (by simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hq.2.1, heq.2.2.1])
    · exact Fin.ext (by simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hq.2.2, heq.2.2.2])
  rw [← hm]
  exact q4ToQM31_qm31ToQ4_of_canon hq

theorem q4ListToArray1024_qm31ListToQ4 {arr : Array aspis_core.field.QM31 1024#usize}
    (hcanon : ∀ r, r < 1024 → PVQM31.CanonQM31 arr.val[r]!) :
    q4ListToArray1024 (qm31ListToQ4 arr.val) = arr := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [q4ListToArray1024, Array.from_val, arr.property]
  · intro i hi1 hi2
    have hi1024 : i < 1024 := by simpa [arr.property] using hi2
    have hval : (q4ListToArray1024 (qm31ListToQ4 arr.val)).val =
        (List.range 1024).map fun j => q4ToQM31 ((qm31ListToQ4 arr.val).getD j Semantic.zero) :=
      Array.from_val _ _
    simp only [hval, List.getElem_map, List.getElem_range]
    have hlen : (qm31ListToQ4 arr.val).length = 1024 := by
      simp [qm31ListToQ4, arr.property]
    have hget : (qm31ListToQ4 arr.val).getD i Semantic.zero = qm31ToQ4 arr.val[i]! := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp [qm31ListToQ4, getElem!_pos arr.val i hi2]
    rw [hget, q4ToQM31_qm31ToQ4_of_canon (hcanon i hi1024), getElem!_pos arr.val i hi2]

theorem q4ListToArray10_of_eq {alpha : Array aspis_core.field.QM31 10#usize} {ms : List Q4}
    (hlen : ms.length = 10)
    (hcanon : ∀ i, i < 10 → PVQM31.CanonQM31 alpha.val[i]!)
    (heq : ∀ i : Fin 10, qm31EqQ4 alpha.val[i.val]! (ms[i.val]!)) :
    q4ListToArray10 ms = alpha := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [q4ListToArray10, Array.from_val, alpha.property]
  · intro i hi1 hi2
    have hi10 : i < 10 := by simpa [alpha.property] using hi2
    have hval : (q4ListToArray10 ms).val =
        (List.range 10).map fun j => q4ToQM31 (ms.getD j Semantic.zero) :=
      Array.from_val _ _
    simp only [hval, List.getElem_map, List.getElem_range]
    have hget : ms.getD i Semantic.zero = ms[i]! := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), getElem!_pos ms i (by omega)]
      rfl
    rw [hget, q4ToQM31_of_qm31EqQ4 (hcanon i hi10) (heq ⟨i, hi10⟩), getElem!_pos alpha.val i hi2]

theorem q4ToE5_qm31ToQ4 (q : aspis_core.field.QM31) : q4ToE5 (qm31ToQ4 q) = qm31ToE5 q := by
  funext k
  fin_cases k <;> simp [q4ToE5, qm31ToQ4, qm31ToE5]

theorem wideExact_from_qm31_eq_e5 {q : aspis_core.field.QM31}
    {w : aspis_core.field.wide_exact.WideExact}
    (hq : PVQM31.CanonQM31 q)
    (hw : aspis_core.field.wide_exact.WideExact.from_qm31 q = ok w) :
    wideExactEqE5 w (qm31ToE5 q) := by
  have hc : aspis_core.field.wide_exact.WideExact.from_qm31 q =
      ok { c0 := q, c1 := aspis_core.field.QM31.ZERO } :=
    Pin3Con.wide_exact_from_qm31_canon q hq
  have he : w = { c0 := q, c1 := aspis_core.field.QM31.ZERO } :=
    Result.ok_injective (hw.symm.trans hc)
  subst he
  intro k
  fin_cases k <;>
    simp [PTOP.R2L.Facts.wideExactLimb, qm31ToE5, f4, aspis_core.field.QM31.ZERO,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
      Nat.mod_eq_of_lt hq.1.1, Nat.mod_eq_of_lt hq.1.2,
      Nat.mod_eq_of_lt hq.2.1, Nat.mod_eq_of_lt hq.2.2]

theorem wideExact_from_m31_eq_e5 {m : aspis_core.field.M31}
    {w : aspis_core.field.wide_exact.WideExact}
    (hm : PVQM31.CanonM31 m)
    (hw : aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok w) :
    wideExactEqE5 w (m31ToE5 m) := by
  unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.from_cm31 aspis_core.field.CM31.from_m31 at hw
  have hP : aspis_core.field.P.val = 2147483647 := by simp [aspis_core.field.P]
  have hrem : m % aspis_core.field.P = ok m := by
    have hne : (aspis_core.field.P.val != 0) = true := by rw [hP]; decide
    simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte]
    congr 1; apply UScalar.eq_of_val_eq
    change m.val % aspis_core.field.P.val = m.val
    rw [hP]; exact Nat.mod_eq_of_lt hm
  simp only [hrem, bind_tc_eq, bind_ok] at hw
  have hcq : PVQM31.CanonQM31
      { c0 := { a := m, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO } :=
    ⟨⟨hm, by simp [PVQM31.CanonM31, aspis_core.field.M31.ZERO]⟩,
     ⟨by simp [PVQM31.CanonM31, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO],
      by simp [PVQM31.CanonM31, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]⟩⟩
  have he := wideExact_from_qm31_eq_e5 hcq hw
  intro k
  have hk := he k
  fin_cases k <;>
    simpa [m31ToE5, qm31ToE5, f4, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO] using hk

/-! ## 3. Pure Oracle-Free Model Callbacks for Stages 5–7 -/

/-- Pure oracle-free helper callback wrapping emitted `build_pool_v1_pair_forest_copy_helper_v1`. -/
def s57Helper (compiled : I1.Compilation) : Semantic.Helper :=
  fun lam chi =>
    let r :=
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace compiled.public_statement.live_snapshot.next_pair_index
        (q4ToQM31 lam) (q4ToQM31 chi)
    open Classical in
    if h : ∃ v, r = ok (.Ok v) then .ok (qm31ListToQ4 (Classical.choose h).val)
    else .error .publicError

/-- Pure oracle-free C2 fibre encoder callback wrapping emitted `write_extension` + `encode_lanes .C2`. -/
def s57EncodeC2
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (g_arr : Array aspis_core.field.QM31 1024#usize) : Semantic.EncodeC2 :=
  fun _ hs u =>
    let h1 := q4ListToArray1024 hs
    let r : Result Bytes := do
      let p0 ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        messages0 26#usize
      let a2 ← prover.write_extension p0.1 h1
      let p1 ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (p0.2 a2) 27#usize
      let a5 ← prover.write_extension p1.1 g_arr
      let v1 := p1.2 a5
      let rlanes ← host_commitment.commitment_lanes .C2
      match rlanes with
      | .Err _ => fail .panic
      | .Ok lanes =>
        let r1 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
          (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes)
        let r2 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
          (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
          (alloc.vec.Vec.len lanes)
        let p3 ← host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1) .S2
          (alloc.vec.Vec.deref lanes) r1.2 r2.2
        match p3.1 with
        | .Err _ => fail .panic
        | .Ok () => ok (fibreModelBytes (alloc.vec.Vec.deref p3.2.1) (alloc.vec.Vec.deref lanes) u)
    open Classical in
    if h : ∃ bs, r = ok bs then Classical.choose h else []

/-- Pure oracle-free mask-sum helper on `hs : List Q4`. -/
def s57MaskSumOfHs
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize) (hs : List Q4) : Q4 :=
  let h1 := q4ListToArray1024 hs
  let r : Result aspis_core.field.QM31 := do
    let c1 ← core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments) (noised_c1, mask_only)
    let columns ← host_semantic.semantic_columns c1 h1 g_arr d_arr
    let dc ← transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr
    let mask_sum ← host_semantic.rows_mask_sum columns
    let q ← host_semantic.side_fold dc 0#usize
    let q1 ← aspis_core.field.QM31.mul_m31 q 512#u32
    let mask_sum1 ← aspis_core.field.QM31.add mask_sum q1
    let q2 ← host_semantic.side_fold dc 1#usize
    let q3 ← aspis_core.field.QM31.mul_m31 q2 512#u32
    aspis_core.field.QM31.add mask_sum1 q3
  open Classical in
  if h : ∃ q, r = ok q then qm31ToQ4 (Classical.choose h) else Semantic.zero

/-- Pure oracle-free mask-sum callback wrapping emitted `semantic_columns` + `rows_mask_sum` + `side_fold`. -/
def s57MaskSum
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize) : Semantic.MaskSum :=
  fun _ hs => s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs

/-- Pure oracle-free 29-column `E5` model table from `(noised_c1, mask_only, hs, g_arr, d_arr)`. -/
def s57ColumnsModel
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (hs : List Q4) : Fin 29 → Fin 1024 → E5 := fun l j =>
  if hl16 : l.val < 16 then
    m31ToE5 ((noised_c1.c1[l.val]!).val[j.val]!)
  else if hl26 : l.val < 26 then
    m31ToE5 ((mask_only[l.val - 16]!).val[j.val]!)
  else if l.val = 26 then
    q4ToE5 (hs.getD j.val Semantic.zero)
  else if l.val = 27 then
    qm31ToE5 (g_arr.val[j.val]!)
  else
    qm31ToE5 (d_arr.val[j.val]!)

/-- Pure oracle-free `Arith4` bundle wrapping the emitted Stage 7 sumcheck and circle arithmetic. -/
def s57Arith4
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize) :
    Arith4 (Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize ×
      Array aspis_core.field.QM31 1024#usize ×
      aspis_core.state_only_prefix.r0.Challenges × aspis_core.field.QM31) where
  columns := fun m =>
    let h1 := q4ListToArray1024 m.semantic.helper
    let c : aspis_core.state_only_prefix.r0.Challenges :=
      { lambda := q4ToQM31 m.semantic.lambda
        chi := q4ToQM31 m.semantic.chi
        theta := q4ToQM31 (m.semantic.later.getD 0 Semantic.zero)
        zc := Array.from
          ((List.range 10).map fun i => q4ToQM31 (m.semantic.later.getD (i + 1) Semantic.zero))
          (by simp)
        mu := q4ToQM31 (m.semantic.later.getD 11 Semantic.zero)
        eta := q4ToQM31 (m.semantic.later.getD 12 Semantic.zero) }
    let eta := q4ToQM31 (m.semantic.later.getD 12 Semantic.zero)
    let rCols : Result (Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) := do
      let c1 ← core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments) (noised_c1, mask_only)
      host_semantic.semantic_columns c1 h1 g_arr d_arr
    let rDc := transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr
    open Classical in
    let cols := if h : ∃ v, rCols = ok v then Classical.choose h
      else Array.repeat 29#usize (alloc.vec.Vec.new aspis_core.field.QM31)
    let dc := if h : ∃ v, rDc = ok v then Classical.choose h
      else Array.repeat 1024#usize aspis_core.field.QM31.ZERO
    (cols, dc, c, eta)
  initial := fun _ sem => s57MaskSumOfHs noised_c1 mask_only d_arr g_arr sem.helper
  roundValues := fun ⟨cols, dc, c, eta⟩ alpha r =>
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let cs : Nat → Pin3Fold.QM31Exact := fun i =>
      Pin3Fold.absQM31 (q4ToQM31 (alpha.getD i Semantic.zero))
    let p := Pin3Redo.hostRoundPoly sp cols c eta dc cs r
    fun j =>
      open Classical in
      let q := Classical.choose (Pin3Con.exists_canon_qm31 (p.eval (j.val : Pin3Fold.QM31Exact)))
      qm31ToQ4 q
  interpolate := fun v =>
    let arr := Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    let r := host_sumcheck.interpolate arr
    open Classical in
    if h : ∃ poly, r = ok poly then fun j => qm31ToQ4 ((Classical.choose h).val[j.val]!)
    else fun _ => Semantic.zero
  boundaryOk := fun v running =>
    let poly := Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    let r := aspis_core.state_only_sumcheck.state_only_boundary_sum poly
    open Classical in
    if h : ∃ q, r = ok q then decide (qm31ToQ4 (Classical.choose h) = running) else false
  evalPolynomial := fun v x =>
    let poly := Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    let r := aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly (q4ToQM31 x)
    open Classical in
    if h : ∃ q, r = ok q then qm31ToQ4 (Classical.choose h) else Semantic.zero
  terminalOk := fun ⟨cols, dc, c, eta⟩ _ alpha running =>
    let pt := q4ListToArray10 alpha
    let r : Result (core.result.Result aspis_core.field.QM31 r1_wire.Error) := do
      let r1 ← host_semantic.point_claims cols pt
      match r1 with
      | .Err e => ok (.Err e)
      | .Ok claims =>
        let r2 ← realComposeInst.call_mut (I3.publicOf32 payment compiled, c, eta, dc) (claims, pt)
        ok r2.1
    open Classical in
    if h : ∃ q, r = ok (.Ok q) then decide (qm31ToQ4 (Classical.choose h) = running) else false
  extraMaskOk := fun r alpha =>
    if r = 9 then
      open Classical in
      decide (Pin3Con.NoActivePole (q4ListToArray10 alpha))
    else true
  claimsRecord := fun ⟨cols, _, _, _⟩ alpha =>
    let pt := q4ListToArray10 alpha
    let r : Result (Array aspis_core.field.wide_exact.WideExact 116#usize) := do
      let r1 ← host_semantic.point_claims cols pt
      match r1 with
      | .Err _ => fail .panic
      | .Ok val39 =>
        let q4 ← Array.index_usize pt 8#usize
        let q5 ← Array.index_usize pt 9#usize
        let extras ← host_semantic.column_extras cols .S2 q4 q5
        host_semantic.before_z0_values val39 extras
    open Classical in
    if h : ∃ a1, r = ok a1 then
      fun i => wideExactToQ4 ((Classical.choose h).val[i.val]!)
    else fun _ => Semantic.zero
  endpointRecord := fun ⟨cols, _, _, _⟩ z0 =>
    let r := host_semantic.endpoint_values cols .S2 { x := q4ToQM31 z0.1, y := q4ToQM31 z0.2 }
    open Classical in
    if h : ∃ ep, r = ok ep then
      fun i => wideExactToQ4 ((Classical.choose h).val[i.val]!)
    else fun _ => Semantic.zero
  encodeRound := fun v =>
    let poly := Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    let r : Result (alloc.vec.Vec U8) := do
      let a ← host_sumcheck.wide_values poly
      r1_wire.encode_value_slice (Array.to_slice a)
    open Classical in
    if h : ∃ bs, r = ok bs ∧ bs.val.length = 896 then
      ⟨(Classical.choose h).val.map sourceByte, by
        rw [List.length_map]; exact (Classical.choose_spec h).2⟩
    else ⟨List.replicate 896 0, List.length_replicate⟩
  encodeClaims := fun v =>
    let a1 : Array aspis_core.field.wide_exact.WideExact 116#usize := Array.from
      ((List.finRange 116).map fun i =>
        open Classical in
        let r := aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i))
        if h : ∃ w, r = ok w then Classical.choose h else aspis_core.field.wide_exact.WideExact.ZERO)
      (by simp)
    let r := r1_wire.encode_value_slice (Array.to_slice a1)
    open Classical in
    if h : ∃ bs, r = ok bs ∧ bs.val.length = 3712 then
      ⟨(Classical.choose h).val.map sourceByte, by
        rw [List.length_map]; exact (Classical.choose_spec h).2⟩
    else ⟨List.replicate 3712 0, List.length_replicate⟩
  encodeEndpoint := fun v =>
    let ep : Array aspis_core.field.wide_exact.WideExact 29#usize := Array.from
      ((List.finRange 29).map fun i =>
        open Classical in
        let r := aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i))
        if h : ∃ w, r = ok w then Classical.choose h else aspis_core.field.wide_exact.WideExact.ZERO)
      (by simp)
    let r := r1_wire.encode_value_slice (Array.to_slice ep)
    open Classical in
    if h : ∃ bs, r = ok bs ∧ bs.val.length = 928 then
      ⟨(Classical.choose h).val.map sourceByte, by
        rw [List.length_map]; exact (Classical.choose_spec h).2⟩
    else ⟨List.replicate 928 0, List.length_replicate⟩

/-- Exact wire tag of `r1_wire::row_shape` (identical to `PTOP.R2L.S8.semanticWireTag`). -/
def s57WireTag (row : Nat) : Fin 256 :=
  if row = 2 then 1
  else if row = 14 then 3
  else if 15 ≤ row ∧ row ≤ 24 then 2
  else if row = 25 then 4
  else if row = 26 then 5
  else 0

/-- Exact `priorRecords` (identical to `PTOP.R2L.S8.priorRecords`). -/
def s57PriorRecords (o : Result6) : List PublishedRecord8 :=
  let row14 := o.priorResult.priorCall.privateRun.events.filterMap fun e =>
    match e with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
        if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none
  let semantic := o.priorResult.rows.map fun z => PublishedRecord8.mk z.row z.payload
  row14 ++ semantic

/-- Exact `semanticPayloadOf` (identical to `PTOP.R2L.S8.semanticPayloadOf`). -/
def s57SemanticPayloadOf (c2Root : State) (records : List PublishedRecord8) (r : Nat) :
    Fin 256 × Bytes :=
  if r = 2 then (1, bytes c2Root)
  else if 14 ≤ r ∧ r ≤ 26 then
    (s57WireTag r,
      match records.find? (fun rec => rec.row == r) with
      | some rec => rec.payload
      | none => [])
  else (0, [])

#print axioms q4ToQM31_canon
#print axioms qm31ToQ4_q4ToQM31
#print axioms q4ToQM31_qm31ToQ4_of_canon
#print axioms q4ListToArray1024_qm31ListToQ4
#print axioms wideExact_from_qm31_eq_e5
#print axioms wideExact_from_m31_eq_e5

end PTOP.R2L.S57
end
