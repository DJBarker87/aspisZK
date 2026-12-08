import R2LGluePrelude
import R2LX8EvalHelpers
import R2LFacts3Fibre
import CompilerRowPoseidonColumnsAgree25

/-!
# Stage 4 → Stage 5 Value-Level Entry Interface (`R2LS57Interface`)

Defines `Stage5EntryRelation`, the pure value relation between the emitted Rust prover's
Stage 4 outputs (`noised_c1`, `mask_only`, `d_arr`, `g_arr`, `h1_pad_arr`, `c1_salts`,
`c2_salts`, `domain`, `messages0`) and the privacy model's Stage 4 outputs (`ready`, `pad`)
for a real compiled payment (`payment`, `compiled`).

For partner job `gm-r2lb4` (`pv-r2l-b3`) to supply at the end of Stage 4.
Every field is a pure value relation: no oracle read equality, no outcome, and no success
proposition appears as a field or hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic
open PTOP.R2L PTOP.R2L.Facts PTOP.R2L.X8

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## Pure value conversions between emitted `ProverAspis` and model `PVSim` types -/

/-- Convert an emitted `M31` limb to the model's `F4 = Fin 2147483647`. -/
def m31ToF4 (m : aspis_core.field.M31) : F4 :=
  f4 m.val

/-- Convert an emitted `QM31` element to the model's `Semantic.Q = Fin 4 → F4`. -/
def qm31ToQ4 (q : aspis_core.field.QM31) : Semantic.Q := fun i =>
  match i.val with
  | 0 => f4 q.c0.a.val
  | 1 => f4 q.c0.b.val
  | 2 => f4 q.c1.a.val
  | _ => f4 q.c1.b.val

/-- Lift a list of emitted `QM31` values to model `List Semantic.Q`. -/
def qm31ListToQ4 (xs : List aspis_core.field.QM31) : List Semantic.Q :=
  xs.map qm31ToQ4

/-- Canonical initial `prover.Backend Hash` constructed at the Stage 4→5 boundary
(matching `prove_masked_with_attempt` immediately before `host_semantic.build_with_material`). -/
def stage5Backend0 (H : Hash)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (c1_salts c2_salts : host_commitment.PrivateSalts) : prover.Backend Hash :=
  { hash := H
    variant := .S2
    domain := domain
    messages := messages0
    c1 := none
    c2 := none
    c1_salts := some c1_salts
    c2_salts := some c2_salts }

/-- Deterministic C1 fibre `Result` returned by the emitted Stage 5 encoder pipeline
(`from_fn` → `first_columns` → `write_c1_columns` → `commitment_lanes .C1` → `encode_lanes`)
at leaf index `u`. -/
def emittedC1FibreResult
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (u : Nat) : Result Bytes := do
  let c1 ← core.array.from_fn 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
      oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
    (noised_c1, mask_only)
  let first ← host_semantic.first_columns c1 d_arr
  let s1 ← prover.write_c1_columns (alloc.vec.Vec.deref_mut messages0).1 first
  let rlanes ← host_commitment.commitment_lanes .C1
  match rlanes with
  | .Err _ => fail .panic
  | .Ok lanes =>
    let r ← host_commitment.encode_lanes domain
      (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)) .S2
      (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    match r.1 with
    | .Err _ => fail .panic
    | .Ok () => ok (fibreModelBytes (alloc.vec.Vec.deref r.2.1) (alloc.vec.Vec.deref lanes) u)

/-- Deterministic C1 fibre bytes returned by the emitted Stage 5 encoder pipeline at leaf index `u`
(or `[]` if an intermediate step does not return `ok`). -/
def emittedC1FibreBytes
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (u : Nat) : Bytes :=
  let r := emittedC1FibreResult noised_c1 mask_only d_arr domain messages0 u
  open Classical in
  if h : ∃ bs, r = ok bs then Classical.choose h else []

/-! ## Stage 5 Entry Relation (supplied by `gm-r2lb4`) -/

/-- Pure value-level relation at the Stage 4→5 boundary between the emitted Rust prover's
Stage 4 outputs and the model's `ready` and `pad` for a single real payment `(payment, compiled)`.

Every field is a pure value/shape fact (no read equality, no outcome, no success):
- `noised_c1_*`, `mask_only_*`: lengths 1024, canonical M31 entries, and `I3.MaskFramePoseidon25`
  (discharged by `I3.mask_frame_poseidon25` from Stage 2 `clone` + `apply_pool_v1_pair_forest_mask_material_v1`).
- `d_canon`, `g_canon`, `h1_pad_*`: canonical QM31 entries and exact correspondence between
  `h1_pad_arr` and `pad : Semantic.Padding` (with active rows zero and inactive sum zero).
- `c1_salts_*`, `c2_salts_*`: exact 2^18 private salts matching `ready.c1Salt` / `ready.c2Salt`.
- `domain_ok`, `messages0_*`: canonical S2 `EncodingDomain` and 29 zero-initialized message slots.
- `c1_payload_eq`: the 27 C1 encoded words produced by `encode_lanes` on `(noised_c1, mask_only, d_arr)`
  have fibre bytes equal to `ready.payload`. -/
structure Stage5EntryRelation
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (ready : Ready)
    (pad : Semantic.Padding) : Prop where
  /-- All 16 masked semantic C1 columns have 1024 rows. -/
  noised_c1_len : ∀ i, i < 16 → (noised_c1.c1[i]!).val.length = 1024
  /-- All 16 masked semantic C1 columns have canonical M31 entries. -/
  noised_c1_canon : ∀ i, i < 16 → ∀ r, r < 1024 → PVQM31.CanonM31 (noised_c1.c1[i]!).val[r]!
  /-- Used Poseidon cells of `noised_c1` agree with `compiled.semantic_c1` (`I3.mask_frame_poseidon25`). -/
  noised_c1_poseidon : I3.MaskFramePoseidon25 noised_c1 compiled
  /-- All 10 mask-only C1 columns have 1024 rows. -/
  mask_only_len : ∀ i, i < 10 → (mask_only[i]!).val.length = 1024
  /-- All 10 mask-only C1 columns have canonical M31 entries. -/
  mask_only_canon : ∀ i, i < 10 → ∀ r, r < 1024 → PVQM31.CanonM31 (mask_only[i]!).val[r]!
  /-- Zero-factor `d` array has canonical QM31 entries. -/
  d_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 d_arr.val[r]!
  /-- Mask `g` array has canonical QM31 entries. -/
  g_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 g_arr.val[r]!
  /-- Padding `h1_padding` array has canonical QM31 entries. -/
  h1_pad_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1_pad_arr.val[r]!
  /-- Pointwise value equality between `h1_pad_arr` and model `pad.values`. -/
  h1_pad_matches : ∀ i : Fin 1024, qm31ToQ4 h1_pad_arr.val[i.val]! = pad.values i
  /-- Padding is zero on all active rows (`pad.active i = true`). -/
  h1_pad_active_zero : ∀ i : Fin 1024, pad.active i = true →
    h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO
  /-- Padding sums to zero on inactive rows (matches Stage 3 `inactive_sum_k = 0`). -/
  h1_pad_inactive_sum_zero :
    Semantic.sum ((List.finRange 1024).filterMap (fun i =>
      if pad.active i then none else some (pad.values i))) = Semantic.zero
  /-- C1 private salts vector has length 2^18. -/
  c1_salts_len : c1_salts.val.length = 2 ^ 18
  /-- C1 private salts agree pointwise with `ready.c1Salt`. -/
  c1_salts_eq : ∀ u, u < 2 ^ 18 → c1_salts.val[u]! = sourceState (ready.c1Salt u)
  /-- C2 private salts vector has length 2^18. -/
  c2_salts_len : c2_salts.val.length = 2 ^ 18
  /-- C2 private salts agree pointwise with `ready.c2Salt`. -/
  c2_salts_eq : ∀ u, u < 2 ^ 18 → c2_salts.val[u]! = sourceState (ready.c2Salt u)
  /-- Encoding domain has canonical S2 level lengths (`2^(18 - depth)` for `depth < 9`). -/
  domain_ok : DomainLevelsOk domain
  /-- Initial backend message buffer has 29 lanes. -/
  messages0_len : messages0.val.length = 29
  /-- Initial backend message buffer is zero-initialized. -/
  messages0_zero : ∀ l, l < 29 → ∀ i, i < 1024 →
    (messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO
  /-- C1 fibre payload agreement: the C1 fibre bytes returned by the emitted Stage 5 encoder
  on `(noised_c1, mask_only, d_arr, domain, messages0)` equal `ready.payload`. -/
  c1_payload_eq : ∀ u, u < 2 ^ 18 →
    emittedC1FibreBytes noised_c1 mask_only d_arr domain messages0 u = ready.payload u

/-! ## Immediate derivations from `Stage5EntryRelation` -/

/-- `qm31ToQ4` maps `QM31.ZERO` to `Semantic.zero`. -/
theorem qm31ToQ4_zero : qm31ToQ4 aspis_core.field.QM31.ZERO = Semantic.zero := by
  funext i
  fin_cases i <;>
    simp [qm31ToQ4, aspis_core.field.QM31.ZERO, Semantic.zero, f4]

/-- Derive `PrivateSaltsMatchesModel` for C1 salts from `Stage5EntryRelation`. -/
theorem c1_salts_matches_model
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding} (a : Nat)
    (h : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad) :
    PTOP.R2L.Stages.PrivateSaltsMatchesModel c1_salts (PVSim.PreludeJoin.input a ready) := by
  intro u hu
  unfold host_commitment.PrivateSalts.get
  have hlen : u.val < c1_salts.val.length := by rw [h.c1_salts_len]; exact hu
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize))
      c1_salts u = ok c1_salts.val[u.val]! := by
    unfold alloc.vec.Vec.index
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
    unfold core.slice.index.Usize.index
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec c1_salts.slice u hlen)
    rw [hx, hval, getElem!_pos c1_salts.val u.val hlen]; rfl
  rw [hidx]
  exact congrArg ok (h.c1_salts_eq u.val hu)

/-- Derive `PrivateSaltsMatchesModel` for C2 salts from `Stage5EntryRelation`. -/
theorem c2_salts_matches_model
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding} (a : Nat)
    (hs : List Semantic.Q) (enc : Semantic.EncodeC2)
    (h : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad) :
    PTOP.R2L.Stages.PrivateSaltsMatchesModel c2_salts (Semantic.c2Input a ready hs enc) := by
  intro u hu
  unfold host_commitment.PrivateSalts.get
  have hlen : u.val < c2_salts.val.length := by rw [h.c2_salts_len]; exact hu
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize))
      c2_salts u = ok c2_salts.val[u.val]! := by
    unfold alloc.vec.Vec.index
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
    unfold core.slice.index.Usize.index
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec c2_salts.slice u hlen)
    rw [hx, hval, getElem!_pos c2_salts.val u.val hlen]; rfl
  rw [hidx]
  exact congrArg ok (h.c2_salts_eq u.val hu)

/-- Extract `fibreModelBytes words lanes u = ready.payload u` from `Stage5EntryRelation.c1_payload_eq`
on concrete successful Stage 5 encoder outputs. -/
theorem c1_fibre_bytes_of_entry
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (h : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    {c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize}
    {first : Array host_semantic.Column 27#usize}
    {s1 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {lanes : alloc.vec.Vec Usize}
    {words : alloc.vec.Vec host_commitment.Word}
    {msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    (hc1 : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
      (noised_c1, mask_only) = ok c1)
    (hfirst : host_semantic.first_columns c1 d_arr = ok first)
    (hs1 : prover.write_c1_columns (alloc.vec.Vec.deref_mut messages0).1 first = ok s1)
    (hlanes : host_commitment.commitment_lanes .C1 = ok (.Ok lanes))
    (henc : host_commitment.encode_lanes domain
      (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)) .S2
      (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) =
      ok (.Ok (), words, msgOut)) :
    ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u = ready.payload u := by
  intro u hu
  have heq := h.c1_payload_eq u hu
  have hres : emittedC1FibreResult noised_c1 mask_only d_arr domain messages0 u =
      ok (fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u) := by
    unfold emittedC1FibreResult
    simp only [hc1, hfirst, hs1, hlanes, henc, bind_ok]
  have hex : ∃ bs, emittedC1FibreResult noised_c1 mask_only d_arr domain messages0 u = ok bs :=
    ⟨_, hres⟩
  have hval : emittedC1FibreBytes noised_c1 mask_only d_arr domain messages0 u =
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u := by
    unfold emittedC1FibreBytes
    dsimp only
    simp only [hex, ↓reduceDIte]
    have hch := hres.symm.trans (Classical.choose_spec hex)
    exact (ok.injEq.mp hch).symm
  rw [← hval]
  exact heq

#print axioms qm31ToQ4_zero
#print axioms c1_salts_matches_model
#print axioms c2_salts_matches_model
#print axioms c1_fibre_bytes_of_entry

end PTOP.R2L.S57
end
