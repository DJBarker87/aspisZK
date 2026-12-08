import R2LX8Settled
import R2LFacts3Fibre
import R2LModelOpening
import R2LS57Stage7Values

/-!
# Stage 7 → Stage 8 Value-Level Interface (`R2LS8Interface`)

Exact VALUE-ONLY relation between what the emitted `ProverAspis` code holds after Stage 7
(`built : host_semantic.BuiltSemantics Hash`, `backend : prover.Backend Hash`,
`reserved : ReservedStateOnlyAttemptSecrets`, `context : StateOnlyHidingContext`)
and what the privacy model holds there (`m5 : Material5`, `semState : State`,
`ctx : Context`, `saltSeed : State`, `o : Result6`, `columnsModel : Fin 29 → Fin 1024 → E5`).

Every field of `Stage7To8Values` is an equality of VALUES only:
- no read equality,
- no outcome equality,
- no helper-success field,
- no quantification over all types, instances, witnesses, or transcripts.

Shared partner definitions (`qm31EqQ4`, `scpEqCircle4`, `wideExactEqE5`, `c1Lanes`, `c2Lanes`,
`CommitmentValuesMatch`, `Stage5To7HandoffValues`) are imported directly from
`R2LS57Stage7Values` (`PTOP.R2L.S57`) — one definition, zero copies.

Each field documents which partner theorem or emitted code line supplies it:
- `gm-r2lb4` (`pv-r2l-b3`, Stages 1–4): secrets, nonce, precommit binding, hiding context, salt seed.
- `gm-r2ls57` (`pv-r2l-s57`, Stages 5–7): `Stage5To7HandoffValues` covering backend messages/domain,
  C1/C2 commitments, semantic transcript state, `alpha`, `z[0..1]`, `roots[0..1]`, and `built.bytes`
  with exact `framed4` / `semanticWireTag` wire framing.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Asm PTOP.R2L.Facts PTOP.R2L.X8 PTOP.R2L.S57

export PTOP.R2L.S57
  (qm31EqQ4 scpEqCircle4 wideExactEqE5 c1Lanes c2Lanes
   CommitmentValuesMatch Stage5To7HandoffValues)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-! ## 1. Pure Model Semantic-Bytes Reconstruction (`built.bytes` ↔ `Result6` / `Publication`) -/

/-- Exact wire tag of `r1_wire::row_shape` (`crates/aspis-r1-cost-probe/src/r1_wire.rs:39-46`)
for all 27 semantic rows `0..26`:
- `0` for empty rows `0, 1, 3..13`
- `1` for row `2` (`c2Root`)
- `3` for row `14` (`maskSum`)
- `2` for rows `15..24` (sumcheck round polynomials)
- `4` for row `25` (sumcheck claims + extras)
- `5` for row `26` (circle endpoint)
Agrees with `PTOP.R2L.Facts.semanticRowTag` on rows `0..14`. -/
def semanticWireTag (row : Nat) : Fin 256 :=
  if row = 2 then 1
  else if row = 14 then 3
  else if 15 ≤ row ∧ row ≤ 24 then 2
  else if row = 25 then 4
  else if row = 26 then 5
  else 0

theorem semanticWireTag_eq_semanticRowTag (row : Nat) (h : row ≤ 14) :
    semanticWireTag row = semanticRowTag row := by
  unfold semanticWireTag semanticRowTag
  by_cases h2 : row = 2
  · simp [h2]
  · by_cases h14 : row = 14
    · simp [h2, h14]
    · have h15 : ¬(15 ≤ row ∧ row ≤ 24) := by omega
      have h25 : row ≠ 25 := by omega
      have h26 : row ≠ 26 := by omega
      simp [h2, h14, h15, h25, h26]

/-- Logical wire framing of one semantic record (`r1_wire::record` / model `framed4`):
1-byte tag `semanticWireTag row`, 4-byte little-endian payload length, then payload bytes. -/
def wireFrame (row : Nat) (payload : Bytes) : Bytes :=
  framed4 (semanticWireTag row) payload

/-- First record payload with the given row index in a `PublishedRecord8` list. -/
def recordPayload (records : List PublishedRecord8) (row : Nat) : Bytes :=
  match records.find? (fun rec => rec.row == row) with
  | some rec => rec.payload
  | none => []

/-- The semantic records (row 14 from `privateRun.events` plus rows 15–26 from `priorResult.rows`)
exactly as assembled by `PVSim.Causal.assemble8`. -/
def priorRecords (o : Result6) : List PublishedRecord8 :=
  let row14 := o.priorResult.priorCall.privateRun.events.filterMap fun e =>
    match e with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
        if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none
  let semantic := o.priorResult.rows.map fun z => PublishedRecord8.mk z.row z.payload
  row14 ++ semantic

/-- Model `(tag, payload)` function for rows `0..26` matching `r1_wire::record` and `framed4`. -/
def semanticPayloadOf (c2Root : State) (records : List PublishedRecord8) (r : Nat) :
    Fin 256 × Bytes :=
  if r = 2 then (1, bytes c2Root)
  else if 14 ≤ r ∧ r ≤ 26 then (semanticWireTag r, recordPayload records r)
  else (0, [])

/-- Exact logical semantic bytes (`BuiltSemantics.bytes`) reconstructed purely from
`c1Root`, `c2Root`, and the `Publication.records` for rows 14..26 using `framed4` / `semanticWireTag`. -/
def rebuildSemanticBytes (c1Root c2Root : State) (records : List PublishedRecord8) : Bytes :=
  bytes c1Root ++
  ((List.range 27).flatMap fun r =>
    let p := semanticPayloadOf c2Root records r
    framed4 p.1 p.2)

/-! ## 2. The Stage 7 → Stage 8 Value Interface (`Stage7To8Values`) -/

/-- Exact VALUE-ONLY relation at the Stage 7 → Stage 8 boundary between:
- Emitted state: `built : BuiltSemantics Hash`, `backend : prover.Backend Hash`,
  `reserved : ReservedStateOnlyAttemptSecrets`, `context : StateOnlyHidingContext`;
- Model state: `m5 : Material5`, `semState : State`, `ctx : Context`, `saltSeed : State`,
  `o : Result6`, `columnsModel : Fin 29 → Fin 1024 → E5`.

No read equalities, no outcomes, no helper-success fields.
Partners `gm-r2lb4` (Stages 1–4) and `gm-r2ls57` (Stages 5–7) supply every field. -/
structure Stage7To8Values
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5)
    (semState : State)
    (ctx : Context)
    (saltSeed : State)
    (o : Result6)
    (columnsModel : Fin 29 → Fin 1024 → E5) : Prop where
  /-- [gm-r2lb4, Stages 1–2] Precommit binding equals `sourceState ctx.binding`.
  Emitted: `crates/aspis-prover/src/state_only_entropy.rs:459` (`precommit_binding`);
  partner: `R2LGlueStage12Target` / `R2LEffectsGmReserveMaterial`. -/
  precommit_binding_eq : reserved.precommit_binding = sourceState ctx.binding
  /-- [gm-r2lb4, Stages 1–2] Mask nonce equals `sourceState ctx.nonce`.
  Emitted: `crates/aspis-prover/src/state_only_entropy.rs:458` (`mask_nonce`);
  partner: `R2LGlueStage12Target.getSecrets_ok_props` & `R2LAsmEntropy.publication_provider_attempt_refines`. -/
  mask_nonce_eq : reserved.mask_nonce = sourceState ctx.nonce
  /-- [gm-r2lb4, Stages 1–2] Reserved hiding context equals `context`.
  Emitted: `crates/aspis-prover/src/state_only_entropy.rs:460` (`reserved_context: context`). -/
  reserved_context_eq : reserved.reserved_context = context
  /-- [gm-r2lb4, Stages 1–2] Hiding context equals `timedSourceContext` of `(ctx.digest, ctx.nonce)`.
  Emitted: `crates/aspis-prover/src/state_only_candidate_prefix.rs:475` (`StateOnlyHidingContext::pinned`);
  partner: `R2LEffectsGmTimedAttempt` / `R2LGlueStage12Target`. -/
  context_eq : context = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
  /-- [gm-r2lb4, Stages 1–2] Leaf salt seed equals `wrap32 (sourceState saltSeed)`.
  Emitted: `crates/aspis-prover/src/state_only_entropy.rs:461` (`leaf_salt_seed`);
  partner: `R2LGlueStage12Target.getSecrets_ok_props` & `R2LAsmEntropy.publication_provider_attempt_refines`. -/
  salt_seed_eq : reserved.leaf_salt_seed = wrap32 (sourceState saltSeed)
  /-- [gm-r2ls57, Stages 5–7] Imported `PTOP.R2L.S57.Stage5To7HandoffValues`:
  - `messages_len`, `messages_eq`: `R2LS57Columns.stage5_columns_all_29_eq`;
  - `domain_ok`: `R2LS57Bridge.stage5_backend0_invariants`;
  - `c1_values`, `c2_values`: `R2LS57TreeValues.{stage5_c1,stage6_c2}_tree_all_levels_cps_eq` +
    `commitment_values_match_of_all_levels`;
  - `transcript_state_eq`, `roots_eq`, `z0_eq`, `z1_eq`, `semantic_bytes_eq`:
    `R2LS57Stage6Accepted.stage6_accepted_full_eq` + `R2LS57Stage7Values.stage7_built_values_cps_eq`;
  - `alpha_len`, `alpha_eq`: `R2LS57Sumcheck.stage7_prove_sumcheck_folded_complete`. -/
  s57 : Stage5To7HandoffValues built backend m5 semState o columnsModel
    (semanticPayloadOf (rootData8 o.priorResult.priorCall.privateRun.events .C2) (priorRecords o))

/-! ## 3. Direct Projections from `Stage7To8Values.s57` and Pure Consequences -/

section Projections
variable {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
  {built : host_semantic.BuiltSemantics Hash}
  {backend : prover.Backend Hash}
  {reserved : ReservedStateOnlyAttemptSecrets}
  {context : StateOnlyHidingContext}
  {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
  {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}

def Stage7To8Values.messages_len
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.messages_len

def Stage7To8Values.messages_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.messages_eq

def Stage7To8Values.domain_ok
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.domain_ok

def Stage7To8Values.c1_values
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.c1_values

def Stage7To8Values.c2_values
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.c2_values

def Stage7To8Values.transcript_state_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.transcript_state_eq

def Stage7To8Values.alpha_len
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.alpha_len

def Stage7To8Values.alpha_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.alpha_eq

def Stage7To8Values.z0_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.z0_eq

def Stage7To8Values.z1_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.z1_eq

def Stage7To8Values.roots_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :=
  hI.s57.roots_eq

theorem Stage7To8Values.semantic_bytes_eq
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    built.bytes.val.map sourceByte =
      rebuildSemanticBytes
        (rootData8 o.priorResult.priorCall.privateRun.events .C1)
        (rootData8 o.priorResult.priorCall.privateRun.events .C2)
        (priorRecords o) :=
  hI.s57.semantic_bytes_eq

/-- `qm31EqQ4` implies every limb is canonical (`< P = 2^31 - 1`). -/
theorem qm31_canonical_of_eqQ4 {q : aspis_core.field.QM31} {m : Q4}
    (h : qm31EqQ4 q m) :
    q.c0.a.val < 2147483647 ∧ q.c0.b.val < 2147483647 ∧
    q.c1.a.val < 2147483647 ∧ q.c1.b.val < 2147483647 :=
  ⟨h.1 ▸ (m 0).isLt, h.2.1 ▸ (m 1).isLt, h.2.2.1 ▸ (m 2).isLt, h.2.2.2 ▸ (m 3).isLt⟩

/-- `Stage7To8Values` implies `r1_wire.SemanticTranscript.impl.state` returns `ok (sourceState semState)`. -/
theorem semantic_transcript_state_eq_of_interface
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    r1_wire.SemanticTranscript.impl.state oracleDigest built.transcript =
      ok (sourceState semState) := by
  unfold r1_wire.SemanticTranscript.impl.state
  rw [hI.transcript_state_eq]

end Projections

#print axioms semanticWireTag_eq_semanticRowTag
#print axioms semantic_transcript_state_eq_of_interface

end PTOP.R2L.S8
end
