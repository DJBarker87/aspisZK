import complete9.RevFinalNK9
import Stages

/-!
# V2-PIN-8 Top-Level Reverse Verifier Refinement (`TopReverseNK9`)

Assembles Stages 0, 1a (`RevSemanticNK9`), 1b (`RevPrepNK9`), 2 (`RevRelations`),
3 (`RevFinalNK9`), and 4 (`RevFinalNK9.merged_merkle_nk_rev`) into
`verifier_ok_of_wire_nk`: any consistent ordered byte-oracle trace satisfying
`TraceSound (Pin8Wire.pin8H H) t` and `WireAcceptanceNK` causes the translated
V2-PIN-8 verifier `AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices`
(using `AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32`) to return
`Result.ok (.Ok ())`.
-/

namespace V2.Complete9.RevNK
open Aeneas Aeneas.Std
open AspisV2 (SolanaDigest)
open AspisV2.aspis_core.field.decic (Decic)
open AspisV2.aspis_r1_cost_probe.f5w24_verify (CanonicalPublicSlices)
open AspisV2.aspis_statement.pool_v1.f5w24_types (PairForestTerminalStatement24)
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.NKRefine.VerifierLeaf V2.NKRefine.Pin8Wire
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- Scan-ordered model acceptance for the V2-PIN-8 split-key AIR `Payment.NKCopy.completeAirNK`. -/
def acceptedNK {Q : ℕ} (t : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF D₀ pack₀ t log success leaves
  let c := Sequential.claim D₀ v2Layout t r
  let ord := OnlineV2.ordOf t log (r.w .queries)
  parseProof t (script log) x claims stops (publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Nodes D₀ t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D₀ m c.messages r.w ∧
  readG claims 1 = queryClaimOrd D₀ m (fillScaled v2Layout c.messages leaves) r.w ord ∧
  AcceptOrd D₀ (Payment.NKCopy.completeAirNK p.toStatement D₀) m
    (fillScaled v2Layout c.messages leaves) r.w ord

/-- Wire-level acceptance for V2-PIN-8: `acceptedNK`, exact retry/query stopping counts
`StopsMinimal`, and scan-ordered Merkle node layout `NodesOrd`. -/
def WireAcceptanceNK {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (pay : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF D₀ pack₀ t log success leaves
  let ord := OnlineV2.ordOf t log (r.w .queries)
  acceptedNK t log success leaves pay env x claims stops ∧
  StopsMinimal bF t (script log) stops ∧
  ∃ a c v, NodesOrd D₀ t r ord x a c v

def StagesNK (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) : Prop :=
  wireChecks (bytes b.val) ∧
  ∃ p g msg claim rhs geo cert w root,
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
        sha pub slices b s (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok p, g) ∧
    Relations b p g msg claim rhs geo cert w root ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
        sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5
        sha b p root s = Result.ok (.Ok ())

private theorem line_sums_half_g_eq_of_canon
    (openings : Slice Std.U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (w : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (line : Slice (Array AspisV2.aspis_core.field.quintic.Quintic 2#usize))
    (half_idx : Std.Usize)
    (hopen : V2.NKRefine.Pin9VerifierScan.FoldedLeavesCanon openings)
    (hgeo : V2.NKRefine.Pin9VerifierScan.InversesCanon geo) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g
  simp only [
    eq_aspis_core_field_quintic_Quintic_ZERO,
    V2.NKRefine.Pin9VerifierScan.line_sums_half_g_loop0_eq_of_canon openings queries geo half_idx hopen hgeo,
    eq_aspis_core_field_quintic_DenseDot_new,
    eq_aspis_r1_cost_probe_f5w24_format_QUERIES,
    eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop1,
    eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop2,
    eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop3,
    eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop4,
    eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop5,
    eq_aspis_core_field_quintic_DenseDot_finish]

private theorem line_sums_and_cubic_g_eq_of_canon
    (openings : Slice Std.U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (w : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (line : Slice (Array AspisV2.aspis_core.field.quintic.Quintic 2#usize))
    (alpha : Array AspisV2.aspis_core.field.decic.Decic 2#usize)
    (merged : Array AspisV2.aspis_core.field.decic.Decic 4#usize)
    (hopen : V2.NKRefine.Pin9VerifierScan.FoldedLeavesCanon openings)
    (hgeo : V2.NKRefine.Pin9VerifierScan.InversesCanon geo) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g
  simp only [
    eq_aspis_r1_cost_probe_f5w24_one_tx_cubic_g,
    line_sums_half_g_eq_of_canon openings queries geo w line 0#usize hopen hgeo,
    line_sums_half_g_eq_of_canon openings queries geo w line 1#usize hopen hgeo,
    eq_aspis_core_field_decic_Decic_new]

theorem stages_suffice_nk (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (stages : StagesNK pub slices b s) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub slices b s =
      Result.ok (.Ok ()) := by
  rw [solana_digest_pin8_eq_sha]
  obtain ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,prep,rel,fin,trees⟩ := stages
  obtain ⟨head,scan⟩ := (wire_pass b).mpr wire
  unfold Relations sectionAt at rel
  obtain ⟨hints,opens,proj,joint,lhs,r0,d0,first,r1,d1,folded,arr,
      eh,eg,ew,eo,ej,ek,eline,e0,ed0,ea,e1,ed1,eb,em,ec,ef,ear,er⟩ := rel
  have hinv := V2.NKRefine.Pin9VerifierScan.checked_geometry_f5_inverses_canon p.queries hints geo eg
  have hopen := V2.NKRefine.Pin9VerifierScan.canonical_scan_f5_folded_canon b opens _ _
    openings_start nodes_start eo scan
  have same := (decic_test lhs lhs).mpr rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
  simp only [
    eq_aspis_r1_cost_probe_f5w24_format_parse_shape_f5,
    eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5,
    eq_aspis_core_field_decic_Decic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_GEOMETRY,
    eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5,
    eq_aspis_r1_cost_probe_f5w24_weights_powers_f,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES,
    eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g,
    eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT,
    eq_aspis_r1_cost_probe_f5w24_one_tx_finish_relation_round_g,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND1,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL,
    eq_aspis_r1_cost_probe_f5w24_format_OFF_CERTIFICATE,
    eq_aspis_r1_cost_probe_f5w24_format_CERTIFICATE_BYTES]
  simp only [head,scan,prep,geo_start,openings_start,nodes_start,
    round0_start,folded_start,round1_start,final_start,cert_start,cert_size,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,eh,eg,ew,eo,
    V2.NKRefine.Pin9VerifierScan.projected_f5_eq_of_inverses_canon w geo hinv,
    ej,ek,
    line_sums_and_cubic_g_eq_of_canon opens p.queries geo w (alloc.vec.Vec.deref proj.line) p.alpha joint hopen hinv,
    eline,same,
    Bool.false_eq_true,↓reduceIte,e0,ed0,ea,e1,ed1,eb,em,bind_lift,cert_end,ec,fin,ef,ear,er,trees]

variable {H : Bytes → Block} {pub : PairForestTerminalStatement24}
  {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
  {b : Slice U8} {s : SolanaDigest} {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}

/-- Reverse verifier completeness for V2-PIN-8 (`AspisV2Pin8`, `a99cc563`):
for every consistent ordered trace `t` satisfying `TraceSound (Pin8Wire.pin8H H) t`
and `WireAcceptanceNK`, `AspisV2Pin8...verify_unobserved_with_slices` returns
`Result.ok (.Ok ())`. -/
theorem verifier_ok_of_wire_nk {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome}
    (h : SHA H) (ht : TraceSound (pin8H H) t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates t Q) (unique : Uncontested bF t Q)
    (accept : WireAcceptanceNK log success leaves pay env (bytes b.val) claims stops) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub o b s =
      Result.ok (.Ok ()) := by
  obtain ⟨⟨parsed,_,first,second,checks⟩,minimal,a,c,v,nodes⟩ := accept
  obtain ⟨z,ok⟩ := Option.ne_none_iff_exists'.mp parsed
  have wire := parseProof_implies_wireChecks ok
  have len : b.val.length = 65372 := by simpa [Refine.bytes] using wire.1.1
  obtain ⟨p,g,ep,prep⟩ := from_proof_with_slices_nk_rev (D := D₀) (layout := v2Layout)
    (success := success) (leaves := leaves) rfl H h ht inputs valid stmt alloc.semantic
    drop chunks ord unique ok minimal s checks.semantic checks.distinct
  obtain ⟨msg,claim,rhs,geo,cert,w,root,rel⟩ := relations_rev_v2 H ok prep nodes checks.check
  have fin := final_sumcheck_checks_f5_nk_rev_v2 H h ht ord unique ok alloc.equality alloc.weights
    slices widen factor prep rel first second checks.final s
  have trees := merged_merkle_nk_rev h ht (by omega) prep rel.root_bytes nodes s
  exact stages_suffice_nk pub o b s
    ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,ep,rel.rel,fin,trees⟩

#print axioms stages_suffice_nk
#print axioms verifier_ok_of_wire_nk
end
end V2.Complete9.RevNK
