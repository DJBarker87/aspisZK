import R2LRepairJoinStage5
import R2LRepairJoinG
import R2LRepairCallbacksA1
import R2LRepairCallbacksB3
import R2LRepairHelperMatch

/-!
# Model/emitted Stage 6 callback transport for the row model (`R2LRepairJoinModel`)

`semanticCode_row_eq`: for the row model's own `helper`/`encodeC2`/`maskSum`, the model's
`semanticCode` run equals the run of the emitted-side surrogate callbacks `s57HelperExact`,
`s57EncodeC2`, `s57MaskSum` used by `stages5to7_to_stage8_values_clean`, from facts that are
outputs of `stage5_entry_for_row` (and `domain_new_values_ok`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P V1Close

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

theorem hst_of_return32 (payment : I3.Payment32) (compiled : I1.Compilation)
    (h : I3.CompileReturn32 payment compiled) : I2.CompilationStorage compiled := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, h⟩ := h
    exact I2.transfer_storage p w ctx s compiled h
  | Withdrawal p =>
    obtain ⟨w, ctx, s, h⟩ := h
    exact I2.withdrawal_storage p w ctx s compiled h

set_option maxHeartbeats 100000 in
theorem rowOf_helper_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).helper =
      helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
        (I3.preOf39 (I3.canonicalEmbedding42 base) c.compiled)
        (I3.indexOf47 c.compiled) (I3.modelVariantOf48 c.payment) := by
  dsimp only [rowOf, rowQuickInputAllSlots]
  rfl

theorem helper_row_eq (L : JoinRows) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled) :
    (rowOf c g4).helper = s57HelperExact c.payment c.compiled := by
  rw [rowOf_helper_eq]
  exact (s57HelperExact_eq_helperAllSlots23 L.platform L.guard2.toTryReserveContents L.reserve72 L.sortTotal
    L.sortAdopted L.dedupTotal L.dedupAdopted c.payment c.compiled returned
    (hst_of_return32 c.payment c.compiled returned) (PR c).g (protocolLayout (PR c)) rfl).symm

set_option maxHeartbeats 100000 in
theorem rowOf_encodeC2_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).encodeC2 =
      encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant Native.domain := by
  dsimp only [rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

set_option maxHeartbeats 100000 in
theorem rowOf_maskSum_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).maskSum =
      maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant := by
  dsimp only [rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

/-- Facts about the Stage 4 values at the row model, as produced by `stage5_entry_for_row`
(plus `domain_new_values_ok`); all quantities are the SAME arrays/domain/ready. -/
structure RowAligned (c : CompiledPayment) (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane) : Prop where
  nc_len : ∀ l, l < 16 → (noised_c1.c1[l]!).val.length = 1024
  nc_can : ∀ l, l < 16 → ∀ r, r < 1024 → PVQM31.CanonM31 (noised_c1.c1[l]!).val[r]!
  mo_len : ∀ i, i < 10 → (mask_only[i]!).val.length = 1024
  mo_can : ∀ i, i < 10 → ∀ r, r < 1024 → PVQM31.CanonM31 (mask_only[i]!).val[r]!
  d_can : ∀ r, r < 1024 → PVQM31.CanonQM31 d_arr.val[r]!
  g_can : ∀ r, r < 1024 → PVQM31.CanonQM31 g_arr.val[r]!
  domain_vals : DomainValuesOk domain
  domain_lv : DomainLevelsOk domain
  msg_len : messages0.val.length = 29
  g_model : ∀ lambda chi (i : Fin 1024),
    MRep (qm31ToQ4 g_arr.val[i.val]!) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) lambda chi 27
        (TracePhysP.physEquiv i)
  d_model : ∀ lambda chi (i : Fin 1024),
    MRep (qm31ToQ4 d_arr.val[i.val]!) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) lambda chi 28
        (TracePhysP.physEquiv i)
  nc_model : ∀ lambda chi (l : Fin 16) (i : Fin 1024),
    (((noised_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) lambda chi
        ⟨l.val, by omega⟩ (TracePhysP.physEquiv i)
  mo_model : ∀ lambda chi (cc : Fin 10) (i : Fin 1024),
    (((mask_only[cc.val]!).val[i.val]!.val : Nat) : MF) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) lambda chi
        ⟨16 + cc.val, by omega⟩ (TracePhysP.physEquiv i)

theorem encodeC2_row_eq (L : JoinRows) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (hs : List Q4) (u : Nat) (hu : u < 2 ^ 18) :
    s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      (rowOf c g4).encodeC2 (restrictReady21 ready) hs u := by
  rw [rowOf_encodeC2_eq]
  exact s57EncodeC2_eq_encodeC223 L.guard2 L.contents_exact L.hAlloc57 (PR c).g rfl
    (protocolLayout (PR c)) rfl (WR c).pre (WR c).index (WR c).variant ready domain
    A.domain_vals A.domain_lv A.domain_vals.xy_len messages0 A.msg_len g_arr A.g_can
    (fun r => A.g_model 0 0 r) hs u hu

theorem canon_getElem_irrel (l : List aspis_core.field.M31) (r : Nat) (hr : r < l.length)
    (I J : Inhabited aspis_core.field.M31)
    (h : PVQM31.CanonM31 (@getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun xs i => i < xs.length) List.instGetElem?NatLtLength I l r)) :
    PVQM31.CanonM31 (@getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun xs i => i < xs.length) List.instGetElem?NatLtLength J l r) := by
  simpa [getElem!_def, List.getElem?_eq_getElem hr] using h

theorem maskSum_row_eq (L : JoinRows) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (hs : List Q4) :
    s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs =
      (rowOf c g4).maskSum (restrictReady21 ready) hs := by
  rw [rowOf_maskSum_eq]
  have hlt_nc : ∀ (l : Fin 16) (r : Fin 1024), r.val < ((noised_c1.c1[l.val]!).val).length :=
    fun l r => by rw [A.nc_len l.val l.isLt]; exact r.isLt
  have hlt_mo : ∀ (cc : Fin 10) (r : Fin 1024), r.val < ((mask_only[cc.val]!).val).length :=
    fun cc r => by rw [A.mo_len cc.val cc.isLt]; exact r.isLt
  exact s57MaskSum_eq_maskSum23 L.platform Compile.unissuedPublic (protocolLayout (PR c))
    (WR c).pre (WR c).index (WR c).variant ready noised_c1 mask_only d_arr g_arr
    A.nc_len
    (fun l hl r hr => by
      have h := A.nc_can l hl r hr
      have hlt : r < ((noised_c1.c1[l]!).val).length := by rw [A.nc_len l hl]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ h)
    A.mo_len
    (fun cc hc r hr => by
      have h := A.mo_can cc hc r hr
      have hlt : r < ((mask_only[cc]!).val).length := by rw [A.mo_len cc hc]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ h)
    A.g_can A.d_can
    (fun l r => by
      have h := A.nc_model 0 0 l r
      simp only [getElem!_def, List.getElem?_eq_getElem (hlt_nc l r)] at h ⊢
      exact h)
    (fun cc r => by
      have h := A.mo_model 0 0 cc r
      simp only [getElem!_def, List.getElem?_eq_getElem (hlt_mo cc r)] at h ⊢
      exact h)
    (fun r => A.g_model 0 0 r) (fun r => A.d_model 0 0 r) hs

/-- **Semantic-phase run transport.** -/
theorem semanticCode_row_eq (L : JoinRows) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (H : Hash) (x : Public) (a : Nat) (c0 : Coins) (store0 : Store) (semStart : State)
    (prior : List EEvent) (pad : Semantic.Pad) :
    eval H (semanticCode x a c0 store0 ready semStart prior (rowOf c g4).helper pad
      (backbone21 (rowOf c g4)).encodeC2 (backbone21 (rowOf c g4)).maskSum) =
    eval H (semanticCode x a c0 store0 ready semStart prior (s57HelperExact c.payment c.compiled) pad
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)) :=
  semanticCode_congr H x a c0 store0 ready semStart prior _ _ pad _ _ _ _
    (helper_row_eq L c g4 returned)
    (fun hs _ u hu => (encodeC2_row_eq L c g4 ready noised_c1 mask_only d_arr g_arr domain messages0
      A hs u hu).symm)
    (fun hs _ => (maskSum_row_eq L c g4 ready noised_c1 mask_only d_arr g_arr domain messages0 A hs).symm)

end PTOP.R2L.Repair
end
