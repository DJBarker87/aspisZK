import R2LRepairJoinSem

/-! Semantic success determines the actual padded helper column, and hence lane 26. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.AspisPrivacyCertificate50P V1Close
open PTOP.Quick PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TraceModelP PTOP.TracePhysP
open PTOP.SpecAttempt PTOP.SpecAttemptPivot PTOP.LinkModel PTOP.LinkModelPivot
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Repair.helperAllSlots23

private theorem mrep_add_law (a b : Q4) : MRep (Semantic.add a b) = MRep a + MRep b := by
  have ha : MRep a = FieldInstance54.limbsToQM31 a := FieldInstanceVb.rep54 a
  have hb : MRep b = FieldInstance54.limbsToQM31 b := FieldInstanceVb.rep54 b
  have hab : MRep (Semantic.add a b) = FieldInstance54.limbsToQM31 (Semantic.add a b) :=
    FieldInstanceVb.rep54 (Semantic.add a b)
  rw [ha, hb, hab]
  have hfin : ∀ x y : Fin 2147483647,
      FieldInstance54.m31Res ⟨(x.val + y.val) % 2147483647, Nat.mod_lt _ (by decide)⟩ =
      FieldInstance54.m31Res x + FieldInstance54.m31Res y := by
    intro x y
    apply ZMod.val_injective
    simp only [FieldInstance54.m31Res, ZMod.val_add]
    rfl
  ext <;> simp only [FieldInstance54.limbsToQM31, Semantic.add, hfin] <;> rfl

theorem semantic_success_helper_lane
    (g : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hterm : TraceReadsP.TerminalShape modelPivot g)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready) (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (h : (eval H (semanticCode x a c store ready s prior
      (helperAllSlots23 modelPivot g layout MRep pre index variant)
      (Semantic.applyPadding (padding23 modelPivot g MBase layout MWords MTower MRep
        (restrictReady21 ready))) enc mask)).2.outcome = .success sem) :
    ∀ row : TraceRows, MRep (sem.helper.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
        (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi) 26 row := by
  obtain ⟨raw, hh, hp, _, _⟩ := semanticCode_success_inv x H a c store ready s prior
    (helperAllSlots23 modelPivot g layout MRep pre index variant)
    (Semantic.applyPadding (padding23 modelPivot g MBase layout MWords MTower MRep
      (restrictReady21 ready))) enc mask sem h
  exact padded_helper27_allSlots modelPivot g MBase layout MWords MTower MRep pre index variant
    hterm mrep_add_law (restrictReady21 ready) sem.lambda sem.chi raw sem.helper hh hp

private theorem toGlueCanonQM31 {q : aspis_core.field.QM31} (hq : CanonQM31 q) :
    PTOP.R2L.Glue.CanonQM31 q := ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

/-- Read back lane 26 from the actual emitted padded helper array. -/
theorem semantic_success_helper_array_lane
    (_platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (hterm : TraceReadsP.TerminalShape modelPivot g)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready) (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (h : (eval H (semanticCode x a c store ready s prior
      (helperAllSlots23 modelPivot g layout MRep pre index variant)
      (Semantic.applyPadding (padding23 modelPivot g MBase layout MWords MTower MRep
        (restrictReady21 ready))) enc mask)).2.outcome = .success sem)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r < 1024, CanonQM31 h1.val[r]!)
    (hhelper : qm31ListToQ4 h1.val = sem.helper) :
    ∀ r : Fin 1024, absQM31 h1.val[r.val]! =
      columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
        (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi) 26 (TracePhysP.physEquiv r) := by
  intro r
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen : h1.val.length = 1024 := by simpa [h1024] using h1.property
  have hget : sem.helper.getD r.val Semantic.zero = qm31ToQ4 (h1.val[r.val]!) := by
    rw [← hhelper]
    have hlt : r.val < (qm31ListToQ4 h1.val).length := by simp [qm31ListToQ4, hlen, r.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, qm31ListToQ4, List.getElem_map]
    exact congrArg qm31ToQ4 (getElem!_pos h1.val r.val (by omega)).symm
  have hlane := semantic_success_helper_lane g layout hterm pre index variant ready x H a c store s prior enc mask sem h (TracePhysP.physEquiv r)
  rw [hphys, TracePhysP.physEquiv.symm_apply_apply, hget] at hlane
  rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (hcan r.val r.isLt))]
  exact hlane

/-- The semantic columns construction agrees with all 29 columns for this row's Stage 4 arrays. -/
theorem semantic_success_columns_row
    (L : JoinRows) (c : CompiledPayment) (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain) (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (x : Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (h : (eval H (semanticCode x a coins store ready s prior
      (helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) MRep
        (WR c).pre (WR c).index (WR c).variant)
      (Semantic.applyPadding (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (restrictReady21 ready))) enc mask)).2.outcome = .success sem)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r < 1024, CanonQM31 h1.val[r]!)
    (hhelper : qm31ListToQ4 h1.val = sem.helper) :
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (cols : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1 ∧
      host_semantic.semantic_columns c1 h1 g_arr d_arr = ok cols ∧
      I3.ColumnShape cols ∧
      (∀ l < 29, ∀ q ∈ (cols.val[l]!).val, CanonQM31 q) ∧
      (∀ (l : Fin 29) (r : Fin 1024), absQM31 (cols.val[l.val]!).val[r.val]! =
        columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
          (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready)
          (MRep sem.lambda) (MRep sem.chi) l (TracePhysP.physEquiv r)) := by
  apply semantic_columns_eq_model_cols L.platform noised_c1 mask_only h1 g_arr d_arr
    A.nc_len
    (fun l hl r hr => by
      have hlt : r < (noised_c1.c1[l]!).val.length := by rw [A.nc_len l hl]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ (A.nc_can l hl r hr))
    A.mo_len
    (fun cc hc r hr => by
      have hlt : r < (mask_only[cc]!).val.length := by rw [A.mo_len cc hc]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ (A.mo_can cc hc r hr))
    hcan A.g_can A.d_can
    (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi))
    (fun l r => by
      have hlt : r.val < (noised_c1.c1[l.val]!).val.length := by rw [A.nc_len l.val l.isLt]; exact r.isLt
      have h := A.nc_model (MRep sem.lambda) (MRep sem.chi) l r
      simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
      exact h)
    (fun cc r => by
      have hlt : r.val < (mask_only[cc.val]!).val.length := by rw [A.mo_len cc.val cc.isLt]; exact r.isLt
      have h := A.mo_model (MRep sem.lambda) (MRep sem.chi) cc r
      simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
      exact h)
  · have hh := semantic_success_helper_array_lane L.platform (PR c).g (protocolLayout (PR c)) rfl
      (PR c).terminalShape (WR c).pre (WR c).index (WR c).variant
      ready x H a coins store s prior enc mask sem h h1 hcan hhelper
    intro r
    exact hh r
  · intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (A.g_can r.val r.isLt))]
    exact A.g_model _ _ r
  · intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (A.d_can r.val r.isLt))]
    exact A.d_model _ _ r

/-- The actual `.S2` coefficient readback supplies the suffix's 56 extra coefficients. -/
theorem s2_coefficients_row_readback
    (platform : I1.PlatformWord64)
    (d_arr dc : Array aspis_core.field.QM31 1024#usize)
    (C : Columns MF 10)
    (hdc : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc)
    (hd : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r)) :
    ∀ k : Fin 56, absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (C 28) k := by
  obtain ⟨dc', hdc', hval⟩ := variant_coefficients_s2_qm31 platform d_arr
  have heq : dc' = dc := Result.ok_injective (hdc'.symm.trans hdc)
  subst dc'
  intro k
  rw [hval k.val (by omega), hd (ProtocolRecords.s2Row ⟨k.val, by omega⟩)]
  rfl

#print axioms s2_coefficients_row_readback
#print axioms semantic_success_columns_row
#print axioms semantic_success_helper_array_lane
#print axioms semantic_success_helper_lane
end PTOP.R2L.Repair
end
