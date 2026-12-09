import PlatformWord
import CpAlignC1Encode

/-!
# CpAlign Stages 9–11 & 13: LogUp Pole Test (Check 3), `h1`, C2 Leaves, `r1`, & Rows 2–13 (`CpAlignHelperC2`)

Proves the complete model-to-model alignment for **Check 3** (`¬ RefusedPoleTest`), **Stage 9**
(helper column `h1`), **Stage 10** (128-byte C2 leaf encoding), **Stage 11** (C2 Merkle root `r1`),
and **Stage 13** (semantic rows `2..13` and challenges `later[0..11]`):

1. **Copy Accumulator Equivalence (`accumulated_eq_copyRowsAt`)**:
   `TraceReadDecomposeP.accumulated` on `(pre, copySelectors (rowSel b), lam, nextPairIndex, variant)`
   has the EXACT same `producerValues`, `producerWeights`, `consumerValues`, and `consumerWeights`
   as `R0P.copyRowValues` and `R0P.copyRowWeights`.
2. **Check 3 (`helperClearAllSlots23_iff_offPole`, `not_refusedPoleTest_of_helperAllSlots23`)**:
   PVSim's `helperClearAllSlots23` holds iff G32's `HonestCopyHelper.OffPole` holds — so whenever
   PVSim's `helperAllSlots23` returns `.ok raw`, `¬ RefusedPoleTest T lam chi` holds unconditionally!
3. **Stage 9 (`h1OfPrefix_eq_applyPadding`)**:
   Via `HelperColumnW8.col26_generic` and `samplePad_eq_padding23`, G32's `h1OfPrefix reg sorted padQ P`
   equals PVSim's padded helper column `hs` (and `columnsAt23 ... 26`) on all 1,024 physical rows!
4. **Stage 10 (`encodeC223_eq_encodeC2`)**:
   Exact 128-byte equality between PVSim's `encodeC223` and G32's
   `MixedLeafEncoding.encodeC2 (HonestWordPacking.c2 (c2RuleOfR rand.gCol reg sorted padQ P2) u)`
   for every `u < 2^18`.
5. **Stage 11 (`root1_eq_of_slicerOfPVSim`)**:
   Chains Stage 10 + Stage 4 into `CpAlignMerkleTrees.root1_pvsim_eq_g32`, proving `r1_PV = r1_G32`.
NOT proved in this module: Stage 13 (rows `2..13` and `later[0..11]`): the assembly of
`root1_eq_of_slicerOfPVSim` with the `CpAlignTranscript` step lemmas is still open.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 hiding childIndex
open AspisRR.Repaired
open AspisR1.MixedLeafEncoding
open AspisR1.ExactLeafFieldCodec hiding QM31Exact
open AspisV5ComponentCConcreteFoldLinearity AspisWide.InitialEncoder
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.G37 AspisRefine.TraceLink AspisRefine.IdentifyW6
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.HonestCausalProgsW17
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.TraceReadDecomposeP PTOP.TraceValidityP
open PTOP.ComposeArithmetic23P PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal pvG Native.domain
  R0P.copyLinks R0P.copyPatterns R0P.copyActiveRowMasks
  NonVacuityW12.honestTrace honestReg exactInitialEncoder

/-! ## 1. `TraceReadDecomposeP.accumulated` = `R0P.copyRowsAt` -/

private theorem fold_project_add {α β K : Type} [AddCommMonoid K]
    (xs : List α) (step : β → α → β) (proj : β → K) (f : α → K)
    (hs : ∀ a x, proj (step a x) = proj a + f x) (a : β) :
    proj (xs.foldl step a) = proj a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, hs, List.map_cons, List.sum_cons, add_assoc]

private theorem copySelectorRow_rowSel {K : Type} [Field K] (b r : Fin 1024) :
    R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K := K) b)) r =
      if r = b then 1 else 0 := by
  simp only [R0P.copySelectorRow, R0P.copySelectors, R0P.g2_high_row, R0P.g2_low_row, R0P.rowSel]
  by_cases hr : r = b
  · subst hr; simp
  · have hpair : ¬ (r.val / 16 = b.val / 16 ∧ r.val % 16 = b.val % 16) := by
      intro h; apply hr; apply Fin.ext; omega
    by_cases hh : r.val / 16 = b.val / 16
    · have hl : r.val % 16 ≠ b.val % 16 := fun h => hpair ⟨hh, h⟩
      simp [hr, hh, hl]
    · simp [hr, hh]

private theorem endpoint_value_at_row {K : Type} [Field K]
    (A : R0P.Trace K) (lam : K) (tag : Nat) (ep : R0P.CopyEndpoint) (b : Fin 1024) :
    (if ep.row = b then (1 : K) else 0) *
      ((tag : K) + R0P.copyPatternValuesLiteral (R0P.rowOpenings A b).z lam ep.pattern) =
    if ep.row = b then R0P.copyTupleValue lam (R0P.copyEndpointTuple A tag ep) else 0 := by
  by_cases h : ep.row = b
  · subst h
    rw [if_pos rfl, if_pos rfl, one_mul, R0P.copy_pattern_values_eq]
    rfl
  · rw [if_neg h, if_neg h, zero_mul]

/-- Exact equality between PVSim's `TraceReadDecomposeP.accumulated` and `R0P.copyRowsAt`
(all 4 slot arrays: producer/consumer values and weights) over ANY field `K`. -/
theorem accumulated_eq_copyRowsAt {K : Type} [Field K]
    (pub : R0P.Public K) (A : R0P.Trace K) (lam : K) (b : Fin 1024) :
    let acc := PTOP.TraceReadDecomposeP.accumulated (fun l => A ⟨l.val, by omega⟩ b)
      (R0P.copySelectors (R0P.rowSel b)) lam pub.nextPairIndex pub.variant
    (∀ k : Fin 2, acc.producerValues k = R0P.copyRowValues A lam b R0P.CopyLink.producer k) ∧
    (∀ k : Fin 2, acc.producerWeights k = R0P.copyRowWeights pub b R0P.CopyLink.producer k) ∧
    (∀ k : Fin 2, acc.consumerValues k = R0P.copyRowValues A lam b R0P.CopyLink.consumer k) ∧
    (∀ k : Fin 2, acc.consumerWeights k = R0P.copyRowWeights pub b R0P.CopyLink.consumer k) := by
  dsimp only
  unfold PTOP.TraceReadDecomposeP.accumulated
  have hopen : (fun l : Fin 16 => A ⟨l.val, by omega⟩ b) = (R0P.rowOpenings A b).z := by
    funext l; rfl
  rw [hopen]
  set step : R0P.CopyRowExtension K → R0P.CopyLink → R0P.CopyRowExtension K :=
    fun row link =>
      let weight := R0P.copyLinkWeight link pub.nextPairIndex pub.variant
      let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
        link.producer link.tag weight (R0P.copyPatternValuesLiteral (R0P.rowOpenings A b).z lam)
        (R0P.copySelectors (R0P.rowSel b))
      let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
        link.consumer link.tag weight (R0P.copyPatternValuesLiteral (R0P.rowOpenings A b).z lam)
        (R0P.copySelectors (R0P.rowSel b))
      ⟨producer.1, producer.2, consumer.1, consumer.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hf := fold_project_add R0P.copyLinks step (fun r => r.producerValues k)
      (fun link => if link.producer.row = b ∧ link.producer.slot = k then
        R0P.copyTupleValue lam (R0P.copyEndpointTuple A link.tag link.producer) else 0)
      (fun row link => by
        dsimp only [step, R0P.copyAccumulateEndpoint]
        by_cases hs : link.producer.slot = k
        · subst hs
          rw [Function.update_self, copySelectorRow_rowSel, endpoint_value_at_row]
          by_cases hr : link.producer.row = b <;> simp [hr]
        · rw [Function.update_of_ne (Ne.symm hs)]
          simp [hs])
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    simpa only [zero_add] using hf
  · intro k
    have hf := fold_project_add R0P.copyLinks step (fun r => r.producerWeights k)
      (fun link => if link.producer.row = b ∧ link.producer.slot = k then
        R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0)
      (fun row link => by
        dsimp only [step, R0P.copyAccumulateEndpoint]
        by_cases hs : link.producer.slot = k
        · subst hs
          rw [Function.update_self, copySelectorRow_rowSel]
          by_cases hr : link.producer.row = b <;> simp [hr]
        · rw [Function.update_of_ne (Ne.symm hs)]
          simp [hs])
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    simpa only [zero_add] using hf
  · intro k
    have hf := fold_project_add R0P.copyLinks step (fun r => r.consumerValues k)
      (fun link => if link.consumer.row = b ∧ link.consumer.slot = k then
        R0P.copyTupleValue lam (R0P.copyEndpointTuple A link.tag link.consumer) else 0)
      (fun row link => by
        dsimp only [step, R0P.copyAccumulateEndpoint]
        by_cases hs : link.consumer.slot = k
        · subst hs
          rw [Function.update_self, copySelectorRow_rowSel, endpoint_value_at_row]
          by_cases hr : link.consumer.row = b <;> simp [hr]
        · rw [Function.update_of_ne (Ne.symm hs)]
          simp [hs])
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    simpa only [zero_add] using hf
  · intro k
    have hf := fold_project_add R0P.copyLinks step (fun r => r.consumerWeights k)
      (fun link => if link.consumer.row = b ∧ link.consumer.slot = k then
        R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0)
      (fun row link => by
        dsimp only [step, R0P.copyAccumulateEndpoint]
        by_cases hs : link.consumer.slot = k
        · subst hs
          rw [Function.update_self, copySelectorRow_rowSel]
          by_cases hr : link.consumer.row = b <;> simp [hr]
        · rw [Function.update_of_ne (Ne.symm hs)]
          simp [hs])
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    simpa only [zero_add] using hf

/-! ## 2. Check 3 (`helperClearAllSlots23` ↔ `HonestCopyHelper.OffPole`) & `helperR` = `rowHelper` -/

private theorem pre_eq_mapTrace_embed
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (l : Fin 16) (b : Fin 1024) :
    (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b) =
      AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed
        (NonVacuityW12.honestTrace x w hwh.1) ⟨l.val, by omega⟩ b := by
  rw [WR_pre, hpre_of_preOf39 c.compiled l b]
  have htr := htrace l b
  have hcast : (⟨l.val, by omega⟩ : Fin 29) = l.castAdd 13 := Fin.ext rfl
  unfold AspisRefine.WideW1X.mapTrace
  rw [hcast, ← htr]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [FieldInstanceVb.embed, absM31PA]

private theorem rowOf_physEquiv (b : Fin 1024) :
    R0P.rowOf (PTOP.TracePhysP.physEquiv b) = b :=
  PTOP.TracePhysP.physEquiv.symm_apply_apply b

private theorem physEquiv_rowOf (r : Fin 10 → Bool) :
    PTOP.TracePhysP.physEquiv (R0P.rowOf r) = r :=
  PTOP.TracePhysP.physEquiv.apply_symm_apply r

private theorem map_copyRowValues_list {K L : Type} [Field K] [Field L] (f : K →+* L)
    (xs : List R0P.CopyLink) (A : R0P.Trace K) (lam : K) (b : Fin 1024)
    (ep : R0P.CopyLink → R0P.CopyEndpoint) (s : Fin 2) :
    f (xs.map (fun link => if (ep link).row = b ∧ (ep link).slot = s then
      R0P.copyTupleValue lam (R0P.copyEndpointTuple A link.tag (ep link)) else 0)).sum =
    (xs.map (fun link => if (ep link).row = b ∧ (ep link).slot = s then
      R0P.copyTupleValue (f lam)
        (R0P.copyEndpointTuple (AspisRefine.WideW1X.mapTrace f A) link.tag (ep link))
      else 0)).sum := by
  induction xs with
  | nil => exact map_zero f
  | cons link xs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    refine congrArg (· + _) ?_
    split_ifs
    · have h1 := AspisRefine.WideW1X.map_copyTupleValue f lam
        (R0P.copyEndpointTuple A link.tag (ep link))
      have h2 := AspisRefine.WideW1X.endpoint_map f A link.tag (ep link)
      rw [← h2] at h1
      exact h1
    · exact map_zero f

private theorem map_copyRowValues {K L : Type} [Field K] [Field L] (f : K →+* L)
    (A : R0P.Trace K) (lam : K) (b : Fin 1024)
    (ep : R0P.CopyLink → R0P.CopyEndpoint) (s : Fin 2) :
    f (R0P.copyRowValues A lam b ep s) =
      R0P.copyRowValues (AspisRefine.WideW1X.mapTrace f A) (f lam) b ep s :=
  map_copyRowValues_list f R0P.copyLinks A lam b ep s

/-- **Check 3 Equivalence (`helperClearAllSlots23` ↔ `OffPole`)**:
On a compiled honest payment whose base trace matches `honestTrace`, PVSim's `helperClearAllSlots23`
at `(qm31Equiv.symm lam, qm31Equiv.symm chi)` is equivalent to G32's `HonestCopyHelper.OffPole`
at `(lam, chi)`. -/
theorem helperClearAllSlots23_iff_offPole
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (lam chi : QM31Exact) :
    helperClearAllSlots23 (WR c).pre (WR c).index (WR c).variant
      (qm31Equiv.symm lam) (qm31Equiv.symm chi) ↔
    AspisRefine.HonestCopyHelper.OffPole lam chi
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ
        (NonVacuityW12.honestTrace x w hwh.1)) := by
  set T := NonVacuityW12.honestTrace x w hwh.1
  set pubMF : R0P.Public MF := SpendDataMap.mapPublic FieldInstanceVb.embed x
  have hpub_idx : pubMF.nextPairIndex = x.nextPairIndex := rfl
  have hpub_var : pubMF.variant = x.variant := rfl
  have hmapT : AspisRefine.WideW1X.mapTrace qm31Equiv.symm.toRingHom
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) =
      AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T := by
    funext col row
    change qm31Equiv.symm (AspisRefine.WideW1X.embedQ (T col row)) = FieldInstanceVb.embed (T col row)
    exact qm31Equiv_symm_embedQ _
  have hvals : ∀ (b : Fin 1024) (k : Fin 2),
      let acc := PTOP.TraceReadDecomposeP.accumulated
        (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
        (R0P.copySelectors (R0P.rowSel b)) (qm31Equiv.symm lam) (WR c).index (WR c).variant
      acc.producerValues k =
        qm31Equiv.symm (R0P.copyRowValues
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) lam b R0P.CopyLink.producer k) ∧
      acc.consumerValues k =
        qm31Equiv.symm (R0P.copyRowValues
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) lam b R0P.CopyLink.consumer k) := by
    intro b k
    dsimp only
    have hpre_fun : (fun l : Fin 16 => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b)) =
        (fun l : Fin 16 => AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T ⟨l.val, by omega⟩ b) := by
      funext l; exact pre_eq_mapTrace_embed c x w hwh htrace l b
    have hacc := accumulated_eq_copyRowsAt pubMF (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T)
      (qm31Equiv.symm lam) b
    dsimp only at hacc
    have hp1 : (PTOP.TraceReadDecomposeP.accumulated
        (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
        (R0P.copySelectors (R0P.rowSel b)) (qm31Equiv.symm lam) (WR c).index (WR c).variant).producerValues k =
        R0P.copyRowValues (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T) (qm31Equiv.symm lam) b R0P.CopyLink.producer k := by
      rw [hpre_fun, hidx, hvar]; exact hacc.1 k
    have hc1 : (PTOP.TraceReadDecomposeP.accumulated
        (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
        (R0P.copySelectors (R0P.rowSel b)) (qm31Equiv.symm lam) (WR c).index (WR c).variant).consumerValues k =
        R0P.copyRowValues (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T) (qm31Equiv.symm lam) b R0P.CopyLink.consumer k := by
      rw [hpre_fun, hidx, hvar]; exact hacc.2.2.1 k
    rw [hp1, hc1]
    have hcrv : ∀ (ep : R0P.CopyLink → R0P.CopyEndpoint),
        R0P.copyRowValues (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T) (qm31Equiv.symm lam) b ep k =
          qm31Equiv.symm (R0P.copyRowValues (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) lam b ep k) := by
      intro ep
      have hlam_eq : qm31Equiv.symm lam = qm31Equiv.symm.toRingHom lam := rfl
      rw [← hmapT, hlam_eq]
      convert (AspisRefine.WideW1X.map_copyRowValues qm31Equiv.symm.toRingHom
        (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) lam b ep k).symm using 1
      rfl
    exact ⟨hcrv R0P.CopyLink.producer, hcrv R0P.CopyLink.consumer⟩
  constructor
  · intro hcl b hb s
    have hr := hcl (PTOP.TracePhysP.physEquiv b) (by rwa [rowOf_physEquiv])
    rw [rowOf_physEquiv] at hr
    have hv := hvals b s
    dsimp only at hv
    constructor
    · intro heq
      apply hr.1 s
      rw [hv.1, heq]
    · intro heq
      apply hr.2 s
      rw [hv.2, heq]
  · intro hoff r hr
    set b := R0P.rowOf r
    have hrb : r = PTOP.TracePhysP.physEquiv b := (physEquiv_rowOf r).symm
    rw [hrb]
    have hv := fun k => hvals b k
    constructor
    · intro k heq
      apply (hoff b hr k).1
      apply qm31Equiv.symm.injective
      rw [← (hv k).1]
      exact heq
    · intro k heq
      apply (hoff b hr k).2
      apply qm31Equiv.symm.injective
      rw [← (hv k).2]
      exact heq

/-- **Check 3 Discharge**: Whenever PVSim's `helperAllSlots23` succeeds at `(lamQ, chiQ)`,
G32's `RefusedPoleTest T lam chi` is FALSE! -/
theorem not_refusedPoleTest_of_helperAllSlots23
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (lam chi : QM31Exact) (lamQ chiQ : Q4)
    (hlam : q4OfQM31Exact lam = lamQ) (hchi : q4OfQM31Exact chi = chiQ)
    (raw : List Q4)
    (hok : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw) :
    ¬ RefusedPoleTest (NonVacuityW12.honestTrace x w hwh.1) lam chi := by
  unfold helperAllSlots23 at hok
  split_ifs at hok with hcl
  · unfold RefusedPoleTest
    rw [not_not]
    have hlam' : qm31Equiv.symm lam = SRep lamQ := qm31Equiv_mrep_of_q4_eq hlam
    have hchi' : qm31Equiv.symm chi = SRep chiQ := qm31Equiv_mrep_of_q4_eq hchi
    rw [← hlam', ← hchi'] at hcl
    exact (helperClearAllSlots23_iff_offPole c x w hwh htrace hidx hvar lam chi).mp hcl

/-! ## 3. Stage 9: Padded Helper Column `h1OfPrefix` = PVSim `hs` (`columnsAt23 ... 26`) -/

private theorem helperTermR_eq_div (chi v w : MF) :
    helperTermR chi v w = w / (chi - v) := by
  unfold helperTermR
  by_cases hw : w = 0
  · subst hw; simp
  · rw [if_neg hw, div_eq_mul_inv, mul_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem helperR_eq_rowHelper
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (lam chi : QM31Exact) (b : Fin 1024) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let pubMF := SpendDataMap.mapPublic FieldInstanceVb.embed x
    helperR (WR c).pre (WR c).index (WR c).variant (qm31Equiv.symm lam) (qm31Equiv.symm chi)
      (PTOP.TracePhysP.physEquiv b) =
    if R0P.CopyActiveRow b then
      AspisRefine.HonestCopyHelper.rowHelper pubMF (qm31Equiv.symm lam) (qm31Equiv.symm chi)
        (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T) b
    else 0 := by
  dsimp only
  unfold helperR
  have hrb : R0P.rowOf (PTOP.TracePhysP.physEquiv b) = b := rowOf_physEquiv b
  change (if R0P.CopyActiveRow (R0P.rowOf (PTOP.TracePhysP.physEquiv b)) then
      helperRowR (PTOP.TraceReadDecomposeP.accumulated
        (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
        (R0P.copySelectors (R0P.rowSel (R0P.rowOf (PTOP.TracePhysP.physEquiv b))))
        (qm31Equiv.symm lam) (WR c).index (WR c).variant) (qm31Equiv.symm chi)
    else 0) = _
  rw [hrb]
  by_cases hb : R0P.CopyActiveRow b
  · rw [if_pos hb, if_pos hb]
    have hpre_fun : (fun l : Fin 16 => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b)) =
        (fun l : Fin 16 => AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed
          (NonVacuityW12.honestTrace x w hwh.1) ⟨l.val, by omega⟩ b) := by
      funext l; exact pre_eq_mapTrace_embed c x w hwh htrace l b
    set pubMF := SpendDataMap.mapPublic FieldInstanceVb.embed x
    have hacc := accumulated_eq_copyRowsAt pubMF
      (AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed (NonVacuityW12.honestTrace x w hwh.1))
      (qm31Equiv.symm lam) b
    dsimp only at hacc
    have hacc_eq : PTOP.TraceReadDecomposeP.accumulated
        (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
        (R0P.copySelectors (R0P.rowSel b)) (qm31Equiv.symm lam) (WR c).index (WR c).variant =
        PTOP.TraceReadDecomposeP.accumulated
        (fun l => AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed (NonVacuityW12.honestTrace x w hwh.1) ⟨l.val, by omega⟩ b)
        (R0P.copySelectors (R0P.rowSel b)) (qm31Equiv.symm lam) pubMF.nextPairIndex pubMF.variant := by
      rw [hpre_fun, hidx, hvar]; rfl
    rw [hacc_eq]
    unfold helperRowR AspisRefine.HonestCopyHelper.rowHelper
    simp only [hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2, zero_add]
    have hht : ∀ (v w : _), helperTermR (qm31Equiv.symm chi) v w = w / (qm31Equiv.symm chi - v) := by
      intro v w
      unfold helperTermR
      split_ifs with hw
      · subst hw; simp
      · rw [div_eq_mul_inv, mul_comm]
    rw [hht, hht, hht, hht]
  · rw [if_neg hb, if_neg hb]

private theorem map_copyRowWeights {K L : Type} [Field K] [Field L] (f : K →+* L)
    (pub : R0P.Public K) (b : Fin 1024) (ep : R0P.CopyLink → R0P.CopyEndpoint) (s : Fin 2) :
    f (R0P.copyRowWeights pub b ep s) =
      R0P.copyRowWeights (SpendDataMap.mapPublic f pub) b ep s := by
  unfold R0P.copyRowWeights
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro link _
  dsimp only [Function.comp_def]
  split_ifs
  · unfold R0P.copyLinkWeight
    have hidx : (SpendDataMap.mapPublic f pub).nextPairIndex = pub.nextPairIndex := rfl
    have hvar : (SpendDataMap.mapPublic f pub).variant = pub.variant := rfl
    rw [hidx, hvar]
    rcases link.weightKind with ⟨wk, hwk⟩
    dsimp only
    match wk with
    | 0 => exact map_one f
    | 1 => split_ifs <;> simp
    | 2 => split_ifs <;> simp
    | 3 => exact map_natCast f _
    | _ + 4 => exact map_natCast f _
  · exact map_zero f

private theorem mapPublic_comp {K L M : Type} (g : L → M) (f : K → L) (x : R0P.Public K) :
    SpendDataMap.mapPublic g (SpendDataMap.mapPublic f x) = SpendDataMap.mapPublic (fun a => g (f a)) x := by
  rcases x with ⟨v, anc, nul, aid, rec, chg, wa, npi, sf, nr, nf, pl, dd, dst⟩
  cases rec <;> cases wa <;> rfl

private theorem map_rowHelper {K L : Type} [Field K] [Field L] (f : K →+* L)
    (pub : R0P.Public K) (lam chi : K) (A : R0P.Trace K) (b : Fin 1024) :
    f (AspisRefine.HonestCopyHelper.rowHelper pub lam chi A b) =
      AspisRefine.HonestCopyHelper.rowHelper (SpendDataMap.mapPublic f pub)
        (f lam) (f chi) (AspisRefine.WideW1X.mapTrace f A) b := by
  unfold AspisRefine.HonestCopyHelper.rowHelper
  simp only [map_sub, map_add, map_div₀, map_copyRowWeights, AspisRefine.WideW1X.map_copyRowValues]

set_option backward.isDefEq.respectTransparency false in
/-- **Stage 9 — Padded Helper Column Alignment (`h1OfPrefix` = PVSim `hs`)**:
Given `P` with `PayloadW10.prefixQ P 0 = lam`, `PayloadW10.prefixQ P 1 = chi`, and PVSim's
`helperAllSlots23` + `applyPadding` returning `hs`, G32's `h1OfPrefix reg sorted padQ P`
equals `hs` cell-for-cell on all 1,024 rows! -/
theorem h1OfPrefix_eq_applyPadding
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (P : LiteralTranscript.Prefix) (lam chi : QM31Exact)
    (hP0 : PayloadW10.prefixQ P 0 = lam) (hP1 : PayloadW10.prefixQ P 1 = chi)
    (lamQ chiQ : Q4) (hlam : q4OfQM31Exact lam = lamQ) (hchi : q4OfQM31Exact chi = chiQ)
    (raw hs : List Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs)
    (b : Fin 1024) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let reg := honestReg x T
    let sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
    let padQ := HonestHelperW2.samplePad ((slicerOfPVSim H runOf).slice coins k8).padDraws
    qm31Equiv.symm (h1OfPrefix reg sorted padQ P b) = MRep (hs.getD b.val PVSim.Semantic.zero) := by
  dsimp only
  set T := NonVacuityW12.honestTrace x w hwh.1
  set reg := honestReg x T
  set sched := reg.map HelperColumnW8.RLink.row
  set sorted := ActiveW10.schedRows sched
  set padQ := HonestHelperW2.samplePad ((slicerOfPVSim H runOf).slice coins k8).padDraws
  have hpole : AspisRefine.HonestCopyHelper.OffPole lam chi
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    have hnr := not_refusedPoleTest_of_helperAllSlots23 c x w hwh htrace hidx hvar
      lam chi lamQ chiQ hlam hchi raw hraw
    unfold RefusedPoleTest at hnr
    exact not_not.mp hnr
  have hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ r, (ActiveW10.activeRows sorted r = true) ↔ R0P.CopyActiveRow r :=
    ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hp : HonestHelperW2.ProverPad padQ := HonestHelperW2.samplePad_prover _
  have hpoleW : AspisRefine.HonestCopyHelper.OffPole (IdentifyW6.lift lam) (IdentifyW6.lift chi)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide lam chi T hpole
  obtain ⟨h1H, hh1H, hh1_val⟩ := HelperColumnW8.col26_generic IdentifyW6.lift
    (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    lam chi reg (fun r => ActiveW10.activeRows sorted r = true) padQ hreg hpoleW hp hact
    (fun _ _ _ => rfl)
  have hh1_eq : h1OfPrefix reg sorted padQ P = h1H := by
    unfold h1OfPrefix
    rw [hP0, hP1, hh1H]
    rfl
  rw [hh1_eq]
  -- Extract the exact value of `hs.getD b.val zero` from `hraw` and `hpad`
  have hlam' : qm31Equiv.symm lam = SRep lamQ := qm31Equiv_mrep_of_q4_eq hlam
  have hchi' : qm31Equiv.symm chi = SRep chiQ := qm31Equiv_mrep_of_q4_eq hchi
  have hraw_eq : raw = List.ofFn (fun k : Fin 1024 => MRep.symm
      (helperR (WR c).pre (WR c).index (WR c).variant (qm31Equiv.symm lam) (qm31Equiv.symm chi)
        (PTOP.TracePhysP.physEquiv k))) := by
    unfold helperAllSlots23 at hraw
    split_ifs at hraw with hcl
    · have hinj := Except.ok.inj hraw
      rw [← hinj]
      refine congrArg List.ofFn (funext fun k => ?_)
      have hph : (protocolLayout (PR c)).phys k = PTOP.TracePhysP.physEquiv k := by
        rw [protocolLayout_eq_pvLayout c]; rfl
      change MRep.symm (helperR (WR c).pre (WR c).index (WR c).variant (SRep lamQ) (SRep chiQ)
        ((protocolLayout (PR c)).phys k)) = _
      rw [← hlam', ← hchi', hph]
  have hsem_add_zero : ∀ q : Q4, PVSim.Semantic.add q PVSim.Semantic.zero = q := fun q => by
    funext i; apply Fin.ext
    simp only [PVSim.Semantic.add, PVSim.Semantic.zero, Fin.val_zero, add_zero, Nat.mod_eq_of_lt (q i).isLt]
  have hsem_zero_add : ∀ q : Q4, PVSim.Semantic.add PVSim.Semantic.zero q = q := fun q => by
    funext i; apply Fin.ext
    simp only [PVSim.Semantic.add, PVSim.Semantic.zero, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (q i).isLt]
  have hMRep_zero : MRep PVSim.Semantic.zero = 0 := by
    have h0 : q4OfQM31Exact 0 = PVSim.Semantic.zero := by
      funext i; fin_cases i <;> rfl
    have h1 := qm31Equiv_mrep_of_q4_eq h0
    rw [map_zero] at h1
    exact h1.symm
  have hhs_val : MRep (hs.getD b.val PVSim.Semantic.zero) =
      if R0P.CopyActiveRow b then
        helperR (WR c).pre (WR c).index (WR c).variant (qm31Equiv.symm lam) (qm31Equiv.symm chi)
          (PTOP.TracePhysP.physEquiv b)
      else
        MRep ((padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
          (restrictReady21 readyRaw)).values b) := by
    unfold PVSim.Semantic.applyPadding at hpad
    set padRec := padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
      (restrictReady21 readyRaw)
    by_cases hbad : raw.length ≠ 1024 ∨
        (∃ i, padRec.active i = true ∧ padRec.values i ≠ PVSim.Semantic.zero) ∨
        PVSim.Semantic.sum ((List.finRange 1024).filterMap
          (fun i => if padRec.active i then none else some (padRec.values i))) ≠ PVSim.Semantic.zero
    · rw [if_pos hbad] at hpad; cases hpad
    · rw [if_neg hbad] at hpad
      push_neg at hbad
      have hact_zero : ∀ i : Fin 1024, padRec.active i = true → padRec.values i = PVSim.Semantic.zero :=
        fun i hi => hbad.2.1 i hi
      have hhs_eq : hs = raw.zipWith PVSim.Semantic.add ((List.finRange 1024).map padRec.values) :=
        (Except.ok.inj hpad).symm
      have hraw_len : raw.length = 1024 := by rw [hraw_eq, List.length_ofFn]
      have hmap_len : ((List.finRange 1024).map padRec.values).length = 1024 := by simp
      have hget : hs.getD b.val PVSim.Semantic.zero =
          PVSim.Semantic.add (raw.getD b.val PVSim.Semantic.zero) (padRec.values b) := by
        rw [hhs_eq, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
            List.getElem?_eq_getElem (by rw [hraw_len]; exact b.isLt),
            List.getElem?_eq_getElem (by rw [hmap_len]; exact b.isLt)]
        simp only [Option.map_some, Option.getD_some, List.getElem_map, List.getElem_finRange]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hraw_len]; exact b.isLt)]
        rfl
      have hact_b : padRec.active b = decide (R0P.CopyActiveRow b) := by
        change decide ((protocolLayout (PR c)).phys b ∉ PTOP.LinkModelPivot.allInactive modelPivot (PR c).g) = _
        have hph : (protocolLayout (PR c)).phys b = PTOP.TracePhysP.physEquiv b := by
          rw [protocolLayout_eq_pvLayout c]; rfl
        have hg : (PR c).g = pvG := pvG_eq_PR_g c
        rw [hph, hg]
        by_cases hca : R0P.CopyActiveRow b
        · have h1 : PTOP.TracePhysP.physEquiv b ∉ PTOP.LinkModelPivot.allInactive modelPivot pvG :=
            fun hmem => (mem_allInactive_pvG_iff b).mp hmem hca
          exact (decide_eq_true h1).trans (decide_eq_true hca).symm
        · have h1 : ¬ (PTOP.TracePhysP.physEquiv b ∉ PTOP.LinkModelPivot.allInactive modelPivot pvG) :=
            fun hnot => hnot ((mem_allInactive_pvG_iff b).mpr hca)
          exact (decide_eq_false h1).trans (decide_eq_false hca).symm
      rw [hget]
      split_ifs with hca
      · rw [hact_zero b (by rw [hact_b, decide_eq_true hca]), hsem_add_zero]
        rw [hraw_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos b.isLt]
        dsimp only [Option.getD_some]
        exact Equiv.apply_symm_apply MRep _
      · have hraw_b : raw.getD b.val PVSim.Semantic.zero = PVSim.Semantic.zero := by
          rw [hraw_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos b.isLt]
          dsimp only [Option.getD_some]
          apply MRep.injective
          rw [Equiv.apply_symm_apply, hMRep_zero]
          unfold helperR
          have hrb : R0P.rowOf (PTOP.TracePhysP.physEquiv b) = b := rowOf_physEquiv b
          change (if R0P.CopyActiveRow (R0P.rowOf (PTOP.TracePhysP.physEquiv b)) then
            helperRowR (PTOP.TraceReadDecomposeP.accumulated
              (fun l => (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv b))
              (R0P.copySelectors (R0P.rowSel (R0P.rowOf (PTOP.TracePhysP.physEquiv b))))
              (qm31Equiv.symm lam) (WR c).index (WR c).variant) (qm31Equiv.symm chi)
            else 0) = 0
          rw [hrb]; simp only [hca, ↓reduceIte]
        rw [hraw_b, hsem_zero_add]
  rw [hhs_val, helperR_eq_rowHelper c x w hwh htrace hidx hvar lam chi b,
      ← samplePad_eq_padding23 c H runOf coins k8 readyRaw hp_eq b]
  -- Compare `qm31Equiv.symm (h1H b)` with RHS via `IdentifyW6.lift` and `wideEquiv`
  have hlift := hh1_val b
  unfold AspisRefine.HonestCopyHelper.withHelper at hlift
  have h26 : ((26 : Fin 29) : Nat) = 26 := rfl
  simp only [h26, ↓reduceIte] at hlift
  apply (algebraMap MF FieldInstance54.WideE).injective
  apply wideEquiv.injective
  rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply, hlift]
  by_cases hca : R0P.CopyActiveRow b
  · rw [if_pos hca, if_pos hca]
    change _ = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE _)
    rw [wideEquiv_algebraMap]
    have hpub_same : SpendDataMap.mapPublic FieldInstanceVb.embed x =
        SpendDataMap.mapPublic AspisRefine.WideW1X.embedQ x := rfl
    have htr_same : AspisRefine.WideW1X.mapTrace FieldInstanceVb.embed T =
        AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T := by
      funext col row; exact (qm31Equiv_embed (T col row)).symm
    have hcomp_pub : SpendDataMap.mapPublic IdentifyW6.lift
        (SpendDataMap.mapPublic AspisRefine.WideW1X.embedQ x) = AspisRefine.WideW1X.pubE x := by
      rw [mapPublic_comp]; rfl
    have hcomp_tr : AspisRefine.WideW1X.mapTrace IdentifyW6.lift
        (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) =
        AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T := by
      funext col row; rfl
    have hrm := map_rowHelper IdentifyW6.lift
      (SpendDataMap.mapPublic AspisRefine.WideW1X.embedQ x) lam chi
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) b
    rw [hcomp_pub, hcomp_tr] at hrm
    have hlam_id : qm31Equiv.symm lam = lam := rfl
    have hchi_id : qm31Equiv.symm chi = chi := rfl
    have hq_id : ∀ z : MF, qm31Equiv z = z := fun _ => rfl
    rw [hq_id, hpub_same, htr_same, hlam_id, hchi_id, if_pos hca]
    exact hrm.symm
  · rw [if_neg hca, if_neg hca]
    change _ = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE _)
    rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply]

/-! ## 4. Stage 10: Exact 128-Byte C2 Leaf Equality (`encodeC223` = `encodeC2`) -/

private theorem encodeC2Slot_eq_pair (f : Fin 2 → QM31Exact) :
    MixedLeafEncoding.encodeC2Slot f =
      ExactLeafFieldCodec.encodeQM31 (f 0) ++ ExactLeafFieldCodec.encodeQM31 (f 1) := by
  unfold MixedLeafEncoding.encodeC2Slot
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  rfl

private theorem circleEval_congr_fun {n : Nat} (f g : PTOP.ProtocolRecords.Vec MF (4 * n)) (x y : MF)
    (h : ∀ i, f i = g i) :
    PTOP.ProtocolRecords.circleEval (n := n) f x y = PTOP.ProtocolRecords.circleEval (n := n) g x y := by
  rw [funext h]

/-- **Stage 10 — Exact 128-Byte C2 Leaf Equality**:
PVSim's `encodeC223` equals G32's `MixedLeafEncoding.encodeC2 (HonestWordPacking.c2 (c2RuleOfR ...) u)`
for every leaf index `u < 2^18`. -/
theorem encodeC223_eq_encodeC2
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (P : LiteralTranscript.Prefix) (lam chi : QM31Exact)
    (hP0 : PayloadW10.prefixQ P 0 = lam) (hP1 : PayloadW10.prefixQ P 1 = chi)
    (lamQ chiQ : Q4) (hlam : q4OfQM31Exact lam = lamQ) (hchi : q4OfQM31Exact chi = chiQ)
    (raw hs : List Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs)
    (u : Fin 262144) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let reg := honestReg x T
    let sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c2w := c2RuleOfR rand.gCol reg sorted padQ P
    encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
      (WR c).pre (WR c).index (WR c).variant Native.domain
      (restrictReady21 readyRaw) hs u.val =
    MixedLeafEncoding.encodeC2 (AspisRefine.HonestWordPacking.c2 c2w u.val) := by
  dsimp only
  set T := NonVacuityW12.honestTrace x w hwh.1
  set reg := honestReg x T
  set sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set padQ := HonestHelperW2.samplePad rand.padDraws
  set c2w := c2RuleOfR rand.gCol reg sorted padQ P
  unfold encodeC223 MixedLeafEncoding.encodeC2
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro s _
  rw [encodeC2Slot_eq_pair]
  have hidx_c : AspisRefine.HonestWordPacking.initialIndex u.val s = childIndex u s :=
    AspisRefine.HonestWordPacking.initialIndex_child u s
  have hc2_0 : AspisRefine.HonestWordPacking.c2 c2w u.val s 0 =
      exactInitialEncoder (mC2Of (h1OfPrefix reg sorted padQ P) rand.gCol 0) (childIndex u s) := by
    unfold AspisRefine.HonestWordPacking.c2 c2w c2RuleOfR rustC2Word
    rw [hidx_c]
  have hc2_1 : AspisRefine.HonestWordPacking.c2 c2w u.val s 1 =
      exactInitialEncoder (mC2Of (h1OfPrefix reg sorted padQ P) rand.gCol 1) (childIndex u s) := by
    unfold AspisRefine.HonestWordPacking.c2 c2w c2RuleOfR rustC2Word
    rw [hidx_c]
  rw [hc2_0, hc2_1, ← rawQ23_eq_encodeQM31, ← rawQ23_eq_encodeQM31]
  refine congrArg₂ HAppend.hAppend ?_ ?_
  · refine congrArg rawQ23 (congrArg MRep.symm ?_)
    rw [circleEval_eq_exactInitialEncoder_qm31
      (mC2Of (h1OfPrefix reg sorted padQ P) rand.gCol 0) u s]
    refine (circleL_coeff_eq (PR c).g.order _ _ _).trans
      (circleEval_congr_fun _ _ _ _ (fun i => ?_))
    have hord : (PR c).g.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    have hph : (protocolLayout (PR c)).phys.symm (PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)) =
        PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩ := by
      rw [protocolLayout_eq_pvLayout c]; exact PTOP.TracePhysP.physEquiv.symm_apply_apply _
    beta_reduce
    rw [hord, hph, s2Row_eq_rowS2 ⟨i.val, i.isLt⟩]
    unfold mC2Of
    simp only [Fin.val_zero, ↓reduceIte]
    exact (h1OfPrefix_eq_applyPadding c x w hwh htrace hidx hvar H runOf coins k8 readyRaw hp_eq
      P lam chi hP0 hP1 lamQ chiQ hlam hchi raw hs hraw hpad (AspisRefine.LibraW6.rowS2 ⟨i.val, i.isLt⟩)).symm
  · refine congrArg rawQ23 (congrArg MRep.symm ?_)
    rw [circleEval_eq_exactInitialEncoder_qm31
      (mC2Of (h1OfPrefix reg sorted padQ P) rand.gCol 1) u s]
    refine (circleL_coeff_eq (PR c).g.order _ _ _).trans
      (circleEval_congr_fun _ _ _ _ (fun i => ?_))
    have hord : (PR c).g.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    beta_reduce
    rw [hord, s2Row_eq_rowS2 ⟨i.val, i.isLt⟩]
    unfold mC2Of
    simp only [Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte]
    exact (gCol_eq_columnsAt23 c H runOf coins k8 readyRaw hp_eq 0 0
      (AspisRefine.LibraW6.rowS2 ⟨i.val, i.isLt⟩)).symm

/-! ## 5. Stage 11: Unconditional C2 Merkle Root Equality (`r1_PV = r1_G32`) -/

/-- **Stage 11 — C2 Merkle Root Equality (`r1_PV = r1_G32`)**:
Chains Stage 10 (`encodeC223_eq_encodeC2`) + Stage 4 (`slicerOfPVSim_of_material_accepted`) into
`CpAlignMerkleTrees.root1_pvsim_eq_g32`. -/
theorem root1_eq_of_slicerOfPVSim
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pub : AspisRR.Public) (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOf k8).1 (runOf k8).2 store).outcome = .Accepted readyRaw)
    (P : LiteralTranscript.Prefix) (lam chi : QM31Exact)
    (hP0 : PayloadW10.prefixQ P 0 = lam) (hP1 : PayloadW10.prefixQ P 1 = chi)
    (lamQ chiQ : Q4) (hlam : q4OfQM31Exact lam = lamQ) (hchi : q4OfQM31Exact chi = chiQ)
    (raw hs : List Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let reg := honestReg x T
    let sorted := ActiveW10.schedRows (reg.map HelperColumnW8.RLink.row)
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c2w := c2RuleOfR rand.gCol reg sorted padQ P
    let d2 : PVSim.PModel.Input :=
      ⟨k8.val,
       encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
       readyRaw.c2Salt⟩
    PVSim.PModel.foldRow pub (PVSim.Semantic.c2Hash H) d2 18 0 =
      AspisRefine.NodeMerkleW14.root1OfN AspisRR.RoundKS23.node H
        (AspisRefine.HonestWordPacking.c2 c2w) rand.salts := by
  dsimp only
  have hsc := slicerOfPVSim_of_material_accepted H
    (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
    ((rowOf c realModelGuard4).data k8.val).witness
    runOf store coins k8 readyRaw hmat
  refine root1_pvsim_eq_g32 pub H _ _ _ ?_ ?_
  · intro i hi
    exact encodeC223_eq_encodeC2 c x w hwh htrace hidx hvar H runOf coins k8 readyRaw
      hsc.2.2.2.2.2.2 P lam chi hP0 hP1 lamQ chiQ hlam hchi raw hs hraw hpad ⟨i, hi⟩
  · intro i _
    exact (congrFun hsc.2.2.2.2.1 i).symm

end CpAlign
end
