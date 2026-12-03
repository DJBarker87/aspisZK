import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldRoundValues
import Pin3FoldFinishRound
import Pin3FoldStep

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem u32_cast_usize_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, ← UScalar.size_def]
  have hs := usize_size_ge
  have hx : x.val < 4294967296 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

theorem prove_folded_round_spec
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (hpoly : PolyOpsSpec)
    (transcript : r1_wire.SemanticTranscript H)
    (output : alloc.vec.Vec U8)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (cs : Nat → QM31Exact)
    (point : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (running : aspis_core.field.QM31) (crun : CanonQM31 running)
    (round : U32) (hr : round.val < 10)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (htab : FoldedInv columns cs round.val tables)
    (compose : F)
    (P : Polynomial QM31Exact) (hdeg : P.natDegree < 28)
    (hP_eval : ∀ j : Nat, j < 28 → P.eval (j : QM31Exact) =
      ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val (j : QM31Exact) a) k))
          (fun c => samplePoint 10 cs round.val (j : QM31Exact) a c.val))
    (hrun : absQM31 running = P.eval 0 + P.eval 1)
    (transcriptOut : r1_wire.SemanticTranscript H)
    (outputOut : alloc.vec.Vec U8)
    (challenge : aspis_core.field.QM31)
    (hhon : ∀ vals pointMid coeffs,
      (∀ j < 28, CanonQM31 vals.val[j]!) →
      (∀ j : Nat, j < 28 → absQM31 vals.val[j]! = P.eval (j : QM31Exact)) →
      (∀ c < 10, CanonQM31 pointMid.val[c]!) →
      (∀ c < round.val, pointMid.val[c]! = point.val[c]!) →
      host_sumcheck.interpolate vals = ok coeffs →
      FinishRoundHonest digest transcript output pointMid round coeffs transcriptOut outputOut challenge) :
    ∃ runningOut tablesOut pointOut composeOut,
      host_sumcheck.prove_folded_round digest inst transcript output tables columns point running round compose =
        ok (.Ok runningOut, transcriptOut, outputOut, tablesOut, pointOut, composeOut) ∧
      CanonQM31 challenge ∧
      CanonQM31 runningOut ∧
      absQM31 runningOut = P.eval (absQM31 challenge) ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c < round.val, pointOut.val[c]! = point.val[c]!) ∧
      pointOut.val[round.val]! = challenge ∧
      (round.val < 9 → FoldedInv columns (Function.update cs round.val (absQM31 challenge)) (round.val + 1) tablesOut) := by
  obtain ⟨vals, point1, compose1, hrv, cp1, hp1, cvals, avals⟩ :=
    folded_round_values_spec inst evalCompose hcompose tables columns hcols ccols cs point cpoint round hr hpref htab compose
  have hvals_P : ∀ j : Nat, j < 28 → absQM31 vals.val[j]! = P.eval (j : QM31Exact) := by
    intro j hj; rw [avals j hj, hP_eval j hj]
  obtain ⟨runningOut, point2, hfin, cchal, crunOut, arunOut, cp2, hp2, hpt2_r⟩ :=
    finish_round_spec digest hpoly transcript output point1 cp1 running crun round hr vals cvals P hdeg hvals_P hrun
      transcriptOut outputOut challenge (fun coeffs hi => hhon vals point1 coeffs cvals hvals_P cp1 hp1 hi)
  have hpref_out : ∀ c < round.val, point2.val[c]! = point.val[c]! := by
    intro c hc; rw [hp2 c hc, hp1 c hc]
  have hcs'_inv : FoldedInv columns (Function.update cs round.val (absQM31 challenge)) round.val tables := by
    rcases htab with ⟨hsize, hplen, cpl, hpl, halen, cab, hab⟩
    have hfp_eq : ∀ f (g1 g2 : Nat → QM31Exact), (∀ c < round.val, g1 c = g2 c) →
        ∀ k ≤ round.val, ∀ i, foldPrefix 10 f g1 k i = foldPrefix 10 f g2 k i := by
      intro f g1 g2 hg k
      induction k with
      | zero => intro _ i; rfl
      | succ k ih =>
        intro hk i
        simp only [foldPrefix, foldStep, hg k (by omega), ih (by omega)]
    refine ⟨hsize, hplen, cpl, ?_, halen, cab, ?_⟩
    · intro l hl i hi
      rw [hpl l hl i hi]
      exact hfp_eq _ cs (Function.update cs round.val (absQM31 challenge))
        (fun c hc => by simp [Function.update, Nat.ne_of_lt hc]) round.val (le_refl _) i
    · intro l hl i hi
      rw [hab l hl i hi]
      exact hfp_eq _ (absorbedPoint cs) (absorbedPoint (Function.update cs round.val (absQM31 challenge)))
        (fun c hc => by simp [absorbedPoint, Function.update, Nat.ne_of_lt hc]) round.val (le_refl _) i
  by_cases hlt9 : round < 9#u32
  · have hlt9n : round.val < 9 := hlt9
    set ridx := UScalar.cast .Usize round
    have hrcast : ridx.val = round.val := u32_cast_usize_val round
    have hp2len : point2.val.length = 10 := by simpa using point2.property
    have hrlt2 : ridx.val < point2.val.length := by omega
    have hidx2 : Array.index_usize point2 ridx = ok challenge := by
      have h1 : Array.index_usize point2 ridx = ok (point2.val[ridx.val]!) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hrlt2]
      rw [h1, hrcast, hpt2_r]
    obtain ⟨tables1, hfold, htab1⟩ :=
      folded_fold_spec columns (Function.update cs round.val (absQM31 challenge)) round hr tables hcs'_inv
        challenge cchal (by simp [Function.update])
    refine ⟨runningOut, tables1, point2, compose1, ?_, cchal, crunOut, arunOut, cp2, hpref_out, hpt2_r, fun _ => htab1⟩
    unfold host_sumcheck.prove_folded_round
    rw [hrv, bind_ok]
    have hstep1 : (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals : core.result.Result _ r1_wire.Error)
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, transcript1, output1, point2') ←
            host_sumcheck.finish_round digest transcript output point1 running round val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if round < 9#u32 then
              let i ← lift (UScalar.cast .Usize round)
              let q ← Array.index_usize point2' i
              let tables1' ← host_sumcheck.Folded.fold tables round q
              ok (core.result.Result.Ok val1, transcript1, output1, tables1', point2', compose1)
            else
              ok (core.result.Result.Ok val1, transcript1, output1, tables, point2', compose1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
            ok (r2, transcript1, output1, tables, point2', compose1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
          ok (r1, transcript, output, tables, point1, compose1)) =
        ok (core.result.Result.Ok runningOut, transcriptOut, outputOut, tables1, point2, compose1) := by
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hfin, bind_ok]
      have hstep2 : (do
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok runningOut : core.result.Result _ r1_wire.Error)
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if round < 9#u32 then
              let i ← lift (UScalar.cast .Usize round)
              let q ← Array.index_usize point2 i
              let tables1' ← host_sumcheck.Folded.fold tables round q
              ok (core.result.Result.Ok val1, transcriptOut, outputOut, tables1', point2, compose1)
            else
              ok (core.result.Result.Ok val1, transcriptOut, outputOut, tables, point2, compose1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
            ok (r2, transcriptOut, outputOut, tables, point2, compose1)) =
          ok (core.result.Result.Ok runningOut, transcriptOut, outputOut, tables1, point2, compose1) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, hlt9, ↓reduceIte, lift, bind_ok]
        rw [show Array.index_usize point2 (UScalar.cast .Usize round) = ok challenge from hidx2, bind_ok, hfold, bind_ok]
      exact hstep2
    exact hstep1
  · have hge9 : ¬ (round.val < 9) := hlt9
    refine ⟨runningOut, tables, point2, compose1, ?_, cchal, crunOut, arunOut, cp2, hpref_out, hpt2_r, fun h => absurd h hge9⟩
    unfold host_sumcheck.prove_folded_round
    rw [hrv, bind_ok]
    have hstep1 : (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals : core.result.Result _ r1_wire.Error)
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, transcript1, output1, point2') ←
            host_sumcheck.finish_round digest transcript output point1 running round val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if round < 9#u32 then
              let i ← lift (UScalar.cast .Usize round)
              let q ← Array.index_usize point2' i
              let tables1' ← host_sumcheck.Folded.fold tables round q
              ok (core.result.Result.Ok val1, transcript1, output1, tables1', point2', compose1)
            else
              ok (core.result.Result.Ok val1, transcript1, output1, tables, point2', compose1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
            ok (r2, transcript1, output1, tables, point2', compose1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
          ok (r1, transcript, output, tables, point1, compose1)) =
        ok (core.result.Result.Ok runningOut, transcriptOut, outputOut, tables, point2, compose1) := by
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hfin, bind_ok]
      have hstep2 : (do
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok runningOut : core.result.Result _ r1_wire.Error)
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if round < 9#u32 then
              let i ← lift (UScalar.cast .Usize round)
              let q ← Array.index_usize point2 i
              let tables1' ← host_sumcheck.Folded.fold tables round q
              ok (core.result.Result.Ok val1, transcriptOut, outputOut, tables1', point2, compose1)
            else
              ok (core.result.Result.Ok val1, transcriptOut, outputOut, tables, point2, compose1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
            ok (r2, transcriptOut, outputOut, tables, point2, compose1)) =
          ok (core.result.Result.Ok runningOut, transcriptOut, outputOut, tables, point2, compose1) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, hlt9, ↓reduceIte, bind_ok]
      exact hstep2
    exact hstep1

#print axioms prove_folded_round_spec

end Pin3Fold
