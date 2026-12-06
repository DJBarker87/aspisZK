import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldPoly
import Pin3FoldNew
import Pin3FoldProveRound

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- Contract for the unchanged `host_semantic.point_claims` helper. -/
structure PointClaimsSpec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) : Prop where
  point_claims_ok :
    ∀ (pt : Array aspis_core.field.QM31 10#usize),
      (∀ c < 10, CanonQM31 pt.val[c]!) →
      ∃ claims,
        host_semantic.point_claims columns pt = ok (.Ok claims) ∧
        (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) ∧
        ∀ (k : Fin 3) (l : Nat), l < 29 →
          absQM31 (claims.val[k.val]!).val[l]! =
            mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!)
              (stmtPoint (fun c => absQM31 pt.val[c]!) k)

/-- Specification of the round oracle polynomial family (degree < 28, evaluates to cube sum). -/
structure RoundPolySpec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact) : Prop where
  deg : ∀ cs r, r < 10 → (roundPoly cs r).natDegree < 28
  eval_eq : ∀ cs r x, r < 10 →
    (roundPoly cs r).eval x =
      ∑ a ∈ Finset.range (2 ^ (9 - r)),
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs r x a) k))
          (fun c => samplePoint 10 cs r x a c.val)

private theorem qm31_ne_canon_false' (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (heq : absQM31 a = absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let b ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok !b) = ok false
  rw [qm31_eq_canon_spec a b ca cb, decide_eq_true heq]
  simp only [bind_ok, Bool.not_true]

private theorem evalF_ext
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (z1 z2 : Nat → QM31Exact) (hz : ∀ k < 10, z1 k = z2 k) :
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z1 k))
      (fun idx => z1 idx.val) =
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z2 k))
      (fun idx => z2 idx.val) := by
  have hf1 : (fun k : Fin 3 => fun l : Fin 29 =>
      mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z1 k)) =
      (fun k : Fin 3 => fun l : Fin 29 =>
      mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z2 k)) := by
    funext k l
    apply mle_congr
    intro i hi
    match k with
    | ⟨0, _⟩ => exact hz i hi
    | ⟨1, _⟩ =>
      simp only [stmtPoint, succPoint, hi, ↓reduceIte, hz i hi]
      have hsc : ∀ d ≤ 10, succCarry 10 z1 d = succCarry 10 z2 d := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih => simp only [succCarry, ih (by omega), hz (10 - 1 - d) (by omega)]
      rw [hsc (10 - 1 - i) (by omega)]
    | ⟨2, _⟩ =>
      simp only [stmtPoint, absorbedPoint]
      split_ifs <;> simp [hz i hi]
  have hf2 : (fun idx : Fin 10 => z1 idx.val) = (fun idx : Fin 10 => z2 idx.val) := by
    funext idx; exact hz idx.val idx.isLt
  rw [hf1, hf2]

private theorem roundPoly_step_boundary
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact}
    {roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact}
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → QM31Exact) (r : Nat) (hr : r < 9) (c : QM31Exact) :
    (roundPoly (Function.update cs r c) (r + 1)).eval 0 +
      (roundPoly (Function.update cs r c) (r + 1)).eval 1 =
      (roundPoly cs r).eval c := by
  let F : (Nat → QM31Exact) → QM31Exact := fun z =>
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z k))
      (fun idx => z idx.val)
  have hF_ext : ∀ z1 z2 : Nat → QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext columns evalCompose
  rw [hrp.eval_eq _ _ 0 (by omega), hrp.eval_eq _ _ 1 (by omega), hrp.eval_eq _ _ c (by omega)]
  have h1 := roundCubeSum_step_boundary F (Function.update cs r c) r hr hF_ext
  have hupd_r : Function.update cs r c r = c := by simp [Function.update]
  rw [hupd_r] at h1
  have h2 : roundCubeSum F (Function.update cs r c) r c = roundCubeSum F cs r c := by
    unfold roundCubeSum
    apply Finset.sum_congr rfl
    intro a _
    apply hF_ext
    intro k hk
    unfold samplePoint
    split_ifs with hlt <;> try rfl
    simp [Function.update, Nat.ne_of_lt hlt]
  exact h1.trans h2

private theorem roundPoly_terminal
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact}
    {roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact}
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → QM31Exact) (z : Nat → QM31Exact)
    (hpref : ∀ c < 9, cs c = z c) :
    (roundPoly cs 9).eval (z 9) =
      evalCompose
        (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z k))
        (fun idx => z idx.val) := by
  let F : (Nat → QM31Exact) → QM31Exact := fun w =>
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint w k))
      (fun idx => w idx.val)
  have hF_ext : ∀ z1 z2 : Nat → QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext columns evalCompose
  rw [hrp.eval_eq cs 9 (z 9) (by omega)]
  have h1 := roundCubeSum_terminal F z hF_ext
  have hsp : ∀ a < 2 ^ (9 - 9), F (samplePoint 10 cs 9 (z 9) a) = F (samplePoint 10 z 9 (z 9) a) := by
    intro a _
    apply hF_ext
    intro k hk
    unfold samplePoint
    split_ifs with hlt <;> try rfl
    exact hpref k hlt
  have h2 : roundCubeSum F cs 9 (z 9) = roundCubeSum F z 9 (z 9) := by
    unfold roundCubeSum
    apply Finset.sum_congr rfl
    intro a ha
    exact hsp a (Finset.mem_range.mp ha)
  exact h2.trans h1

/-- Multi-round honesty witness for `prove_sumcheck_folded_full` (mirrors `I3SumcheckHonest.SumcheckHonest`). -/
def FoldedSumcheckHonest {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact) :
    Nat → U32 → r1_wire.SemanticTranscript H → alloc.vec.Vec U8 →
      Array aspis_core.field.QM31 10#usize → (Nat → QM31Exact) → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, round, transcript, output, point, cs =>
      ∃ transcript' output' challenge,
        (∀ vals pointMid coeffs,
          (∀ j < 28, CanonQM31 vals.val[j]!) →
          (∀ j : Nat, j < 28 → absQM31 vals.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact)) →
          (∀ c < 10, CanonQM31 pointMid.val[c]!) →
          (∀ c < round.val, pointMid.val[c]! = point.val[c]!) →
          host_sumcheck.interpolate vals = ok coeffs →
          FinishRoundHonest digest transcript output pointMid round coeffs transcript' output' challenge) ∧
        ∀ point',
          (∀ c < 10, CanonQM31 point'.val[c]!) →
          (∀ c < round.val, point'.val[c]! = point.val[c]!) →
          point'.val[round.val]! = challenge →
          FoldedSumcheckHonest digest roundPoly n (U32.wrapping_add round 1#u32)
            transcript' output' point' (Function.update cs round.val (absQM31 challenge))

private theorem prove_sumcheck_folded_full_loop_spec
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (n : Nat) (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (compose : F) (tables : host_sumcheck.Folded)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32) (cs : Nat → QM31Exact)
    (hn : round.val + n = 10)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (crun : CanonQM31 running)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (htab : round.val < 10 → FoldedInv columns cs round.val tables)
    (hclaim : ∀ h : round.val < 10, absQM31 running = (roundPoly cs round.val).eval 0 + (roundPoly cs round.val).eval 1)
    (hterm : round.val = 10 → absQM31 running = (roundPoly cs 9).eval (absQM31 point.val[9]!))
    (hhon : FoldedSumcheckHonest digest roundPoly n round transcript output point cs) :
    ∃ pointF runningF transcriptF outputF composeF,
      host_sumcheck.prove_sumcheck_folded_full_loop digest inst transcript output columns compose tables point running round =
        ok (.Ok (pointF, runningF), transcriptF, outputF, composeF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧
      CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i < 10, (if i < 9 then base i else absQM31 pointF.val[9]!) = absQM31 pointF.val[i]!) ∧
        absQM31 runningF = (roundPoly base 9).eval (absQM31 pointF.val[9]!) := by
  induction n generalizing transcript output compose tables point running round cs with
  | zero =>
    have hr10 : round.val = 10 := by omega
    have hge : ¬ (round < 10#u32) := by
      intro h; have : round.val < 10 := h; omega
    obtain ⟨claims, hcl_eq, cclaims, aclaims⟩ := hpc.point_claims_ok point cpoint
    obtain ⟨val1, compose1, hcall, cval1, aval1⟩ := hcompose compose claims point cclaims cpoint
    have hterm_eq : absQM31 val1 = absQM31 running := by
      rw [hterm hr10, roundPoly_terminal hrp cs (fun c => absQM31 point.val[c]!) (fun c hc => (hpref c (by omega)).symm), aval1]
      have hf1 : (fun k : Fin 3 => fun l : Fin 29 => absQM31 (claims.val[k.val]!).val[l.val]!) =
          (fun k : Fin 3 => fun l : Fin 29 =>
            mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (fun c => absQM31 point.val[c]!) k)) := by
        funext k l; exact aclaims k l.val l.isLt
      rw [hf1]
    have hne_false : core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 val1 running = ok false :=
      qm31_ne_canon_false' val1 running cval1 crun hterm_eq
    have hbody : host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns transcript output compose tables point running round =
        ok (.done (.Ok (point, running), transcript, output, compose1)) := by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [hge, ↓reduceIte, hcl_eq, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [hcall, bind_ok]
      let α := (r1_wire.SemanticTranscript H) × (alloc.vec.Vec U8) × F × host_sumcheck.Folded ×
        (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31 × U32
      have hstep : (do
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok val1 : core.result.Result _ r1_wire.Error)
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue v1 =>
            let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 v1 running
            if b then ok (@ControlFlow.done α _ (core.result.Result.Err r1_wire.Error.Terminal, transcript, output, compose1))
            else ok (@ControlFlow.done α _ (core.result.Result.Ok (point, running), transcript, output, compose1))
          | core.ops.control_flow.ControlFlow.Break res =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
              (core.convert.FromSame r1_wire.Error) res
            ok (@ControlFlow.done α _ (r2, transcript, output, compose1))) =
          ok (@ControlFlow.done α _ (core.result.Result.Ok (point, running), transcript, output, compose1)) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hne_false, Bool.false_eq_true, ↓reduceIte]
      exact hstep
    refine ⟨point, running, transcript, output, compose1, ?_, ?_, crun, cs, ?_, hterm hr10⟩
    · unfold host_sumcheck.prove_sumcheck_folded_full_loop
      exact loop_done_step _ _ _ hbody
    · intro q hq
      have hplen : point.val.length = 10 := by simpa using point.property
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hqi := cpoint i (by omega)
      rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hqi
    · intro i hi
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceIte]; exact (hpref i (by omega)).symm
      · have hi9 : i = 9 := by omega
        subst hi9; simp only [lt_irrefl, ↓reduceIte]
  | succ n ih =>
    have hlt_nat : round.val < 10 := by omega
    have hlt : round < 10#u32 := hlt_nat
    rcases hhon with ⟨transcript1, output1, challenge, hhon_step, hhon_next⟩
    obtain ⟨running1, tables1, point1, compose1, hpr, cchal, crun1, arun1, cp1, hp1, hpt1_r, htab1⟩ :=
      prove_folded_round_spec digest inst evalCompose hcompose hpoly transcript output tables columns
        hcols ccols cs point cpoint running crun round hlt_nat hpref (htab hlt_nat) compose
        (roundPoly cs round.val) (hrp.deg cs round.val hlt_nat)
        (fun j _ => hrp.eval_eq cs round.val (j : QM31Exact) hlt_nat) (hclaim hlt_nat)
        transcript1 output1 challenge hhon_step
    have h1u32 : (1#u32).val = 1 := rfl
    have hr1_val : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
      u32_wrapping_add_val round 1#u32 (by omega)
    have hbody : host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns transcript output compose tables point running round =
        ok (.cont (transcript1, output1, compose1, tables1, point1, running1, U32.wrapping_add round 1#u32)) := by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [hlt, ↓reduceIte]
      rw [hpr, bind_ok]
      have hstep : (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok running1 : core.result.Result _ r1_wire.Error)
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let round1 ← lift (U32.wrapping_add round 1#u32)
            ok (ControlFlow.cont (transcript1, output1, compose1, tables1, point1, val, round1))
          | core.ops.control_flow.ControlFlow.Break res =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
              (core.convert.FromSame r1_wire.Error) res
            ok (ControlFlow.done (r1, transcript1, output1, compose1))) =
          ok (ControlFlow.cont (transcript1, output1, compose1, tables1, point1, running1, U32.wrapping_add round 1#u32)) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
      exact hstep
    set cs1 := Function.update cs round.val (absQM31 challenge)
    have hpref1 : ∀ c < (U32.wrapping_add round 1#u32).val, absQM31 point1.val[c]! = cs1 c := by
      intro c hc
      by_cases hltc : c < round.val
      · rw [hp1 c hltc, hpref c hltc]
        simp [cs1, Function.update, Nat.ne_of_lt hltc]
      · have heqc : c = round.val := by omega
        subst heqc; rw [hpt1_r]; simp [cs1, Function.update]
    have htab1' : (U32.wrapping_add round 1#u32).val < 10 → FoldedInv columns cs1 (U32.wrapping_add round 1#u32).val tables1 := by
      intro hlt10
      rw [hr1_val] at hlt10 ⊢
      exact htab1 (by omega)
    have hclaim1 : ∀ h : (U32.wrapping_add round 1#u32).val < 10,
        absQM31 running1 = (roundPoly cs1 (U32.wrapping_add round 1#u32).val).eval 0 +
          (roundPoly cs1 (U32.wrapping_add round 1#u32).val).eval 1 := by
      intro hlt10
      rw [hr1_val] at hlt10 ⊢
      rw [arun1, roundPoly_step_boundary hrp cs round.val (by omega) (absQM31 challenge)]
    have hterm1 : (U32.wrapping_add round 1#u32).val = 10 →
        absQM31 running1 = (roundPoly cs1 9).eval (absQM31 point1.val[9]!) := by
      intro heq10
      have hr9 : round.val = 9 := by omega
      rw [arun1, ← hr9, hpt1_r]
      have hpoly_eq : (roundPoly cs1 9).eval (absQM31 challenge) = (roundPoly cs 9).eval (absQM31 challenge) := by
        rw [hrp.eval_eq cs1 9 _ (by omega), hrp.eval_eq cs 9 _ (by omega)]
        apply Finset.sum_congr rfl
        intro a _
        apply evalF_ext columns evalCompose
        intro k hk; unfold samplePoint
        split_ifs with hlt9 <;> try rfl
        simp [cs1, Function.update, hr9, Nat.ne_of_lt hlt9]
      rw [hr9] at hpt1_r ⊢
      exact hpoly_eq.symm
    obtain ⟨pF, rF, tF, oF, cF, hrec, cpF, crF, hbase⟩ :=
      ih transcript1 output1 compose1 tables1 point1 running1 (U32.wrapping_add round 1#u32) cs1
        (by omega) cp1 crun1 hpref1 htab1' hclaim1 hterm1 (hhon_next point1 cp1 hp1 hpt1_r)
    refine ⟨pF, rF, tF, oF, cF, ?_, cpF, crF, hbase⟩
    unfold host_sumcheck.prove_sumcheck_folded_full_loop
    exact loop_cont_step _ _ _ _ hbody hrec

theorem prove_sumcheck_folded_full_spec
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) (cclaim : CanonQM31 initial_claim)
    (compose : F)
    (eclaim : absQM31 initial_claim =
      (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1)
    (hhon : FoldedSumcheckHonest digest roundPoly 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)) :
    ∃ pointF runningF transcriptF outputF composeF,
      host_sumcheck.prove_sumcheck_folded_full digest inst transcript output initial_claim columns compose =
        ok (.Ok (pointF, runningF), transcriptF, outputF, composeF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧
      CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i < 10, (if i < 9 then base i else absQM31 pointF.val[9]!) = absQM31 pointF.val[i]!) ∧
        absQM31 runningF = (roundPoly base 9).eval (absQM31 pointF.val[9]!) := by
  unfold host_sumcheck.prove_sumcheck_folded_full
  obtain ⟨tables, hnew, hsz, hplen, habs_eq, hacc⟩ := folded_new_spec columns hcols
  simp only [hnew, bind_ok]
  have cplain : ∀ q ∈ tables.plain.val, CanonQM31 q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
    have hidx_lt : idx < 29 * 1024 := by omega
    have hlt_l : idx / 1024 < 29 := by omega
    have hlt_r : idx % 1024 < 1024 := Nat.mod_lt _ (by omega)
    have hidx_eq : idx / 1024 * 1024 + idx % 1024 = idx := by omega
    have hq_eq : tables.plain.val[idx] = (columns.val[idx / 1024]!).val[idx % 1024]! := by
      have h1 := hacc (idx / 1024) (idx % 1024) hlt_l hlt_r
      rw [hidx_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx] at h1
      exact h1
    rw [hq_eq]
    have hcl := hcols (idx / 1024) hlt_l
    have hlt_r' : idx % 1024 < (columns.val[idx / 1024]!).val.length := by omega
    apply ccols (idx / 1024) hlt_l
    rw [List.getElem!_eq_getElem?_getD (l := (columns.val[idx / 1024]!).val), List.getElem?_eq_getElem hlt_r']
    exact List.getElem_mem hlt_r'
  have htab0 : FoldedInv columns (fun _ => 0) 0 tables := by
    refine ⟨by rw [hsz]; rfl, hplen, cplain, ?_, by rw [habs_eq]; exact hplen, by rw [habs_eq]; exact cplain, ?_⟩
    · intro l hl i hi
      simp only [Nat.sub_zero, foldPrefix]
      change absQM31 tables.plain.val[l * 1024 + i]! = _
      rw [hacc l i hl hi]
    · intro l hl i hi
      simp only [Nat.sub_zero, foldPrefix, habs_eq]
      change absQM31 tables.plain.val[l * 1024 + i]! = _
      rw [hacc l i hl hi]
  have cpoint0 : ∀ c < 10, CanonQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val[c]! := by
    intro c hc
    have hval : (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val =
        List.replicate 10 aspis_core.field.QM31.ZERO := by
      simp [Array.repeat]
    rw [hval, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp [hc, qm31_zero_canon]
  exact prove_sumcheck_folded_full_loop_spec digest inst evalCompose hcompose hpoly columns hcols ccols
    hpc roundPoly hrp 10 transcript output compose tables (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
    initial_claim 0#u32 (fun _ => 0) (by simp) cpoint0 cclaim
    (fun c hc => by have : (0#u32).val = 0 := rfl; omega)
    (fun _ => htab0)
    (fun _ => eclaim)
    (fun h => by have : (0#u32).val = 0 := rfl; omega)
    hhon

#print axioms prove_sumcheck_folded_full_spec

end Pin3Fold
