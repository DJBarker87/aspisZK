import R2LS7InitialClaim
import R2LS7SumcheckRoundStep

/-!
# Stage 7 Step 2b: Ten Folded Sumcheck Rounds & Round-9 `ActivePole` Split (`R2LS7SumcheckRounds`)

Consumes `R2LS7InitialClaim` and `R2LS7SumcheckRoundStep` and proves `stage7_sumcheck_rounds_split`:
for every oracle `H`, from `Stage7Entry`, `proveSumcheckProgram` / `prove_sumcheck_folded` at
`(pub, c, eta, dc)` runs in exact lockstep with `sumcheckCode` across rounds `0..9` (rows `15..24`)
for THIS run's concrete `enc` vectors and sampled `alpha` challenges, and splits into:
1. `activePole`: round-9 `ActivePole` (`¬ NoActivePole finalPoint`), where `prove_sumcheck_folded`
   returns `ok (.Err .ActivePole, tr25, bytes24)` and `sc.2.cut = some (.extraMask 9)` with
   exact CPS oracle read and outcome equality; or
2. `accepted`: `NoActivePole pointF`, where `prove_sumcheck_folded` passes the terminal check and
   returns `ok (.Ok (pointF, runningF), tr25, bytes16)` with `sc.2.cut = none`, concrete `encs`
   for rows `15..24`, `q4ListToArray10 sc.2.cursor.alpha = pointF`, `tr25` at `next_row = 25#u8`,
   `bytes16` (`9181` bytes) equal to `bytes15` plus the 10 `framed4 2` records, and exact CPS
   oracle read and outcome equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis Polynomial
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (alloc.vec.Vec U8) := ⟨alloc.vec.Vec.new U8⟩

attribute [local irreducible] Pin3Redo.hostEvalCompose

/-! ## 1. Polynomial Step & U8/U32 Index Helpers -/

private theorem evalF_ext_s7
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (evalCompose : (Fin 3 → Fin 29 → Pin3Fold.QM31Exact) → (Fin 10 → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact)
    (z1 z2 : Nat → Pin3Fold.QM31Exact) (hz : ∀ k < 10, z1 k = z2 k) :
    evalCompose
      (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint z1 k))
      (fun idx => z1 idx.val) =
    evalCompose
      (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint z2 k))
      (fun idx => z2 idx.val) := by
  have hf1 : (fun k : Fin 3 => fun l : Fin 29 =>
      Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint z1 k)) =
      (fun k : Fin 3 => fun l : Fin 29 =>
      Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint z2 k)) := by
    funext k l
    apply Pin3Fold.mle_congr
    intro i hi
    match k with
    | ⟨0, _⟩ => exact hz i hi
    | ⟨1, _⟩ =>
      simp only [Pin3Fold.stmtPoint, Pin3Fold.succPoint, hi, ↓reduceIte, hz i hi]
      have hsc : ∀ d ≤ 10, Pin3Fold.succCarry 10 z1 d = Pin3Fold.succCarry 10 z2 d := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          simp only [Pin3Fold.succCarry, ih (by omega), hz (10 - 1 - d) (by omega)]
      rw [hsc (10 - 1 - i) (by omega)]
    | ⟨2, _⟩ =>
      simp only [Pin3Fold.stmtPoint, Pin3Fold.absorbedPoint]
      split_ifs <;> simp [hz i hi]
  have hf2 : (fun idx : Fin 10 => z1 idx.val) = (fun idx : Fin 10 => z2 idx.val) := by
    funext idx; exact hz idx.val idx.isLt
  rw [hf1, hf2]

private theorem roundPoly_step_boundary_s7
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → Pin3Fold.QM31Exact) → (Fin 10 → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact}
    {roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact}
    (hrp : Pin3Fold.RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → Pin3Fold.QM31Exact) (r : Nat) (hr : r < 9) (ch : Pin3Fold.QM31Exact) :
    (roundPoly (Function.update cs r ch) (r + 1)).eval 0 +
      (roundPoly (Function.update cs r ch) (r + 1)).eval 1 =
      (roundPoly cs r).eval ch := by
  let F : (Nat → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact := fun z =>
    evalCompose
      (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint z k))
      (fun idx => z idx.val)
  have hF_ext : ∀ z1 z2 : Nat → Pin3Fold.QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext_s7 columns evalCompose
  rw [hrp.eval_eq _ _ 0 (by omega), hrp.eval_eq _ _ 1 (by omega), hrp.eval_eq _ _ ch (by omega)]
  have h1 := Pin3Fold.roundCubeSum_step_boundary F (Function.update cs r ch) r hr hF_ext
  have hupd_r : Function.update cs r ch r = ch := by simp [Function.update]
  rw [hupd_r] at h1
  have h2 : Pin3Fold.roundCubeSum F (Function.update cs r ch) r ch =
      Pin3Fold.roundCubeSum F cs r ch := by
    unfold Pin3Fold.roundCubeSum
    apply Finset.sum_congr rfl
    intro a _
    apply hF_ext
    intro k _
    unfold Pin3Fold.samplePoint
    split_ifs with hlt <;> try rfl
    simp [Function.update, Nat.ne_of_lt hlt]
  exact h1.trans h2

private theorem roundPoly_terminal_s7
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → Pin3Fold.QM31Exact) → (Fin 10 → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact}
    {roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact}
    (hrp : Pin3Fold.RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → Pin3Fold.QM31Exact) (z : Nat → Pin3Fold.QM31Exact)
    (hpref : ∀ k < 9, cs k = z k) :
    (roundPoly cs 9).eval (z 9) =
      evalCompose
        (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
          (Pin3Fold.stmtPoint z k))
        (fun idx => z idx.val) := by
  let F : (Nat → Pin3Fold.QM31Exact) → Pin3Fold.QM31Exact := fun w =>
    evalCompose
      (fun k l => Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
        (Pin3Fold.stmtPoint w k))
      (fun idx => w idx.val)
  have hF_ext : ∀ z1 z2 : Nat → Pin3Fold.QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext_s7 columns evalCompose
  rw [hrp.eval_eq cs 9 (z 9) (by omega)]
  have h1 := Pin3Fold.roundCubeSum_terminal F z hF_ext
  have h2 : Pin3Fold.roundCubeSum F cs 9 (z 9) = Pin3Fold.roundCubeSum F z 9 (z 9) := by
    unfold Pin3Fold.roundCubeSum
    apply Finset.sum_congr rfl
    intro a _
    apply hF_ext
    intro k _
    unfold Pin3Fold.samplePoint
    split_ifs with hlt <;> try rfl
    exact hpref k hlt
  exact h2.trans h1

private theorem u8_next_row_succ_s7 (round : U32) (hr : round.val < 9) :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) 1#u8 =
      U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
  apply UScalar.eq_of_val_eq
  have hr1 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
    Pin3Fold.u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
  have h1 := u8_sumcheck_row_val_s7 round (by omega)
  have h2 := u8_sumcheck_row_val_s7 (U32.wrapping_add round 1#u32) (by rw [hr1]; omega)
  have h1u : (1#u8).val = 1 := rfl
  have h256 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  rw [U8.wrapping_add_val_eq, h1, h1u, h2, hr1, UScalar.size_def, h256]
  omega

private theorem u8_row24_succ_25_s7 :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32)) 1#u8 = 25#u8 := by
  apply UScalar.eq_of_val_eq
  have h1 := u8_sumcheck_row_val_s7 9#u32 (by change 9 < 10; omega)
  have h9 : (9#u32).val = 9 := rfl
  have h1u : (1#u8).val = 1 := rfl
  have h25 : (25#u8).val = 25 := rfl
  have h256 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  rw [U8.wrapping_add_val_eq, h1, h9, h1u, h25, UScalar.size_def, h256]

private def dummyGuardPayloadS7 : PTOP.GuardModel.Public Unit where
  order := PTOP.TracePhysP.coefficientChart
  first := PTOP.R2L.C.earlyFirst
  inactive := ∅
  alpha := fun _ => 0
  shift := fun _ x => x
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := algebraMap FieldInstance54.QM31 FieldInstance54.WideE
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  node := fun _ => 0
  queries := fun _ => 0
  cx := fun _ => 0
  cy := fun _ => 0
  lx := fun _ => 0
  ly := fun _ => 0
  nodes := fun _ => 0
  w := fun _ _ => 0
  challenge := ()
  eta := 0

/-! ## 2. Rounds 0..8 Unconditional Prefix Induction -/

private theorem sumcheck_rounds_0_to_8_step
    (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ q ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 q)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (hcomp_const :
      let sp := Compile.semanticView (I3.publicOf32 payment compiled)
      let compose := (I3.publicOf32 payment compiled, c, eta, dc)
      Pin3Fold.ComposeSpec (Pin3Con.constComposeInst realComposeInst compose)
        (Pin3Redo.hostEvalCompose sp c eta dc))
    (semSucc : Semantic.Success)
    (H : Hash) (x : Public) :
    let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    let cols4 := (columns, dc, c, eta)
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let compose := (I3.publicOf32 payment compiled, c, eta, dc)
    ∀ (n : Nat) (round : U32) (cur : Cursor4) (output : alloc.vec.Vec U8)
      (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31),
      round.val + n = 9 →
      cur.alpha.length = round.val →
      output.val.length + 901 * (n + 1) ≤ Usize.max →
      (∀ i < 10, Pin3Fold.CanonQM31 point.val[i]!) →
      (∀ i < round.val, point.val[i]! = q4ToQM31 (cur.alpha[i]!)) →
      Pin3Fold.CanonQM31 running →
      qm31ToQ4 running = cur.running →
      Pin3Fold.FoldedInv columns
        (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero)))
        round.val tables →
      Pin3Fold.absQM31 running =
        (Pin3Redo.hostRoundPoly sp columns c eta dc
          (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))) round.val).eval 0 +
        (Pin3Redo.hostRoundPoly sp columns c eta dc
          (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))) round.val).eval 1 →
      ∃ (cur9 : Cursor4) (output9 : alloc.vec.Vec U8) (tables9 : host_sumcheck.Folded)
        (point9 : Array aspis_core.field.QM31 10#usize) (running9 : aspis_core.field.QM31)
        (rows08 : List Row4) (encs08 : List (alloc.vec.Vec U8)),
        cur9.alpha.length = 9 ∧
        output9.val.length = output.val.length + 901 * n ∧
        output9.val.map sourceByte =
          output.val.map sourceByte ++ rows08.flatMap (fun z => framed4 2 z.payload) ∧
        rows08.length = n ∧
        encs08.length = n ∧
        (∀ k < n, ∃ rk ek,
          rows08[k]? = some rk ∧
          encs08[k]? = some ek ∧
          rk.row = 15 + round.val + k ∧
          rk.tag = 2 ∧
          rk.payload = ek.val.map sourceByte ∧
          ek.val.length = 896) ∧
        (∀ i < 10, Pin3Fold.CanonQM31 point9.val[i]!) ∧
        (∀ i < 9, point9.val[i]! = q4ToQM31 (cur9.alpha[i]!)) ∧
        Pin3Fold.CanonQM31 running9 ∧
        qm31ToQ4 running9 = cur9.running ∧
        Pin3Fold.FoldedInv columns
          (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur9.alpha.getD i Semantic.zero)))
          9 tables9 ∧
        Pin3Fold.absQM31 running9 =
          (Pin3Redo.hostRoundPoly sp columns c eta dc
            (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur9.alpha.getD i Semantic.zero))) 9).eval 0 +
          (Pin3Redo.hostRoundPoly sp columns c eta dc
            (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur9.alpha.getD i Semantic.zero))) 9).eval 1 ∧
        (∀ (o9 : SumResult4),
          SumPath4 a4 cols4 semSucc x H 1 9 cur9 o9 →
          SumPath4 a4 cols4 semSucc x H (n + 1) round.val cur
            { o9 with rows := rows08 ++ o9.rows }) ∧
        (∀ {A : Type} (next :
            (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
              r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
              RealComposeClosureType → Program Bytes State (Result A)),
          AspisV8R19.MemoizedProgramLaw.eval H
            (proveSumcheckFoldedLoopProgram realComposeInst (n + 1)
              { state := sourceState cur.state, hash := H,
                next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round) }
              output columns compose tables point running round next) =
            (rows08.flatMap (fun z => z.reads x) ++
              (AspisV8R19.MemoizedProgramLaw.eval H
                (proveSumcheckFoldedLoopProgram realComposeInst 1
                  { state := sourceState cur9.state, hash := H,
                    next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32) }
                  output9 columns compose tables9 point9 running9 9#u32 next)).1,
             (AspisV8R19.MemoizedProgramLaw.eval H
                (proveSumcheckFoldedLoopProgram realComposeInst 1
                  { state := sourceState cur9.state, hash := H,
                    next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32) }
                  output9 columns compose tables9 point9 running9 9#u32 next)).2)) := by
  dsimp only
  set a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  set cols4 := (columns, dc, c, eta)
  set sp := Compile.semanticView (I3.publicOf32 payment compiled)
  set compose := (I3.publicOf32 payment compiled, c, eta, dc)
  intro n
  induction n with
  | zero =>
    intro round cur output tables point running hrn halpha hfit cpoint hpt_a crun hrun_q4 htab hrun_e
    have hr9_val : round.val = 9 := by omega
    have hr9_eq : round = 9#u32 := UScalar.eq_of_val_eq hr9_val
    subst hr9_eq
    refine ⟨cur, output, tables, point, running, [], [], halpha, by simp, by simp, rfl, rfl,
      fun _ hk => absurd hk (by omega), cpoint, hpt_a, crun, hrun_q4, htab, hrun_e,
      fun o9 hpath => by simpa using hpath, ?_⟩
    intro A next
    simp
  | succ m ih =>
    intro round cur output tables point running hrn halpha hfit cpoint hpt_a crun hrun_q4 htab hrun_e
    have hr9 : round.val < 9 := by omega
    have hr10 : round.val < 10 := by omega
    have hr_lt9u : round < 9#u32 := hr9
    let cs : Nat → Pin3Fold.QM31Exact :=
      fun i => Pin3Fold.absQM31 (q4ToQM31 (cur.alpha.getD i Semantic.zero))
    have hpref_cs : ∀ i < round.val, Pin3Fold.absQM31 point.val[i]! = cs i := by
      intro i hi
      have hi_a : i < cur.alpha.length := by omega
      rw [hpt_a i hi]
      simp only [cs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_a,
        getElem!_pos cur.alpha i hi_a]
      rfl
    have ccols' : ∀ l < 29, ∀ q ∈ (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _
        columns.val l).val, Pin3Fold.CanonQM31 q := by
      intro l hl
      have hl' : l < columns.val.length := by rw [columns.property]; exact hl
      have h1 := ccols l hl
      simp only [getElem!_def, List.getElem?_eq_getElem hl', Option.getD_some] at h1 ⊢
      exact h1
    obtain ⟨vals, pointMid, composeMid, hrv_const, cpMid, hpMid_pt, cvals, avals⟩ :=
      Pin3Fold.folded_round_values_spec (Pin3Con.constComposeInst realComposeInst compose)
        (Pin3Redo.hostEvalCompose sp c eta dc) hcomp_const tables columns hcols ccols'
        cs point cpoint round hr10 hpref_cs htab compose
    obtain ⟨hrv_real, hcompMid⟩ :=
      folded_round_values_real_of_const_s7 compose tables columns point round
        (.Ok vals, pointMid, composeMid) hrv_const
    dsimp only at hcompMid
    subst hcompMid
    have hpMid_a : ∀ i < round.val, pointMid.val[i]! = q4ToQM31 (cur.alpha[i]!) := by
      intro i hi; rw [hpMid_pt i hi, hpt_a i hi]
    have hrp := Pin3Redo.round_poly_spec sp columns c eta dc
    have hvals_P : ∀ j : Nat, j < 28 →
        Pin3Fold.absQM31 vals.val[j]! =
          (Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val).eval (j : Pin3Fold.QM31Exact) := by
      intro j hj
      rw [avals j hj, hrp.eval_eq cs round.val (j : Pin3Fold.QM31Exact) hr10]
    obtain ⟨coeffs, q_bnd, wv, enc, wire, chal, tr1, point1,
      hinterp, hbnd, hne_false, hbnd_model, hwv, henc, henc_len, henc_model, hz_pay,
      hrec, hwire_len, hwire_framed, hsem_ok, hsem_cps, htr1_eq,
      cchal, hchal_to_q4, hq4_to_chal, hupd, cp1, hp1_alpha, hcs_upd, hpass⟩ :=
      s57Arith4_round_common_step platform payment compiled noised_c1 mask_only d_arr g_arr
        columns dc c eta H x round hr10 cur halpha output running crun hrun_q4
        vals cvals pointMid cpMid hpMid_a hvals_P hrun_e
    have hchk_ok : prover.check_extra_mask_challenges round point1 = ok (.Ok ()) :=
      Pin3Con.check_extra_mask_challenges_ok_of_noActivePole round point1
        (fun h9_eq => absurd (congrArg UScalar.val h9_eq) (by change round.val ≠ 9; omega))
    have hfit0 : output.val.length + 901 ≤ Usize.max := by omega
    obtain ⟨output1, running1, hhon, hout1_len, hout1_bytes, hfin_ok, hfin_cps,
      crun1, arun1, hrun1_q4⟩ := hpass hchk_ok hfit0
    -- Use `Pin3Fold.prove_folded_round_spec` + `prove_folded_round_real_of_const_s7` to get `tables1` and `FoldedInv`
    set row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
    set tr := ({ state := sourceState cur.state, hash := H, next_row := row } :
      r1_wire.SemanticTranscript Hash)
    obtain ⟨out_ext, hout_ext, _⟩ :=
      Pin3Con.vec_extend_u8_total output (alloc.vec.Vec.deref wire)
        (by simpa [alloc.vec.Vec.deref, hwire_len] using hfit0)
    obtain ⟨runningOut, tables1, pointOut, composeOut, hpr_const, _, _, _, _, _, _, htab1_fn⟩ :=
      Pin3Fold.prove_folded_round_spec oracleDigest
        (Pin3Con.constComposeInst realComposeInst compose)
        (Pin3Redo.hostEvalCompose sp c eta dc) hcomp_const (Pin3Redo.poly_ops_spec platform)
        tr output tables columns hcols ccols' cs point cpoint running crun round hr10
        hpref_cs htab compose (Pin3Redo.hostRoundPoly sp columns c eta dc cs round.val)
        (hrp.deg cs round.val hr10)
        (fun j _ => hrp.eval_eq cs round.val (j : Pin3Fold.QM31Exact) hr10) hrun_e
        tr1 out_ext chal
        (fun v' pt' cf' cv' av' _ _ hi' => by
          have hv_eq : v' = vals := by
            apply Aeneas.Std.Array.ext
            apply List.ext_getElem
            · simp [v'.property, vals.property]
            · intro j hj1 hj2
              have hj28 : j < 28 := by simpa [vals.property] using hj2
              rw [← getElem!_pos v'.val j hj1, ← getElem!_pos vals.val j hj2]
              exact canon_qm31_eq_of_abs_eq (cv' j hj28) (cvals j hj28)
                ((av' j hj28).trans (hvals_P j hj28).symm)
          subst v'
          have hcf_eq : cf' = coeffs := Result.ok_injective (hi'.symm.trans hinterp)
          subst cf'
          refine ⟨wv, enc, wire, hwv, henc, hrec, hsem_ok, cchal, ?_, hout_ext⟩
          intro pt1' _
          exact Pin3Con.check_extra_mask_challenges_ok_of_noActivePole round pt1'
            (fun h9_eq => absurd (congrArg UScalar.val h9_eq) (by change round.val ≠ 9; omega)))
    obtain ⟨hpr_real, _⟩ := prove_folded_round_real_of_const_s7 compose tr output tables columns
      point running round (.Ok runningOut, tr1, out_ext, tables1, pointOut, composeOut) hpr_const
    -- Invert `hpr_real` to extract `Array.index_usize` and `Folded.fold` at `(point1, tables1)`
    have hfold_steps :
        runningOut = running1 ∧ pointOut = point1 ∧ out_ext = output1 ∧
        ∃ q_idx,
          Array.index_usize point1 (UScalar.cast .Usize round) = ok q_idx ∧
          host_sumcheck.Folded.fold tables round q_idx = ok tables1 := by
      unfold host_sumcheck.prove_folded_round at hpr_real
      obtain ⟨⟨r0, ptM, compM⟩, hrv0, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      have hinj0 := Result.ok_injective (hrv0.symm.trans hrv_real)
      cases hinj0
      obtain ⟨cf0, hcf0, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      cases Result.ok_injective hcf0
      obtain ⟨⟨rF, trF, outF, ptF⟩, hfinF, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      have hinjF := Result.ok_injective (hfinF.symm.trans hfin_ok)
      cases hinjF
      obtain ⟨cf1, hcf1, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      cases Result.ok_injective hcf1
      simp only [hr_lt9u, ↓reduceIte, lift, bind_ok] at hpr_real
      obtain ⟨q_idx, hq_idx, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      obtain ⟨tab_out, htab_out, hpr_real⟩ := I1.bind_returns _ _ _ hpr_real
      have hinj := Result.ok_injective hpr_real
      have hr_eq : runningOut = running1 := by
        have h1 := congrArg Prod.fst hinj; simpa using h1.symm
      have ho_eq : out_ext = output1 := (congrArg (fun p => p.2.2.1) hinj).symm
      have ht_eq : tab_out = tables1 := congrArg (fun p => p.2.2.2.1) hinj
      have hp_eq : pointOut = point1 := (congrArg (fun p => p.2.2.2.2.1) hinj).symm
      subst ht_eq
      exact ⟨hr_eq, hp_eq, ho_eq, q_idx, hq_idx, htab_out⟩
    obtain ⟨hrunOut_eq, hptOut_eq, _, q_idx, hq_idx, hfold_ok⟩ := hfold_steps
    subst runningOut pointOut
    -- Step to round `round1 := round + 1`
    set v := roundPolynomial4 a4 cols4 cur round.val
    set z := rowAnswers4 x H cur.state (15 + round.val) 2 (a4.encodeRound v).1
    set cur1 := acceptedRound4 a4 cur v z
    set round1 := U32.wrapping_add round 1#u32
    have hr1_val : round1.val = round.val + 1 :=
      Pin3Fold.u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
    have hcur1_alpha : cur1.alpha.length = round1.val := by
      simp [cur1, acceptedRound4, challenged4, halpha, hr1_val]
    have hfit1 : output1.val.length + 901 * (m + 1) ≤ Usize.max := by
      rw [hout1_len]; omega
    have htab1 : Pin3Fold.FoldedInv columns
        (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur1.alpha.getD i Semantic.zero)))
        round1.val tables1 := by
      have ht := htab1_fn hr9
      rw [hcs_upd, ← hr1_val] at ht
      exact ht
    have hrun1_e :
        Pin3Fold.absQM31 running1 =
          (Pin3Redo.hostRoundPoly sp columns c eta dc
            (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur1.alpha.getD i Semantic.zero))) round1.val).eval 0 +
          (Pin3Redo.hostRoundPoly sp columns c eta dc
            (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur1.alpha.getD i Semantic.zero))) round1.val).eval 1 := by
      have hstep_b := roundPoly_step_boundary_s7 hrp cs round.val hr9 (Pin3Fold.absQM31 chal)
      rw [arun1, ← hstep_b, hcs_upd, hr1_val]
      rfl
    have hp1_a1 : ∀ i < round1.val, point1.val[i]! = q4ToQM31 (cur1.alpha[i]!) := by
      rw [hr1_val]; exact hp1_alpha
    obtain ⟨cur9, output9, tables9, point9, running9, rows_tail, encs_tail,
      hcur9_a, hout9_len, hout9_bytes, hrows_len, hencs_len, hrows_spec,
      cp9, hp9_a, crun9, hrun9_q4, htab9, hrun9_e, hpath_tail, hcps_tail⟩ :=
      ih round1 cur1 output1 tables1 point1 running1 (by rw [hr1_val]; omega)
        hcur1_alpha hfit1 cp1 hp1_a1 crun1 hrun1_q4 htab1 hrun1_e
    refine ⟨cur9, output9, tables9, point9, running9, z :: rows_tail, enc :: encs_tail,
      hcur9_a, ?_, ?_, ?_, ?_, ?_, cp9, hp9_a, crun9, hrun9_q4, htab9, hrun9_e, ?_, ?_⟩
    · rw [hout9_len, hout1_len]; ring
    · rw [hout9_bytes, hout1_bytes, List.flatMap_cons, List.append_assoc]
    · simp [hrows_len]
    · simp [hencs_len]
    · intro k hk
      cases k with
      | zero =>
        exact ⟨z, enc, rfl, rfl, by simp [z, rowAnswers4], rfl, hz_pay, henc_len⟩
      | succ k' =>
        have hk' : k' < m := by omega
        obtain ⟨rk, ek, hrk, hek, h1, h2, h3, h4⟩ := hrows_spec k' hk'
        exact ⟨rk, ek, hrk, hek, by rw [h1, hr1_val]; omega, h2, h3, h4⟩
    · intro o9 hpath9
      have hextra_ok : a4.extraMaskOk round.val (cur.alpha ++ [z.challenge]) = true := by
        simp [a4, s57Arith4, show round.val ≠ 9 by omega]
      have ht := hpath_tail o9 hpath9
      rw [hr1_val] at ht
      exact SumPath4.next (m + 1) round.val cur { o9 with rows := rows_tail ++ o9.rows }
        hbnd_model hextra_ok ht
    · intro A next
      have htr1_next : tr1 = { state := sourceState cur1.state, hash := H,
                               next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round1) } := by
        rw [htr1_eq, u8_next_row_succ_s7 round hr9]
        rfl
      change AspisV8R19.MemoizedProgramLaw.eval H
        (proveFoldedRoundProgram realComposeInst tr output tables columns point running round compose _) = _
      unfold proveFoldedRoundProgram
      simp only [hrv_real, result_program_ok]
      rw [hfin_cps]
      simp only [hr_lt9u, ↓reduceIte, hq_idx, hfold_ok, result_program_ok]
      rw [htr1_next]
      have hrec_cps := hcps_tail next
      rw [congrArg Prod.fst hrec_cps, congrArg Prod.snd hrec_cps]
      simp [List.flatMap_cons, List.append_assoc]

/-! ## 3. Complete 10-Round Split Proposition & Main Theorem -/

/-- Exact two-branch outcome of Stage 7's 10 folded sumcheck rounds (`proveSumcheckProgram` /
`prove_sumcheck_folded` vs `sumcheckCode`). -/
def Stage7SumcheckSplit
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (semSucc : Semantic.Success) : Prop :=
  let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  let cols4 := (columns, dc, c, eta)
  let compose := (I3.publicOf32 payment compiled, c, eta, dc)
  let sc := AspisV8R19.MemoizedProgramLaw.eval H
    (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
  (∃ (finalPoint : Array aspis_core.field.QM31 10#usize)
     (tr25 : r1_wire.SemanticTranscript Hash)
     (bytes24 : alloc.vec.Vec U8),
    ¬ Pin3Con.NoActivePole finalPoint ∧
    host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15 initial_claim
      columns compose = ok (.Err r1_wire.Error.ActivePole, tr25, bytes24) ∧
    (∀ {A : Type} (next :
        (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
          Program Bytes State (Result A)),
      AspisV8R19.MemoizedProgramLaw.eval H
        (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns compose next) =
        (sc.1 ++ (AspisV8R19.MemoizedProgramLaw.eval H
          (next (.Err r1_wire.Error.ActivePole, tr25, bytes24))).1,
         (AspisV8R19.MemoizedProgramLaw.eval H
          (next (.Err r1_wire.Error.ActivePole, tr25, bytes24))).2)) ∧
    sc.2.cut = some (.extraMask 9)) ∨
  (∃ (pointF : Array aspis_core.field.QM31 10#usize)
     (runningF : aspis_core.field.QM31)
     (tr25 : r1_wire.SemanticTranscript Hash)
     (bytes16 : alloc.vec.Vec U8)
     (encs : Fin 10 → alloc.vec.Vec U8),
    Pin3Con.NoActivePole pointF ∧
    host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15 initial_claim
      columns compose = ok (.Ok (pointF, runningF), tr25, bytes16) ∧
    (∀ {A : Type} (next :
        (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
          Program Bytes State (Result A)),
      AspisV8R19.MemoizedProgramLaw.eval H
        (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns compose next) =
        (sc.1 ++ (AspisV8R19.MemoizedProgramLaw.eval H
          (next (.Ok (pointF, runningF), tr25, bytes16))).1,
         (AspisV8R19.MemoizedProgramLaw.eval H
          (next (.Ok (pointF, runningF), tr25, bytes16))).2)) ∧
    sc.2.cut = none ∧
    sc.2.rows.length = 10 ∧
    (∀ i : Fin 10, ∃ rk : Row4,
      sc.2.rows[i.val]? = some rk ∧
      rk.row = 15 + i.val ∧
      rk.tag = 2 ∧
      rk.payload = (encs i).val.map sourceByte ∧
      (encs i).val.length = 896) ∧
    sc.2.cursor.alpha.length = 10 ∧
    q4ListToArray10 sc.2.cursor.alpha = pointF ∧
    (∀ i < 10, Pin3Fold.CanonQM31 pointF.val[i]!) ∧
    (∀ i : Fin 10, qm31EqQ4 pointF.val[i.val]! (sc.2.cursor.alpha[i.val]!)) ∧
    tr25 = { state := sourceState sc.2.cursor.state, hash := H, next_row := 25#u8 } ∧
    bytes16.val.length = 9181 ∧
    bytes16.val.map sourceByte =
      bytes15.val.map sourceByte ++
        sc.2.rows.flatMap (fun r => framed4 2 r.payload))

/-- Main Stage-7 sumcheck step theorem: executes all 10 folded sumcheck rounds from `Stage7Entry`
and splits unconditionally into `Stage7SumcheckSplit.activePole` or `Stage7SumcheckSplit.accepted`. -/
theorem stage7_sumcheck_rounds_split
    (R : GuardLibraryRows2)
    (mapRow : I3.StdArrayMapPointwise19)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt64 : StdOptionEqU64)
    (hAny : StdIteratorAnyRangeUsize)
    (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    (returned : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    {H : Hash} {a : Nat} {c0 : Coins} {store0 : Store} {hist0 : History}
    {prior : List EEvent} {H_call : Hash} {n_pre : Nat} {helper : Semantic.Helper}
    {c : aspis_core.state_only_prefix.r0.Challenges} {eta : aspis_core.field.QM31}
    {bytes15 : alloc.vec.Vec U8} {backend2 : prover.Backend Hash}
    {tr15 : r1_wire.SemanticTranscript Hash}
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {initial_claim : aspis_core.field.QM31}
    {val val10 : Array U8 32#usize} {semSucc : Semantic.Success}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hframe23 : I3.MaskFrame23 noised_c1 compiled)
    (hframeCopy : I3.MaskFrameCopy27 noised_c1 compiled)
    (hframePartial : I3.MaskFramePartial noised_c1 compiled)
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      c eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc) :
    Stage7SumcheckSplit H payment compiled noised_c1 mask_only d_arr g_arr columns dc c eta
      tr15 bytes15 initial_claim semSucc := by
  have platform : I1.PlatformWord64 := R.toPlatform
  set pub := I3.publicOf32 payment compiled
  set x := Compile.sourcePublic pub
  set sp := Compile.semanticView pub
  set a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  set cols4 := (columns, dc, c, eta)
  set compose := (pub, c, eta, dc)
  -- Gather setup facts from `R2LS7PrefixPayloads` and `R2LS7InitialClaim`
  obtain ⟨cclaim, eclaim⟩ := stage7_initial_claim_eval_eq R htz
    returned hst hEntry hframe23 hframeCopy hframePartial h7
  obtain ⟨hb15_len, hfit15⟩ := stage7_bytes15_len_and_fit platform h7.bytes15_eq
  let m4_dummy : Material4 := ⟨x, 2, default, ready, semSucc⟩
  obtain ⟨_, hinit_q4, clambda, cchi, ctheta, cmu, czc, ceta, cdc, hcols, _, ccols⟩ :=
    stage7_arith4_columns_and_initial_eq platform hst hEntry h7 m4_dummy rfl
  obtain ⟨cpub, ca_sp, cw_sp⟩ :=
    digest_public_canonical_s7_of_compile_return32 platform payment compiled returned
  have hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp :=
    Compile.semantic_payment payment compiled
  have hvalid : Pin3Con.ValidSemanticPublic sp :=
    valid_semantic_public_of_compile_return32 platform hmap hopt64 payment compiled returned
  have hcomp_at : Pin3Redo.ComposeSpecAt realComposeInst compose (Pin3Redo.hostEvalCompose sp c eta dc) :=
    Pin3Con.host_compose_spec_at_discharged oracleDigest realHelperFnOnceInst realBackendCommitments
      pub c eta dc platform mapRow hmap hclone hco htz sp cpub hsp hvalid
      clambda cchi ctheta cmu czc ceta cdc ca_sp cw_sp
  have hcomp_const : Pin3Fold.ComposeSpec (Pin3Con.constComposeInst realComposeInst compose)
      (Pin3Redo.hostEvalCompose sp c eta dc) :=
    Pin3Con.compose_spec_constCompose realComposeInst compose
      (Pin3Redo.hostEvalCompose sp c eta dc) hcomp_at
  -- Initialize `full_columns` and `Folded.new`
  have hfull_cols : host_sumcheck.full_columns columns = ok true :=
    Pin3Fold.full_columns_true columns hcols
  obtain ⟨tables0, hnew0, hsz0, hplen0, habs0, hacc0⟩ := Pin3Fold.folded_new_spec columns hcols
  have ccols' : ∀ l < 29, ∀ q ∈ (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _
      columns.val l).val, Pin3Fold.CanonQM31 q := by
    intro l hl
    have hl' : l < columns.val.length := by rw [columns.property]; exact hl
    have h1 := ccols l hl
    simp only [getElem!_def, List.getElem?_eq_getElem hl', Option.getD_some] at h1 ⊢
    exact h1
  have cplain0 : ∀ q ∈ tables0.plain.val, Pin3Fold.CanonQM31 q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
    have hidx_lt : idx < 29 * 1024 := by omega
    have hlt_l : idx / 1024 < 29 := by omega
    have hlt_r : idx % 1024 < 1024 := Nat.mod_lt _ (by omega)
    have hidx_eq : idx / 1024 * 1024 + idx % 1024 = idx := by omega
    have hq_eq : tables0.plain.val[idx] = (columns.val[idx / 1024]!).val[idx % 1024]! := by
      have h1 := hacc0 (idx / 1024) (idx % 1024) hlt_l hlt_r
      rw [hidx_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx] at h1
      exact h1
    rw [hq_eq]
    have hcl := hcols (idx / 1024) hlt_l
    have hlt_r' : idx % 1024 < (columns.val[idx / 1024]!).val.length := by omega
    apply ccols (idx / 1024) hlt_l
    rw [List.getElem!_eq_getElem?_getD (l := (columns.val[idx / 1024]!).val),
        List.getElem?_eq_getElem hlt_r']
    exact List.getElem_mem hlt_r'
  set cur0 := initialCursor4 a4 cols4 semSucc
  have hz_zero : q4ToQM31 Semantic.zero = aspis_core.field.QM31.ZERO := by
    unfold q4ToQM31 f4ToM31 Semantic.zero aspis_core.field.QM31.ZERO
    simp only [aspis_core.field.QM31.mk.injEq, aspis_core.field.CM31.mk.injEq]
    exact ⟨⟨UScalar.eq_of_val_eq rfl, UScalar.eq_of_val_eq rfl⟩,
           ⟨UScalar.eq_of_val_eq rfl, UScalar.eq_of_val_eq rfl⟩⟩
  have hcs0_eq : (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur0.alpha.getD i Semantic.zero))) =
      (fun _ => (0 : Pin3Fold.QM31Exact)) := by
    funext i
    change Pin3Fold.absQM31 (q4ToQM31 Semantic.zero) = 0
    rw [hz_zero]
    unfold aspis_core.field.QM31.ZERO
    ext <;> simp [Pin3Fold.absQM31, Pin3Fold.absCM31, Pin3Fold.absM31,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  have htab0 : Pin3Fold.FoldedInv columns
      (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur0.alpha.getD i Semantic.zero))) 0 tables0 := by
    rw [hcs0_eq]
    refine ⟨by rw [hsz0]; rfl, hplen0, cplain0, ?_, by rw [habs0]; exact hplen0,
      by rw [habs0]; exact cplain0, ?_⟩
    · intro l hl i hi
      simp only [Nat.sub_zero, Pin3Fold.foldPrefix]
      change Pin3Fold.absQM31 tables0.plain.val[l * 1024 + i]! = _
      rw [hacc0 l i hl hi]
    · intro l hl i hi
      rw [habs0]
      simp only [Nat.sub_zero, Pin3Fold.foldPrefix]
      change Pin3Fold.absQM31 tables0.plain.val[l * 1024 + i]! = _
      rw [hacc0 l i hl hi]
  set point0 := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  have cpoint0 : ∀ i < 10, Pin3Fold.CanonQM31 point0.val[i]! := by
    intro i hi
    have h10v : (10#usize).val = 10 := rfl
    have hlen : point0.val.length = 10 := by simp [h10v]
    rw [getElem!_pos point0.val i (by omega)]
    have hval : point0.val = List.replicate 10 aspis_core.field.QM31.ZERO := by
      simp [point0, Array.repeat, h10v]
    simp only [hval, List.getElem_replicate, ← hz_zero]
    exact q4ToQM31_canon Semantic.zero
  have hrun0_e : Pin3Fold.absQM31 initial_claim =
      (Pin3Redo.hostRoundPoly sp columns c eta dc
        (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur0.alpha.getD i Semantic.zero))) (0#u32).val).eval 0 +
      (Pin3Redo.hostRoundPoly sp columns c eta dc
        (fun i => Pin3Fold.absQM31 (q4ToQM31 (cur0.alpha.getD i Semantic.zero))) (0#u32).val).eval 1 := by
    have h0v : (0#u32).val = 0 := rfl
    rw [hcs0_eq, h0v]
    exact eclaim
  -- Run rounds 0..8 (`n = 9`, `round = 0#u32`)
  obtain ⟨cur9, output9, tables9, point9, running9, rows08, encs08,
    hcur9_a, hout9_len, hout9_bytes, hrows08_len, hencs08_len, hrows08_spec,
    cp9, hp9_a, crun9, hrun9_q4, htab9, hrun9_e, hpath08, hcps08⟩ :=
    sumcheck_rounds_0_to_8_step platform payment compiled noised_c1 mask_only d_arr g_arr
      columns hcols ccols dc c eta hcomp_const semSucc H x
      9 0#u32 cur0 bytes15 tables0 point0 initial_claim
      (by change 0 + 9 = 9; omega) rfl (by omega) cpoint0
      (fun i hi => absurd hi (by change ¬ i < 0; omega))
      cclaim hinit_q4 htab0 hrun0_e
  -- Execute round 9 (`9#u32`) common prefix
  have h9v : (9#u32).val = 9 := rfl
  have hr9_lt10 : (9#u32).val < 10 := by rw [h9v]; omega
  set cs9 : Nat → Pin3Fold.QM31Exact :=
    fun i => Pin3Fold.absQM31 (q4ToQM31 (cur9.alpha.getD i Semantic.zero))
  have hpref_cs9 : ∀ i < (9#u32).val, Pin3Fold.absQM31 point9.val[i]! = cs9 i := by
    intro i hi
    rw [h9v] at hi
    have hi_a : i < cur9.alpha.length := by omega
    rw [hp9_a i hi]
    simp only [cs9, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_a,
      getElem!_pos cur9.alpha i hi_a]
    rfl
  obtain ⟨vals9, pointMid9, composeMid9, hrv9_const, cpMid9, hpMid9_pt, cvals9, avals9⟩ :=
    Pin3Fold.folded_round_values_spec (Pin3Con.constComposeInst realComposeInst compose)
      (Pin3Redo.hostEvalCompose sp c eta dc) hcomp_const tables9 columns hcols ccols'
      cs9 point9 cp9 9#u32 hr9_lt10 hpref_cs9 (by rw [h9v]; exact htab9) compose
  obtain ⟨hrv9_real, hcompMid9⟩ :=
    folded_round_values_real_of_const_s7 compose tables9 columns point9 9#u32
      (.Ok vals9, pointMid9, composeMid9) hrv9_const
  dsimp only at hcompMid9
  subst hcompMid9
  have hpMid9_a : ∀ i < (9#u32).val, pointMid9.val[i]! = q4ToQM31 (cur9.alpha[i]!) := by
    intro i hi; rw [hpMid9_pt i hi, hp9_a i (by rw [h9v] at hi; exact hi)]
  have hrp := Pin3Redo.round_poly_spec sp columns c eta dc
  have hvals9_P : ∀ j : Nat, j < 28 →
      Pin3Fold.absQM31 vals9.val[j]! =
        (Pin3Redo.hostRoundPoly sp columns c eta dc cs9 (9#u32).val).eval (j : Pin3Fold.QM31Exact) := by
    intro j hj
    rw [avals9 j hj, hrp.eval_eq cs9 (9#u32).val (j : Pin3Fold.QM31Exact) hr9_lt10]
  obtain ⟨coeffs9, q_bnd9, wv9, enc9, wire9, chal9, tr25, point10,
    hinterp9, hbnd9, hne_false9, hbnd_model9, hwv9, henc9, henc9_len, henc_model9, hz9_pay,
    hrec9, hwire9_len, hwire9_framed, hsem9_ok, hsem9_cps, htr25_eq_raw,
    cchal9, hchal9_to_q4, hq4_to_chal9, hupd9, cp10, hp10_alpha, hcs9_upd, hpass9⟩ :=
    s57Arith4_round_common_step platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc c eta H x 9#u32 hr9_lt10 cur9 (by rw [h9v]; exact hcur9_a)
      output9 running9 crun9 hrun9_q4 vals9 cvals9 pointMid9 cpMid9 hpMid9_a hvals9_P
      (by rw [h9v]; exact hrun9_e)
  set v9 := roundPolynomial4 a4 cols4 cur9 (9#u32).val
  set z9 := rowAnswers4 x H cur9.state (15 + (9#u32).val) 2 (a4.encodeRound v9).1
  have htr25_eq : tr25 = { state := sourceState z9.advanced, hash := H, next_row := 25#u8 } := by
    rw [htr25_eq_raw, u8_row24_succ_25_s7]
  set alpha10 := cur9.alpha ++ [z9.challenge]
  have halpha10_len : alpha10.length = 10 := by simp [alpha10, hcur9_a]
  have hpt10_eq_q4 : ∀ i : Fin 10, qm31EqQ4 point10.val[i.val]! (alpha10[i.val]!) := by
    intro i
    have hp := hp10_alpha i.val (by rw [h9v]; exact i.isLt)
    change point10.val[i.val]! = q4ToQM31 (alpha10[i.val]!) at hp
    rw [hp]
    set q := alpha10[i.val]!
    exact ⟨by simp [q4ToQM31, f4ToM31_val], by simp [q4ToQM31, f4ToM31_val],
           by simp [q4ToQM31, f4ToM31_val], by simp [q4ToQM31, f4ToM31_val]⟩
  have hq4_arr10 : q4ListToArray10 alpha10 = point10 :=
    q4ListToArray10_of_eq halpha10_len cp10 hpt10_eq_q4
  have htr15_init : tr15 = { state := sourceState cur0.state, hash := H,
                             next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 0#u32) } := by
    have h0row : U8.wrapping_add 15#u8 (UScalar.cast .U8 0#u32) = 15#u8 :=
      UScalar.eq_of_val_eq (by rw [u8_sumcheck_row_val_s7 0#u32 (by change 0 < 10; omega)]; rfl)
    rw [h0row]
    exact h7.tr15_eq
  -- Split on `Pin3Con.NoActivePole point10`!
  by_cases hpole : Pin3Con.NoActivePole point10
  · -- Branch 2: `NoActivePole point10` (all 10 rounds + terminal check pass)
    have hchk9_ok : prover.check_extra_mask_challenges 9#u32 point10 = ok (.Ok ()) :=
      Pin3Con.check_extra_mask_challenges_ok_of_noActivePole 9#u32 point10 (fun _ => hpole)
    have hfit9 : output9.val.length + 901 ≤ Usize.max := by
      rw [hout9_len, hb15_len] at *; omega
    obtain ⟨bytes16, running10, _, hbytes16_len, hbytes16_bytes, hfin9_ok, hfin9_cps,
      crun10, arun10, hrun10_q4⟩ := hpass9 hchk9_ok hfit9
    -- Terminal check at fuel `0` (`10#u32`)
    obtain ⟨claims, hcl_eq, cclaims, aclaims⟩ :=
      (Pin3Redo.point_claims_spec platform columns hcols ccols).point_claims_ok point10 cp10
    have cclaims_const : ∀ k < 3, ∀ l < 29,
        Pin3Fold.CanonQM31 ((@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _ _
          claims.val k).val[l]!) := by
      intro k hk l hl
      have hk' : k < claims.val.length := by rw [claims.property]; exact hk
      have h1 := cclaims k hk l hl
      simpa only [getElem!_def, List.getElem?_eq_getElem hk', Option.getD_some] using h1
    obtain ⟨expected, composeEnd, hcall_const, cexp, aexp⟩ :=
      hcomp_const compose claims point10 cclaims_const cp10
    have hcall_r : realComposeInst.call_mut compose (claims, point10) =
        ok (.Ok expected, composeEnd) := hcall_const
    have hcompEnd : composeEnd = compose :=
      Pin3Con.host_closure_3_preserves_capture oracleDigest realHelperFnOnceInst
        realBackendCommitments compose (claims, point10) (.Ok expected) composeEnd hcall_r
    subst composeEnd
    have hcall_end : realComposeInst.call_mut compose (claims, point10) =
        ok (.Ok expected, compose) := hcall_r
    have hcs9_pref : ∀ k < 9, cs9 k = Pin3Fold.absQM31 point10.val[k]! := by
      intro k hk
      have hk10 : k < 10 := by omega
      have hp := hp10_alpha k (by rw [h9v]; exact hk10)
      change point10.val[k]! = q4ToQM31 (alpha10[k]!) at hp
      have hk_a9 : k < cur9.alpha.length := by omega
      rw [hp]
      simp only [cs9, alpha10, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_a9,
        Option.getD_some,
        getElem!_pos (cur9.alpha ++ [z9.challenge]) k (by simp [hcur9_a]; omega),
        List.getElem_append_left hk_a9]
    have hpt10_at9 : point10.val[9]! = chal9 := by
      have hp := hp10_alpha 9 (by rw [h9v]; omega)
      change point10.val[9]! = q4ToQM31 (alpha10[9]!) at hp
      rw [hp]
      have hlen_app : 9 < alpha10.length := by rw [halpha10_len]; omega
      rw [getElem!_pos alpha10 9 hlen_app]
      simp only [alpha10, List.getElem_append_right (by omega : cur9.alpha.length ≤ 9),
        hcur9_a, Nat.sub_self, List.getElem_singleton]
      exact hq4_to_chal9
    have hterm_abs : Pin3Fold.absQM31 expected = Pin3Fold.absQM31 running10 := by
      rw [h9v] at arun10
      rw [arun10, ← hpt10_at9,
          roundPoly_terminal_s7 hrp cs9 (fun k => Pin3Fold.absQM31 point10.val[k]!) hcs9_pref,
          aexp]
      refine congrArg₂ (Pin3Redo.hostEvalCompose sp c eta dc) ?_ rfl
      funext k l
      have hcl_cell :
          (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _ _ claims.val k.val).val[l.val]! =
          (claims.val[k.val]!).val[l.val]! := by
        have hk' : k.val < claims.val.length := by rw [claims.property]; exact k.isLt
        simp only [getElem!_def, List.getElem?_eq_getElem hk', Option.getD_some]
      rw [hcl_cell, aclaims k l.val l.isLt]
    have hexp_eq : expected = running10 := canon_qm31_eq_of_abs_eq cexp crun10 hterm_abs
    have hne_term : core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 expected running10 = ok false :=
      qm31_ne_canon_false_s7 cexp crun10 hterm_abs
    -- Model `SumPath4` for accepted 10 rounds
    set cur10 := acceptedRound4 a4 cur9 v9 z9
    have hterm_model : a4.terminalOk cols4 semSucc cur10.alpha cur10.running = true := by
      have ha10_eq : q4ListToArray10 cur10.alpha = point10 := hq4_arr10
      let termFn : Result (core.result.Result aspis_core.field.QM31 r1_wire.Error) := do
        let r1 ← host_semantic.point_claims columns point10
        match r1 with
        | .Err e => ok (.Err e)
        | .Ok cl =>
          let r2 ← realComposeInst.call_mut compose (cl, point10)
          ok r2.1
      have hterm_ok : termFn = ok (.Ok expected) := by
        dsimp [termFn]
        rw [hcl_eq, bind_ok]
        dsimp only
        rw [hcall_end, bind_ok]
      dsimp [a4, s57Arith4]
      rw [ha10_eq]
      split_ifs with hq_ex
      · have hspec : termFn = ok (.Ok (Classical.choose hq_ex)) := Classical.choose_spec hq_ex
        have hch : Classical.choose hq_ex = expected := by
          have hinj := Result.ok_injective (hspec.symm.trans hterm_ok)
          simpa using hinj
        have hrun10_cur : qm31ToQ4 running10 = cur10.running := hrun10_q4
        rw [hch, hexp_eq, hrun10_cur]
        simp
      · exact absurd ⟨expected, hterm_ok⟩ hq_ex
    have hextra9_model : a4.extraMaskOk 9 (cur9.alpha ++ [z9.challenge]) = true := by
      dsimp [a4, s57Arith4]
      rw [hq4_arr10]
      simp [hpole]
    have hpath9 : SumPath4 a4 cols4 semSucc x H 1 9 cur9 ⟨cur10, [z9], none⟩ := by
      have ht0 := SumPath4.terminal (a := a4) (columns := cols4) (sem := semSucc) (x := x) (H := H)
        10 cur10
      rw [if_pos hterm_model] at ht0
      exact SumPath4.next 0 9 cur9 ⟨cur10, [], none⟩ hbnd_model9 hextra9_model ht0
    have hpath10 : SumPath4 a4 cols4 semSucc x H 10 0 cur0 ⟨cur10, rows08 ++ [z9], none⟩ := by
      simpa using hpath08 ⟨cur10, [z9], none⟩ hpath9
    have hsc_eval := sumcheckCode_path a4 cols4 semSucc x H 10 0 cur0
      ⟨cur10, rows08 ++ [z9], none⟩ hpath10
    -- CPS equation for `proveSumcheckProgram`
    have hnlt9 : ¬ (9#u32 < 9#u32) := by intro h; change 9 < 9 at h; omega
    have hprog_cps : ∀ {A : Type} (next :
        (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
          Program Bytes State (Result A)),
        AspisV8R19.MemoizedProgramLaw.eval H
          (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns compose next) =
          ((rows08 ++ [z9]).flatMap (fun z => z.reads x) ++
            (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Ok (point10, running10), tr25, bytes16))).1,
           (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Ok (point10, running10), tr25, bytes16))).2) := by
      intro A next
      unfold proveSumcheckProgram
      simp only [hfull_cols, ↓reduceIte, hnew0, result_program_ok]
      rw [htr15_init]
      have h08 := hcps08 (fun out => next (out.1, out.2.1, out.2.2.1))
      have h9step :
          AspisV8R19.MemoizedProgramLaw.eval H
            (proveSumcheckFoldedLoopProgram realComposeInst 1
              { state := sourceState cur9.state, hash := H,
                next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32) }
              output9 columns compose tables9 point9 running9 9#u32
              (fun out => next (out.1, out.2.1, out.2.2.1))) =
            (z9.reads x ++ (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Ok (point10, running10), tr25, bytes16))).1,
             (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Ok (point10, running10), tr25, bytes16))).2) := by
        change AspisV8R19.MemoizedProgramLaw.eval H
          (proveFoldedRoundProgram realComposeInst _ output9 tables9 columns point9 running9 9#u32 compose _) = _
        unfold proveFoldedRoundProgram
        simp only [hrv9_real, result_program_ok]
        rw [hfin9_cps]
        simp only [hnlt9, ↓reduceIte, proveSumcheckFoldedLoopProgram,
          hcl_eq, hcall_end, hne_term, Bool.false_eq_true, result_program_ok]
      rw [congrArg Prod.fst h9step, congrArg Prod.snd h9step] at h08
      rw [h08, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    -- Derive `prove_sumcheck_folded = ok (.Ok (point10, running10), tr25, bytes16)` from `prove_sumcheck_source_program`
    have hprove_ok : host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15
        initial_claim columns compose = ok (.Ok (point10, running10), tr25, bytes16) := by
      have hsrc := prove_sumcheck_source_program H realComposeInst tr15
        (by rw [h7.tr15_eq]) bytes15 initial_claim columns compose (fun out => .done (ok out))
      have hcps2 := congrArg Prod.snd (hprog_cps (fun out => .done (ok out)))
      rw [hcps2] at hsrc
      obtain ⟨v_pr, hpr, hrest⟩ := I1.bind_returns _ _ _ hsrc
      rw [hpr]
      change ok v_pr = ok (core.result.Result.Ok (point10, running10), tr25, bytes16) at hrest
      exact hrest
    -- Package `encs : Fin 10 → alloc.vec.Vec U8`
    let encs : Fin 10 → alloc.vec.Vec U8 := fun i =>
      if hlt : i.val < 9 then encs08[i.val]! else enc9
    have hsc1 : (AspisV8R19.MemoizedProgramLaw.eval H
        (sumcheckCode a4 cols4 semSucc x 10 0 cur0)).1 =
        (rows08 ++ [z9]).flatMap (fun z => z.reads x) := congrArg Prod.fst hsc_eval
    have hsc2 : (AspisV8R19.MemoizedProgramLaw.eval H
        (sumcheckCode a4 cols4 semSucc x 10 0 cur0)).2 =
        ⟨cur10, rows08 ++ [z9], none⟩ := congrArg Prod.snd hsc_eval
    refine Or.inr ⟨point10, running10, tr25, bytes16, encs,
      hpole, hprove_ok, ?_, ?_, ?_, ?_, ?_, ?_, cp10, ?_, ?_, ?_, ?_⟩
    · intro A next
      rw [hsc1]
      exact hprog_cps next
    · rw [hsc2]
    · rw [hsc2]; simp [hrows08_len]
    · intro i
      rw [hsc2]; dsimp only
      by_cases hi9 : i.val < 9
      · have hi_r : i.val < rows08.length := by omega
        obtain ⟨rk, ek, hrk, hek, h1, h2, h3, h4⟩ := hrows08_spec i.val hi9
        have h0v : (0#u32).val = 0 := rfl
        rw [h0v, Nat.add_zero] at h1
        have henc_i : encs i = ek := by
          simp [encs, hi9, List.getElem!_eq_getElem?_getD, hek]
        refine ⟨rk, ?_, h1, h2, ?_, ?_⟩
        · rw [List.getElem?_append_left hi_r, hrk]
        · rw [henc_i]; exact h3
        · rw [henc_i]; exact h4
      · have hi_eq : i.val = 9 := by omega
        have henc_9 : encs i = enc9 := by
          simp [encs, hi9]
        refine ⟨z9, ?_, ?_, rfl, ?_, ?_⟩
        · rw [hi_eq, List.getElem?_append_right (by omega : rows08.length ≤ 9)]
          simp [hrows08_len]
        · rw [hi_eq]; rfl
        · rw [henc_9]; exact hz9_pay
        · rw [henc_9]; exact henc9_len
    · rw [hsc2]; exact halpha10_len
    · rw [hsc2]; exact hq4_arr10
    · intro i; rw [hsc2]; exact hpt10_eq_q4 i
    · rw [hsc2]; exact htr25_eq
    · rw [hbytes16_len, hout9_len, hb15_len]
    · rw [hsc2]; dsimp only
      rw [hbytes16_bytes, hout9_bytes, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · -- Branch 1: `¬ NoActivePole point10` (round-9 `ActivePole` refusal)
    have hrec9_raw : r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32))
        (alloc.vec.Vec.deref enc9) = ok (.Ok wire9) := hrec9
    set row9 := U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32)
    set tr24 := ({ state := sourceState cur9.state, hash := H, next_row := row9 } :
      r1_wire.SemanticTranscript Hash)
    have hfin9_err : ∀ {A : Type} (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
        r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
        Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)),
        AspisV8R19.MemoizedProgramLaw.eval H
          (finishRoundProgram tr24 output9 pointMid9 running9 9#u32 vals9 next) =
          (z9.reads x ++ (AspisV8R19.MemoizedProgramLaw.eval H
            (next (.Err r1_wire.Error.ActivePole, tr25, output9, point10))).1,
           (AspisV8R19.MemoizedProgramLaw.eval H
            (next (.Err r1_wire.Error.ActivePole, tr25, output9, point10))).2) :=
      fun next => finish_round_9_active_pole_exits R hAny hPair hactive_masks dummyGuardPayloadS7
        H tr24 output9 pointMid9 point10 running9 vals9 coeffs9 q_bnd9 wv9 enc9 wire9 chal9 tr25
        (z9.reads x) hinterp9 hbnd9 hne_false9 hwv9 henc9 hrec9_raw
        (fun k => hsem9_cps k) hupd9 cp10 hpole next
    -- Model `SumPath4` for round-9 `extraMask` cut
    have hextra9_false : a4.extraMaskOk 9 (cur9.alpha ++ [z9.challenge]) = false := by
      dsimp [a4, s57Arith4]
      rw [hq4_arr10]
      simp [hpole]
    have hpath9_err : SumPath4 a4 cols4 semSucc x H 1 9 cur9
        ⟨challenged4 cur9 z9, [z9], some (.extraMask 9)⟩ :=
      SumPath4.extra 0 9 cur9 hbnd_model9 hextra9_false
    have hpath10_err : SumPath4 a4 cols4 semSucc x H 10 0 cur0
        ⟨challenged4 cur9 z9, rows08 ++ [z9], some (.extraMask 9)⟩ := by
      simpa using hpath08 ⟨challenged4 cur9 z9, [z9], some (.extraMask 9)⟩ hpath9_err
    have hsc_eval := sumcheckCode_path a4 cols4 semSucc x H 10 0 cur0
      ⟨challenged4 cur9 z9, rows08 ++ [z9], some (.extraMask 9)⟩ hpath10_err
    have hsc1 : (AspisV8R19.MemoizedProgramLaw.eval H
        (sumcheckCode a4 cols4 semSucc x 10 0 cur0)).1 =
        (rows08 ++ [z9]).flatMap (fun z => z.reads x) := congrArg Prod.fst hsc_eval
    have hsc2 : (AspisV8R19.MemoizedProgramLaw.eval H
        (sumcheckCode a4 cols4 semSucc x 10 0 cur0)).2 =
        ⟨challenged4 cur9 z9, rows08 ++ [z9], some (.extraMask 9)⟩ := congrArg Prod.snd hsc_eval
    -- CPS equation for `proveSumcheckProgram` on `ActivePole`
    have hprog_cps : ∀ {A : Type} (next :
        (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
          Program Bytes State (Result A)),
        AspisV8R19.MemoizedProgramLaw.eval H
          (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns compose next) =
          ((rows08 ++ [z9]).flatMap (fun z => z.reads x) ++
            (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Err r1_wire.Error.ActivePole, tr25, output9))).1,
           (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Err r1_wire.Error.ActivePole, tr25, output9))).2) := by
      intro A next
      unfold proveSumcheckProgram
      simp only [hfull_cols, ↓reduceIte, hnew0, result_program_ok]
      rw [htr15_init]
      have h08 := hcps08 (fun out => next (out.1, out.2.1, out.2.2.1))
      have h9step :
          AspisV8R19.MemoizedProgramLaw.eval H
            (proveSumcheckFoldedLoopProgram realComposeInst 1 tr24
              output9 columns compose tables9 point9 running9 9#u32
              (fun out => next (out.1, out.2.1, out.2.2.1))) =
            (z9.reads x ++ (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Err r1_wire.Error.ActivePole, tr25, output9))).1,
             (AspisV8R19.MemoizedProgramLaw.eval H
              (next (.Err r1_wire.Error.ActivePole, tr25, output9))).2) := by
        change AspisV8R19.MemoizedProgramLaw.eval H
          (proveFoldedRoundProgram realComposeInst tr24 output9 tables9 columns point9 running9 9#u32 compose _) = _
        unfold proveFoldedRoundProgram
        simp only [hrv9_real, result_program_ok]
        exact hfin9_err _
      rw [congrArg Prod.fst h9step, congrArg Prod.snd h9step] at h08
      rw [h08, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    -- Derive `prove_sumcheck_folded = ok (.Err .ActivePole, tr25, output9)` from `prove_sumcheck_source_program`
    have hprove_err : host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15
        initial_claim columns compose = ok (.Err r1_wire.Error.ActivePole, tr25, output9) := by
      have hsrc := prove_sumcheck_source_program H realComposeInst tr15
        (by rw [h7.tr15_eq]) bytes15 initial_claim columns compose (fun out => .done (ok out))
      have hcps2 := congrArg Prod.snd (hprog_cps (fun out => .done (ok out)))
      rw [hcps2] at hsrc
      obtain ⟨v_pr, hpr, hrest⟩ := I1.bind_returns _ _ _ hsrc
      rw [hpr]
      change ok v_pr = ok (core.result.Result.Err r1_wire.Error.ActivePole, tr25, output9) at hrest
      exact hrest
    refine Or.inl ⟨point10, tr25, output9, hpole, hprove_err, ?_, ?_⟩
    · intro A next
      rw [hsc1]
      exact hprog_cps next
    · rw [hsc2]

#print axioms stage7_sumcheck_rounds_split

end PTOP.R2L.S7
end
