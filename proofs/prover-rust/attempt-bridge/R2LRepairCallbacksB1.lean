import PlatformWord
import R2LRepairHelperModel
import R2LGlueC1Encode
import R2LS8WideArith
import Pin3RedoPolyOps
import Pin3ConWireTotal
import SatNativeRecord

/-!
# Stage 7 Callback Equivalences Part 1 (`R2LRepairCallbacksB1`)

Closes the pure-arithmetic, wire-encoding, and control-flow congruence parts of Work Order Item 3:
1. `sumcheckCode_congr`, `circleCode_congr`, `suffixCode4_congr`: exact congruence of
   `eval H (suffixCode4 ...)` across ALL branches (boundary refusal, round-9 extraMask refusal,
   terminal refusal, equalCirclePoints refusal, and honest acceptance) whenever two `Arith4`
   bundles agree on the reachable callback inputs.
2. `s57Arith4_interpolate_eq`: emitted `host_sumcheck.interpolate` equals `interpolate23 Native.g MRep`.
3. `s57Arith4_boundaryOk_eq`: emitted `state_only_boundary_sum` equals `arithmetic423.boundaryOk`.
4. `s57Arith4_evalPolynomial_eq`: emitted `evaluate_state_only_polynomial` equals `arithmetic423.evalPolynomial`.
5. `s57Arith4_encodeRound_eq`, `s57Arith4_encodeClaims_eq`, `s57Arith4_encodeEndpoint_eq`:
   all three emitted `r1_wire.encode_value_slice` callbacks equal `encodeQ23`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev MRepF : _root_.Equiv Q4 PTOP.Satisfier.F :=
  canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem mrep_symm_absQM31_eq_qm31ToQ4_b1 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    MRepF.symm (absQM31 q) = qm31ToQ4 q := by
  funext k
  apply Fin.ext
  have h1 := qm31_rep_limbs_val q k
  have h2 : (qm31ToQ4 q k).val =
      match k with
      | ⟨0, _⟩ => q.c0.a.val % 2147483647
      | ⟨1, _⟩ => q.c0.b.val % 2147483647
      | ⟨2, _⟩ => q.c1.a.val % 2147483647
      | ⟨3, _⟩ => q.c1.b.val % 2147483647 := by
    fin_cases k <;> rfl
  rw [show (MRepF.symm (absQM31 q) k).val = (MRep.symm (absQM31 q) k).val from rfl, h1, h2]
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  rcases hq with ⟨⟨h0, h1'⟩, ⟨h2', h3'⟩⟩
  unfold CanonM31 at h0 h1' h2' h3'
  rw [hP] at h0 h1' h2' h3'
  fin_cases k <;> simp [Nat.mod_eq_of_lt, h0, h1', h2', h3']

private theorem absQM31_q4ToQM31_eq_mrep_b1 (x : Q4) :
    absQM31 (q4ToQM31 x) = MRepF x := by
  have h := mrep_symm_absQM31_eq_qm31ToQ4_b1 (q4ToQM31 x) (q4ToQM31_canon x)
  rw [qm31ToQ4_q4ToQM31] at h
  exact MRepF.symm_apply_eq.mp h

private theorem list_getElem!_irrel_qm31_b1 (l : List aspis_core.field.QM31) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited aspis_core.field.QM31) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h1 l i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem usize_28_val_any : (28#usize).val = 28 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalar.val, h]
  | inr h => simp [UScalar.val, h]

private theorem usize_max_ge_b1 (_platform : I1.PlatformWord64) : 4294967295 ≤ Usize.max := by
  have := PlatformWord.usize_max_ge
  omega

/-! ## 1. General Stage 7 `suffixCode4_congr` (All Cuts and Acceptance) -/

theorem sumcheckCode_congr {C1 C2 : Type} (a1 : Arith4 C1) (a2 : Arith4 C2)
    (c1 : C1) (c2 : C2) (s : Semantic.Success) (x : Public) (H : Hash)
    (hround : ∀ alpha r, r < 10 → alpha.length = r → a1.roundValues c1 alpha r = a2.roundValues c2 alpha r)
    (hinterp : ∀ v, a1.interpolate v = a2.interpolate v)
    (hbnd : ∀ v running, a1.boundaryOk v running = a2.boundaryOk v running)
    (heval : ∀ v z, a1.evalPolynomial v z = a2.evalPolynomial v z)
    (hterm : ∀ alpha running, alpha.length = 10 → a1.terminalOk c1 s alpha running = a2.terminalOk c2 s alpha running)
    (hextra : ∀ r alpha, r < 10 → alpha.length = r + 1 → a1.extraMaskOk r alpha = a2.extraMaskOk r alpha)
    (hencR : ∀ v, a1.encodeRound v = a2.encodeRound v) :
    ∀ (n r : Nat) (cur : Cursor4), n + r = 10 → cur.alpha.length = r →
      eval H (sumcheckCode a1 c1 s x n r cur) = eval H (sumcheckCode a2 c2 s x n r cur) := by
  intro n
  induction n with
  | zero =>
    intro r cur hnr hlen
    have h10 : cur.alpha.length = 10 := by omega
    unfold sumcheckCode
    rw [hterm cur.alpha cur.running h10]
  | succ m ih =>
    intro r cur hnr hlen
    have hr : r < 10 := by omega
    unfold sumcheckCode
    have hv : roundPolynomial4 a1 c1 cur r = roundPolynomial4 a2 c2 cur r := by
      unfold roundPolynomial4
      rw [hround cur.alpha r hr hlen, hinterp]
    rw [hv]
    simp only [hbnd]
    cases a2.boundaryOk (roundPolynomial4 a2 c2 cur r) cur.running with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hencR]
      simp only [eval_bind, rowCode4_eval]
      set z := rowAnswers4 x H cur.state (15 + r) 2 (a2.encodeRound (roundPolynomial4 a2 c2 cur r)).1
      have hlen1 : (cur.alpha ++ [z.challenge]).length = r + 1 := by simp [hlen]
      rw [hextra r (cur.alpha ++ [z.challenge]) hr hlen1]
      cases a2.extraMaskOk r (cur.alpha ++ [z.challenge]) with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        have hacc : acceptedRound4 a1 cur (roundPolynomial4 a2 c2 cur r) z =
            acceptedRound4 a2 cur (roundPolynomial4 a2 c2 cur r) z := by
          unfold acceptedRound4; rw [heval]
        rw [hacc]
        have htail := ih (r + 1) (acceptedRound4 a2 cur (roundPolynomial4 a2 c2 cur r) z) (by omega)
          (by simp [acceptedRound4, challenged4, hlen])
        simp only [eval_bind, htail]

theorem circleCode_congr {C1 C2 : Type} (a1 : Arith4 C1) (a2 : Arith4 C2)
    (c1 : C1) (c2 : C2) (x : Public) (H : Hash) (cur : Cursor4)
    (hclaims : a1.claimsRecord c1 cur.alpha = a2.claimsRecord c2 cur.alpha)
    (hend : ∀ z0, a1.endpointRecord c1 z0 = a2.endpointRecord c2 z0)
    (hencC : ∀ v, a1.encodeClaims v = a2.encodeClaims v)
    (hencE : ∀ v, a1.encodeEndpoint v = a2.encodeEndpoint v) :
    eval H (circleCode a1 c1 x cur) = eval H (circleCode a2 c2 x cur) := by
  rw [circleCode_eval, circleCode_eval]
  simp only [hclaims, hencC, hend, hencE]

/-- **Stage 7 Suffix Congruence (`suffixCode4_congr`)**:
Covers every sumcheck cut (`boundary`, `extraMask`, `terminal`), `equalCirclePoints`, and `success`. -/
theorem suffixCode4_congr {C1 C2 : Type} (a1 : Arith4 C1) (a2 : Arith4 C2)
    (c1 : C1) (c2 : C2) (s : Semantic.Success) (x : Public) (H : Hash) (p : JointCall SRun)
    (hinit : a1.initial c1 s = a2.initial c2 s)
    (hround : ∀ alpha r, r < 10 → alpha.length = r → a1.roundValues c1 alpha r = a2.roundValues c2 alpha r)
    (hinterp : ∀ v, a1.interpolate v = a2.interpolate v)
    (hbnd : ∀ v running, a1.boundaryOk v running = a2.boundaryOk v running)
    (heval : ∀ v z, a1.evalPolynomial v z = a2.evalPolynomial v z)
    (hterm : ∀ alpha running, alpha.length = 10 → a1.terminalOk c1 s alpha running = a2.terminalOk c2 s alpha running)
    (hextra : ∀ r alpha, r < 10 → alpha.length = r + 1 → a1.extraMaskOk r alpha = a2.extraMaskOk r alpha)
    (hclaims : ∀ alpha, alpha.length = 10 → a1.claimsRecord c1 alpha = a2.claimsRecord c2 alpha)
    (hend : ∀ z0, a1.endpointRecord c1 z0 = a2.endpointRecord c2 z0)
    (hencR : ∀ v, a1.encodeRound v = a2.encodeRound v)
    (hencC : ∀ v, a1.encodeClaims v = a2.encodeClaims v)
    (hencE : ∀ v, a1.encodeEndpoint v = a2.encodeEndpoint v) :
    eval H (suffixCode4 a1 c1 s x p) = eval H (suffixCode4 a2 c2 s x p) := by
  have hcur0 : initialCursor4 a1 c1 s = initialCursor4 a2 c2 s := by
    unfold initialCursor4; rw [hinit]
  have hsc := sumcheckCode_congr a1 a2 c1 c2 s x H hround hinterp hbnd heval hterm hextra hencR
    10 0 (initialCursor4 a2 c2 s) rfl rfl
  have hlen_none : ∀ (n r : Nat) (cur : Cursor4) (o : SumResult4),
      SumPath4 a2 c2 s x H n r cur o → n + r = 10 → cur.alpha.length = r →
      o.cut = none → o.cursor.alpha.length = 10 := by
    intro n r cur o hpath
    induction hpath with
    | terminal r c => intro hnr hl _; dsimp only; omega
    | boundary _ _ _ _ => intro _ _ hc; cases hc
    | extra _ _ _ _ _ => intro _ _ hc; cases hc
    | next n r c o _ _ tail ih =>
      intro hnr hl hc
      exact ih (by omega) (by simp [acceptedRound4, challenged4, hl]) hc
  obtain ⟨o, ho_path, ho_eval⟩ := sumcheckCode_eval a2 c2 s x H 10 0 (initialCursor4 a2 c2 s)
  unfold suffixCode4
  rw [hcur0]
  simp only [eval_bind, hsc, ho_eval]
  cases hcut : o.cut with
  | some why => rfl
  | none =>
    have h10 := hlen_none 10 0 (initialCursor4 a2 c2 s) o ho_path rfl rfl hcut
    have hcirc := circleCode_congr a1 a2 c1 c2 x H o.cursor (hclaims o.cursor.alpha h10) hend hencC hencE
    simp only [eval_bind, hcirc]

/-! ## 2. Polynomial Operations (`interpolate`, `boundaryOk`, `evalPolynomial`) -/

private theorem array28_of_values_canon (v : Values4 28) :
    let arr : Array aspis_core.field.QM31 28#usize :=
      Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    (∀ (inst : Inhabited aspis_core.field.QM31) j, j < 28 →
      CanonQM31 (@getElem! _ _ _ _ List.instGetElem?NatLtLength inst arr.val j)) ∧
    (∀ x ∈ arr.val, CanonQM31 x) ∧
    (∀ (inst : Inhabited aspis_core.field.QM31) (j : Fin 28),
      @getElem! _ _ _ _ List.instGetElem?NatLtLength inst arr.val j.val = q4ToQM31 (v j)) := by
  intro arr
  have hval : arr.val = (List.finRange 28).map fun j => q4ToQM31 (v j) := Array.from_val _ _
  have hat : ∀ (inst : Inhabited aspis_core.field.QM31) (j : Fin 28),
      @getElem! _ _ _ _ List.instGetElem?NatLtLength inst arr.val j.val = q4ToQM31 (v j) := by
    intro inst j
    rw [hval, getElem!_pos _ j.val (by simp), List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
  refine ⟨fun inst j hj => by rw [hat inst ⟨j, hj⟩]; exact q4ToQM31_canon _,
    fun x hx => by
      rw [hval, List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact q4ToQM31_canon _,
    hat⟩

private theorem array_getElem!_val_i3 {n : Usize} (a : Array aspis_core.field.QM31 n) (i : Nat) :
    @getElem! (Array aspis_core.field.QM31 n) Nat aspis_core.field.QM31 _ _ I3.qm31InhabitedI3 a i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ I3.qm31InhabitedI3 a.val i :=
  @Array.getElem!_Nat_eq aspis_core.field.QM31 I3.qm31InhabitedI3 n a i

private theorem wireValues23_coeffWire {F : Type} [Field F] (p : Polynomial F) (j : Fin 28) :
    wireValues23 (coeffWire p) j = p.coeff j.val := by
  simp only [wireValues23, coeffWire, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : j.val = 0
  · simp [h0]
  · by_cases h1 : j.val = 1
    · simp [h1]
    · simp only [h0, h1, ↓reduceIte]
      congr 1; omega

private theorem mrep_symm_congr_b1 (a b : PTOP.Satisfier.F) (h : a = b) :
    MRepF.symm a = MRepF.symm b := by subst h; rfl

private theorem qpoly_eval_eq_wireEval (v : Values4 28) (x : PTOP.Satisfier.F) :
    let arr : Array aspis_core.field.QM31 28#usize :=
      Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
    (I3.qpoly arr).eval x = wireEval (valuesWire23 (fun i => MRepF (v i))) x := by
  intro arr
  have hat := (array28_of_values_canon v).2.2
  have hcoeff : ∀ j : Fin 28, (I3.qpoly arr).coeff j.val = MRepF (v j) := by
    intro j
    rw [I3.qpoly_coeff_lt arr j.val j.isLt, array_getElem!_val_i3 arr j.val,
      hat I3.qm31InhabitedI3 j, absQM31_q4ToQM31_eq_mrep_b1]
  have hdeg : (I3.qpoly arr).natDegree < 28 := by
    have hd := I3.qpoly_degree arr
    by_cases hz : I3.qpoly arr = 0
    · rw [hz, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
  have hcw : coeffWire (I3.qpoly arr) = valuesWire23 (fun i => MRepF (v i)) := by
    unfold coeffWire valuesWire23
    dsimp only
    refine Prod.ext (hcoeff 0) (Prod.ext (hcoeff 1) (funext fun i => hcoeff ⟨i.val + 2, by omega⟩))
  rw [← hcw]
  exact (EarlyRows.coeffWire_eval (I3.qpoly arr) hdeg x).symm

private theorem dite_choose_fn_eq_b1 {α β : Type} (r : Result α) (x : α) (f : α → β) (d : β) (hr : r = ok x) :
    (open Classical in if h : ∃ y, r = ok y then f (Classical.choose h) else d) = f x := by
  open Classical in
  have hex : ∃ y, r = ok y := ⟨x, hr⟩
  rw [dite_eq_left hex]
  exact congrArg f (Result.ok_injective ((Classical.choose_spec hex).symm.trans hr))

theorem s57Arith4_interpolate_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 28) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).interpolate v =
      interpolate23 Native.g MRepF v := by
  let arr : Array aspis_core.field.QM31 28#usize :=
    Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
  obtain ⟨hcan_i, hcan_m, hat⟩ := array28_of_values_canon v
  obtain ⟨poly, hpoly_ok, hpoly_can⟩ := Pin3Redo.interpolate_total platform arr (fun j hj => hcan_i _ j hj)
  obtain ⟨_, href⟩ := I3.interpolate_refines platform arr poly hcan_m hpoly_ok
  have hqpoly_lag : I3.qpoly poly =
      Lagrange.interpolate Finset.univ Native.g.nodes (fun k => MRepF (v k)) := by
    apply Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := Native.g.nodes)
      (r := fun k => MRepF (v k)) PTOP.Satisfier.nodes_injective.injOn
    · simpa using I3.qpoly_degree poly
    · intro i _
      have heval : (I3.qpoly poly).eval (i.val : PTOP.Satisfier.F) = MRepF (v i) := by
        rw [href, I3.interpolationStage_eval arr i, array_getElem!_val_i3 arr i.val,
          hat I3.qm31InhabitedI3 i, absQM31_q4ToQM31_eq_mrep_b1]
      exact heval
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).interpolate v =
      fun j => qm31ToQ4 (poly.val[j.val]!) := by
    unfold s57Arith4
    dsimp only
    have hex : ∃ p, host_sumcheck.interpolate arr = ok p := ⟨poly, hpoly_ok⟩
    open Classical in
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = poly := Result.ok_injective ((Classical.choose_spec hex).symm.trans hpoly_ok)
    rw [hch]
    funext j
    exact congrArg qm31ToQ4 (list_getElem!_irrel_qm31_b1 poly.val j.val (by rw [poly.property, usize_28_val_any]; exact j.isLt) _ _)
  rw [hs57]
  funext j
  unfold interpolate23
  have hpc : CanonQM31 (poly.val[j.val]!) := by
    have h1 := hpoly_can j.val j.isLt
    rw [list_getElem!_irrel_qm31_b1 poly.val j.val (by rw [poly.property, usize_28_val_any]; exact j.isLt) _ inferInstance] at h1
    exact h1
  rw [← mrep_symm_absQM31_eq_qm31ToQ4_b1 (poly.val[j.val]!) hpc]
  apply mrep_symm_congr_b1
  have hcj : absQM31 (poly.val[j.val]!) = (I3.qpoly poly).coeff j.val := by
    rw [I3.qpoly_coeff_lt poly j.val j.isLt, array_getElem!_val_i3 poly j.val]
    exact congrArg absQM31 (list_getElem!_irrel_qm31_b1 poly.val j.val (by rw [poly.property, usize_28_val_any]; exact j.isLt) _ _)
  rw [hcj, hqpoly_lag, wireValues23_coeffWire]

theorem s57Arith4_boundaryOk_eq
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 28) (running : Q4) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).boundaryOk v running =
      decide (wireEval (valuesWire23 (fun i => MRepF (v i))) 0 +
        wireEval (valuesWire23 (fun i => MRepF (v i))) 1 = MRepF running) := by
  let poly : Array aspis_core.field.QM31 28#usize :=
    Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
  obtain ⟨out, hout⟩ := Pin3Redo.boundary_sum_total poly
  obtain ⟨cout, eout⟩ := I3.boundary_sum_exact poly out hout
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).boundaryOk v running =
      decide (qm31ToQ4 out = running) := by
    unfold s57Arith4
    dsimp only
    exact dite_choose_fn_eq_b1 (aspis_core.state_only_sumcheck.state_only_boundary_sum poly) out
      (fun q => decide (qm31ToQ4 q = running)) false hout
  rw [hs57]
  apply decide_eq_decide.mpr
  have hsum : absQM31 out = wireEval (valuesWire23 (fun i => MRepF (v i))) 0 +
      wireEval (valuesWire23 (fun i => MRepF (v i))) 1 := by
    rw [eout, qpoly_eval_eq_wireEval v 0, qpoly_eval_eq_wireEval v 1]
  rw [← hsum, ← mrep_symm_absQM31_eq_qm31ToQ4_b1 out cout]
  exact MRepF.symm_apply_eq

theorem s57Arith4_evalPolynomial_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 28) (x : Q4) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).evalPolynomial v x =
      MRepF.symm (wireEval (valuesWire23 (fun i => MRepF (v i))) (MRepF x)) := by
  let poly : Array aspis_core.field.QM31 28#usize :=
    Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
  obtain ⟨hcan_i, hcan_m, _⟩ := array28_of_values_canon v
  obtain ⟨out, hout⟩ := Pin3Redo.evaluate_polynomial_total poly (q4ToQM31 x) (fun j hj => hcan_i _ j hj) (q4ToQM31_canon x)
  obtain ⟨cout, eout⟩ := I3.evaluate_polynomial_exact platform poly (q4ToQM31 x) out hcan_m (q4ToQM31_canon x) hout
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).evalPolynomial v x =
      qm31ToQ4 out := by
    unfold s57Arith4
    dsimp only
    exact dite_choose_fn_eq_b1 (aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly (q4ToQM31 x))
      out qm31ToQ4 Semantic.zero hout
  rw [hs57, ← mrep_symm_absQM31_eq_qm31ToQ4_b1 out cout, eout, absQM31_q4ToQM31_eq_mrep_b1,
      qpoly_eval_eq_wireEval v (MRepF x)]

/-! ## 3. Wire Encoding Callbacks (`encodeRound`, `encodeClaims`, `encodeEndpoint` = `encodeQ23`) -/

private theorem wideExactEqE5_q4ToQM31 (q : Q4) :
    wideExactEqE5 { c0 := q4ToQM31 q, c1 := aspis_core.field.QM31.ZERO } (q4ToE5 q) := by
  intro k
  fin_cases k
  · simp [wideExactLimb, q4ToQM31, q4ToE5, f4ToM31]
  · simp [wideExactLimb, q4ToQM31, q4ToE5, f4ToM31]
  · simp [wideExactLimb, q4ToQM31, q4ToE5, f4ToM31]
  · simp [wideExactLimb, q4ToQM31, q4ToE5, f4ToM31]
  · simp [wideExactLimb, q4ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactLimb, q4ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactLimb, q4ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactLimb, q4ToE5, aspis_core.field.QM31.ZERO]

private theorem encodeE23_q4ToE5_eq_encodeQ23 {n : Nat} (v : Values4 n) :
    (PTOP.ComposeArithmetic23P.encodeE23 (fun i : Fin n => q4ToE5 (v i))).1 = (encodeQ23 v).1 := by
  unfold PTOP.ComposeArithmetic23P.encodeE23 encodeQ23
  refine List.flatMap_congr fun i _ => ?_
  unfold Semantic.wide
  have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have h4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  have h16 : List.replicate 16 (0 : Fin 256) =
      le 0 4 ++ le 0 4 ++ le 0 4 ++ le 0 4 := by decide
  rw [h8, h4]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, q4ToE5]
  change le (v i 0).val 4 ++ (le (v i 1).val 4 ++ (le (v i 2).val 4 ++ (le (v i 3).val 4 ++
      (le 0 4 ++ (le 0 4 ++ (le 0 4 ++ le 0 4)))))) =
    (le (v i 0).val 4 ++ (le (v i 1).val 4 ++ (le (v i 2).val 4 ++ le (v i 3).val 4))) ++
      List.replicate 16 0
  rw [h16]
  simp [List.append_assoc]

/-- Exact byte-for-byte specification of `r1_wire.encode_value_slice` on any `N`-element `WideExact`
array whose entries are `{ c0 := q4ToQM31 (v i), c1 := QM31.ZERO }`. -/
theorem encode_value_slice_eq_encodeQ23 (platform : I1.PlatformWord64)
    {n : Nat} {N : Usize} (hN : N.val = n) (hn : n ≤ 200)
    (wv : Array aspis_core.field.wide_exact.WideExact N)
    (v : Values4 n)
    (hwv : ∀ i : Fin n, wv.val[i.val]! = { c0 := q4ToQM31 (v i), c1 := aspis_core.field.QM31.ZERO }) :
    ∃ bs : alloc.vec.Vec U8,
      r1_wire.encode_value_slice (Array.to_slice wv) = ok bs ∧
      bs.val.length = 32 * n ∧
      bs.val.map sourceByte = (encodeQ23 v).1 := by
  have h0v : (0#usize).val = 0 := rfl
  have hloop : ∀ (k : Nat) (out : alloc.vec.Vec U8) (idx : Usize),
      idx.val + k = n →
      out.val.map sourceByte =
        ((List.finRange n).take idx.val).flatMap (fun i => Semantic.wide (v i)) →
      ∃ enc : alloc.vec.Vec U8,
        r1_wire.encode_value_slice_loop (Array.to_slice wv) out idx = ok enc ∧
        enc.val.map sourceByte = (encodeQ23 v).1 := by
    intro k
    induction k with
    | zero =>
      intro out idx hidx hout
      have hge : ¬ idx < Slice.len (Array.to_slice wv) := by
        intro hlt; change idx.val < (Slice.len (Array.to_slice wv)).val at hlt
        simp [Slice.len, Array.to_slice, hN] at hlt; omega
      refine ⟨out, ?_, ?_⟩
      · unfold r1_wire.encode_value_slice_loop
        apply Pin3Fold.loop_done_step
        unfold r1_wire.encode_value_slice_loop.body
        simp only [hge, ↓reduceIte]
      · have hidxn : idx.val = n := by omega
        rw [hout, hidxn, List.take_of_length_le (by simp)]
        unfold encodeQ23; rfl
    | succ m ih =>
      intro out idx hidx hout
      have hlt : idx < Slice.len (Array.to_slice wv) := by
        change idx.val < (Slice.len (Array.to_slice wv)).val
        simp [Slice.len, Array.to_slice, hN]; omega
      have hil : idx.val < wv.val.length := by rw [wv.property, hN]; omega
      have hidx_get : Slice.index_usize (Array.to_slice wv) idx = ok wv.val[idx.val]! := by
        simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hil,
          List.getElem!_eq_getElem?_getD]
      let iFin : Fin n := ⟨idx.val, by omega⟩
      have hwi := hwv iFin
      obtain ⟨bytes, hto, hbytes_map⟩ := wide_to_le_bytes_eq_encodeE23 platform
        { c0 := q4ToQM31 (v iFin), c1 := aspis_core.field.QM31.ZERO } (q4ToE5 (v iFin))
        (wideExactEqE5_q4ToQM31 (v iFin))
      have hbytes_wide : bytes.val.map sourceByte = Semantic.wide (v iFin) := by
        rw [hbytes_map]
        have h1 := encodeE23_q4ToE5_eq_encodeQ23 (fun _ : Fin 1 => v iFin)
        simpa only [encodeQ23, show List.finRange 1 = [0] from rfl, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] using h1
      have hout_len : out.val.length = 32 * idx.val := by
        have h1 := congrArg List.length hout
        rw [List.length_map] at h1
        have hwide_len : ∀ q : Q4, (Semantic.wide q).length = 32 := fun q => by
          unfold Semantic.wide; simp [le]
        have htake_len : ((List.finRange n).take idx.val).length = idx.val := by
          rw [List.length_take, List.length_finRange]; omega
        rw [h1, List.length_flatMap]
        have : (((List.finRange n).take idx.val).map (fun i => (Semantic.wide (v i)).length)).sum =
            32 * idx.val := by
          rw [List.map_congr_left (fun i _ => hwide_len (v i)), List.map_const', List.sum_replicate,
              htake_len, smul_eq_mul]; omega
        exact this
      have hblen : bytes.val.length = 32 := bytes.property
      have hfit : out.val.length + (Array.to_slice bytes).val.length ≤ Usize.max := by
        have := usize_max_ge_b1 platform
        simp [Array.to_slice, hblen, hout_len]; omega
      obtain ⟨out1, hext, hout1_val⟩ := Pin3Con.vec_extend_u8_total out (Array.to_slice bytes) hfit
      have hi1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        I2.usize_succ30 platform idx (by omega)
      have hout1_map : out1.val.map sourceByte =
          ((List.finRange n).take (Usize.wrapping_add idx 1#usize).val).flatMap (fun i => Semantic.wide (v i)) := by
        rw [hi1, hout1_val, List.map_append, hout]
        have hs_eq : (Array.to_slice bytes).val.map sourceByte = Semantic.wide (v iFin) := by
          simpa [Array.to_slice] using hbytes_wide
        rw [hs_eq]
        have htake_succ : (List.finRange n).take (idx.val + 1) =
            (List.finRange n).take idx.val ++ [iFin] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [iFin]
        rw [htake_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨enc, henc, henc_map⟩ := ih out1 (Usize.wrapping_add idx 1#usize) (by omega) hout1_map
      refine ⟨enc, ?_, henc_map⟩
      unfold r1_wire.encode_value_slice_loop
      apply Pin3Fold.loop_cont_step _ _ _ _ ?_ henc
      unfold r1_wire.encode_value_slice_loop.body
      have hwi' : wv.val[idx.val]! = { c0 := q4ToQM31 (v iFin), c1 := aspis_core.field.QM31.ZERO } := hwi
      simp only [hlt, ↓reduceIte, hidx_get, hwi', hto, lift, hext, bind_ok]
  obtain ⟨enc, henc, hmap⟩ := hloop n (alloc.vec.Vec.new U8) 0#usize (by omega) (by rw [h0v]; rfl)
  have hlen : enc.val.length = 32 * n := by
    have h1 := congrArg List.length hmap
    rw [List.length_map, (encodeQ23 v).2] at h1
    exact h1
  exact ⟨enc, henc, hlen, hmap⟩

theorem s57Arith4_encodeRound_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 28) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).encodeRound v = encodeQ23 v := by
  let poly : Array aspis_core.field.QM31 28#usize :=
    Array.from ((List.finRange 28).map fun j => q4ToQM31 (v j)) (by simp)
  obtain ⟨hcan_i, _, hat⟩ := array28_of_values_canon v
  obtain ⟨wv, hwv_ok, hwv_at⟩ := Pin3Con.wide_values_total poly (fun j hj => hcan_i _ j hj)
  obtain ⟨bs, hbs_ok, hbs_len, hbs_map⟩ := encode_value_slice_eq_encodeQ23 platform
    (n := 28) (N := 28#usize) rfl (by omega) wv v
    (fun i => by
      have hw := hwv_at i.val i.isLt
      rw [hw, hat _ i])
  have hr : (do let a ← host_sumcheck.wide_values poly; r1_wire.encode_value_slice (Array.to_slice a)) = ok bs := by
    rw [hwv_ok, bind_ok, hbs_ok]
  have hex : ∃ b, (do let a ← host_sumcheck.wide_values poly; r1_wire.encode_value_slice (Array.to_slice a)) = ok b ∧
      b.val.length = 896 := ⟨bs, hr, hbs_len⟩
  apply Subtype.ext
  unfold s57Arith4
  dsimp only
  open Classical in
  rw [dite_eq_left hex]
  dsimp only
  have hch : Classical.choose hex = bs := Result.ok_injective ((Classical.choose_spec hex).1.symm.trans hr)
  rw [hch, hbs_map]

private theorem s57Arith4_encodeWideArr_eq (platform : I1.PlatformWord64)
    {n : Nat} {N : Usize} (hN : N.val = n) (hn : n ≤ 200) (v : Values4 n) :
    let a1 : Array aspis_core.field.wide_exact.WideExact N := Array.from
      ((List.finRange n).map fun i =>
        open Classical in
        let r := aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i))
        if h : ∃ w, r = ok w then Classical.choose h else aspis_core.field.wide_exact.WideExact.ZERO)
      (by simp [hN])
    ∃ bs : alloc.vec.Vec U8,
      r1_wire.encode_value_slice (Array.to_slice a1) = ok bs ∧
      bs.val.length = 32 * n ∧
      bs.val.map sourceByte = (encodeQ23 v).1 := by
  intro a1
  apply encode_value_slice_eq_encodeQ23 platform hN hn a1 v
  intro i
  have hval : a1.val = (List.finRange n).map fun j =>
      open Classical in
      let r := aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v j))
      if h : ∃ w, r = ok w then Classical.choose h else aspis_core.field.wide_exact.WideExact.ZERO :=
    Array.from_val _ _
  rw [hval, getElem!_pos _ i.val (by simp), List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have hfrom := Pin3Con.wide_exact_from_qm31_canon (q4ToQM31 (v i)) (q4ToQM31_canon (v i))
  have hex : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w := ⟨_, hfrom⟩
  open Classical in
  rw [dite_eq_left hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans hfrom)

theorem s57Arith4_encodeClaims_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 116) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).encodeClaims v = encodeQ23 v := by
  obtain ⟨bs, hbs_ok, hbs_len, hbs_map⟩ :=
    s57Arith4_encodeWideArr_eq platform (n := 116) (N := 116#usize)
      rfl (by omega) v
  apply Subtype.ext
  unfold s57Arith4
  dsimp only
  open Classical in
  have hex : ∃ b, r1_wire.encode_value_slice _ = ok b ∧ b.val.length = 3712 := ⟨bs, hbs_ok, hbs_len⟩
  rw [dite_eq_left hex]
  dsimp only
  have hch : Classical.choose hex = bs := Result.ok_injective ((Classical.choose_spec hex).1.symm.trans hbs_ok)
  rw [hch, hbs_map]

theorem s57Arith4_encodeEndpoint_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (v : Values4 29) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).encodeEndpoint v = encodeQ23 v := by
  obtain ⟨bs, hbs_ok, hbs_len, hbs_map⟩ :=
    s57Arith4_encodeWideArr_eq platform (n := 29) (N := 29#usize)
      rfl (by omega) v
  apply Subtype.ext
  unfold s57Arith4
  dsimp only
  open Classical in
  have hex : ∃ b, r1_wire.encode_value_slice _ = ok b ∧ b.val.length = 928 := ⟨bs, hbs_ok, hbs_len⟩
  rw [dite_eq_left hex]
  dsimp only
  have hch : Classical.choose hex = bs := Result.ok_injective ((Classical.choose_spec hex).1.symm.trans hbs_ok)
  rw [hch, hbs_map]

#print axioms suffixCode4_congr
#print axioms s57Arith4_interpolate_eq
#print axioms s57Arith4_boundaryOk_eq
#print axioms s57Arith4_evalPolynomial_eq
#print axioms s57Arith4_encodeRound_eq
#print axioms s57Arith4_encodeClaims_eq
#print axioms s57Arith4_encodeEndpoint_eq

end PTOP.R2L.Repair
end
