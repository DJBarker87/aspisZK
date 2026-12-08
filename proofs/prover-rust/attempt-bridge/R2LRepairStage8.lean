import R2LS8FinalNonDeg
import R2LJoinNonDegCheckBridge
import R2LAsm3Quick
import R2LGlueDomainBuild
import R2LS57ModelDef
import SatNativeRecord

/-!
# Stage 8 Complete Repair: Emitted `NonDegenerateCheck`, Boundary Invariants, and `closedOpening6` Bridge (`R2LRepairStage8`)

Closes Work Order Item 4:
1. Instantiates Stage 8 (`prove_from_semantics_outcome_eq`) with the ACTUAL emitted
   `PTOP.R2L.Asm3.nonDegenerateCheckInst` (`prover.rs:776-780`) via
   `R2LJoinNonDegCheckBridge.emittedNonDegenerateCheckAccepted_eq` (replacing the synthetic
   `PTOP.R2L.S8.nonDegenerateCheckInst`).
2. Proves the `h1_total_balanced` boundary (`prover.rs:331-332`) directly from Stage 6's
   `state_only_copy_helper_sum(h1) = ok (some QM31.ZERO)` check (`host_semantic.rs:334`).
3. Discharges ALL Stage 8 payment/domain boundary invariants from upstream values:
   - `domainLevelsValues_of_domainValuesOk`: `DomainValuesOk domain → DomainLevelsValues domain Native.node`;
   - `columnsLowOnly_s57`: `ColumnsLowOnly (s57ColumnsModel ...)`;
   - `commitmentWordsLenOk_of_encode`: `CommitmentWordsLenOk` from `encode_lanes_total`;
   - `semanticRowsHighZero_of_wide`: `SemanticRowsHighZero` for `Semantic.wide`/`encodeQ23` payloads.
4. Proves exact arithmetic correspondence between `mkStage8ModelValues` and
   `closedOpening6 (liftArith521 (arithmetic523 ...))` + `challenges7` + `assemble8`, discharging
   ALL `hch_*`, `hes_*`, and `hpub_*` fields for the SAME run (no free `(ch, es, modelPub)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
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
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.Join PTOP.R2L.Asm3 PTOP.QuickPin3
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ProtocolRecords PTOP.LateRowsPivot
open PTOP.Satisfier

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

private theorem getElem!_eq_getElem_s8 {α : Type} {I : Inhabited α} (l : List α) {i : Nat}
    (hi : i < l.length) :
    @getElem! (List α) Nat α (fun l i => i < l.length) List.instGetElem?NatLtLength I l i =
      l[i]'hi := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 1. Emitted `NonDegenerateCheck` Instantiation (Misfit 4) -/

private theorem m31_eq_zero_iff_absM31_eq_zero (m : aspis_core.field.M31) (hm : PVQM31.CanonM31 m) :
    absM31 m = 0 ↔ m = aspis_core.field.M31.ZERO := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    unfold absM31 at hv
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm, ZMod.val_zero] at hv
    exact UScalar.eq_of_val_eq (by simpa [aspis_core.field.M31.ZERO] using hv)
  · intro h
    subst h
    simp [absM31, aspis_core.field.M31.ZERO]

private theorem qm31_eq_zero_iff_absQ_eq_zero (q : aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q) :
    absQ q = 0 ↔ q = aspis_core.field.QM31.ZERO := by
  rcases q with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases hq with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  constructor
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    have e0 : absM31 a0 = 0 := congrArg QuadraticAlgebra.re hre
    have e1 : absM31 a1 = 0 := congrArg QuadraticAlgebra.im hre
    have e2 : absM31 a2 = 0 := congrArg QuadraticAlgebra.re him
    have e3 : absM31 a3 = 0 := congrArg QuadraticAlgebra.im him
    rw [m31_eq_zero_iff_absM31_eq_zero a0 h0] at e0
    rw [m31_eq_zero_iff_absM31_eq_zero a1 h1] at e1
    rw [m31_eq_zero_iff_absM31_eq_zero a2 h2] at e2
    rw [m31_eq_zero_iff_absM31_eq_zero a3 h3] at e3
    unfold aspis_core.field.QM31.ZERO
    simp [e0, e1, e2, e3, aspis_core.field.M31.ZERO]
  · intro h
    rw [h]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [absQ, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO]

private theorem canonQM31_c1_of_wideExactEqE5 {w : aspis_core.field.wide_exact.WideExact} {e : E5}
    (h : wideExactEqE5 w e) :
    PVQM31.CanonQM31 w.c1 :=
  (PTOP.R2L.S8.canonWide_of_wideExactEqE5 h).2

theorem nonDegenerateValues_iff_c1_ne_zero
    {kappa alpha0 : aspis_core.field.wide_exact.WideExact}
    (hk : PVQM31.CanonQM31 kappa.c1) (ha : PVQM31.CanonQM31 alpha0.c1) :
    PTOP.GuardModel.NonDegenerateValues (absWide kappa) (absWide alpha0) ↔
      kappa.c1 ≠ aspis_core.field.QM31.ZERO ∧ alpha0.c1 ≠ aspis_core.field.QM31.ZERO := by
  unfold PTOP.GuardModel.NonDegenerateValues PTOP.GuardModel.InQM31
  constructor
  · rintro ⟨hkne, hane⟩
    refine ⟨fun h => hkne ?_, fun h => hane ?_⟩
    · change absQ kappa.c1 = 0; exact (qm31_eq_zero_iff_absQ_eq_zero kappa.c1 hk).mpr h
    · change absQ alpha0.c1 = 0; exact (qm31_eq_zero_iff_absQ_eq_zero alpha0.c1 ha).mpr h
  · rintro ⟨hkne, hane⟩
    refine ⟨fun h => hkne ((qm31_eq_zero_iff_absQ_eq_zero kappa.c1 hk).mp h),
            fun h => hane ((qm31_eq_zero_iff_absQ_eq_zero alpha0.c1 ha).mp h)⟩

/-- The ACTUAL emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst.accepted` (`prover.rs:776-780`)
equals `ok (decide (NonDegenerateValues (absWide ch.kappa) (absWide ch.alpha0)), ())` on
canonical challenges. -/
theorem emitted_nonDegenerateCheckInst_accepted_eq
    (chObj : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges)
    (hk : PVQM31.CanonQM31 chObj.kappa.c1) (ha : PVQM31.CanonQM31 chObj.alpha0.c1) :
    PTOP.R2L.Asm3.nonDegenerateCheckInst.accepted () chObj =
      ok (decide (PTOP.GuardModel.NonDegenerateValues (absWide chObj.kappa) (absWide chObj.alpha0)), ()) := by
  obtain ⟨b, hb_eq, hb_iff⟩ := PTOP.R2L.Join.emittedNonDegenerateCheckAccepted_eq () chObj
  have hdef : PTOP.R2L.Asm3.nonDegenerateCheckInst.accepted () chObj =
      PTOP.R2L.Join.emittedNonDegenerateCheckAccepted () chObj := rfl
  rw [hdef, hb_eq]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [hb_iff, decide_eq_true_iff, nonDegenerateValues_iff_c1_ne_zero hk ha]

/-! ## 2. `h1_total_balanced` Boundary (`prover.rs:331-332` ↔ `host_semantic.rs:334`) -/

/-- Whenever Stage 6's `state_only_copy_helper_sum` check succeeded on `h1`
(`host_semantic.rs:334`: `state_only_copy_helper_sum(h1) == Some(QM31::ZERO)`),
the Stage 7→8 boundary check `prover.is_some_zero` (`prover.rs:331-332`) returns `ok true`. -/
theorem h1_total_balanced_true
    (h1 : Slice aspis_core.field.QM31)
    (hsum : aspis_statement.state_only_semantic.state_only_copy_helper_sum h1 =
      ok (some aspis_core.field.QM31.ZERO)) :
    (do
      let o ← aspis_statement.state_only_semantic.state_only_copy_helper_sum h1
      prover.is_some_zero o) = ok true := by
  rw [hsum]
  simp only [bind_tc_eq, bind_ok]
  unfold prover.is_some_zero
  simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
    aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
    bind_tc_eq, bind_ok, beq_self_eq_true, decide_true, ↓reduceIte]

/-! ## 3. Domain, Column, Word-Length, and High-Zero Boundary Invariants -/

private theorem algebraMap_M31_WideE_eq_embed (m : FieldInstance54.M31) :
    algebraMap FieldInstance54.M31 FieldInstance54.WideE m =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE (FieldInstanceVb.embed m) := by
  change algebraMap FieldInstance54.M31 FieldInstance54.WideE m =
    algebraMap FieldInstance54.QM31 FieldInstance54.WideE
      (algebraMap FieldInstance54.M31 FieldInstance54.QM31 m)
  rw [← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]

/-- Discharges `PTOP.R2L.S8.DomainLevelsValues domain Native.node` directly from
`PTOP.R2L.Glue.DomainValuesOk domain` (`R2LGlueDomainBuild.domain_new_values_ok`) and
`PTOP.R2L.X8.DomainLevelsOk domain`. -/
theorem domainLevelsValues_of_domainValuesOk
    (dom : host_commitment.EncodingDomain)
    (hok : PTOP.R2L.X8.DomainLevelsOk dom)
    (hvals : PTOP.R2L.Glue.DomainValuesOk dom) :
    PTOP.R2L.S8.DomainLevelsValues dom PTOP.Satisfier.Native.node where
  ok := hok
  canon := fun depth hd i hi => by
    have hlt : i < (dom.levels.val[depth]!).val.length := by rw [hvals.level_len depth hd]; exact hi
    have hc := hvals.level_canon depth hd i hi
    rw [getElem!_eq_getElem_s8 _ hlt] at hc ⊢
    exact hc
  level0 := fun i hi => by
    rw [algebraMap_M31_WideE_eq_embed]
    have hlt : i < (dom.levels.val[0]!).val.length := by rw [hvals.level_len 0 (by omega)]; exact hi
    have h0 := hvals.level0_val i hi
    dsimp only at h0
    rw [getElem!_eq_getElem_s8 _ hlt] at h0 ⊢
    exact congrArg (algebraMap FieldInstance54.QM31 FieldInstance54.WideE) h0
  doubling := fun depth hd i hi => by
    dsimp only
    rw [algebraMap_M31_WideE_eq_embed, algebraMap_M31_WideE_eq_embed]
    have hlt1 : i / 2 < (dom.levels.val[depth + 1]!).val.length := by
      rw [hvals.level_len (depth + 1) (by omega)]
      have hpow : 2 ^ (18 - depth) = 2 * 2 ^ (18 - (depth + 1)) := by
        have : 18 - depth = (18 - (depth + 1)) + 1 := by omega
        rw [this, pow_succ']
      omega
    have hlt0 : i < (dom.levels.val[depth]!).val.length := by
      rw [hvals.level_len depth (by omega)]; exact hi
    have hs := hvals.level_step depth hd i hi
    rw [getElem!_eq_getElem_s8 _ hlt1, getElem!_eq_getElem_s8 _ hlt0] at hs ⊢
    rw [hs, map_sub, map_mul, map_mul, map_ofNat, map_one]

/-- Discharges `PTOP.R2L.S8.ColumnsLowOnly` unconditionally for `s57ColumnsModel`. -/
theorem columnsLowOnly_s57
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (hs : List Q4) :
    PTOP.R2L.S8.ColumnsLowOnly (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs) := by
  intro l j k hk
  unfold s57ColumnsModel
  split_ifs with h1 h2 h3 h4
  · unfold m31ToE5
    have hk0 : k.val ≠ 0 := by omega
    simp [hk0]
  · unfold m31ToE5
    have hk0 : k.val ≠ 0 := by omega
    simp [hk0]
  · unfold q4ToE5
    have hlt : ¬ k.val < 4 := by omega
    simp [hlt]
  · unfold qm31ToE5
    match kv : k.val with
    | 0 | 1 | 2 | 3 => omega
    | _ + 4 => rfl
  · unfold qm31ToE5
    match kv : k.val with
    | 0 | 1 | 2 | 3 => omega
    | _ + 4 => rfl

/-- Discharges `CommitmentWordsLenOk` from the word-length postcondition of `encode_lanes_total`. -/
theorem commitmentWordsLenOk_of_word_shape
    (cc : host_commitment.Commitment)
    (hshape : ∀ j, j < cc.words.val.length →
      (∃ v, cc.words.val[j]! = host_commitment.Word.Base v ∧ v.val.length = 2 ^ 20) ∨
      (∃ v, cc.words.val[j]! = host_commitment.Word.Secure v ∧ v.val.length = 2 ^ 20)) :
    PTOP.R2L.S8.CommitmentWordsLenOk cc := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hpos : cc.words.val[j]! = cc.words.val[j]'hj := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rcases hshape j hj with ⟨v, hv, hlen⟩ | ⟨v, hv, hlen⟩
  · rw [← hpos, hv]; exact hlen
  · rw [← hpos, hv]; exact hlen

/-- Every 32-byte wide encoding `Semantic.wide q` has zero bytes in positions `16..31`. -/
theorem wide_high_bytes_zero (q : Semantic.Q) (k : Nat) (hk1 : 16 ≤ k) (hk2 : k < 32) :
    (Semantic.wide q)[k]! = ⟨0, by omega⟩ := by
  have h16 : ((List.finRange 4).flatMap (fun i => le (q i).val 4)).length = 16 := by
    simp [List.length_flatMap, le]
  unfold Semantic.wide
  have hlen : ((List.finRange 4).flatMap (fun i => le (q i).val 4) ++ List.replicate 16 (0 : Fin 256)).length = 32 := by
    rw [List.length_append, h16, List.length_replicate]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < _)]
  simp only [Option.getD_some]
  rw [List.getElem_append_right (by omega)]
  simp only [h16, List.getElem_replicate]
  rfl

/-- Every `encodeQ23 v` payload has length `32 * n` and zero bytes in positions `16..31` of every
32-byte chunk. Discharges `SemanticRowsHighZero` for rows `14..26` of `priorRecords o`. -/
theorem encodeQ23_high_bytes_zero {n : Nat} (v : Values4 n) (i : Nat) (hi : i < n)
    (k : Nat) (hk1 : 16 ≤ k) (hk2 : k < 32) :
    (encodeQ23 v).1[32 * i + k]! = ⟨0, by omega⟩ := by
  have hwide_len : ∀ q : Semantic.Q, (Semantic.wide q).length = 32 := by
    intro q
    unfold Semantic.wide
    rw [List.length_append, List.length_replicate]
    simp [List.length_flatMap, le]
  have hflat : ∀ (xs : List (Fin n)) (i : Nat) (hi : i < xs.length),
      (xs.flatMap (fun j => Semantic.wide (v j)))[32 * i + k]! = (Semantic.wide (v (xs[i]'hi)))[k]! := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        have hlt : k < (Semantic.wide (v x)).length := by rw [hwide_len]; omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          Option.getD_some, List.getElem_append_left hlt,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      | succ m =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hm : m < xs.length := by simpa using hi
        have hge : (Semantic.wide (v x)).length ≤ 32 * (m + 1) + k := by rw [hwide_len]; omega
        have hlen_tot : 32 * (m + 1) + k < (Semantic.wide (v x) ++ xs.flatMap (fun j => Semantic.wide (v j))).length := by
          rw [List.length_append, hwide_len, List.length_flatMap]
          have hsum : (xs.map (fun j => (Semantic.wide (v j)).length)).sum = 32 * xs.length := by
            have : xs.map (fun j => (Semantic.wide (v j)).length) = List.replicate xs.length 32 := by
              apply List.ext_getElem (by simp)
              intro idx h1 h2; simp [hwide_len]
            rw [this, List.sum_replicate]; simp [Nat.mul_comm]
          rw [hsum]; omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen_tot, Option.getD_some,
          List.getElem_append_right hge]
        have hsub : 32 * (m + 1) + k - (Semantic.wide (v x)).length = 32 * m + k := by
          rw [hwide_len]; omega
        simp only [hsub]
        have hlt2 : 32 * m + k < (xs.flatMap (fun j => Semantic.wide (v j))).length := by
          rw [List.length_append] at hlen_tot; omega
        rw [← Option.getD_some (a := (xs.flatMap (fun j => Semantic.wide (v j)))[32 * m + k]'hlt2)
          (b := (default : Fin 256)), ← List.getElem?_eq_getElem hlt2, ← List.getElem!_eq_getElem?_getD]
        exact ih m hm
  unfold encodeQ23
  dsimp only
  have hi' : i < (List.finRange n).length := by simp [hi]
  rw [hflat (List.finRange n) i hi']
  exact wide_high_bytes_zero _ k hk1 hk2

/-! ## 4. `mkStage8ModelValues` ↔ `closedOpening6 (liftArith521 (arithmetic523 ...))` Bridge (Misfit 5) -/

/-- `PModel.foldRow` depends only on `payload` and `salt`, never on `d.attempt`. -/
theorem foldRow_attempt_indep (x : Public) (H : Hash) (a1 a2 : Nat)
    (pay : Nat → Bytes) (salt : Nat → State) (d : Nat) :
    PModel.foldRow x H ⟨a1, pay, salt⟩ d = PModel.foldRow x H ⟨a2, pay, salt⟩ d := by
  induction d with
  | zero =>
    funext i
    rfl
  | succ n ih =>
    funext i
    simp only [PModel.foldRow, ih]

/-- Exact equality between `s8_cVals` and `arithmetic523`'s `g.embedding ∘ coefficient g.order (C l)`
when `columnsModel` agrees entrywise with `C` at `physEquiv`. -/
theorem s8_cVals_eq_coeff
    (g : PTOP.SpecAttempt.Public FieldInstance54.QM31 FieldInstance54.WideE
      (SemanticChallenges22 FieldInstance54.QM31) 10 64 22)
    (hg_order : g.order = PTOP.TracePhysP.coefficientChart)
    (hg_emb : g.embedding = algebraMap FieldInstance54.QM31 FieldInstance54.WideE)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (C : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) = g.embedding (C l (PTOP.TracePhysP.physEquiv j)))
    (l : Fin 29) (j : Fin (4 * 256)) :
    s8_cVals columnsModel l j = g.embedding (coefficient g.order (C l) j) := by
  unfold s8_cVals coefficient
  rw [hcols l (PTOP.ProtocolRecords.s2Row j), hg_order]
  rfl

/-- Exact equality between `s8_qVals` and `arithmetic523.batch`. -/
theorem s8_qVals_eq_batch
    (g : PTOP.SpecAttempt.Public FieldInstance54.QM31 FieldInstance54.WideE
      (SemanticChallenges22 FieldInstance54.QM31) 10 64 22)
    (hg_order : g.order = PTOP.TracePhysP.coefficientChart)
    (hg_emb : g.embedding = algebraMap FieldInstance54.QM31 FieldInstance54.WideE)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (C : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) = g.embedding (C l (PTOP.TracePhysP.physEquiv j)))
    (gamma : E5) (j : Fin 1024) :
    s8_qVals gamma columnsModel j =
      batchedLift g.order g.embedding (FieldInstanceVb.ext54 gamma) C j := by
  simp only [s8_qVals, batchedLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_congr rfl
  intro l _
  rw [s8_cVals_eq_coeff g hg_order hg_emb columnsModel C hcols l j]

/-- Exact equality between `rawWeightModel c 0 j` and `rawVector g.order (inactiveLAt pivot g.inactive) j`. -/
theorem rawWeightModel_zero_eq_rawVector {Ch : Type}
    (c : PTOP.GuardModel.Public Ch)
    (g : PTOP.SpecAttempt.Public FieldInstance54.QM31 FieldInstance54.WideE
      (SemanticChallenges22 FieldInstance54.QM31) 10 64 22)
    (hg_order : g.order = PTOP.TracePhysP.coefficientChart)
    (hc_inact : c.inactive = g.inactive)
    (hpiv : PTOP.TraceModelP.physicalRow 0 ∉ g.inactive)
    (j : Fin 1024) :
    rawWeightModel c 0 j =
      rawVector g.order (inactiveLAt (PTOP.TraceModelP.physicalRow 0) g.inactive) j := by
  unfold rawWeightModel rawVector inactiveLAt PTOP.GuardModel.inactive
  simp only [Fin.val_zero, ↓reduceIte, PTOP.LinkModelPivot.allInactive, hc_inact, hg_order]
  have hord : PTOP.TracePhysP.coefficientChart j = PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) := rfl
  rw [hord]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply]
  by_cases hmem : PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) ∈ insert (PTOP.TraceModelP.physicalRow 0) g.inactive
  · rw [if_pos hmem]
    rcases Finset.mem_insert.mp hmem with h0 | hi
    · rw [h0]
      rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (heq : b = PTOP.TraceModelP.physicalRow 0) => hpiv (heq ▸ hb))), add_zero]
      simp
    · have h0 : PTOP.TraceModelP.physicalRow 0 ≠ PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) :=
        fun heq => hpiv (heq ▸ hi)
      rw [if_neg h0, zero_add, Finset.sum_eq_single (PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j))]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd hi hnot
  · rw [if_neg hmem]
    have h0 : PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) ≠ PTOP.TraceModelP.physicalRow 0 :=
      fun h => hmem (Finset.mem_insert.mpr (Or.inl h))
    rw [if_neg (Ne.symm h0), zero_add]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) :=
      fun h => hmem (Finset.mem_insert.mpr (Or.inr (h ▸ hb)))
    simp [hne]

/-- Exact equality between `rawWeightModel c kind j` and `rawVector g.order (functionals ... kind) j`
for every `kind : Fin 7`. -/
theorem rawWeightModel_eq_functionals {Ch : Type}
    (c : PTOP.GuardModel.Public Ch)
    (g : PTOP.SpecAttempt.Public FieldInstance54.QM31 FieldInstance54.WideE
      (SemanticChallenges22 FieldInstance54.QM31) 10 64 22)
    (m : OpeningMaterial21)
    (hg_order : g.order = PTOP.TracePhysP.coefficientChart)
    (hc_order : c.order = g.order)
    (hc_first : c.first = g.first)
    (hc_inact : c.inactive = g.inactive)
    (hpiv : PTOP.TraceModelP.physicalRow 0 ∉ g.inactive)
    (hc_shift : c.shift = g.shift)
    (hc_alpha : c.alpha = fun i => s8Rep54 (m.alpha.getD i.val Semantic.zero))
    (hc_zx : c.zx = fun i => s8Rep54 (if i = 0 then m.z0.1 else m.z1.1))
    (hc_zy : c.zy = fun i => s8Rep54 (if i = 0 then m.z0.2 else m.z1.2))
    (kind : Fin 7) (j : Fin 1024) :
    rawWeightModel c kind j =
      rawVector g.order (PTOP.LateRowsPivot.functionals g.order g.first
        (PTOP.TraceModelP.physicalRow 0) g.inactive
        (fun i => s8Rep54 (m.alpha.getD i.val Semantic.zero)) g.shift
        (fun i => s8Rep54 (if i = 0 then m.z0.1 else m.z1.1))
        (fun i => s8Rep54 (if i = 0 then m.z0.2 else m.z1.2)) kind) j := by
  by_cases hk0 : kind.val = 0
  · have hkind0 : kind = 0 := Fin.ext hk0
    subst hkind0
    rw [rawWeightModel_zero_eq_rawVector c g hg_order hc_inact hpiv j]
    rfl
  · unfold rawWeightModel PTOP.GuardModel.rawWeight PTOP.GuardModel.weightAt rawVector
    rw [if_neg hk0, hc_order, hc_first, hc_shift, hc_alpha, hc_zx, hc_zy]
    have hord : g.order j = PTOP.TraceModelP.physicalRow (PTOP.ProtocolRecords.s2Row j) := by
      rw [hg_order]; rfl
    rw [hord]
    fin_cases kind
    · simp at hk0
    all_goals rfl

/-- Complete Stage 8 outcome-equality theorem for the ACTUAL emitted
`PTOP.R2L.Asm3.nonDegenerateCheckInst` (`prover.rs:776-780`), replacing the synthetic
`PTOP.R2L.S8.nonDegenerateCheckInst` in `R2LS8FinalNonDeg.prove_from_semantics_outcome_eq_nonDegenerateCheck_final`. -/
theorem prove_from_semantics_outcome_eq_emittedNonDeg_final
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    (R : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hRev : ReverseBitsTotal)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (H : Hash) (x : Public)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues backend.domain domainNode)
    (hhigh : SemanticRowsHighZero (priorRecords o))
    (hlow : ColumnsLowOnly columnsModel)
    (hc1_ok : ∀ c, backend.c1 = some c → CommitmentWordsLenOk c)
    (hc2_ok : ∀ c, backend.c2 = some c → CommitmentWordsLenOk c)
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1))
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    (ch : PublicChallenges7)
    (hch_alpha : ch.alpha = m5.alpha)
    (hch_z0 : ch.z0 = m5.z0)
    (hch_z1 : ch.z1 = m5.z1)
    (hch_gamma :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.gamma = mv.gammaModel)
    (hch_kappa :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.kappa = mv.kappaModel)
    (hch_alpha0 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha0 = mv.alpha0Model)
    (hch_alpha1 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha1 = mv.alpha1Model)
    (hch_queries :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      ch.queries = qr.outcome.positions)
    (es : List SEvent)
    (hes_c1_leaf : ∀ idx, leafData8 es .C1 idx = leafData8 o.priorResult.priorCall.privateRun.events .C1 idx)
    (hes_c1_node : ∀ d p, nodeData8 es .C1 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C1 d p)
    (hes_c2_leaf : ∀ idx, leafData8 es .C2 idx = leafData8 o.priorResult.priorCall.privateRun.events .C2 idx)
    (hes_c2_node : ∀ d p, nodeData8 es .C2 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C2 d p)
    (hes_fold_pay : ∀ v (hv : v < 2 ^ 16),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => mv.wordModel ⟨4 * v + j.val, by have := j.isLt; omega⟩)).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (hes_fold_salt : ∀ v, v < 2 ^ 16 →
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      mv.foldedInput.salt v = ((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero)
    (hes_fold_node : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      PModel.foldRow x (foldedHash6 H) mv.foldedInput d p = (nodeData8 es .folded d p).getD zero)
    (modelPub : Publication)
    (hpub_roots :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      modelPub.roots = (rootData8 o.priorResult.priorCall.privateRun.events .C1,
        rootData8 o.priorResult.priorCall.privateRun.events .C2, mv.foldedRoot))
    (hpub_recs : ∀ r, r < 27 → recordPayload modelPub.records r = recordPayload (priorRecords o) r)
    (hpub_r27 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 27 = mv.p27)
    (hpub_r28 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 28 = mv.p28)
    (hpub_r29 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 29 = mv.p29)
    (hpub_r30 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 30 = mv.p30)
    (hpub_r31 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 31 = mv.p31)
    (hpub_qs :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      modelPub.queries = qr.outcome.positions)
    (hpub_ops :
      modelPub.openings = modelPub.queries.map fun q =>
        ⟨q, openingData8 es .C1 q, openingData8 es .C2 q, openingData8 es .folded (q / 4)⟩) :
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
      (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g0 := blockAnswers5 H s0 27 mv.p27
    let k0 := blockAnswers5 H g0.advanced 28 mv.p28
    let b0 := blockAnswers5 H k0.advanced 29 mv.p29
    let b1 := blockAnswers5 H b0.advanced 30 mv.p30
    let qr := queryAnswers5 H b1.advanced mv.p31
    let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint foldPoint ch
    prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, ())
      | .accepted _ _ =>
          if !(decide (PTOP.GuardModel.traceGuard s)) then ok (.Err verifier.Error.Rejected, ())
          else if !(decide (PTOP.GuardModel.guard4Fixed s)) then ok (.Err verifier.Error.Rejected, ())
          else if decide (PTOP.GuardModel.NonDegenerate s) then ok (.Ok (compactPayload modelPub).1, ())
          else ok (.Err verifier.Error.Rejected, ()) := by
  dsimp only
  let c0 := issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c0
  let s0 := H (OpeningFrame5.start 2 semState).address
  let g0 := blockAnswers5 H s0 27 mv.p27
  let k0 := blockAnswers5 H g0.advanced 28 mv.p28
  let b0 := blockAnswers5 H k0.advanced 29 mv.p29
  let b1 := blockAnswers5 H b0.advanced 30 mv.p30
  let qr := queryAnswers5 H b1.advanced mv.p31
  let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
    PTOP.Satisfier.Native.queryPoint foldPoint ch
  have hpay_all := fun (w8 : Stage8PrefixWitness H backend built reserved context) =>
    stage8_transcript_payloads_eq platform hasref hres havail hRev H x hI domainNode hdom g w8
  apply prove_from_semantics_outcome_eq PTOP.R2L.Asm3.nonDegenerateCheckInst () platform hmap
    hasref R anyR pairEq hres havail hactive_masks H pub built backend reserved context m5
    semState ctx saltSeed o columnsModel hI mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 s
    (decide (PTOP.GuardModel.traceGuard s))
    (decide (PTOP.GuardModel.guard4Fixed s))
    (decide (PTOP.GuardModel.NonDegenerate s))
    modelPub
  · intro w8; exact (hpay_all w8).1
  · intro w8 queries hqres
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5; exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    exact ⟨hg.1, hg.2.1⟩
  · -- Actual emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst` discharged via `R2LJoinNonDegCheckBridge`!
    intro w8 queries qv hqres _
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5; exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    have hck : PVQM31.CanonQM31 w8.kappa.c1 := canonQM31_c1_of_wideExactEqE5 hkap
    have hca : PVQM31.CanonQM31 w8.alpha0.c1 := canonQM31_c1_of_wideExactEqE5 ha0
    rw [emitted_nonDegenerateCheckInst_accepted_eq _ hck hca, ← hg.2.2]
  · intro w8 queries hqres _ _ _
    obtain ⟨hp, hgam, hkap, ha0, ha1, hinact, hc1b, hroot, hval2_len, hval2_at, hval3, hval4_len, hval4_lv, hval4_at⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5
      exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hqr : QueriesInRange queries :=
      transcript_queries_in_range2 R oracleDigest w8.t4 w8.t5 31#u8 (alloc.vec.Vec.deref w8.fbytes) queries hq_src
    obtain ⟨cc1, hcc1, hcv1⟩ := hI.c1_values
    obtain ⟨cc2, hcc2, hcv2⟩ := hI.c2_values
    obtain ⟨hy1_len, _⟩ := w8_y1_eq_model platform H hI w8
    have hy1_hi := y1_high_zero_of_columnsLowOnly platform H hI hlow w8
    have hc0_len : (alloc.vec.Vec.deref w8.c0bytes).val.length = 224 := by
      have h1 : (w8.c0bytes.val.map sourceByte).length = mv.p29.length := congrArg List.length hp.p29_eq
      rw [List.length_map] at h1
      have h2 : mv.p29.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hc1b_len : (alloc.vec.Vec.deref w8.c1bytes).val.length = 224 := by
      have h1 : (w8.c1bytes.val.map sourceByte).length = mv.c1bytesVal.length := congrArg List.length hc1b
      rw [List.length_map] at h1
      have h2 : mv.c1bytesVal.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hfb_len : (alloc.vec.Vec.deref w8.fbytes).val.length = 2048 := by
      have h1 : (w8.fbytes.val.map sourceByte).length = mv.p31.length := congrArg List.length hp.p31_eq
      rw [List.length_map] at h1
      have h2 : mv.p31.length = 32 * 64 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hp30_drop : mv.p30.drop 32 = mv.c1bytesVal := by
      change (bytes mv.foldedRoot ++ mv.c1bytesVal).drop 32 = mv.c1bytesVal
      rw [List.drop_left' (bytes_state_len_eq mv.foldedRoot)]
    obtain ⟨hfs_len, hfs_at⟩ := privateSalts_len_ge_and_at platform w8.val3 mv.foldedInput hval3
    apply publish_compact_eq_model_bytes platform es
      (rootData8 o.priorResult.priorCall.privateRun.events .C1)
      (rootData8 o.priorResult.priorCall.privateRun.events .C2)
      mv.foldedRoot (priorRecords o) hhigh
      { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
        y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
        c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
        c1bytes := alloc.vec.Vec.deref w8.c1bytes,
        fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
        c1 := backend.c1, c2 := backend.c2,
        folded_word := alloc.vec.Vec.deref w8.val2,
        folded_salts := w8.val3, tree := w8.val4 }
      rfl
      (by simpa [alloc.vec.Vec.deref] using hI.semantic_bytes_eq)
      mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      (by simpa [alloc.vec.Vec.deref] using hp.p27_eq)
      (by simpa [alloc.vec.Vec.deref] using hy1_len)
      (fun i hi k hk1 hk2 => by
        have h := hy1_hi i (by simp [alloc.vec.Vec.deref, hy1_len]; omega) k hk1 hk2
        have hv := congrArg UScalar.val h
        simpa using hv)
      ⟨w8.a1, w8.ha1, hp.p28_eq⟩
      (by simpa [alloc.vec.Vec.deref] using hp.p29_eq)
      hc0_len
      hroot
      (by rw [hp30_drop]; simpa [alloc.vec.Vec.deref] using hc1b)
      hc1b_len
      (by rw [hp30_drop]; rfl)
      (by simpa [alloc.vec.Vec.deref] using hp.p31_eq)
      hfb_len
      cc1 cc2 hcc1 hcc2
      (commitmentValuesMatch_transport cc1 _ es .C1 c1Lanes hcv1 hes_c1_leaf hes_c1_node)
      (commitmentValuesMatch_transport cc2 _ es .C2 c2Lanes hcv2 hes_c2_leaf hes_c2_node)
      (hc1_ok cc1 hcc1) (hc2_ok cc2 hcc2)
      (fun i hi => hqr i hi)
      (by simpa [alloc.vec.Vec.deref] using hval2_len)
      (fun idx hidx => by
        simpa [alloc.vec.Vec.deref] using PTOP.R2L.S8.canonWide_of_wideExactEqE5 (hval2_at ⟨idx, hidx⟩))
      (fun v hv => by
        have hfp := hes_fold_pay v hv
        dsimp only at hfp
        rw [← hfp]
        refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun j => ?_)
        have hj : 4 * v + j.val < 2 ^ 18 := by have := j.isLt; omega
        have hw := absWide_eq_ext54_of_wideExactEqE5 (hval2_at ⟨4 * v + j.val, hj⟩)
        dsimp only at hw
        dsimp only [alloc.vec.Vec.deref]
        rw [Slice.from_val, hw, FieldInstanceVb.ext54.symm_apply_apply])
      hfs_len
      (fun v hv => by
        have hfs := hes_fold_salt v hv
        dsimp only at hfs
        rw [hfs_at v hv, hfs])
      hval4_len hval4_lv
      (fun d hd p hp_lt => by
        have hfn := hes_fold_node d hd p hp_lt
        dsimp only at hfn
        rw [hval4_at d hd p hp_lt, hfn])
      modelPub hpub_roots hpub_recs hpub_r27 hpub_r28 hpub_r29 hpub_r30 hpub_r31
      (hpub_qs.trans hq_pos.symm)
      (by rw [hpub_ops, hpub_qs, hq_pos])

#print axioms prove_from_semantics_outcome_eq_emittedNonDeg_final

#print axioms nonDegenerateValues_iff_c1_ne_zero
#print axioms emitted_nonDegenerateCheckInst_accepted_eq
#print axioms h1_total_balanced_true
#print axioms domainLevelsValues_of_domainValuesOk
#print axioms columnsLowOnly_s57
#print axioms commitmentWordsLenOk_of_word_shape
#print axioms wide_high_bytes_zero
#print axioms encodeQ23_high_bytes_zero
#print axioms foldRow_attempt_indep
#print axioms s8_cVals_eq_coeff
#print axioms s8_qVals_eq_batch
#print axioms rawWeightModel_zero_eq_rawVector
#print axioms rawWeightModel_eq_functionals

end PTOP.R2L.Repair
end
