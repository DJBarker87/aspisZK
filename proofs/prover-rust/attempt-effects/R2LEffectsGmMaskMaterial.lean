import R2LEffectsGmMaskSampling
import R2LEffectsMaskSeed
import R2LMaterialSamplePadding

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Program combinator matching Material.sampleThen, preserving error state and suffix. -/
def sampleThenProgram {V W A : Type}
    (step : ((core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A))
    (k : V → SeedExpander Hash →
      ((core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A))
    (next : (core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  step fun pair =>
    match pair.1 with
    | .Ok v => k v pair.2 next
    | .Err e => next (.Err e, pair.2)

theorem sample_then_hash {V W : Type}
    (sample : Result ((core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash))
    (k : V → SeedExpander Hash →
      Result ((core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash))
    (h : Hash)
    (hs : ∀ out, sample = ok out → out.2.hash = h)
    (hk : ∀ v st out, st.hash = h → k v st = ok out → out.2.hash = h)
    out (returned : Material.sampleThen sample k = ok out) :
    out.2.hash = h := by
  rw [Material.sampleThen_match] at returned
  obtain ⟨⟨r, st⟩, hr, returned⟩ := I1.bind_returns _ _ _ returned
  have hst : st.hash = h := hs (r, st) hr
  simp only [uncurry_apply_pair] at returned
  cases r with
  | Ok v => exact hk v st out hst returned
  | Err e => cases Result.ok_injective returned; exact hst

theorem sample_then_source_program {V W A : Type} (oracle : Hash)
    (sample : Result ((core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash))
    (step : ((core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A))
    (k : V → SeedExpander Hash →
      Result ((core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash))
    (kp : V → SeedExpander Hash →
      ((core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hs_hash : ∀ out, sample = ok out → out.2.hash = oracle)
    (hs_prog : ∀ next : (core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A),
      Aeneas.Std.bind sample (fun v => (eval oracle (next v)).2) = (eval oracle (step next)).2)
    (hk_prog : ∀ v st, st.hash = oracle →
      ∀ next : (core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A),
      Aeneas.Std.bind (k v st) (fun w => (eval oracle (next w)).2) = (eval oracle (kp v st next)).2)
    (next : (core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (Material.sampleThen sample k) (fun w => (eval oracle (next w)).2) =
      (eval oracle (sampleThenProgram step kp next)).2 := by
  rw [Material.sampleThen_match]
  unfold sampleThenProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← hs_prog]
  apply effect_bind_returned_congr
  rintro ⟨r, st⟩ hr
  have hst : st.hash = oracle := hs_hash (r, st) hr
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => simp only [bind_ok]
  | Ok v => exact hk_prog v st hst next

theorem sample_g_hash (platform : I1.PlatformWord64) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) out
    (returned : sample_mask_g oracleDigest self active dependent = ok out) :
    out.2.hash = self.hash := by
  rw [Material.sample_g platform] at returned
  unfold Material.sampleG at returned
  obtain ⟨⟨r, st, values⟩, hr, returned⟩ := I1.bind_returns _ _ _ returned
  have hst := fill_values_hash (Material.maskSampleQM31 oracleDigest)
    (mask_qm31_hash oracleDigest) 1024 self _ (r, st, values) hr
  simp only [uncurry_apply_pair] at returned
  cases r with
  | Err e => cases Result.ok_injective returned; exact hst
  | Ok _ =>
    dsimp only at returned
    obtain ⟨⟨r1, balanced⟩, _, returned⟩ := I1.bind_returns _ _ _ returned
    simp only [uncurry_apply_pair] at returned
    cases r1 <;> (cases Result.ok_injective returned; exact hst)

/-- Complete Program for sample_mask_cells. -/
def sampleCellsProgram {A : Type} (self : SeedExpander Hash) (count : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  fillValuesProgram (rejectMaskProgram 16) count.val self
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 count) fun triple =>
    match triple.1 with
    | .Ok _ => next (.Ok triple.2.2, triple.2.1)
    | .Err e => next (.Err e, triple.2.1)

theorem sample_cells_hash (self : SeedExpander Hash) (count : Usize) out
    (returned : sample_mask_cells oracleDigest self count = ok out) :
    out.2.hash = self.hash := by
  unfold sample_mask_cells at returned
  dsimp only at returned
  rw [Material.mask_m31_into] at returned
  obtain ⟨⟨r, st, values⟩, hr, returned⟩ := I1.bind_returns _ _ _ returned
  have hst := fill_values_hash (Material.rejectMaskM31 oracleDigest 16)
    (mask_rejection_hash oracleDigest 16) count.val self _ (r, st, values) hr
  simp only [uncurry_apply_pair] at returned
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at returned
  all_goals (cases Result.ok_injective returned; exact hst)

theorem sample_cells_source_program {A : Type} (oracle : Hash)
    (self : SeedExpander Hash) (sameOracle : self.hash = oracle) (count : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_mask_cells oracleDigest self count)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sampleCellsProgram self count next)).2 := by
  unfold sample_mask_cells sampleCellsProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← mask_m31_into_source_program oracle self sameOracle]
  apply effect_bind_congr
  rintro ⟨r, st, values⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Complete Program for sample_mask_columns (10 sequential columns). -/
def sampleColumnsProgram {A : Type} (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
      StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  sampleThenProgram (sampleColumnProgram self active dependent) (fun v0 st1 =>
  sampleThenProgram (sampleColumnProgram st1 active dependent) (fun v1 st2 =>
  sampleThenProgram (sampleColumnProgram st2 active dependent) (fun v2 st3 =>
  sampleThenProgram (sampleColumnProgram st3 active dependent) (fun v3 st4 =>
  sampleThenProgram (sampleColumnProgram st4 active dependent) (fun v4 st5 =>
  sampleThenProgram (sampleColumnProgram st5 active dependent) (fun v5 st6 =>
  sampleThenProgram (sampleColumnProgram st6 active dependent) (fun v6 st7 =>
  sampleThenProgram (sampleColumnProgram st7 active dependent) (fun v7 st8 =>
  sampleThenProgram (sampleColumnProgram st8 active dependent) (fun v8 st9 =>
  sampleThenProgram (sampleColumnProgram st9 active dependent) (fun v9 st10 k =>
    k (.Ok (Array.make 10#usize [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]), st10))))))))))) next

theorem sample_columns_hash (platform : I1.PlatformWord64) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) out
    (returned : sample_mask_columns oracleDigest self active dependent = ok out) :
    out.2.hash = self.hash := by
  rw [Material.sample_columns platform] at returned
  unfold Material.sampleColumns at returned
  have hcol : ∀ (st : SeedExpander Hash) o,
      st.hash = self.hash → Material.sampleColumn oracleDigest st active dependent = ok o →
      o.2.hash = self.hash := fun st o hst ho =>
    (sample_column_hash st active dependent o ho).trans hst
  refine sample_then_hash _ _ self.hash (hcol self · rfl) (fun _ st1 o1 h1 r1 => ?_) out returned
  refine sample_then_hash _ _ self.hash (hcol st1 · h1) (fun _ st2 o2 h2 r2 => ?_) o1 r1
  refine sample_then_hash _ _ self.hash (hcol st2 · h2) (fun _ st3 o3 h3 r3 => ?_) o2 r2
  refine sample_then_hash _ _ self.hash (hcol st3 · h3) (fun _ st4 o4 h4 r4 => ?_) o3 r3
  refine sample_then_hash _ _ self.hash (hcol st4 · h4) (fun _ st5 o5 h5 r5 => ?_) o4 r4
  refine sample_then_hash _ _ self.hash (hcol st5 · h5) (fun _ st6 o6 h6 r6 => ?_) o5 r5
  refine sample_then_hash _ _ self.hash (hcol st6 · h6) (fun _ st7 o7 h7 r7 => ?_) o6 r6
  refine sample_then_hash _ _ self.hash (hcol st7 · h7) (fun _ st8 o8 h8 r8 => ?_) o7 r7
  refine sample_then_hash _ _ self.hash (hcol st8 · h8) (fun _ st9 o9 h9 r9 => ?_) o8 r8
  refine sample_then_hash _ _ self.hash (hcol st9 · h9) (fun _ st10 o10 h10 r10 => ?_) o9 r9
  cases Result.ok_injective r10; exact h10

theorem sample_columns_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
      StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_mask_columns oracleDigest self active dependent)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sampleColumnsProgram self active dependent next)).2 := by
  rw [Material.sample_columns platform]
  unfold Material.sampleColumns sampleColumnsProgram
  have hcol_hash : ∀ (st : SeedExpander Hash) o,
      st.hash = oracle → Material.sampleColumn oracleDigest st active dependent = ok o →
      o.2.hash = oracle := fun st o hst ho =>
    (sample_column_hash st active dependent o ho).trans hst
  have hcol_prog : ∀ (st : SeedExpander Hash), st.hash = oracle →
      ∀ k : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
          SeedExpander Hash → Program Bytes State (Result A),
      Aeneas.Std.bind (Material.sampleColumn oracleDigest st active dependent)
        (fun v => (eval oracle (k v)).2) =
        (eval oracle (sampleColumnProgram st active dependent k)).2 := by
    intro st hst k
    rw [← Material.sample_column platform]
    exact sample_column_source_program platform oracle st hst active dependent k
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash self · sameOracle) (hcol_prog self sameOracle) (fun _ st1 h1 k1 => ?_) next
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st1 · h1) (hcol_prog st1 h1) (fun _ st2 h2 k2 => ?_) k1
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st2 · h2) (hcol_prog st2 h2) (fun _ st3 h3 k3 => ?_) k2
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st3 · h3) (hcol_prog st3 h3) (fun _ st4 h4 k4 => ?_) k3
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st4 · h4) (hcol_prog st4 h4) (fun _ st5 h5 k5 => ?_) k4
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st5 · h5) (hcol_prog st5 h5) (fun _ st6 h6 k6 => ?_) k5
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st6 · h6) (hcol_prog st6 h6) (fun _ st7 h7 k7 => ?_) k6
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st7 · h7) (hcol_prog st7 h7) (fun _ st8 h8 k8 => ?_) k7
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st8 · h8) (hcol_prog st8 h8) (fun _ st9 h9 k9 => ?_) k8
  refine sample_then_source_program oracle _ _ _ _ (hcol_hash st9 · h9) (hcol_prog st9 h9) (fun _ st10 _ k10 => ?_) k9
  simp only [bind_ok]

/-- Complete Program for Material.paddingValues (symbolic induction on n). -/
def paddingValuesProgram {A : Type} (active : Array Bool 1024#usize) (dependent : Usize) :
    Nat → SeedExpander Hash → alloc.vec.Vec aspis_core.field.QM31 → Usize →
    ((core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0, self, values, _, next => next (.Ok values, self)
  | n + 1, self, values, row, next =>
    resultProgram (Array.index_usize active row) fun isActive =>
      if isActive then
        resultProgram (alloc.vec.Vec.push values aspis_core.field.QM31.ZERO) fun appended =>
          paddingValuesProgram active dependent n self appended (Usize.wrapping_add row 1#usize) next
      else if row != dependent then
        maskQM31Program self fun pair =>
          match pair.1 with
          | .Err e => next (.Err e, pair.2)
          | .Ok value =>
            resultProgram (alloc.vec.Vec.push values value) fun appended =>
              paddingValuesProgram active dependent n pair.2 appended (Usize.wrapping_add row 1#usize) next
      else
        resultProgram (alloc.vec.Vec.push values aspis_core.field.QM31.ZERO) fun appended =>
          paddingValuesProgram active dependent n self appended (Usize.wrapping_add row 1#usize) next

theorem padding_values_source_program {A : Type} (oracle : Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) (n : Nat) :
    ∀ (self : SeedExpander Hash), self.hash = oracle →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize)
      (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
        SeedExpander Hash → Program Bytes State (Result A)),
    Aeneas.Std.bind (Material.paddingValues oracleDigest active dependent n self values row)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (paddingValuesProgram active dependent n self values row next)).2 := by
  induction n with
  | zero => intros; simp only [Material.paddingValues, paddingValuesProgram, bind_ok]
  | succ n ih =>
    intro self sameOracle values row next
    simp only [Material.paddingValues, paddingValuesProgram, result_program_eval,
      bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    intro isActive
    by_cases hact : isActive = true
    · subst hact
      simp only [ite_true, Material.sampleThen_match, bind_tc_eq, bind_ok, uncurry_apply_pair,
        Std.bind_assoc, result_program_eval]
      apply effect_bind_congr
      intro appended
      exact ih self sameOracle appended (Usize.wrapping_add row 1#usize) next
    · have hf : isActive = false := Bool.eq_false_iff.mpr hact
      subst hf
      simp only [Bool.false_eq_true, ite_false]
      by_cases hdep : (row != dependent) = true
      · simp only [hdep, ite_true, Material.sampleThen_match, bind_tc_eq, Std.bind_assoc]
        rw [← mask_qm31_source_program oracle self sameOracle]
        apply effect_bind_returned_congr
        rintro ⟨r, st⟩ hr
        have hst : st.hash = oracle := (mask_qm31_hash oracleDigest self (r, st) hr).trans sameOracle
        simp only [uncurry_apply_pair]
        cases r with
        | Err e => simp only [bind_ok]
        | Ok value =>
          simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
          apply effect_bind_congr
          intro appended
          exact ih st hst appended (Usize.wrapping_add row 1#usize) next
      · have hdf : (row != dependent) = false := Bool.eq_false_iff.mpr hdep
        simp only [hdf, Bool.false_eq_true, ite_false, Material.sampleThen_match, bind_tc_eq,
          bind_ok, uncurry_apply_pair, Std.bind_assoc, result_program_eval]
        apply effect_bind_congr
        intro appended
        exact ih self sameOracle appended (Usize.wrapping_add row 1#usize) next

/-- Complete Program for sample_mask_h1_padding (1024-row padding traversal + pure balancing). -/
def samplePaddingProgram {A : Type} (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  paddingValuesProgram active dependent 1024 self
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize fun pair =>
    match pair.1 with
    | .Err e => next (.Err e, pair.2)
    | .Ok values =>
      let (slice, giveBack) := alloc.vec.Vec.deref_mut values
      resultProgram (Material.balanceTable slice dependent active) fun bres =>
        match bres.1 with
        | .Ok _ => next (.Ok (giveBack bres.2), pair.2)
        | .Err e => next (.Err e, pair.2)

theorem sample_padding_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_mask_h1_padding oracleDigest self active dependent)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (samplePaddingProgram self active dependent next)).2 := by
  rw [Material.sample_padding platform]
  unfold Material.samplePadding samplePaddingProgram
  rw [Material.sampleThen_match]
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← padding_values_source_program oracle active dependent 1024 self sameOracle]
  apply effect_bind_congr
  rintro ⟨r, st⟩
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => simp only [bind_ok]
  | Ok values =>
    rcases hdm : alloc.vec.Vec.deref_mut values with ⟨slice, giveBack⟩
    simp only [hdm]
    change Aeneas.Std.bind
      (do
        let (r, balanced) ← Material.balanceTable slice dependent active
        match r with
        | .Ok _ => ok (core.result.Result.Ok (giveBack balanced), st)
        | .Err error => ok (core.result.Result.Err error, st))
      (fun value => (eval oracle (next value)).2) = _
    simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    rintro ⟨r1, balanced⟩
    simp only [uncurry_apply_pair]
    cases r1 <;> simp only [bind_ok]

/-- Complete Program for build_mask_material_for_layout under any nonce store T1.
Preserves nonce-store refusal, zero-entropy refusal, maskSeed digest, and all
subsequent SeedExpander reads (cells, 10 columns, g, h1_padding) in exact order. -/
def buildMaskMaterialProgram {T1 A : Type}
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × T1 →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (storeInst.reserve nonce_store context.statement_digest context.mask_nonce) fun rsv =>
    if rsv.1 then
      maskSeedProgram precommit_binding context private_entropy fun seedRes =>
        match seedRes with
        | .Err e => next (.Err e, rsv.2)
        | .Ok seed =>
          let exp0 : SeedExpander Hash :=
            { hash := oracle, seed := seed, counter := 0#u64,
              block := Array.repeat 32#usize 0#u8, word := 8#usize }
          resultProgram (first_inactive_row active) fun inactive_dependent =>
            sampleCellsProgram exp0 (Slice.len cells) fun r1 =>
              match r1.1 with
              | .Err e => next (.Err e, rsv.2)
              | .Ok val1 =>
                sampleColumnsProgram r1.2 active inactive_dependent fun r2 =>
                  match r2.1 with
                  | .Err e => next (.Err e, rsv.2)
                  | .Ok val2 =>
                    sampleGProgram r2.2 active inactive_dependent fun r3 =>
                      match r3.1 with
                      | .Err e => next (.Err e, rsv.2)
                      | .Ok val3 =>
                        samplePaddingProgram r3.2 active inactive_dependent fun r4 =>
                          match r4.1 with
                          | .Err e => next (.Err e, rsv.2)
                          | .Ok val4 =>
                            next (.Ok {
                              c1 := val1,
                              mask_only_c1 := val2,
                              g := val3,
                              h1_padding := val4,
                              mask_nonce := context.mask_nonce
                            }, rsv.2)
    else
      next (.Err .ReusedMaskNonce, rsv.2)

theorem build_mask_material_source_program {T1 A : Type} (platform : I1.PlatformWord64)
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × T1 →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (build_mask_material_for_layout oracleDigest storeInst oracle
        precommit_binding context private_entropy nonce_store cells active)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (buildMaskMaterialProgram storeInst oracle precommit_binding context
        private_entropy nonce_store cells active next)).2 := by
  unfold build_mask_material_for_layout buildMaskMaterialProgram
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  rintro ⟨b, nonce_store1⟩
  simp only [uncurry_apply_pair]
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
  | true =>
    simp only [ite_true, bind_tc_eq, Std.bind_assoc]
    rw [← mask_seed_source_program oracle precommit_binding private_entropy context]
    apply effect_bind_congr
    intro r
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok seed =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, SeedExpander.new,
        bind_tc_eq, bind_ok, Std.bind_assoc, result_program_eval]
      apply effect_bind_congr
      intro inactive_dependent
      let exp0 : SeedExpander Hash :=
        { hash := oracle, seed := seed, counter := 0#u64,
          block := Array.repeat 32#usize 0#u8, word := 8#usize }
      rw [← sample_cells_source_program oracle exp0 rfl (Slice.len cells)]
      apply effect_bind_returned_congr
      rintro ⟨r1, exp1⟩ hr1
      have hexp1 : exp1.hash = oracle := sample_cells_hash exp0 (Slice.len cells) (r1, exp1) hr1
      simp only [uncurry_apply_pair]
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, Std.bind_assoc]
        rw [← sample_columns_source_program platform oracle exp1 hexp1 active inactive_dependent]
        apply effect_bind_returned_congr
        rintro ⟨r2, exp2⟩ hr2
        have hexp2 : exp2.hash = oracle :=
          (sample_columns_hash platform exp1 active inactive_dependent (r2, exp2) hr2).trans hexp1
        simp only [uncurry_apply_pair]
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, Std.bind_assoc]
          rw [← sample_g_source_program platform oracle exp2 hexp2 active inactive_dependent]
          apply effect_bind_returned_congr
          rintro ⟨r3, exp3⟩ hr3
          have hexp3 : exp3.hash = oracle :=
            (sample_g_hash platform exp2 active inactive_dependent (r3, exp3) hr3).trans hexp2
          simp only [uncurry_apply_pair]
          cases r3 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          | Ok val3 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, Std.bind_assoc]
            rw [← sample_padding_source_program platform oracle exp3 hexp3 active inactive_dependent]
            apply effect_bind_congr
            rintro ⟨r4, exp4⟩
            simp only [uncurry_apply_pair]
            cases r4 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]

#print axioms sample_cells_source_program
#print axioms sample_columns_source_program
#print axioms sample_padding_source_program
#print axioms build_mask_material_source_program
end PTOP.R2L.Gm
end
