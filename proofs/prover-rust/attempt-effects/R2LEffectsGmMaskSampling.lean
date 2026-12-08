import R2LEffectsGmExpanderFrames
import R2LMaterialSampleG
import R2LMaterialSampleColumns

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Complete Program for sampling one QM31 from SeedExpander. -/
def maskQM31Program {A : Type} (self : SeedExpander Hash)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  rejectMaskProgram 16 self fun p1 =>
    match p1.1 with
    | .Err e => next (.Err e, p1.2)
    | .Ok a => rejectMaskProgram 16 p1.2 fun p2 =>
      match p2.1 with
      | .Err e => next (.Err e, p2.2)
      | .Ok b => rejectMaskProgram 16 p2.2 fun p3 =>
        match p3.1 with
        | .Err e => next (.Err e, p3.2)
        | .Ok c => rejectMaskProgram 16 p3.2 fun p4 =>
          match p4.1 with
          | .Err e => next (.Err e, p4.2)
          | .Ok d => next (.Ok {c0 := {a := a, b := b}, c1 := {a := c, b := d}}, p4.2)

theorem mask_qm31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) out
    (returned : Material.maskSampleQM31 dg self = ok out) :
    out.2.hash = self.hash := by
  unfold Material.maskSampleQM31 at returned
  rw [Material.sampleThen_match] at returned
  obtain ⟨⟨r1,s1⟩,h1,returned⟩ := I1.bind_returns _ _ _ returned
  have hs1 := mask_rejection_hash dg 16 self (r1,s1) h1
  simp only [uncurry_apply_pair] at returned
  cases r1 with
  | Err e => cases Result.ok_injective returned; exact hs1
  | Ok a =>
    dsimp only at returned
    rw [Material.sampleThen_match] at returned
    obtain ⟨⟨r2,s2⟩,h2,returned⟩ := I1.bind_returns _ _ _ returned
    have hs2 := (mask_rejection_hash dg 16 s1 (r2,s2) h2).trans hs1
    simp only [uncurry_apply_pair] at returned
    cases r2 with
    | Err e => cases Result.ok_injective returned; exact hs2
    | Ok b =>
      dsimp only at returned
      rw [Material.sampleThen_match] at returned
      obtain ⟨⟨r3,s3⟩,h3,returned⟩ := I1.bind_returns _ _ _ returned
      have hs3 := (mask_rejection_hash dg 16 s2 (r3,s3) h3).trans hs2
      simp only [uncurry_apply_pair] at returned
      cases r3 with
      | Err e => cases Result.ok_injective returned; exact hs3
      | Ok c =>
        dsimp only at returned
        rw [Material.sampleThen_match] at returned
        obtain ⟨⟨r4,s4⟩,h4,returned⟩ := I1.bind_returns _ _ _ returned
        have hs4 := (mask_rejection_hash dg 16 s3 (r4,s4) h4).trans hs3
        simp only [uncurry_apply_pair] at returned
        cases r4 with
        | Err e => cases Result.ok_injective returned; exact hs4
        | Ok d => cases Result.ok_injective returned; exact hs4

theorem mask_qm31_source_program {A : Type} (oracle : Hash)
    (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (Material.maskSampleQM31 oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (maskQM31Program self next)).2 := by
  unfold Material.maskSampleQM31 maskQM31Program
  rw [Material.sampleThen_match]
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← mask_rejection_source_program oracle 16 self sameOracle]
  apply effect_bind_returned_congr
  rintro ⟨r1,s1⟩ h1
  have hs1 : s1.hash = oracle := (mask_rejection_hash oracleDigest 16 self (r1,s1) h1).trans sameOracle
  simp only [uncurry_apply_pair]
  cases r1 with
  | Err e => simp only [bind_ok]
  | Ok a =>
    dsimp only
    rw [Material.sampleThen_match]
    simp only [bind_tc_eq, Std.bind_assoc]
    rw [← mask_rejection_source_program oracle 16 s1 hs1]
    apply effect_bind_returned_congr
    rintro ⟨r2,s2⟩ h2
    have hs2 : s2.hash = oracle := (mask_rejection_hash oracleDigest 16 s1 (r2,s2) h2).trans hs1
    simp only [uncurry_apply_pair]
    cases r2 with
    | Err e => simp only [bind_ok]
    | Ok b =>
      dsimp only
      rw [Material.sampleThen_match]
      simp only [bind_tc_eq, Std.bind_assoc]
      rw [← mask_rejection_source_program oracle 16 s2 hs2]
      apply effect_bind_returned_congr
      rintro ⟨r3,s3⟩ h3
      have hs3 : s3.hash = oracle := (mask_rejection_hash oracleDigest 16 s2 (r3,s3) h3).trans hs2
      simp only [uncurry_apply_pair]
      cases r3 with
      | Err e => simp only [bind_ok]
      | Ok c =>
        dsimp only
        rw [Material.sampleThen_match]
        simp only [bind_tc_eq, Std.bind_assoc]
        rw [← mask_rejection_source_program oracle 16 s3 hs3]
        apply effect_bind_returned_congr
        rintro ⟨r4,s4⟩ h4
        simp only [uncurry_apply_pair]
        cases r4 with
        | Err e => simp only [bind_ok]
        | Ok d => simp only [bind_ok]

/-- Generic finite vector-fill Program over any SeedExpander item sampler. -/
def fillValuesProgram {Item A : Type}
    (itemProg : SeedExpander Hash →
      ((core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A)) :
    Nat → SeedExpander Hash → alloc.vec.Vec Item →
    ((core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
      alloc.vec.Vec Item → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, self, values, next => next (.Ok (), self, values)
  | n+1, self, values, next =>
    itemProg self fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          fillValuesProgram itemProg n pair.2 appended next

theorem fill_values_hash {Item : Type}
    (sample : SeedExpander Hash → Result ((core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash))
    (hstep : ∀ self out, sample self = ok out → out.2.hash = self.hash) (n : Nat) :
    ∀ (self : SeedExpander Hash) (values : alloc.vec.Vec Item) out,
    Material.fillValues sample n self values = ok out → out.2.1.hash = self.hash := by
  induction n with
  | zero =>
    intro self values out returned
    simp only [Material.fillValues] at returned
    cases Result.ok_injective returned
    rfl
  | succ n ih =>
    intro self values out returned
    simp only [Material.fillValues] at returned
    obtain ⟨⟨r,st⟩,hr,returned⟩ := I1.bind_returns _ _ _ returned
    have hst := hstep self (r,st) hr
    simp only [uncurry_apply_pair] at returned
    cases r with
    | Err e => cases Result.ok_injective returned; exact hst
    | Ok value =>
      obtain ⟨appended,_,returned⟩ := I1.bind_returns _ _ _ returned
      exact (ih st appended out returned).trans hst

theorem fill_values_source_program {Item A : Type} (oracle : Hash)
    (sample : SeedExpander Hash → Result ((core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash))
    (itemProg : SeedExpander Hash →
      ((core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hstep : ∀ self out, sample self = ok out → out.2.hash = self.hash)
    (hprog : ∀ self, self.hash = oracle →
      ∀ next : (core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A),
      Aeneas.Std.bind (sample self) (fun v => (eval oracle (next v)).2) =
        (eval oracle (itemProg self next)).2) (n : Nat) :
    ∀ (self : SeedExpander Hash), self.hash = oracle →
    ∀ (values : alloc.vec.Vec Item)
      (next : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
        alloc.vec.Vec Item → Program Bytes State (Result A)),
    Aeneas.Std.bind (Material.fillValues sample n self values)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (fillValuesProgram itemProg n self values next)).2 := by
  induction n with
  | zero => intros; simp only [Material.fillValues, fillValuesProgram, bind_ok]
  | succ n ih =>
    intro self sameOracle values next
    simp only [Material.fillValues, fillValuesProgram, bind_tc_eq, Std.bind_assoc]
    rw [← hprog self sameOracle]
    apply effect_bind_returned_congr
    rintro ⟨r,st⟩ hr
    have hst : st.hash = oracle := (hstep self (r,st) hr).trans sameOracle
    simp only [uncurry_apply_pair]
    cases r with
    | Err e => simp only [bind_ok]
    | Ok value =>
      simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
      apply effect_bind_congr
      intro appended
      exact ih st hst appended next

theorem mask_m31_into_source_program {A : Type} (oracle : Hash)
    (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (values : alloc.vec.Vec aspis_core.field.M31) (count : Usize)
    (next : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
      alloc.vec.Vec aspis_core.field.M31 → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_m31_into oracleDigest self values count)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (fillValuesProgram (rejectMaskProgram 16) count.val self values next)).2 := by
  rw [Material.mask_m31_into]
  exact fill_values_source_program oracle (Material.rejectMaskM31 oracleDigest 16)
    (rejectMaskProgram 16) (mask_rejection_hash oracleDigest 16)
    (mask_rejection_source_program oracle 16) count.val self sameOracle values next

theorem mask_qm31_into_source_program {A : Type} (oracle : Hash)
    (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (values : alloc.vec.Vec aspis_core.field.QM31) (count : Usize)
    (next : (core.result.Result Unit StateOnlyMaskBuildError) × SeedExpander Hash ×
      alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_qm31_into oracleDigest self values count)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (fillValuesProgram maskQM31Program count.val self values next)).2 := by
  rw [Material.mask_qm31_into]
  exact fill_values_source_program oracle (Material.maskSampleQM31 oracleDigest)
    maskQM31Program (mask_qm31_hash oracleDigest)
    (mask_qm31_source_program oracle) count.val self sameOracle values next

/-- Complete Program for sample_mask_g (1024 QM31 draws + pure balancing). -/
def sampleGProgram {A : Type} (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  fillValuesProgram maskQM31Program 1024 self
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun triple =>
    match triple.1 with
    | .Err e => next (.Err e, triple.2.1)
    | .Ok _ =>
      let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
      resultProgram (Material.balanceTable slice dependent active) fun bres =>
        match bres.1 with
        | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
        | .Err e => next (.Err e, triple.2.1)

theorem sample_g_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_mask_g oracleDigest self active dependent)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sampleGProgram self active dependent next)).2 := by
  rw [Material.sample_g platform]
  unfold Material.sampleG sampleGProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← fill_values_source_program oracle (Material.maskSampleQM31 oracleDigest)
    maskQM31Program (mask_qm31_hash oracleDigest) (mask_qm31_source_program oracle)
    1024 self sameOracle]
  apply effect_bind_congr
  rintro ⟨r, st, values⟩
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => simp only [bind_ok]
  | Ok _ =>
    dsimp only
    simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    rintro ⟨r1, balanced⟩
    simp only [uncurry_apply_pair]
    cases r1 <;> simp only [bind_ok]

/-- Complete Program for sample_mask_column (1024 M31 draws + pure M31 balancing). -/
def sampleColumnProgram {A : Type} (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  fillValuesProgram (rejectMaskProgram 16) 1024 self
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize) fun triple =>
    match triple.1 with
    | .Err e => next (.Err e, triple.2.1)
    | .Ok _ =>
      let (slice, giveBack) := alloc.vec.Vec.deref_mut triple.2.2
      resultProgram (Material.balanceM31Table slice dependent active) fun bres =>
        match bres.1 with
        | .Ok _ => next (.Ok (giveBack bres.2), triple.2.1)
        | .Err e => next (.Err e, triple.2.1)

theorem sample_column_hash (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) out
    (returned : Material.sampleColumn oracleDigest self active dependent = ok out) :
    out.2.hash = self.hash := by
  unfold Material.sampleColumn at returned
  obtain ⟨⟨r, st, values⟩, hr, returned⟩ := I1.bind_returns _ _ _ returned
  have hst := fill_values_hash (Material.rejectMaskM31 oracleDigest 16)
    (mask_rejection_hash oracleDigest 16) 1024 self _ (r, st, values) hr
  simp only [uncurry_apply_pair] at returned
  cases r with
  | Err e => cases Result.ok_injective returned; exact hst
  | Ok _ =>
    dsimp only at returned
    obtain ⟨⟨r1, balanced⟩, _, returned⟩ := I1.bind_returns _ _ _ returned
    simp only [uncurry_apply_pair] at returned
    cases r1 <;> (cases Result.ok_injective returned; exact hst)

theorem sample_column_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : SeedExpander Hash) (sameOracle : self.hash = oracle)
    (active : Array Bool 1024#usize) (dependent : Usize)
    (next : (core.result.Result (alloc.vec.Vec aspis_core.field.M31) StateOnlyMaskBuildError) ×
      SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (sample_mask_column oracleDigest self active dependent)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sampleColumnProgram self active dependent next)).2 := by
  rw [Material.sample_column platform]
  unfold Material.sampleColumn sampleColumnProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← fill_values_source_program oracle (Material.rejectMaskM31 oracleDigest 16)
    (rejectMaskProgram 16) (mask_rejection_hash oracleDigest 16)
    (mask_rejection_source_program oracle 16) 1024 self sameOracle]
  apply effect_bind_congr
  rintro ⟨r, st, values⟩
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => simp only [bind_ok]
  | Ok _ =>
    dsimp only
    simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    rintro ⟨r1, balanced⟩
    simp only [uncurry_apply_pair]
    cases r1 <;> simp only [bind_ok]

#print axioms mask_qm31_source_program
#print axioms mask_m31_into_source_program
#print axioms mask_qm31_into_source_program
#print axioms sample_g_source_program
#print axioms sample_column_source_program
end PTOP.R2L.Gm
end
