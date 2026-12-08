import R2LBridge4Wide
import R2LAttemptGuardField
import R2LAttemptCDependent
import PlatformWord
import ClientM31InverseRefine

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited RawRow := ⟨Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO⟩
local instance : Inhabited LocalBlock :=
  ⟨Aeneas.Std.Array.repeat 11#usize (Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO)⟩
local instance : Inhabited SemanticRow :=
  ⟨Aeneas.Std.Array.repeat 10#usize (Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO)⟩
local instance : Inhabited SemanticVec :=
  ⟨Aeneas.Std.Array.repeat 271#usize aspis_core.field.QM31.ZERO⟩

/-! ### Table correspondence for `OWN` and `SEMANTIC` -/

theorem guard4_own_list_eq :
    prover.guard4.OWN.val.map (fun x => x.val) = PTOP.GuardModel.Tables.own := by
  unfold prover.guard4.OWN PTOP.GuardModel.Tables.own
  decide

theorem guard4_own_lt_1024 :
    PTOP.GuardModel.Tables.own.all (fun x => decide (x < 1024)) = true := by
  unfold PTOP.GuardModel.Tables.own
  decide

theorem guard4_own_entry_val (j : Fin 112) :
    (prover.guard4.OWN[j.val]!).val = (PTOP.GuardModel.ownRows j).val := by
  have hlen : j.val < prover.guard4.OWN.val.length := by
    rw [prover.guard4.OWN.property]; exact j.isLt
  have hmap := congrArg (fun l => l.getD j.val 0) guard4_own_list_eq
  have hget : (prover.guard4.OWN.val.map (fun x => x.val)).getD j.val 0 =
      (prover.guard4.OWN[j.val]!).val := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    rfl
  rw [hget] at hmap
  have hlt : PTOP.GuardModel.Tables.own.getD j.val 0 < 1024 := by
    have hall := List.all_eq_true.mp guard4_own_lt_1024
    have hlen_t : j.val < PTOP.GuardModel.Tables.own.length := by
      have := congrArg List.length guard4_own_list_eq
      simp only [List.length_map] at this
      omega
    have hmem : PTOP.GuardModel.Tables.own[j.val] ∈ PTOP.GuardModel.Tables.own :=
      List.getElem_mem hlen_t
    have hdec := hall _ hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_t]
    exact of_decide_eq_true hdec
  simp only [PTOP.GuardModel.ownRows]
  rw [hmap, Nat.mod_eq_of_lt hlt]

theorem guard4_semantic_list_eq :
    prover.guard4.SEMANTIC.val.map (fun x => x.val) = PTOP.GuardModel.Tables.semantic := by
  unfold prover.guard4.SEMANTIC PTOP.GuardModel.Tables.semantic
  decide

/-- Cumulative starting index of each physical lane `16..26` in `SEMANTIC`. -/
def semLaneStart (lane : Nat) : Nat :=
  match lane with
  | 16 => 0
  | 17 => 480
  | 18 => 720
  | 19 => 859
  | 20 => 968
  | 21 => 992
  | 22 => 1016
  | 23 => 1048
  | 24 => 1064
  | 25 => 1080
  | _ => 1080

/-- Linear-time checker for the semantic lane partition (avoids quadratic `getD`). -/
def checkSemanticLanes : Nat → List Nat → Bool
  | _, [] => true
  | idx, v :: vs =>
    let l := v / 1024
    decide (l < 9 ∧ semLaneStart (16 + l) ≤ idx ∧ idx < semLaneStart (17 + l)) &&
      checkSemanticLanes (idx + 1) vs

theorem checkSemanticLanes_spec (l : List Nat) :
    ∀ (base : Nat), checkSemanticLanes base l = true →
      ∀ (k : Nat), k < l.length →
        let v := l.getD k 0
        let lane := v / 1024
        lane < 9 ∧ semLaneStart (16 + lane) ≤ base + k ∧ base + k < semLaneStart (17 + lane) := by
  induction l with
  | nil => intro _ _ k hk; simp at hk
  | cons a tl ih =>
    intro base hcheck k hk
    simp only [checkSemanticLanes, Bool.and_eq_true] at hcheck
    cases k with
    | zero =>
      simpa using of_decide_eq_true hcheck.1
    | succ k' =>
      have hk' : k' < tl.length := by simpa using hk
      have h := ih (base + 1) hcheck.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem guard4_semantic_lane_partition :
    checkSemanticLanes 0 PTOP.GuardModel.Tables.semantic = true := by
  unfold PTOP.GuardModel.Tables.semantic
  decide

theorem guard4_semantic_entry_val (j : Fin 1080) :
    (prover.guard4.SEMANTIC[j.val]!).val = PTOP.GuardModel.Tables.semantic.getD j.val 0 := by
  have hlen : j.val < prover.guard4.SEMANTIC.val.length := by
    rw [prover.guard4.SEMANTIC.property]; exact j.isLt
  have hmap := congrArg (fun l => l.getD j.val 0) guard4_semantic_list_eq
  have hget : (prover.guard4.SEMANTIC.val.map (fun x => x.val)).getD j.val 0 =
      (prover.guard4.SEMANTIC[j.val]!).val := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    rfl
  rw [← hget, hmap]

theorem guard4_semantic_lane_lt9 (j : Fin 1080) :
    PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024 < 9 ∧
    semLaneStart (16 + PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024) ≤ j.val ∧
    j.val < semLaneStart (17 + PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024) := by
  have hlen : PTOP.GuardModel.Tables.semantic.length = 1080 := by
    have := congrArg List.length guard4_semantic_list_eq
    simp only [List.length_map, prover.guard4.SEMANTIC.property] at this
    exact this.symm
  simpa using checkSemanticLanes_spec PTOP.GuardModel.Tables.semantic 0
    guard4_semantic_lane_partition j.val (by omega)

theorem guard4_semantic_lane_eq_iff (j : Fin 1080) (lane : Nat) (h16 : 16 ≤ lane) (h26 : lane < 26) :
    16 + (prover.guard4.SEMANTIC[j.val]!).val / 1024 = lane ↔
      semLaneStart lane ≤ j.val ∧ j.val < semLaneStart (lane + 1) := by
  rw [guard4_semantic_entry_val j]
  have hpart := guard4_semantic_lane_lt9 j
  set l := PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024
  constructor
  · intro heq
    subst heq
    have h17 : 16 + l + 1 = 17 + l := by omega
    rw [h17]
    exact hpart.2
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    have hl_lt : l < 9 := hpart.1
    have hmono : ∀ a b, 16 ≤ a → a ≤ b → b ≤ 26 → semLaneStart a ≤ semLaneStart b := by
      intro a b ha hab hb
      have : ∀ x y : Fin 11, x.val ≤ y.val → semLaneStart (16 + x.val) ≤ semLaneStart (16 + y.val) := by
        decide
      have h := this ⟨a - 16, by omega⟩ ⟨b - 16, by omega⟩ (by dsimp only; omega)
      simpa [show 16 + (a - 16) = a by omega, show 16 + (b - 16) = b by omega] using h
    by_cases hlt : 16 + l < lane
    · have h1 := hmono (17 + l) lane (by omega) (by omega) (by omega)
      omega
    · have hgt : lane + 1 ≤ 16 + l := by omega
      have h1 := hmono (lane + 1) (16 + l) (by omega) (by omega) (by omega)
      omega

theorem guard4_semantic_cell_eq (j : Fin 1080) :
    (prover.guard4.SEMANTIC[j.val]!).val / 1024 = (PTOP.GuardModel.semanticCell j).1.val ∧
    (prover.guard4.SEMANTIC[j.val]!).val % 1024 = (PTOP.GuardModel.semanticCell j).2.val := by
  rw [guard4_semantic_entry_val j]
  have hlt9 := (guard4_semantic_lane_lt9 j).1
  change PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024 =
      (PTOP.GuardModel.Tables.semantic.getD j.val 0 / 1024) % 10 ∧
    PTOP.GuardModel.Tables.semantic.getD j.val 0 % 1024 =
      PTOP.GuardModel.Tables.semantic.getD j.val 0 % 1024
  exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, rfl⟩

theorem guard4_semantic_lane_nonempty (l : Fin 10) :
    (∃ i : Fin 1080, (PTOP.GuardModel.semanticCell i).1 = l) ↔ l.val < 9 := by
  constructor
  · rintro ⟨i, hi⟩
    have h1 := (guard4_semantic_cell_eq i).1
    have h2 := (guard4_semantic_lane_lt9 i).1
    rw [guard4_semantic_entry_val i] at h1
    rw [← hi, ← h1]
    exact h2
  · intro hl
    let idx : Fin 1080 := ⟨semLaneStart (16 + l.val), by
      have : ∀ x : Fin 9, semLaneStart (16 + x.val) < 1080 := by decide
      exact this ⟨l.val, hl⟩⟩
    have hlt_next : semLaneStart (16 + l.val) < semLaneStart (16 + l.val + 1) := by
      have : ∀ x : Fin 9, semLaneStart (16 + x.val) < semLaneStart (16 + x.val + 1) := by decide
      exact this ⟨l.val, hl⟩
    have heq := (guard4_semantic_lane_eq_iff idx (16 + l.val) (by omega) (by omega)).mpr
      ⟨le_refl _, hlt_next⟩
    refine ⟨idx, Fin.ext ?_⟩
    have hc := (guard4_semantic_cell_eq idx).1
    omega

/-! ### `M31` equality and `Usize` division/modulo helpers -/

theorem m31_eq_refines (x y : aspis_core.field.M31) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x y = ok (decide (x = y)) := by
  simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]

theorem m31_ne_zero_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x aspis_core.field.M31.ZERO =
      ok (decide (absM31 x ≠ 0)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    m31_eq_refines, bind_ok]
  by_cases h : absM31 x = 0
  · have hx0 : x = aspis_core.field.M31.ZERO :=
      absM31_injective_on x aspis_core.field.M31.ZERO hx m31_zero_canon (h.trans absM31_zero.symm)
    simp [h, hx0, absM31_zero]
  · have hxn : x ≠ aspis_core.field.M31.ZERO :=
      fun hx0 => h (by rw [hx0]; exact absM31_zero)
    simp [h, hxn]

theorem usize_div_ok (a b : Usize) (hb : b.val ≠ 0) :
    ∃ q : Usize, (a / b) = ok q ∧ q.val = a.val / b.val := by
  change ∃ q : Usize, UScalar.div a b = ok q ∧ q.val = a.val / b.val
  unfold UScalar.div
  split
  · exact ⟨_, rfl, BitVec.toNat_udiv⟩
  · rename_i h
    have hb0 : b.bv = 0 := by simpa using h
    exact absurd (by change b.bv.toNat = 0; rw [hb0]; rfl) hb

theorem usize_rem_ok (a b : Usize) (hb : b.val ≠ 0) :
    ∃ r : Usize, (a % b) = ok r ∧ r.val = a.val % b.val := by
  change ∃ r : Usize, UScalar.rem a b = ok r ∧ r.val = a.val % b.val
  unfold UScalar.rem
  have hne : (b.val != 0) = true := by simp [hb]
  simp only [hne, ite_true]
  exact ⟨_, rfl, BitVec.toNat_umod⟩

/-! ### `CoverageSemanticsMatches`, `semantic_with_dependent`, and `compensated_column` -/

/-- Agreement of `prover.guard3.coverage_semantics` on a zero-initialized buffer
with `PTOP.GuardModel.semantics c`. -/
def CoverageSemanticsMatches {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize) : Prop :=
  ∀ (lane row : Usize), (16 ≤ lane.val ∧ lane.val < 26 ∨ lane.val = 27 ∨ lane.val = 28) →
    row.val < 1024 →
    ∃ v, prover.guard3.coverage_semantics
        (Aeneas.Std.Array.repeat 271#usize aspis_core.field.QM31.ZERO) alpha lane row = ok v ∧
      (∀ k : Fin 271, CanonQM31 v[k.val]!) ∧
      (∀ k : Fin 271, absQ v[k.val]! = PTOP.GuardModel.semantics c lane.val row.val k)

theorem coverage_balance_loop_abs (platform : I1.PlatformWord64)
    (dep : SemanticCells) (hdep : ∀ k : Fin 271, CanonQM31 dep[k.val]!)
    (fuel : Nat) (v : SemanticCells) (j : Usize) (hfuel : j.val + fuel = 271)
    (hv : ∀ k : Fin 271, CanonQM31 v[k.val]!) :
    ∃ v1, indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dep) fuel v j = ok v1 ∧
      (∀ k : Fin 271, CanonQM31 v1[k.val]!) ∧
      (∀ k : Fin 271, absQ v1[k.val]! =
        if j.val ≤ k.val then absQ v[k.val]! - absQ dep[k.val]! else absQ v[k.val]!) := by
  induction fuel generalizing v j with
  | zero =>
    refine ⟨v, rfl, hv, fun k => by simp [show ¬j.val ≤ k.val by omega]⟩
  | succ fuel ih =>
    have hj : j.val < 271 := by omega
    obtain ⟨q, hq, cq, eq⟩ := qm31_sub_refines v[j.val]! dep[j.val]! (hv ⟨j.val, hj⟩) (hdep ⟨j.val, hj⟩)
    have hact : coverageBalanceAction dep v j = ok (v.set j q) := by
      simp only [coverageBalanceAction, hq, bind_ok]
    have hstep : indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dep) (fuel + 1) v j =
        indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (coverageBalanceAction dep) fuel (v.set j q) (Usize.wrapping_add j 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hj, hact, bind_ok]
    rw [hstep]
    have hjn : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 271 (by decide) j hj
    have hv' : ∀ k : Fin 271, CanonQM31 (v.set j q)[k.val]! := by
      intro k
      by_cases hkj : k.val = j.val
      · rw [hkj, aeneas_array_set_self v j q (by simpa using hj)]; exact cq
      · rw [aeneas_array_set_ne v j q k.val hkj (by simpa using k.isLt)]; exact hv k
    obtain ⟨v1, hv1, hc1, he1⟩ := ih (v.set j q) (Usize.wrapping_add j 1#usize) (by omega) hv'
    refine ⟨v1, hv1, hc1, fun k => ?_⟩
    rw [he1 k]
    by_cases hgt : j.val + 1 ≤ k.val
    · have h1 : (Usize.wrapping_add j 1#usize).val ≤ k.val := by omega
      have h2 : j.val ≤ k.val := by omega
      have hset : (v.set j q)[k.val]! = v[k.val]! :=
        aeneas_array_set_ne v j q k.val (by omega) (by simpa using k.isLt)
      simp only [h1, h2, hset, ite_true]
    · have h1 : ¬(Usize.wrapping_add j 1#usize).val ≤ k.val := by omega
      by_cases hkj : k.val = j.val
      · have h2 : j.val ≤ k.val := by omega
        have hset : (v.set j q)[k.val]! = q := by
          rw [hkj]; exact aeneas_array_set_self v j q (by simpa using hj)
        rw [if_neg h1, if_pos h2, hset, hkj]; exact eq
      · have h2 : ¬j.val ≤ k.val := by omega
        have hset : (v.set j q)[k.val]! = v[k.val]! :=
          aeneas_array_set_ne v j q k.val hkj (by simpa using k.isLt)
        simp only [h1, h2, hset, ite_false]

theorem semantic_with_dependent_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (active : Aeneas.Std.Array U16 64#usize)
    (hcov : CoverageSemanticsMatches c alpha) (hact : ActiveMasksMatch c active)
    (lane row : Usize) (hl : 16 ≤ lane.val ∧ lane.val < 26 ∨ lane.val = 27 ∨ lane.val = 28)
    (hr : row.val < 1024) (dep : SemanticCells)
    (hdepc : ∀ k : Fin 271, CanonQM31 dep[k.val]!)
    (hdepe : ∀ k : Fin 271, absQ dep[k.val]! = PTOP.GuardModel.semantics c lane.val 0 k) :
    ∃ v, prover.guard4.semantic_with_dependent alpha active lane row dep = ok v ∧
      (∀ k : Fin 271, CanonQM31 v[k.val]!) ∧
      (∀ k : Fin 271, absQ v[k.val]! = PTOP.GuardModel.balancedSemantics c lane.val ⟨row.val, hr⟩ k) := by
  rw [guard4_semantic_with_dependent_spec platform alpha active lane row dep]
  obtain ⟨v0, hv0, hv0c, hv0e⟩ := hcov lane row hl hr
  rw [hv0, bind_ok, hact row hr, bind_ok]
  by_cases hin : PTOP.GuardModel.inactive c ⟨row.val, hr⟩
  · simp only [hin, decide_true, ite_true]
    obtain ⟨v1, hv1, hv1c, hv1e⟩ := coverage_balance_loop_abs platform dep hdepc 271 v0 0#usize rfl hv0c
    refine ⟨v1, ?_, hv1c, fun k => ?_⟩
    · simpa only [Bind.bind, bind_ok] using hv1
    rw [hv1e k]
    simp only [show (0#usize).val ≤ k.val from Nat.zero_le _, ite_true, hv0e k, hdepe k,
      PTOP.GuardModel.balancedSemantics, hin, Pi.sub_apply]
  · simp only [hin, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨v0, rfl, hv0c, fun k => ?_⟩
    simp only [hv0e k, PTOP.GuardModel.balancedSemantics, hin, ite_false]

theorem semantic_set_loop_abs (platform : I1.PlatformWord64)
    (j : Usize) (hj : j.val < 271) (x : aspis_core.field.QM31)
    (fuel : Nat) (v : LocalBlock) (h : Usize) (hfuel : h.val + fuel = 4) :
    let at_ := Usize.wrapping_add 112#usize (Usize.wrapping_mul 4#usize j)
    let words := Aeneas.Std.Array.make 4#usize [x.c0.a, x.c0.b, x.c1.a, x.c1.b]
    ∃ v1, indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticSetAction at_ words) fuel v h = ok v1 ∧
      v1[0]! = v[0]! ∧
      (∀ (k : Fin 1084),
        (v1[1 + k.val / 112]!)[k.val % 112]! =
          if 4 * j.val + h.val ≤ k.val ∧ k.val < 4 * j.val + 4 then
            words[k.val - 4 * j.val]!
          else (v[1 + k.val / 112]!)[k.val % 112]!) ∧
      (∀ (idx : Nat), 76 ≤ idx → idx < 112 → (v1[10]!)[idx]! = (v[10]!)[idx]!) := by
  intro at_ words
  have hat_val : at_.val = 112 + 4 * j.val := by
    have h4j : (Usize.wrapping_mul 4#usize j).val = 4 * j.val := by
      have h1 : 4 * j.val < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change (4 * j.val) % 2 ^ System.Platform.numBits = 4 * j.val
      exact Nat.mod_eq_of_lt h1
    have h1 : 112 + 4 * j.val < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
    change (112 + (Usize.wrapping_mul 4#usize j).val) % 2 ^ System.Platform.numBits = 112 + 4 * j.val
    rw [h4j]; exact Nat.mod_eq_of_lt h1
  induction fuel generalizing v h with
  | zero =>
    refine ⟨v, rfl, rfl, fun k => by simp [show ¬(4 * j.val + h.val ≤ k.val ∧ k.val < 4 * j.val + 4) by omega],
      fun _ _ _ => rfl⟩
  | succ fuel ih =>
    have hh : h.val < 4 := by omega
    have hi_val : (Usize.wrapping_add at_ h).val = 112 + 4 * j.val + h.val := by
      have h1 : 112 + 4 * j.val + h.val < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change (at_.val + h.val) % 2 ^ System.Platform.numBits = 112 + 4 * j.val + h.val
      rw [hat_val]; exact Nat.mod_eq_of_lt h1
    obtain ⟨i1, hi1, hi1v⟩ := usize_div_ok (Usize.wrapping_add at_ h) 112#usize (by decide)
    obtain ⟨i3, hi3, hi3v⟩ := usize_rem_ok (Usize.wrapping_add at_ h) 112#usize (by decide)
    have h112 : (112#usize).val = 112 := rfl
    have hi1_eq : i1.val = 1 + (4 * j.val + h.val) / 112 := by rw [hi1v, hi_val, h112]; omega
    have hi3_eq : i3.val = (4 * j.val + h.val) % 112 := by rw [hi3v, hi_val, h112]; omega
    have hi1_lt : i1.val < 11 := by omega
    have hi3_lt : i3.val < 112 := by omega
    let v' := v.set i1 ((v[i1.val]!).set i3 words[h.val]!)
    have hact : semanticSetAction at_ words v h = ok v' := by
      dsimp only [semanticSetAction]
      rw [hi1, bind_ok, hi3, bind_ok]
      have hmut : Aeneas.Std.Array.index_mut_usize v i1 = ok (v[i1.val]!, fun a => v.set i1 a) := by
        simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize, hi1_lt, v.property,
          Aeneas.Std.Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
      rw [hmut, bind_ok]
      dsimp! only
      rw [guard_update_ok (v[i1.val]!) i3 words[h.val]! (by simpa using hi3_lt), bind_ok]
    have hstep : indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticSetAction at_ words) (fuel + 1) v h =
        indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (semanticSetAction at_ words) fuel v' (Usize.wrapping_add h 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hh, hact, bind_ok]
    rw [hstep]
    have hhn : (Usize.wrapping_add h 1#usize).val = h.val + 1 :=
      indexed_usize_progress platform 4 (by decide) h hh
    obtain ⟨v1, hv1, hv10, hv1k, hv1tail⟩ := ih v' (Usize.wrapping_add h 1#usize) (by omega)
    refine ⟨v1, hv1, ?_, ?_, ?_⟩
    · rw [hv10]
      exact aeneas_array_set_ne v i1 _ 0 (by omega) (by decide)
    · intro k
      rw [hv1k k]
      by_cases hge : 4 * j.val + h.val + 1 ≤ k.val ∧ k.val < 4 * j.val + 4
      · have h1 : 4 * j.val + (Usize.wrapping_add h 1#usize).val ≤ k.val ∧ k.val < 4 * j.val + 4 := by omega
        have h2 : 4 * j.val + h.val ≤ k.val ∧ k.val < 4 * j.val + 4 := by omega
        rw [if_pos h1, if_pos h2]
      · have h1 : ¬(4 * j.val + (Usize.wrapping_add h 1#usize).val ≤ k.val ∧ k.val < 4 * j.val + 4) := by omega
        rw [if_neg h1]
        by_cases hkeq : k.val = 4 * j.val + h.val
        · have h2 : 4 * j.val + h.val ≤ k.val ∧ k.val < 4 * j.val + 4 := by omega
          rw [if_pos h2]
          have hb : 1 + k.val / 112 = i1.val := by omega
          have ho : k.val % 112 = i3.val := by omega
          rw [hb, ho]
          have hset1 : v'[i1.val]! = (v[i1.val]!).set i3 words[h.val]! :=
            aeneas_array_set_self v i1 _ (by simpa using hi1_lt)
          rw [hset1, aeneas_array_set_self (v[i1.val]!) i3 _ (by simpa using hi3_lt),
              show k.val - 4 * j.val = h.val by omega]
        · have h2 : ¬(4 * j.val + h.val ≤ k.val ∧ k.val < 4 * j.val + 4) := by omega
          rw [if_neg h2]
          by_cases hb : 1 + k.val / 112 = i1.val
          · rw [hb, aeneas_array_set_self v i1 _ (by simpa using hi1_lt)]
            have hne_o : k.val % 112 ≠ i3.val := by omega
            exact aeneas_array_set_ne (v[i1.val]!) i3 _ (k.val % 112) hne_o (Nat.mod_lt _ (by decide))
          · rw [aeneas_array_set_ne v i1 _ (1 + k.val / 112) hb (by have := k.isLt; change 1 + k.val / 112 < 11; omega)]
    · intro idx h76 h112
      rw [hv1tail idx h76 h112]
      by_cases hb : 10 = i1.val
      · rw [hb, aeneas_array_set_self v i1 _ (by simpa using hi1_lt)]
        have hne_o : idx ≠ i3.val := by omega
        exact aeneas_array_set_ne (v[i1.val]!) i3 _ idx hne_o h112
      · rw [aeneas_array_set_ne v i1 _ 10 hb (by decide)]

theorem compensated_column_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace)
    (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (active : Aeneas.Std.Array U16 64#usize)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (hcov : CoverageSemanticsMatches c alpha) (hact : ActiveMasksMatch c active)
    (laneF : Fin 10) (row : Usize) (hr : row.val < 1024)
    (a b : aspis_core.field.QM31) (ha : CanonQM31 a) (hb : CanonQM31 b)
    (hae : absQ a = (PTOP.GuardModel.compensation c laneF).1)
    (hbe : absQ b = (PTOP.GuardModel.compensation c laneF).2)
    (deps : Aeneas.Std.Array SemanticVec 3#usize)
    (hdeps0 : (∀ k : Fin 271, CanonQM31 (deps[0]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[0]!)[k.val]! = PTOP.GuardModel.semantics c (16 + laneF.val) 0 k)
    (hdeps1 : (∀ k : Fin 271, CanonQM31 (deps[1]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[1]!)[k.val]! = PTOP.GuardModel.semantics c 27 0 k)
    (hdeps2 : (∀ k : Fin 271, CanonQM31 (deps[2]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[2]!)[k.val]! = PTOP.GuardModel.semantics c 28 0 k) :
    let laneU : Usize := UScalar.ofNatCore (16 + laneF.val) (by have := laneF.isLt; scalar_tac)
    ∃ v, prover.guard4.compensated_column raw alpha active laneU row a b deps = ok v ∧
      (∀ (bl : Fin 11) (i : Fin 112), CanonM31 (v[bl.val]!)[i.val]!) ∧
      (∀ (i : Fin 112), absM31 (v[0]!)[i.val]! = PTOP.GuardModel.balancedRaw c 0 ⟨row.val, hr⟩ i) ∧
      (∀ (k : Fin 1084),
        absM31 (v[1 + k.val / 112]!)[k.val % 112]! =
          PTOP.GuardModel.compensated c laneF ⟨row.val, hr⟩ k) := by
  intro laneU
  rw [guard4_compensated_column_spec platform raw alpha active laneU row a b deps]
  have hlane_val : laneU.val = 16 + laneF.val := rfl
  obtain ⟨m, hm, hmc, hme⟩ := semantic_with_dependent_abs platform c alpha active hcov hact laneU row
    (Or.inl ⟨by omega, by have := laneF.isLt; omega⟩) hr deps[0]! hdeps0.1 hdeps0.2
  obtain ⟨g, hg, hgc, hge⟩ := semantic_with_dependent_abs platform c alpha active hcov hact 27#usize row
    (Or.inr (Or.inl rfl)) hr deps[1]! hdeps1.1 hdeps1.2
  obtain ⟨d, hd, hdc, hde⟩ := semantic_with_dependent_abs platform c alpha active hcov hact 28#usize row
    (Or.inr (Or.inr rfl)) hr deps[2]! hdeps2.1 hdeps2.2
  obtain ⟨a5, ha5, ha5c, ha5e⟩ := own_column_abs platform c raw active hcanon hmatch hact row hr
  rw [hm, bind_ok, hg, bind_ok, hd, bind_ok]
  dsimp only
  rw [ha5, bind_ok]
  -- Prove the 271-step loop by induction
  let v0 : LocalBlock :=
    (Aeneas.Std.Array.repeat 11#usize (Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO)).set 0#usize a5
  have hloop : ∀ (fuel : Nat) (v : LocalBlock) (j : Usize), j.val + fuel = 271 →
      v[0]! = a5 →
      (∀ (k : Fin 1084), k.val < 4 * j.val →
        CanonM31 (v[1 + k.val / 112]!)[k.val % 112]! ∧
        absM31 (v[1 + k.val / 112]!)[k.val % 112]! =
          PTOP.GuardModel.compensated c laneF ⟨row.val, hr⟩ k) →
      (∀ (idx : Nat), 76 ≤ idx → idx < 112 → CanonM31 (v[10]!)[idx]!) →
      ∃ v1, indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (compensatedColumnAction platform a b m g d) fuel v j = ok v1 ∧
        v1[0]! = a5 ∧
        (∀ (k : Fin 1084),
          CanonM31 (v1[1 + k.val / 112]!)[k.val % 112]! ∧
          absM31 (v1[1 + k.val / 112]!)[k.val % 112]! =
            PTOP.GuardModel.compensated c laneF ⟨row.val, hr⟩ k) ∧
        (∀ (idx : Nat), 76 ≤ idx → idx < 112 → CanonM31 (v1[10]!)[idx]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v j hfuel hv0 hlow htail
      refine ⟨v, rfl, hv0, fun k => hlow k (by omega), htail⟩
    | succ fuel ih =>
      intro v j hfuel hv0 hlow htail
      have hj : j.val < 271 := by omega
      let jf : Fin 271 := ⟨j.val, hj⟩
      obtain ⟨q2, hq2, cq2, eq2⟩ := qm31_mul_refines a g[j.val]! ha (hgc jf)
      obtain ⟨q3, hq3, cq3, eq3⟩ := qm31_sub_refines m[j.val]! q2 (hmc jf) cq2
      obtain ⟨q5, hq5, cq5, eq5⟩ := qm31_mul_refines b d[j.val]! hb (hdc jf)
      obtain ⟨q6, hq6, cq6, eq6⟩ := qm31_sub_refines q3 q5 cq3 cq5
      obtain ⟨v', hv', hv'0, hv'k, hv'tail⟩ := semantic_set_loop_abs platform j hj q6 4 v 0#usize rfl
      have hact_c : compensatedColumnAction platform a b m g d v j = ok v' := by
        simp only [compensatedColumnAction, hq2, hq3, hq5, hq6, bind_ok]
        exact hv'
      have hstep : indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (compensatedColumnAction platform a b m g d) (fuel + 1) v j =
          indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (compensatedColumnAction platform a b m g d) fuel v' (Usize.wrapping_add j 1#usize) := by
        dsimp only [indexedModel]
        rw [if_pos hj, hact_c, bind_ok]
      rw [hstep]
      have hjn : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        indexed_usize_progress platform 271 (by decide) j hj
      have hq6_abs : absQ q6 =
          PTOP.GuardModel.balancedSemantics c (16 + laneF.val) ⟨row.val, hr⟩ jf -
          (PTOP.GuardModel.compensation c laneF).1 * PTOP.GuardModel.balancedSemantics c 27 ⟨row.val, hr⟩ jf -
          (PTOP.GuardModel.compensation c laneF).2 * PTOP.GuardModel.balancedSemantics c 28 ⟨row.val, hr⟩ jf := by
        have hge' : absQ g[j.val]! = PTOP.GuardModel.balancedSemantics c 27 ⟨row.val, hr⟩ jf := hge jf
        have hde' : absQ d[j.val]! = PTOP.GuardModel.balancedSemantics c 28 ⟨row.val, hr⟩ jf := hde jf
        rw [show absQ q6 = absQ q3 - absQ q5 from eq6,
            show absQ q3 = absQ m[j.val]! - absQ q2 from eq3,
            show absQ q2 = absQ a * absQ g[j.val]! from eq2,
            show absQ q5 = absQ b * absQ d[j.val]! from eq5,
            hae, hbe, hme jf, hge', hde', hlane_val]
      apply ih v' (Usize.wrapping_add j 1#usize) (by omega) (hv'0.trans hv0)
      · intro k hk
        rw [hv'k k]
        by_cases hlt : k.val < 4 * j.val
        · have hnot : ¬(4 * j.val + (0#usize).val ≤ k.val ∧ k.val < 4 * j.val + 4) := by
            change ¬(4 * j.val + 0 ≤ k.val ∧ k.val < 4 * j.val + 4); omega
          rw [if_neg hnot]
          exact hlow k hlt
        · have hin : 4 * j.val + (0#usize).val ≤ k.val ∧ k.val < 4 * j.val + 4 := by
            change 4 * j.val + 0 ≤ k.val ∧ k.val < 4 * j.val + 4; omega
          rw [if_pos hin]
          have hdiv : (⟨k.val / 4, by omega⟩ : Fin 271) = jf := Fin.ext (by change k.val / 4 = j.val; omega)
          have hrem : k.val - 4 * j.val = k.val % 4 := by omega
          rw [hrem]
          have hmod4 : k.val % 4 < 4 := Nat.mod_lt _ (by decide)
          rcases (show k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 by omega)
            with h0 | h1 | h2 | h3
          · refine ⟨by simpa [h0] using cq6.1.1, ?_⟩
            unfold PTOP.GuardModel.compensated
            simp only [hdiv, h0, PTOP.GuardModel.limb, Matrix.cons_val_zero, ← hq6_abs]
            rfl
          · refine ⟨by simpa [h1] using cq6.1.2, ?_⟩
            unfold PTOP.GuardModel.compensated
            simp only [hdiv, h1, PTOP.GuardModel.limb, Matrix.cons_val_one, Matrix.cons_val_zero, ← hq6_abs]
            rfl
          · refine ⟨by simpa [h2] using cq6.2.1, ?_⟩
            unfold PTOP.GuardModel.compensated
            simp only [hdiv, h2, PTOP.GuardModel.limb, ← hq6_abs]
            rfl
          · refine ⟨by simpa [h3] using cq6.2.2, ?_⟩
            unfold PTOP.GuardModel.compensated
            simp only [hdiv, h3, PTOP.GuardModel.limb, ← hq6_abs]
            rfl
      · intro idx h76 h112
        rw [hv'tail idx h76 h112]
        exact htail idx h76 h112
  have hv0_0 : v0[0]! = a5 := aeneas_array_set_self _ 0#usize a5 (by decide)
  have hv0_tail : ∀ idx, 76 ≤ idx → idx < 112 → CanonM31 (v0[10]!)[idx]! := by
    intro idx _ h112
    have h1 : v0[10]! = Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO := by
      rw [aeneas_array_set_ne _ 0#usize a5 10 (by decide) (by decide)]
      exact aeneas_array_repeat_get (n := 11#usize) _ 10 (by decide)
    rw [h1, aeneas_array_repeat_get (n := 112#usize) _ idx h112]
    exact m31_zero_canon
  obtain ⟨v1, hv1, hv10, hv1k, hv1tail⟩ := hloop 271 v0 0#usize rfl hv0_0
    (fun k hk => by change k.val < 4 * 0 at hk; omega) hv0_tail
  have hv10_i : ∀ i : Fin 112, (v1[0]!)[i.val]! = a5[i.val]! := fun i =>
    congrArg (fun r : RawRow => r[i.val]!) hv10
  refine ⟨v1, hv1, ?_, ?_, fun k => (hv1k k).2⟩
  · intro bl i
    by_cases hbl0 : bl.val = 0
    · rw [hbl0, hv10_i i]; exact ha5c i
    · by_cases hlt : (bl.val - 1) * 112 + i.val < 1084
      · let k : Fin 1084 := ⟨(bl.val - 1) * 112 + i.val, hlt⟩
        have hb : 1 + k.val / 112 = bl.val := by
          have := i.isLt; change 1 + ((bl.val - 1) * 112 + i.val) / 112 = bl.val; omega
        have ho : k.val % 112 = i.val := by
          have := i.isLt; change ((bl.val - 1) * 112 + i.val) % 112 = i.val; omega
        have hc := (hv1k k).1
        rwa [hb, ho] at hc
      · have hb10 : bl.val = 10 := by have := bl.isLt; have := i.isLt; omega
        have hi76 : 76 ≤ i.val := by have := i.isLt; omega
        rw [hb10]; exact hv1tail i.val hi76 i.isLt
  · intro i; rw [hv10_i i]; exact ha5e i

/-! ### `local_reduce_pivot` and `local_normalize` over `M31` -/

/-- Canonicality of all `11 × 112` entries in a `LocalBlock`. -/
def LocalBlockCanon (v : LocalBlock) : Prop :=
  ∀ (bl : Fin 11) (i : Fin 112), CanonM31 (v[bl.val]!)[i.val]!

theorem local_reduce_pivot_loop_abs (platform : I1.PlatformWord64)
    (pivot : LocalBlock) (hpiv : LocalBlockCanon pivot)
    (x : aspis_core.field.M31) (hx : CanonM31 x) (p : Usize) (hp : p.val < 112)
    (fuel : Nat) (v : LocalBlock) (bl : Usize) (hfuel : bl.val + fuel = 11)
    (hv : LocalBlockCanon v) :
    ∃ v1, prover.guard4.local_reduce_pivot_loop v pivot x p bl = ok v1 ∧
      LocalBlockCanon v1 ∧
      (∀ (b : Fin 11) (i : Fin 112),
        absM31 (v1[b.val]!)[i.val]! =
          if bl.val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val) then
            absM31 (v[b.val]!)[i.val]! - absM31 x * absM31 (pivot[b.val]!)[i.val]!
          else absM31 (v[b.val]!)[i.val]!) := by
  induction fuel generalizing v bl with
  | zero =>
    unfold prover.guard4.local_reduce_pivot_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.local_reduce_pivot_loop.body]
    have hnot : ¬bl < 11#usize := by change ¬bl.val < 11; omega
    simp only [hnot, ite_false, bind_ok]
    refine ⟨v, rfl, hv, fun b i => by rw [if_neg (by have := b.isLt; omega)]⟩
  | succ fuel ih =>
    have hbl : bl.val < 11 := by omega
    unfold prover.guard4.local_reduce_pivot_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.local_reduce_pivot_loop.body]
    have hbl_lt : bl < 11#usize := hbl
    simp only [hbl_lt, ite_true, lift, Std.bind_assoc, bind_ok]
    let start : Usize := if bl = 0#usize then p else 0#usize
    have hstart_eq : (if bl = 0#usize then ok p else ok 0#usize) = ok start := by
      by_cases h0 : bl = 0#usize <;> simp [start, h0]
    rw [hstart_eq, bind_ok]
    have hmut : Aeneas.Std.Array.index_mut_usize v bl = ok (v[bl.val]!, fun a => v.set bl a) := by
      simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize, hbl, v.property,
        Aeneas.Std.Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [hmut, bind_ok]
    dsimp! only
    rw [I2.idx_ok29 pivot bl hbl_lt, bind_ok]
    obtain ⟨a2, ha2, ha2post⟩ := guard_reduce_column_field platform v[bl.val]! pivot[bl.val]! x
      start 112#usize (by decide)
      (fun j hj => hv ⟨bl.val, hbl⟩ ⟨j, hj⟩)
      (fun j hj => hpiv ⟨bl.val, hbl⟩ ⟨j, hj⟩) hx
    rw [ha2, bind_ok]
    have hbln : (Usize.wrapping_add bl 1#usize).val = bl.val + 1 :=
      indexed_usize_progress platform 11 (by decide) bl hbl
    have hv' : LocalBlockCanon (v.set bl a2) := by
      intro b i
      by_cases hb : b.val = bl.val
      · rw [hb, aeneas_array_set_self v bl a2 (by simpa using hbl)]
        exact (ha2post i.val i.isLt).1
      · rw [aeneas_array_set_ne v bl a2 b.val hb (by simpa using b.isLt)]
        exact hv b i
    obtain ⟨v1, hv1, hv1c, hv1e⟩ := ih (v.set bl a2) (Usize.wrapping_add bl 1#usize) (by omega) hv'
    refine ⟨v1, ?_, hv1c, fun b i => ?_⟩
    · simpa only [prover.guard4.local_reduce_pivot_loop, prover.guard4.local_reduce_pivot_loop.body,
        lift, bind_ok] using hv1
    · rw [hv1e b i]
      by_cases hgt : bl.val + 1 ≤ b.val
      · have hset : (v.set bl a2)[b.val]! = v[b.val]! :=
          aeneas_array_set_ne v bl a2 b.val (by omega) (by simpa using b.isLt)
        have h1 : (Usize.wrapping_add bl 1#usize).val ≤ b.val := by omega
        have h2 : bl.val ≤ b.val := by omega
        simp only [h1, h2, true_and, hset]
      · have h1 : ¬((Usize.wrapping_add bl 1#usize).val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val)) := by omega
        rw [if_neg h1]
        by_cases hb : b.val = bl.val
        · rw [hb, aeneas_array_set_self v bl a2 (by simpa using hbl), (ha2post i.val i.isLt).2]
          by_cases hbl0 : bl = 0#usize
          · have hblv : bl.val = 0 := by rw [hbl0]; rfl
            simp only [start, hbl0, ite_true, show (112#usize).val = 112 from rfl,
              show (0#usize).val = 0 from rfl, le_refl, true_and, ne_eq, not_true_eq_false,
              false_or, i.isLt, and_true]
          · have hblv : bl.val ≠ 0 := fun h => hbl0 (UScalar.eq_of_val_eq h)
            simp only [start, hbl0, ite_false, show (112#usize).val = 112 from rfl,
              show (0#usize).val = 0 from rfl, hblv, le_refl, true_and, ne_eq, not_false_eq_true,
              true_or, Nat.zero_le, i.isLt, and_self, ite_true]
        · have h2 : ¬(bl.val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val)) := by omega
          rw [if_neg h2, aeneas_array_set_ne v bl a2 b.val hb (by simpa using b.isLt)]

theorem local_reduce_pivot_abs (platform : I1.PlatformWord64)
    (v pivot : LocalBlock) (hv : LocalBlockCanon v) (hpiv : LocalBlockCanon pivot)
    (x : aspis_core.field.M31) (hx : CanonM31 x) (p : Usize) (hp : p.val < 112) :
    ∃ v1, prover.guard4.local_reduce_pivot v pivot x p = ok v1 ∧
      LocalBlockCanon v1 ∧
      (∀ (b : Fin 11) (i : Fin 112),
        absM31 (v1[b.val]!)[i.val]! =
          if b.val ≠ 0 ∨ p.val ≤ i.val then
            absM31 (v[b.val]!)[i.val]! - absM31 x * absM31 (pivot[b.val]!)[i.val]!
          else absM31 (v[b.val]!)[i.val]!) := by
  obtain ⟨v1, hv1, hv1c, hv1e⟩ := local_reduce_pivot_loop_abs platform pivot hpiv x hx p hp
    11 v 0#usize rfl hv
  refine ⟨v1, hv1, hv1c, fun b i => ?_⟩
  simpa using hv1e b i

theorem local_normalize_loop_abs (platform : I1.PlatformWord64)
    (iv : aspis_core.field.M31) (hiv : CanonM31 iv) (p : Usize) (hp : p.val < 112)
    (fuel : Nat) (v : LocalBlock) (bl : Usize) (hfuel : bl.val + fuel = 11)
    (hv : LocalBlockCanon v) :
    ∃ v1, prover.guard4.local_normalize_loop v iv p bl = ok v1 ∧
      LocalBlockCanon v1 ∧
      (∀ (b : Fin 11) (i : Fin 112),
        absM31 (v1[b.val]!)[i.val]! =
          if bl.val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val) then
            absM31 (v[b.val]!)[i.val]! * absM31 iv
          else absM31 (v[b.val]!)[i.val]!) := by
  induction fuel generalizing v bl with
  | zero =>
    unfold prover.guard4.local_normalize_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.local_normalize_loop.body]
    have hnot : ¬bl < 11#usize := by change ¬bl.val < 11; omega
    simp only [hnot, ite_false, bind_ok]
    refine ⟨v, rfl, hv, fun b i => by rw [if_neg (by have := b.isLt; omega)]⟩
  | succ fuel ih =>
    have hbl : bl.val < 11 := by omega
    unfold prover.guard4.local_normalize_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.local_normalize_loop.body]
    have hbl_lt : bl < 11#usize := hbl
    simp only [hbl_lt, ite_true, lift, Std.bind_assoc, bind_ok]
    let start : Usize := if bl = 0#usize then p else 0#usize
    have hstart_eq : (if bl = 0#usize then ok p else ok 0#usize) = ok start := by
      by_cases h0 : bl = 0#usize <;> simp [start, h0]
    rw [hstart_eq, bind_ok]
    have hmut : Aeneas.Std.Array.index_mut_usize v bl = ok (v[bl.val]!, fun a => v.set bl a) := by
      simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize, hbl, v.property,
        Aeneas.Std.Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [hmut, bind_ok]
    dsimp! only
    obtain ⟨a1, ha1, ha1post⟩ := guard_normalize_column_field platform v[bl.val]! iv
      start 112#usize (by decide) (fun j hj => hv ⟨bl.val, hbl⟩ ⟨j, hj⟩) hiv
    rw [ha1, bind_ok]
    have hbln : (Usize.wrapping_add bl 1#usize).val = bl.val + 1 :=
      indexed_usize_progress platform 11 (by decide) bl hbl
    have hv' : LocalBlockCanon (v.set bl a1) := by
      intro b i
      by_cases hb : b.val = bl.val
      · rw [hb, aeneas_array_set_self v bl a1 (by simpa using hbl)]
        exact (ha1post i.val i.isLt).1
      · rw [aeneas_array_set_ne v bl a1 b.val hb (by simpa using b.isLt)]
        exact hv b i
    obtain ⟨v1, hv1, hv1c, hv1e⟩ := ih (v.set bl a1) (Usize.wrapping_add bl 1#usize) (by omega) hv'
    refine ⟨v1, ?_, hv1c, fun b i => ?_⟩
    · simpa only [prover.guard4.local_normalize_loop, prover.guard4.local_normalize_loop.body,
        lift, bind_ok] using hv1
    · rw [hv1e b i]
      by_cases hgt : bl.val + 1 ≤ b.val
      · have hset : (v.set bl a1)[b.val]! = v[b.val]! :=
          aeneas_array_set_ne v bl a1 b.val (by omega) (by simpa using b.isLt)
        have h1 : (Usize.wrapping_add bl 1#usize).val ≤ b.val := by omega
        have h2 : bl.val ≤ b.val := by omega
        simp only [h1, h2, true_and, hset]
      · have h1 : ¬((Usize.wrapping_add bl 1#usize).val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val)) := by omega
        rw [if_neg h1]
        by_cases hb : b.val = bl.val
        · rw [hb, aeneas_array_set_self v bl a1 (by simpa using hbl), (ha1post i.val i.isLt).2]
          by_cases hbl0 : bl = 0#usize
          · have hblv : bl.val = 0 := by rw [hbl0]; rfl
            simp only [start, hbl0, ite_true, show (112#usize).val = 112 from rfl,
              show (0#usize).val = 0 from rfl, le_refl, true_and, ne_eq, not_true_eq_false,
              false_or, i.isLt, and_true]
          · have hblv : bl.val ≠ 0 := fun h => hbl0 (UScalar.eq_of_val_eq h)
            simp only [start, hbl0, ite_false, show (112#usize).val = 112 from rfl,
              show (0#usize).val = 0 from rfl, hblv, le_refl, true_and, ne_eq, not_false_eq_true,
              true_or, Nat.zero_le, i.isLt, and_self, ite_true]
        · have h2 : ¬(bl.val ≤ b.val ∧ (b.val ≠ 0 ∨ p.val ≤ i.val)) := by omega
          rw [if_neg h2, aeneas_array_set_ne v bl a1 b.val hb (by simpa using b.isLt)]

theorem local_normalize_abs (platform : I1.PlatformWord64)
    (v : LocalBlock) (hv : LocalBlockCanon v)
    (iv : aspis_core.field.M31) (hiv : CanonM31 iv) (p : Usize) (hp : p.val < 112) :
    ∃ v1, prover.guard4.local_normalize v iv p = ok v1 ∧
      LocalBlockCanon v1 ∧
      (∀ (b : Fin 11) (i : Fin 112),
        absM31 (v1[b.val]!)[i.val]! =
          if b.val ≠ 0 ∨ p.val ≤ i.val then
            absM31 (v[b.val]!)[i.val]! * absM31 iv
          else absM31 (v[b.val]!)[i.val]!) := by
  obtain ⟨v1, hv1, hv1c, hv1e⟩ := local_normalize_loop_abs platform iv hiv p hp 11 v 0#usize rfl hv
  refine ⟨v1, hv1, hv1c, fun b i => ?_⟩
  simpa using hv1e b i

/-! ### `semantic_reduce`, `semantic_normalize`, and `semantic_insert` over `M31` -/

/-- Canonicality of all `10 × 112` entries in a `SemanticRow`. -/
def SemRowCanon (v : SemanticRow) : Prop :=
  ∀ (bl : Fin 10) (i : Fin 112), CanonM31 (v[bl.val]!)[i.val]!

/-- Read a `SemanticRow` as a `Fin 1084 → FieldInstance54.M31` vector. -/
def semVec (v : SemanticRow) : Fin 1084 → FieldInstance54.M31 :=
  fun k => absM31 (v[k.val / 112]!)[k.val % 112]!

def semRows (b : prover.guard4.SemanticBasis) : Fin 1084 → Fin 1084 → FieldInstance54.M31 :=
  fun p => semVec b.columns[p.val]!

def semUsed (b : prover.guard4.SemanticBasis) : Fin 1084 → Bool :=
  fun p => b.used[p.val]!

def SemBasisCanon (b : prover.guard4.SemanticBasis) : Prop :=
  ∀ p : Fin 1084, SemRowCanon b.columns[p.val]!

theorem semantic_reduce_loop_abs (platform : I1.PlatformWord64)
    (pivot : SemanticRow) (hpiv : SemRowCanon pivot)
    (x : aspis_core.field.M31) (hx : CanonM31 x) (p : Usize) (hp : p.val < 1084)
    (fuel : Nat) (v : SemanticRow) (bl : Usize) (hfuel : bl.val + fuel = 10)
    (hbl_ge : p.val / 112 ≤ bl.val) (hv : SemRowCanon v) :
    ∃ v1, prover.guard4.semantic_reduce_loop v pivot x p bl = ok v1 ∧
      SemRowCanon v1 ∧
      (∀ (k : Fin 1084),
        semVec v1 k =
          if bl.val * 112 ≤ k.val ∧ p.val ≤ k.val then
            semVec v k - absM31 x * semVec pivot k
          else semVec v k) := by
  induction fuel generalizing v bl with
  | zero =>
    unfold prover.guard4.semantic_reduce_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.semantic_reduce_loop.body]
    have hnot : ¬bl < 10#usize := by change ¬bl.val < 10; omega
    simp only [hnot, ite_false, bind_ok]
    refine ⟨v, rfl, hv, fun k => by simp [show ¬(bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) by have := k.isLt; omega]⟩
  | succ fuel ih =>
    have hbl : bl.val < 10 := by omega
    have hunfold : prover.guard4.semantic_reduce_loop v pivot x p bl =
        (prover.guard4.semantic_reduce_loop.body pivot x p v bl >>= fun cf =>
          match cf with
          | ControlFlow.cont (v', bl') => prover.guard4.semantic_reduce_loop v' pivot x p bl'
          | ControlFlow.done v' => ok v') := by
      unfold prover.guard4.semantic_reduce_loop
      rw [loop.eq_1]
      dsimp only
      congr 1; funext cf
      cases cf with
      | cont pair => rcases pair with ⟨v', bl'⟩; rfl
      | done v' => rfl
    rw [hunfold]
    dsimp only [prover.guard4.semantic_reduce_loop.body]
    have hbl_lt : bl < 10#usize := hbl
    simp only [hbl_lt, ite_true, lift, Std.bind_assoc, bind_ok]
    obtain ⟨ip, hip, hipv⟩ := usize_div_ok p 112#usize (by decide)
    have h112 : (112#usize).val = 112 := rfl
    rw [h112] at hipv
    rw [hip, bind_ok]
    obtain ⟨rp, hrp, hrpv⟩ := usize_rem_ok p 112#usize (by decide)
    rw [h112] at hrpv
    let start : Usize := if bl = ip then rp else 0#usize
    have hstart_eq : (if bl = ip then p % 112#usize else ok 0#usize) = ok start := by
      by_cases h : bl = ip <;> simp [start, h, hrp]
    rw [hstart_eq, bind_ok]
    let end_ : Usize := if bl = 9#usize then 76#usize else 112#usize
    have hend_eq : (if bl = 9#usize then ok 76#usize else ok 112#usize) = ok end_ := by
      by_cases h : bl = 9#usize <;> simp [end_, h]
    rw [hend_eq, bind_ok]
    have hmut : Aeneas.Std.Array.index_mut_usize v bl = ok (v[bl.val]!, fun a => v.set bl a) := by
      simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize, hbl, v.property,
        Aeneas.Std.Array.getElem!_Nat_eq]
    rw [hmut, bind_ok]
    dsimp! only
    rw [I2.idx_ok29 pivot bl hbl_lt, bind_ok]
    have hend_le : end_.val ≤ 112 := by
      by_cases h : bl = 9#usize <;> simp [end_, h]
    obtain ⟨a2, ha2, ha2post⟩ := guard_reduce_column_field platform v[bl.val]! pivot[bl.val]! x
      start end_ hend_le
      (fun j hj => hv ⟨bl.val, hbl⟩ ⟨j, hj⟩)
      (fun j hj => hpiv ⟨bl.val, hbl⟩ ⟨j, hj⟩) hx
    rw [ha2, bind_ok]
    have hbln : (Usize.wrapping_add bl 1#usize).val = bl.val + 1 :=
      indexed_usize_progress platform 10 (by decide) bl hbl
    have hv' : SemRowCanon (v.set bl a2) := by
      intro b i
      by_cases hb : b.val = bl.val
      · rw [hb, aeneas_array_set_self v bl a2 (by simpa using hbl)]
        exact (ha2post i.val i.isLt).1
      · rw [aeneas_array_set_ne v bl a2 b.val hb (by simpa using b.isLt)]
        exact hv b i
    obtain ⟨v1, hv1, hv1c, hv1e⟩ := ih (v.set bl a2) (Usize.wrapping_add bl 1#usize) (by omega) (by omega) hv'
    refine ⟨v1, ?_, hv1c, fun k => ?_⟩
    · simpa only [Bind.bind, bind_ok] using hv1
    · rw [hv1e k]
      by_cases hgt : (bl.val + 1) * 112 ≤ k.val
      · have h1 : (Usize.wrapping_add bl 1#usize).val * 112 ≤ k.val ∧ p.val ≤ k.val := by omega
        have h2 : bl.val * 112 ≤ k.val ∧ p.val ≤ k.val := by omega
        have hne_b : k.val / 112 ≠ bl.val := by omega
        have hset : (v.set bl a2)[k.val / 112]! = v[k.val / 112]! :=
          aeneas_array_set_ne v bl a2 (k.val / 112) hne_b (by have := k.isLt; change k.val / 112 < 10; omega)
        simp only [h1, h2, ite_true, semVec, hset]
      · have h1 : ¬((Usize.wrapping_add bl 1#usize).val * 112 ≤ k.val ∧ p.val ≤ k.val) := by omega
        rw [if_neg h1]
        by_cases hbl_k : k.val / 112 = bl.val
        · simp only [semVec, hbl_k]
          rw [aeneas_array_set_self v bl a2 (by simpa using hbl), (ha2post (k.val % 112) (Nat.mod_lt _ (by decide))).2]
          have hlt_end : k.val % 112 < end_.val := by
            by_cases h9 : bl = 9#usize
            · have h9v : bl.val = 9 := by rw [h9]; rfl
              have := k.isLt
              simp only [end_, h9, ite_true]
              change k.val % 112 < 76
              omega
            · have h9v : bl.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq h)
              simp only [end_, h9, ite_false]
              exact Nat.mod_lt _ (by decide)
          have hcond : (start.val ≤ k.val % 112 ∧ k.val % 112 < end_.val) ↔
              (bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) := by
            by_cases heq : bl = ip
            · have hbv : bl.val = p.val / 112 := by rw [heq, hipv]
              simp only [start, heq, ite_true, hrpv, hlt_end, and_true]
              omega
            · have hbv : bl.val ≠ p.val / 112 := fun h => heq (UScalar.eq_of_val_eq (by omega))
              simp only [start, heq, ite_false, hlt_end, and_true,
                show (0#usize).val ≤ k.val % 112 from Nat.zero_le _, true_iff]
              have hlt_p : p.val / 112 < bl.val := by omega
              omega
          simp only [hcond]
        · have h2 : ¬(bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) := by omega
          rw [if_neg h2]
          simp only [semVec]
          rw [aeneas_array_set_ne v bl a2 (k.val / 112) hbl_k (by have := k.isLt; change k.val / 112 < 10; omega)]

theorem semantic_reduce_abs (platform : I1.PlatformWord64)
    (v pivot : SemanticRow) (hv : SemRowCanon v) (hpiv : SemRowCanon pivot)
    (x : aspis_core.field.M31) (hx : CanonM31 x) (p : Usize) (hp : p.val < 1084) :
    ∃ v1, prover.guard4.semantic_reduce v pivot x p = ok v1 ∧
      SemRowCanon v1 ∧
      (∀ (k : Fin 1084),
        semVec v1 k =
          if p.val ≤ k.val then semVec v k - absM31 x * semVec pivot k else semVec v k) := by
  unfold prover.guard4.semantic_reduce
  obtain ⟨bl, hbl, hblv⟩ := usize_div_ok p 112#usize (by decide)
  have h112 : (112#usize).val = 112 := rfl
  rw [h112] at hblv
  rw [hbl, bind_ok]
  obtain ⟨v1, hv1, hv1c, hv1e⟩ := semantic_reduce_loop_abs platform pivot hpiv x hx p hp
    (10 - bl.val) v bl (by omega) (by omega) hv
  refine ⟨v1, hv1, hv1c, fun k => ?_⟩
  rw [hv1e k]
  have hcond : (bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) ↔ p.val ≤ k.val := by omega
  simp only [hcond]

theorem semantic_normalize_loop_abs (platform : I1.PlatformWord64)
    (iv : aspis_core.field.M31) (hiv : CanonM31 iv) (p : Usize) (hp : p.val < 1084)
    (fuel : Nat) (v : SemanticRow) (bl : Usize) (hfuel : bl.val + fuel = 10)
    (hbl_ge : p.val / 112 ≤ bl.val) (hv : SemRowCanon v) :
    ∃ v1, prover.guard4.semantic_normalize_loop v iv p bl = ok v1 ∧
      SemRowCanon v1 ∧
      (∀ (k : Fin 1084),
        semVec v1 k =
          if bl.val * 112 ≤ k.val ∧ p.val ≤ k.val then
            semVec v k * absM31 iv
          else semVec v k) := by
  induction fuel generalizing v bl with
  | zero =>
    unfold prover.guard4.semantic_normalize_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.semantic_normalize_loop.body]
    have hnot : ¬bl < 10#usize := by change ¬bl.val < 10; omega
    simp only [hnot, ite_false, bind_ok]
    refine ⟨v, rfl, hv, fun k => by simp [show ¬(bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) by have := k.isLt; omega]⟩
  | succ fuel ih =>
    have hbl : bl.val < 10 := by omega
    have hunfold : prover.guard4.semantic_normalize_loop v iv p bl =
        (prover.guard4.semantic_normalize_loop.body iv p v bl >>= fun cf =>
          match cf with
          | ControlFlow.cont (v', bl') => prover.guard4.semantic_normalize_loop v' iv p bl'
          | ControlFlow.done v' => ok v') := by
      unfold prover.guard4.semantic_normalize_loop
      rw [loop.eq_1]
      dsimp only
      congr 1; funext cf
      cases cf with
      | cont pair => rcases pair with ⟨v', bl'⟩; rfl
      | done v' => rfl
    rw [hunfold]
    dsimp only [prover.guard4.semantic_normalize_loop.body]
    have hbl_lt : bl < 10#usize := hbl
    simp only [hbl_lt, ite_true, lift, Std.bind_assoc, bind_ok]
    obtain ⟨ip, hip, hipv⟩ := usize_div_ok p 112#usize (by decide)
    have h112 : (112#usize).val = 112 := rfl
    rw [h112] at hipv
    rw [hip, bind_ok]
    obtain ⟨rp, hrp, hrpv⟩ := usize_rem_ok p 112#usize (by decide)
    rw [h112] at hrpv
    let start : Usize := if bl = ip then rp else 0#usize
    have hstart_eq : (if bl = ip then p % 112#usize else ok 0#usize) = ok start := by
      by_cases h : bl = ip <;> simp [start, h, hrp]
    rw [hstart_eq, bind_ok]
    let end_ : Usize := if bl = 9#usize then 76#usize else 112#usize
    have hend_eq : (if bl = 9#usize then ok 76#usize else ok 112#usize) = ok end_ := by
      by_cases h : bl = 9#usize <;> simp [end_, h]
    rw [hend_eq, bind_ok]
    have hmut : Aeneas.Std.Array.index_mut_usize v bl = ok (v[bl.val]!, fun a => v.set bl a) := by
      simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize, hbl, v.property,
        Aeneas.Std.Array.getElem!_Nat_eq]
    rw [hmut, bind_ok]
    dsimp! only
    have hend_le : end_.val ≤ 112 := by
      by_cases h : bl = 9#usize <;> simp [end_, h]
    obtain ⟨a1, ha1, ha1post⟩ := guard_normalize_column_field platform v[bl.val]! iv
      start end_ hend_le (fun j hj => hv ⟨bl.val, hbl⟩ ⟨j, hj⟩) hiv
    rw [ha1, bind_ok]
    have hbln : (Usize.wrapping_add bl 1#usize).val = bl.val + 1 :=
      indexed_usize_progress platform 10 (by decide) bl hbl
    have hv' : SemRowCanon (v.set bl a1) := by
      intro b i
      by_cases hb : b.val = bl.val
      · rw [hb, aeneas_array_set_self v bl a1 (by simpa using hbl)]
        exact (ha1post i.val i.isLt).1
      · rw [aeneas_array_set_ne v bl a1 b.val hb (by simpa using b.isLt)]
        exact hv b i
    obtain ⟨v1, hv1, hv1c, hv1e⟩ := ih (v.set bl a1) (Usize.wrapping_add bl 1#usize) (by omega) (by omega) hv'
    refine ⟨v1, ?_, hv1c, fun k => ?_⟩
    · simpa only [Bind.bind, bind_ok] using hv1
    · rw [hv1e k]
      by_cases hgt : (bl.val + 1) * 112 ≤ k.val
      · have h1 : (Usize.wrapping_add bl 1#usize).val * 112 ≤ k.val ∧ p.val ≤ k.val := by omega
        have h2 : bl.val * 112 ≤ k.val ∧ p.val ≤ k.val := by omega
        have hne_b : k.val / 112 ≠ bl.val := by omega
        have hset : (v.set bl a1)[k.val / 112]! = v[k.val / 112]! :=
          aeneas_array_set_ne v bl a1 (k.val / 112) hne_b (by have := k.isLt; change k.val / 112 < 10; omega)
        simp only [h1, h2, ite_true, semVec, hset]
      · have h1 : ¬((Usize.wrapping_add bl 1#usize).val * 112 ≤ k.val ∧ p.val ≤ k.val) := by omega
        rw [if_neg h1]
        by_cases hbl_k : k.val / 112 = bl.val
        · simp only [semVec, hbl_k]
          rw [aeneas_array_set_self v bl a1 (by simpa using hbl), (ha1post (k.val % 112) (Nat.mod_lt _ (by decide))).2]
          have hlt_end : k.val % 112 < end_.val := by
            by_cases h9 : bl = 9#usize
            · have h9v : bl.val = 9 := by rw [h9]; rfl
              have := k.isLt
              simp only [end_, h9, ite_true]
              change k.val % 112 < 76
              omega
            · have h9v : bl.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq h)
              simp only [end_, h9, ite_false]
              exact Nat.mod_lt _ (by decide)
          have hcond : (start.val ≤ k.val % 112 ∧ k.val % 112 < end_.val) ↔
              (bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) := by
            by_cases heq : bl = ip
            · have hbv : bl.val = p.val / 112 := by rw [heq, hipv]
              simp only [start, heq, ite_true, hrpv, hlt_end, and_true]
              omega
            · have hbv : bl.val ≠ p.val / 112 := fun h => heq (UScalar.eq_of_val_eq (by omega))
              simp only [start, heq, ite_false, hlt_end, and_true,
                show (0#usize).val ≤ k.val % 112 from Nat.zero_le _, true_iff]
              have hlt_p : p.val / 112 < bl.val := by omega
              omega
          simp only [hcond]
        · have h2 : ¬(bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) := by omega
          rw [if_neg h2]
          simp only [semVec]
          rw [aeneas_array_set_ne v bl a1 (k.val / 112) hbl_k (by have := k.isLt; change k.val / 112 < 10; omega)]

theorem semantic_normalize_abs (platform : I1.PlatformWord64)
    (v : SemanticRow) (hv : SemRowCanon v)
    (iv : aspis_core.field.M31) (hiv : CanonM31 iv) (p : Usize) (hp : p.val < 1084) :
    ∃ v1, prover.guard4.semantic_normalize v iv p = ok v1 ∧
      SemRowCanon v1 ∧
      (∀ (k : Fin 1084),
        semVec v1 k =
          if p.val ≤ k.val then semVec v k * absM31 iv else semVec v k) := by
  unfold prover.guard4.semantic_normalize
  obtain ⟨bl, hbl, hblv⟩ := usize_div_ok p 112#usize (by decide)
  have h112 : (112#usize).val = 112 := rfl
  rw [h112] at hblv
  rw [hbl, bind_ok]
  obtain ⟨v1, hv1, hv1c, hv1e⟩ := semantic_normalize_loop_abs platform iv hiv p hp
    (10 - bl.val) v bl (by omega) (by omega) hv
  refine ⟨v1, hv1, hv1c, fun k => ?_⟩
  rw [hv1e k]
  have hcond : (bl.val * 112 ≤ k.val ∧ p.val ≤ k.val) ↔ p.val ≤ k.val := by omega
  simp only [hcond]

theorem semantic_insert_loop_abs (platform : I1.PlatformWord64)
    (basis : prover.guard4.SemanticBasis) (hbc : SemBasisCanon basis)
    (hech : EchelonRows (semRows basis) (semUsed basis))
    (hrank_lt : basis.rank.val < 1084)
    (vOrig : Fin 1084 → FieldInstance54.M31)
    (fuel : Nat) (v : SemanticRow) (p : Usize) (hfuel : p.val + fuel = 1084)
    (hvc : SemRowCanon v)
    (hdiff : semVec v - vOrig ∈ echelonSpan (semRows basis) (semUsed basis))
    (hpre : ∀ k : Fin 1084, k.val < p.val → semVec v k = 0) :
    ∃ added basis1 v1,
      prover.guard4.semantic_insert_loop basis v p false = ok (added, basis1, v1) ∧
      (added = true ↔ vOrig ∉ echelonSpan (semRows basis) (semUsed basis)) ∧
      (added = true →
        SemBasisCanon basis1 ∧
        EchelonRows (semRows basis1) (semUsed basis1) ∧
        basis1.rank.val = basis.rank.val + 1 ∧
        echelonSpan (semRows basis1) (semUsed basis1) =
          echelonSpan (semRows basis) (semUsed basis) ⊔ Submodule.span FieldInstance54.M31 {vOrig}) := by
  induction fuel generalizing v p with
  | zero =>
    unfold prover.guard4.semantic_insert_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.semantic_insert_loop.body]
    have hnot : ¬p < 1084#usize := by change ¬p.val < 1084; omega
    simp only [hnot, ite_false, bind_ok]
    have hvzero : semVec v = 0 := by funext k; exact hpre k (by omega)
    have hmem : vOrig ∈ echelonSpan (semRows basis) (semUsed basis) := by
      rw [hvzero, zero_sub] at hdiff
      simpa using Submodule.neg_mem _ hdiff
    refine ⟨false, basis, v, rfl, by simp [hmem], fun h => absurd h Bool.false_ne_true⟩
  | succ fuel ih =>
    have hp : p.val < 1084 := by omega
    let pf : Fin 1084 := ⟨p.val, hp⟩
    unfold prover.guard4.semantic_insert_loop
    rw [loop.eq_1]
    dsimp only [prover.guard4.semantic_insert_loop.body]
    have hp_lt : p < 1084#usize := hp
    simp only [hp_lt, ite_true, Bool.false_eq_true, ite_false, lift, Std.bind_assoc, bind_ok]
    obtain ⟨ip, hip, hipv⟩ := usize_div_ok p 112#usize (by decide)
    obtain ⟨rp, hrp, hrpv⟩ := usize_rem_ok p 112#usize (by decide)
    have h112 : (112#usize).val = 112 := rfl
    rw [h112] at hipv hrpv
    rw [hip, bind_ok, hrp, bind_ok,
        I2.idx_ok29 v ip (by change ip.val < 10; omega), bind_ok,
        I2.idx_ok29 v[ip.val]! rp (by change rp.val < 112; omega), bind_ok]
    have hx_eq : (v[ip.val]!)[rp.val]! = (v[p.val / 112]!)[p.val % 112]! := by rw [hipv, hrpv]
    have hxc : CanonM31 (v[ip.val]!)[rp.val]! := by
      rw [hx_eq]; exact hvc ⟨p.val / 112, by omega⟩ ⟨p.val % 112, Nat.mod_lt _ (by decide)⟩
    have hne_ref := m31_ne_zero_refines (v[ip.val]!)[rp.val]! hxc
    rw [hne_ref, bind_ok]
    have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
      indexed_usize_progress platform 1084 (by decide) p hp
    by_cases hvp : semVec v pf = 0
    · have hvp' : absM31 (v[ip.val]!)[rp.val]! = 0 := by rw [hx_eq]; exact hvp
      simp only [hvp', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_ok]
      obtain ⟨added, basis1, v1, hrec, hiff, hpost⟩ := ih v (Usize.wrapping_add p 1#usize) (by omega) hvc hdiff
        (fun k hk => by
          by_cases hkp : k.val = p.val
          · have : k = pf := Fin.ext hkp; rw [this]; exact hvp
          · exact hpre k (by omega))
      refine ⟨added, basis1, v1, ?_, hiff, hpost⟩
      simpa only [prover.guard4.semantic_insert_loop, prover.guard4.semantic_insert_loop.body,
        lift, bind_ok] using hrec
    · have hvp' : absM31 (v[ip.val]!)[rp.val]! ≠ 0 := by rw [hx_eq]; exact hvp
      simp only [decide_eq_true hvp', ite_true]
      rw [I2.idx_ok29 basis.used p hp_lt, bind_ok]
      by_cases hused : semUsed basis pf = true
      · have hused' : basis.used[p.val]! = true := hused
        simp only [hused', ite_true]
        rw [I2.idx_ok29 basis.columns p hp_lt, bind_ok]
        obtain ⟨v1, hv1, hv1c, hv1e⟩ := semantic_reduce_abs platform v basis.columns[p.val]!
          hvc (hbc pf) (v[ip.val]!)[rp.val]! hxc p hp
        rw [hv1, bind_ok]
        have hv1_vec : semVec v1 = semVec v - semVec v pf • semRows basis pf := by
          funext k
          rw [hv1e k, hx_eq]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, semRows, pf]
          split
          · rfl
          · next h =>
            have hlt : k.val < p.val := by omega
            have hrow0 : semVec basis.columns[p.val]! k = 0 := (hech pf hused).2 k hlt
            rw [hrow0, mul_zero, sub_zero]
        have hdiff1 : semVec v1 - vOrig ∈ echelonSpan (semRows basis) (semUsed basis) := by
          rw [hv1_vec]
          have hrow_mem : semRows basis pf ∈ echelonSpan (semRows basis) (semUsed basis) :=
            Submodule.subset_span ⟨pf, hused, rfl⟩
          have hsub : (semVec v - vOrig) - semVec v pf • semRows basis pf ∈
              echelonSpan (semRows basis) (semUsed basis) :=
            Submodule.sub_mem _ hdiff (Submodule.smul_mem _ _ hrow_mem)
          convert hsub using 1
          funext k; simp only [Pi.sub_apply]; ring
        obtain ⟨added, basis1, v2, hrec, hiff, hpost⟩ := ih v1 (Usize.wrapping_add p 1#usize) (by omega)
          hv1c hdiff1 (fun k hk => by
            rw [hv1e k, hx_eq]
            by_cases hkp : k.val = p.val
            · have hle : p.val ≤ k.val := by omega
              rw [if_pos hle]
              have hkf : k = pf := Fin.ext hkp
              rw [hkf]
              have hdiag : semVec basis.columns[p.val]! pf = 1 := (hech pf hused).1
              rw [hdiag, mul_one]
              change semVec v pf - semVec v pf = 0
              exact sub_self _
            · rw [if_neg (by omega)]
              exact hpre k (by omega))
        refine ⟨added, basis1, v2, ?_, hiff, hpost⟩
        simpa only [prover.guard4.semantic_insert_loop, prover.guard4.semantic_insert_loop.body,
          lift, bind_ok] using hrec
      · have hunused : semUsed basis pf = false := Bool.eq_false_iff.mpr hused
        have hunused' : basis.used[p.val]! = false := hunused
        simp only [hunused', Bool.false_eq_true, ite_false]
        obtain ⟨iv, hiv, civ, eiv⟩ := m31_inv_refines (v[ip.val]!)[rp.val]! hxc hvp'
        obtain ⟨v1, hv1, hv1c, hv1e⟩ := semantic_normalize_abs platform v hvc iv civ p hp
        rw [hiv, bind_ok, hv1, bind_ok,
            guard_update_ok basis.columns p v1 hp_lt, bind_ok,
            guard_update_ok basis.used p true hp_lt, bind_ok]
        let basis1 : prover.guard4.SemanticBasis :=
          { columns := basis.columns.set p v1,
            used := basis.used.set p true,
            rank := Usize.wrapping_add basis.rank 1#usize }
        have hdone : prover.guard4.semantic_insert_loop basis1 v1 (Usize.wrapping_add p 1#usize) true =
            ok (true, basis1, v1) := by
          unfold prover.guard4.semantic_insert_loop
          rw [loop.eq_1]
          dsimp only [prover.guard4.semantic_insert_loop.body]
          by_cases hlt : Usize.wrapping_add p 1#usize < 1084#usize
          · simp [hlt]
          · simp [hlt]
        have hnotmem : vOrig ∉ echelonSpan (semRows basis) (semUsed basis) := by
          intro hmem
          have hvmem : semVec v ∈ echelonSpan (semRows basis) (semUsed basis) := by
            simpa using Submodule.add_mem _ hdiff hmem
          exact echelon_not_mem_span_of_pivot (semRows basis) (semUsed basis) hech
            pf hpre hvp hunused hvmem
        refine ⟨true, basis1, v1, ?_, by simp [hnotmem], fun _ => ?_⟩
        · simpa only [prover.guard4.semantic_insert_loop, prover.guard4.semantic_insert_loop.body,
            lift, bind_ok] using hdone
        · have hbc1 : SemBasisCanon basis1 := by
            intro q
            by_cases hqp : q.val = p.val
            · rw [show basis1.columns[q.val]! = v1 by
                rw [hqp]; exact aeneas_array_set_self basis.columns p v1 (by simpa using hp)]
              exact hv1c
            · rw [show basis1.columns[q.val]! = basis.columns[q.val]! by
                exact aeneas_array_set_ne basis.columns p v1 q.val hqp (by simpa using q.isLt)]
              exact hbc q
          have hrows1 : semRows basis1 =
              Function.update (semRows basis) pf
                (fun k => if pf.val ≤ k.val then (semVec v pf)⁻¹ * semVec v k else semVec v k) := by
            funext q k
            by_cases hqp : q = pf
            · subst hqp
              simp only [semRows, Function.update_self, pf, basis1]
              rw [aeneas_array_set_self basis.columns p v1 (by simpa using hp), hv1e k, eiv, hx_eq]
              split
              · exact mul_comm _ _
              · rfl
            · have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
              simp only [semRows, Function.update_of_ne hqp, basis1]
              rw [aeneas_array_set_ne basis.columns p v1 q.val hne (by simpa using q.isLt)]
          have hused1 : semUsed basis1 = Function.update (semUsed basis) pf true := by
            funext q
            by_cases hqp : q = pf
            · subst hqp
              simp only [semUsed, Function.update_self, pf, basis1]
              exact aeneas_array_set_self basis.used p true (by simpa using hp)
            · have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
              simp only [semUsed, Function.update_of_ne hqp, basis1]
              exact aeneas_array_set_ne basis.used p true q.val hne (by simpa using q.isLt)
          have hrank1 : basis1.rank.val = basis.rank.val + 1 :=
            indexed_usize_progress platform 1084 (by decide) basis.rank hrank_lt
          have hins := echelon_insert_step (semRows basis) (semUsed basis) hech
            vOrig (semVec v) hdiff pf hunused hpre hvp
          rw [hrows1, hused1]
          exact ⟨hbc1, hins.1, hrank1, hins.2⟩

theorem semantic_insert_abs (platform : I1.PlatformWord64)
    (basis : prover.guard4.SemanticBasis) (hbc : SemBasisCanon basis)
    (hech : EchelonRows (semRows basis) (semUsed basis))
    (hrank_lt : basis.rank.val < 1084)
    (v : SemanticRow) (hvc : SemRowCanon v) :
    ∃ added basis1 v1,
      prover.guard4.semantic_insert basis v = ok (added, basis1, v1) ∧
      (added = true ↔ semVec v ∉ echelonSpan (semRows basis) (semUsed basis)) ∧
      (added = true →
        SemBasisCanon basis1 ∧
        EchelonRows (semRows basis1) (semUsed basis1) ∧
        basis1.rank.val = basis.rank.val + 1 ∧
        echelonSpan (semRows basis1) (semUsed basis1) =
          echelonSpan (semRows basis) (semUsed basis) ⊔
            Submodule.span FieldInstance54.M31 {semVec v}) := by
  exact semantic_insert_loop_abs platform basis hbc hech hrank_lt (semVec v) 1084 v 0#usize rfl hvc
    (by rw [sub_self]; exact Submodule.zero_mem _) (fun k hk => by simp at hk)

#print axioms guard4_semantic_lane_eq_iff
#print axioms compensated_column_abs
#print axioms local_reduce_pivot_abs
#print axioms local_normalize_abs
#print axioms semantic_insert_abs

end PTOP.R2L.C
end
