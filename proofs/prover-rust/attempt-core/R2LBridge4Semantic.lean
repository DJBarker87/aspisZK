import R2LBridge4SemOps

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

private theorem array_getElem!_inhabited_eq {α : Type*} {n : Usize}
    (i1 i2 : Inhabited α) (a : Aeneas.Std.Array α n) (k : Nat) (hk : k < n.val) :
    @getElem! (Aeneas.Std.Array α n) Nat α (fun a i => i < a.val.length)
      Aeneas.Std.instGetElem?ArrayNatLtLengthVal i1 a k =
    @getElem! (Aeneas.Std.Array α n) Nat α (fun a i => i < a.val.length)
      Aeneas.Std.instGetElem?ArrayNatLtLengthVal i2 a k := by
  have hlen : k < a.val.length := by rw [a.property]; exact hk
  change a.val.getD k i1.default = a.val.getD k i2.default
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

theorem matrix_isUnit_det_of_linearIndependent_cols {K : Type*} [Field K] {n : Nat}
    (A : Matrix (Fin n) (Fin n) K) (hli : LinearIndependent K A.col) : IsUnit A.det := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hsum : ∑ j : Fin n, v j • A.col j = 0 := by
      funext r
      have h0 := congrFun hv r
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using h0
    funext j
    exact Fintype.linearIndependent_iff.mp hli v hsum j
  have hsurj : Function.Surjective A.mulVec := LinearMap.injective_iff_surjective.mp hinj
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)

/-! ### Coupled augmented-echelon invariant for `localChartModel` -/

def locBlockOwn (v : LocalBlock) : Fin 112 → FieldInstance54.M31 :=
  fun i => absM31 (v[0]!)[i.val]!

def locBlockComp (v : LocalBlock) : Fin 1084 → FieldInstance54.M31 :=
  fun k => absM31 (v[1 + k.val / 112]!)[k.val % 112]!

def locOwnRows (m : LocalMatrix) : Fin 112 → Fin 112 → FieldInstance54.M31 :=
  fun p => locBlockOwn m[p.val]!

def locUsed (m : LocalMatrix) : Fin 112 → Bool :=
  fun p => decide (locOwnRows m p p ≠ 0)

def locCompRows (m : LocalMatrix) : Fin 112 → Fin 1084 → FieldInstance54.M31 :=
  fun p => locBlockComp m[p.val]!

/-- Coupled augmented-echelon invariant for `LocalMatrix` after `j` `OWN` columns. -/
def LocalChartInv {Ch : Type} (c : PTOP.GuardModel.Public Ch) (laneF : Fin 10)
    (j : Nat) (m : LocalMatrix) : Prop :=
  (∀ p : Fin 112, LocalBlockCanon m[p.val]!) ∧
  EchelonRows (locOwnRows m) (locUsed m) ∧
  echelonSpan (locOwnRows m) (locUsed m) =
    Submodule.span FieldInstance54.M31
      {w | ∃ i : Fin 112, i.val < j ∧
        w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i)} ∧
  (∀ p : Fin 112, locUsed m p = true →
    ∃ coeff : Fin 112 → FieldInstance54.M31,
      locOwnRows m p = ∑ i : Fin 112,
        coeff i • PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i) ∧
      locCompRows m p = ∑ i : Fin 112,
        coeff i • PTOP.GuardModel.compensated c laneF (PTOP.GuardModel.ownRows i))

private theorem zero_usize_val : (0#usize).val = 0 := rfl

theorem local_reduce_loop_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (laneF : Fin 10) (j : Nat)
    (m : LocalMatrix) (hm : LocalChartInv c laneF j m)
    (fuel : Nat) (v : LocalBlock) (p : Usize) (hfuel : p.val + fuel = 112)
    (hv : LocalBlockCanon v)
    (hpre : ∀ q : Fin 112, q.val < p.val → locUsed m q = true → locBlockOwn v q = 0) :
    ∃ (v1 : LocalBlock) (coeff : Fin 112 → FieldInstance54.M31),
      indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (localReduceAction m) fuel v p = ok v1 ∧
      LocalBlockCanon v1 ∧
      locBlockOwn v1 = locBlockOwn v - ∑ i : Fin 112,
        coeff i • PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i) ∧
      locBlockComp v1 = locBlockComp v - ∑ i : Fin 112,
        coeff i • PTOP.GuardModel.compensated c laneF (PTOP.GuardModel.ownRows i) ∧
      locBlockOwn v1 - locBlockOwn v ∈ echelonSpan (locOwnRows m) (locUsed m) ∧
      (∀ q : Fin 112, locUsed m q = true → locBlockOwn v1 q = 0) := by
  induction fuel generalizing v p with
  | zero =>
    refine ⟨v, fun _ => 0, rfl, hv, by simp, by simp, by rw [sub_self]; exact Submodule.zero_mem _,
      fun q hq => hpre q (by omega) hq⟩
  | succ fuel ih =>
    have hp : p.val < 112 := by omega
    let pf : Fin 112 := ⟨p.val, hp⟩
    have hne_v := m31_ne_zero_refines (v[0]!)[p.val]! (hv ⟨0, by decide⟩ pf)
    have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
      indexed_usize_progress platform 112 (by decide) p hp
    by_cases hvp : locBlockOwn v pf = 0
    · have hvp' : absM31 (v[0]!)[p.val]! = 0 := hvp
      have hact : localReduceAction m v p = ok v := by
        dsimp only [localReduceAction]
        rw [I2.idx_ok29 v 0#usize (by decide), bind_ok, zero_usize_val,
            I2.idx_ok29 v[0]! p (by simpa using hp), bind_ok, hne_v, bind_ok]
        simp only [hvp', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      have hstep : indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
          (localReduceAction m) (fuel + 1) v p =
          indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
            (localReduceAction m) fuel v (Usize.wrapping_add p 1#usize) := by
        dsimp only [indexedModel]
        rw [if_pos hp, hact, bind_ok]
      rw [hstep]
      apply ih v (Usize.wrapping_add p 1#usize) (by omega) hv
      intro q hq hqu
      by_cases hqp : q.val = p.val
      · have : q = pf := Fin.ext hqp; rw [this]; exact hvp
      · exact hpre q (by omega) hqu
    · have hvp' : absM31 (v[0]!)[p.val]! ≠ 0 := hvp
      have hne_m := m31_ne_zero_refines ((m[p.val]!)[0]!)[p.val]! (hm.1 pf ⟨0, by decide⟩ pf)
      by_cases hused : locUsed m pf = true
      · have hmp_ne : absM31 ((m[p.val]!)[0]!)[p.val]! ≠ 0 := by
          simpa [locUsed, locOwnRows, locBlockOwn, pf] using hused
        obtain ⟨v', hv', hv'c, hv'e⟩ := local_reduce_pivot_abs platform v m[p.val]! hv (hm.1 pf)
          (v[0]!)[p.val]! (hv ⟨0, by decide⟩ pf) p hp
        have hact : localReduceAction m v p = ok v' := by
          dsimp only [localReduceAction]
          rw [I2.idx_ok29 v 0#usize (by decide), bind_ok, zero_usize_val,
              I2.idx_ok29 v[0]! p (by simpa using hp), bind_ok, hne_v, bind_ok]
          simp only [decide_eq_true hvp', ite_true]
          rw [I2.idx_ok29 m p (by simpa using hp), bind_ok,
              I2.idx_ok29 m[p.val]! 0#usize (by decide), bind_ok, zero_usize_val,
              I2.idx_ok29 (m[p.val]!)[0]! p (by simpa using hp), bind_ok, hne_m, bind_ok]
          simp only [decide_eq_true hmp_ne, ite_true]
          exact hv'
        have hstep : indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
            (localReduceAction m) (fuel + 1) v p =
            indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
              (localReduceAction m) fuel v' (Usize.wrapping_add p 1#usize) := by
          dsimp only [indexedModel]
          rw [if_pos hp, hact, bind_ok]
        rw [hstep]
        have hv'_own : locBlockOwn v' = locBlockOwn v - locBlockOwn v pf • locOwnRows m pf := by
          funext k
          have h := hv'e ⟨0, by decide⟩ k
          simp only [locBlockOwn, locOwnRows, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pf]
          rw [h]
          by_cases hle : p.val ≤ k.val
          · simp [hle]
          · simp only [ne_eq, not_true_eq_false, hle, or_self, ite_false]
            have hrow0 : locOwnRows m pf k = 0 := (hm.2.1 pf hused).2 k (by show k.val < p.val; omega)
            change absM31 (v[0]!)[k.val]! = absM31 (v[0]!)[k.val]! - absM31 (v[0]!)[p.val]! * locOwnRows m pf k
            rw [hrow0, mul_zero, sub_zero]
        have hv'_comp : locBlockComp v' = locBlockComp v - locBlockOwn v pf • locCompRows m pf := by
          funext k
          have h := hv'e ⟨1 + k.val / 112, by have := k.isLt; omega⟩ ⟨k.val % 112, Nat.mod_lt _ (by decide)⟩
          simp only [locBlockComp, locCompRows, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pf]
          rw [h]
          have hne0 : 1 + k.val / 112 ≠ 0 := by omega
          simp [hne0, locBlockOwn]
        have hpre' : ∀ q : Fin 112, q.val < (Usize.wrapping_add p 1#usize).val →
            locUsed m q = true → locBlockOwn v' q = 0 := by
          intro q hq hqu
          rw [hv'_own]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hqp : q.val = p.val
          · have hqf : q = pf := Fin.ext hqp
            rw [hqf, (hm.2.1 pf hused).1, mul_one, sub_self]
          · rw [hpre q (by omega) hqu, (hm.2.1 pf hused).2 q (by show q.val < p.val; omega), mul_zero, sub_zero]
        obtain ⟨v1, c1, hv1, hv1c, hv1own, hv1comp, hv1diff, hv1zero⟩ :=
          ih v' (Usize.wrapping_add p 1#usize) (by omega) hv'c hpre'
        obtain ⟨cp, hcp_own, hcp_comp⟩ := hm.2.2.2 pf hused
        refine ⟨v1, fun i => c1 i + locBlockOwn v pf * cp i, hv1, hv1c, ?_, ?_, ?_, hv1zero⟩
        · rw [hv1own, hv'_own, hcp_own]
          simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, mul_smul]
          funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
        · rw [hv1comp, hv'_comp, hcp_comp]
          simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, mul_smul]
          funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
        · have hrow_mem : locOwnRows m pf ∈ echelonSpan (locOwnRows m) (locUsed m) :=
            Submodule.subset_span ⟨pf, hused, rfl⟩
          have hsub1 : locBlockOwn v' - locBlockOwn v ∈ echelonSpan (locOwnRows m) (locUsed m) := by
            rw [hv'_own]
            have h := Submodule.neg_mem _ (Submodule.smul_mem _ (locBlockOwn v pf) hrow_mem)
            convert h using 1
            funext k; simp only [Pi.sub_apply, Pi.neg_apply]; ring
          have hadd := Submodule.add_mem _ hv1diff hsub1
          convert hadd using 1
          funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
      · have hmp0 : absM31 ((m[p.val]!)[0]!)[p.val]! = 0 := by
          have : locUsed m pf = false := Bool.eq_false_iff.mpr hused
          simpa [locUsed, locOwnRows, locBlockOwn, pf] using this
        have hact : localReduceAction m v p = ok v := by
          dsimp only [localReduceAction]
          rw [I2.idx_ok29 v 0#usize (by decide), bind_ok, zero_usize_val,
              I2.idx_ok29 v[0]! p (by simpa using hp), bind_ok, hne_v, bind_ok]
          simp only [decide_eq_true hvp', ite_true]
          rw [I2.idx_ok29 m p (by simpa using hp), bind_ok,
              I2.idx_ok29 m[p.val]! 0#usize (by decide), bind_ok, zero_usize_val,
              I2.idx_ok29 (m[p.val]!)[0]! p (by simpa using hp), bind_ok, hne_m, bind_ok]
          simp only [hmp0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        have hstep : indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
            (localReduceAction m) (fuel + 1) v p =
            indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
              (localReduceAction m) fuel v (Usize.wrapping_add p 1#usize) := by
          dsimp only [indexedModel]
          rw [if_pos hp, hact, bind_ok]
        rw [hstep]
        apply ih v (Usize.wrapping_add p 1#usize) (by omega) hv
        intro q hq hqu
        by_cases hqp : q.val = p.val
        · have : q = pf := Fin.ext hqp; rw [this] at hqu; exact absurd hqu hused
        · exact hpre q (by omega) hqu

theorem local_chart_inner_abs (platform : I1.PlatformWord64)
    (v : LocalBlock) (hv : LocalBlockCanon v)
    (fuel : Nat) (p : Usize) (hfuel : p.val + fuel = 112)
    (hpre : ∀ k : Fin 112, k.val < p.val → locBlockOwn v k = 0) :
    ∃ pOut, localChartInnerModel v fuel p = ok pOut ∧
      pOut.val ≤ 112 ∧
      (∀ k : Fin 112, k.val < pOut.val → locBlockOwn v k = 0) ∧
      (∀ hlt : pOut.val < 112, locBlockOwn v ⟨pOut.val, hlt⟩ ≠ 0) := by
  induction fuel generalizing p with
  | zero =>
    refine ⟨p, rfl, by omega, fun k hk => hpre k (by omega), fun hlt => by omega⟩
  | succ fuel ih =>
    have hp : p.val < 112 := by omega
    let pf : Fin 112 := ⟨p.val, hp⟩
    have hvp_get : (v[0]!)[p.val]! = (v[0]!)[p.val]! := rfl
    by_cases hvp : locBlockOwn v pf = 0
    · have hvp_z : (v[0]!)[p.val]! = aspis_core.field.M31.ZERO :=
        absM31_injective_on _ _ (hv ⟨0, by decide⟩ pf) m31_zero_canon (hvp.trans absM31_zero.symm)
      have hstep : localChartInnerModel v (fuel + 1) p =
          localChartInnerModel v fuel (Usize.wrapping_add p 1#usize) := by
        simp only [localChartInnerModel, hp, ite_true]
        rw [m31_eq_refines, bind_ok]
        have h0eq := array_getElem!_inhabited_eq
          (@Aeneas.Std.instInhabitedArray _ _ _) inferInstance v 0 (by decide)
        rw [h0eq]
        exact if_pos (decide_eq_true hvp_z)
      rw [hstep]
      have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
        indexed_usize_progress platform 112 (by decide) p hp
      apply ih (Usize.wrapping_add p 1#usize) (by omega)
      intro k hk
      by_cases hkp : k.val = p.val
      · have : k = pf := Fin.ext hkp; rw [this]; exact hvp
      · exact hpre k (by omega)
    · have hvp_nz : (v[0]!)[p.val]! ≠ aspis_core.field.M31.ZERO :=
        fun hz => hvp (by change absM31 (v[0]!)[p.val]! = 0; rw [hz]; exact absM31_zero)
      have hdone : localChartInnerModel v (fuel + 1) p = ok p := by
        simp only [localChartInnerModel, hp, ite_true]
        rw [m31_eq_refines, bind_ok]
        have h0eq := array_getElem!_inhabited_eq
          (@Aeneas.Std.instInhabitedArray _ _ _) inferInstance v 0 (by decide)
        rw [h0eq]
        exact if_neg (by rw [decide_eq_false hvp_nz]; exact Bool.false_ne_true)
      refine ⟨p, hdone, by omega, hpre, fun _ => hvp⟩

theorem local_chart_model_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace)
    (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (active : Aeneas.Std.Array U16 64#usize)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (hcov : CoverageSemanticsMatches c alpha) (hact : ActiveMasksMatch c active)
    (laneF : Fin 10) (a b : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b)
    (hae : absQ a = (PTOP.GuardModel.compensation c laneF).1)
    (hbe : absQ b = (PTOP.GuardModel.compensation c laneF).2)
    (deps : Aeneas.Std.Array SemanticVec 3#usize)
    (hdeps0 : (∀ k : Fin 271, CanonQM31 (deps[0]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[0]!)[k.val]! = PTOP.GuardModel.semantics c (16 + laneF.val) 0 k)
    (hdeps1 : (∀ k : Fin 271, CanonQM31 (deps[1]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[1]!)[k.val]! = PTOP.GuardModel.semantics c 27 0 k)
    (hdeps2 : (∀ k : Fin 271, CanonQM31 (deps[2]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[2]!)[k.val]! = PTOP.GuardModel.semantics c 28 0 k)
    (fuel : Nat) (m : LocalMatrix) (j : Usize) (hfuel : j.val + fuel = 112)
    (hm : LocalChartInv c laneF j.val m) :
    let laneU : Usize := UScalar.ofNatCore (16 + laneF.val) (by have := laneF.isLt; scalar_tac)
    ∃ okOut mOut,
      localChartModel platform raw alpha active laneU a b deps fuel m j true = ok (okOut, mOut) ∧
      (okOut = true ↔ ∀ i : Fin 112, j.val ≤ i.val →
        PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i) ∉
          Submodule.span FieldInstance54.M31
            {w | ∃ k : Fin 112, k.val < i.val ∧
              w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows k)}) ∧
      (okOut = true → LocalChartInv c laneF 112 mOut) := by
  intro laneU
  induction fuel generalizing m j with
  | zero =>
    have hj112 : j.val = 112 := by omega
    refine ⟨true, m, rfl, by simp [show ∀ i : Fin 112, ¬j.val ≤ i.val by intro i; omega],
      fun _ => by rwa [← hj112]⟩
  | succ fuel ih =>
    have hj : j.val < 112 := by omega
    let jf : Fin 112 := ⟨j.val, hj⟩
    let rowU : Usize := UScalar.cast .Usize prover.guard4.OWN[j.val]!
    have hrow_val : rowU.val = (PTOP.GuardModel.ownRows jf).val := by
      have htab := guard4_own_entry_val jf
      have hlt : (prover.guard4.OWN[j.val]!).val < 2 ^ System.Platform.numBits :=
        PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by rw [htab]; have := (PTOP.GuardModel.ownRows jf).isLt; omega)
      simp only [rowU, UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      change (prover.guard4.OWN[j.val]!).val % 2 ^ System.Platform.numBits = _
      rw [Nat.mod_eq_of_lt hlt, htab]
    have hrow_lt : rowU.val < 1024 := by rw [hrow_val]; exact (PTOP.GuardModel.ownRows jf).isLt
    have hrow_fin : (⟨rowU.val, hrow_lt⟩ : Fin 1024) = PTOP.GuardModel.ownRows jf := Fin.ext hrow_val
    obtain ⟨v, hv, hvc, hv_own, hv_comp⟩ := compensated_column_abs platform c raw alpha active
      hcanon hmatch hcov hact laneF rowU hrow_lt a b ha hb hae hbe deps hdeps0 hdeps1 hdeps2
    have hv_own_eq : locBlockOwn v = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows jf) := by
      funext k; rw [locBlockOwn, hv_own k, hrow_fin]
    have hv_comp_eq : locBlockComp v = PTOP.GuardModel.compensated c laneF (PTOP.GuardModel.ownRows jf) := by
      funext k; rw [locBlockComp, hv_comp k, hrow_fin]
    obtain ⟨v1, c1, hv1, hv1c, hv1_own, hv1_comp, hv1_diff, hv1_zero⟩ :=
      local_reduce_loop_abs platform c laneF j.val m hm 112 v 0#usize rfl hvc (fun _ h _ => by simp at h)
    obtain ⟨pOut, hpOut, hpLe, hpPre, hpNe⟩ := local_chart_inner_abs platform v1 hv1c 112 0#usize rfl
      (fun _ h => by simp at h)
    have hjn : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 112 (by decide) j hj
    by_cases hpLt : pOut.val < 112
    · let pf : Fin 112 := ⟨pOut.val, hpLt⟩
      have hpNe' : absM31 (v1[0]!)[pOut.val]! ≠ 0 := hpNe hpLt
      have hunused : locUsed m pf = false := by
        by_contra h
        have htrue : locUsed m pf = true := Bool.eq_true_of_not_eq_false h
        exact hpNe' (hv1_zero pf htrue)
      obtain ⟨iv, hiv, civ, eiv⟩ := m31_inv_refines (v1[0]!)[pOut.val]! (hv1c ⟨0, by decide⟩ pf) hpNe'
      obtain ⟨v2, hv2, hv2c, hv2e⟩ := local_normalize_abs platform v1 hv1c iv civ pOut hpLt
      have hact : localChartAction platform raw alpha active laneU a b deps m j = ok (m.set pOut v2, true) := by
        dsimp only [localChartAction]
        have hrow_eq : UScalar.cast .Usize prover.guard4.OWN[j.val]! = rowU := rfl
        rw [hrow_eq, hv, bind_ok, hv1, bind_ok, hpOut, bind_ok]
        have hlt_u : pOut < 112#usize := hpLt
        simp only [hlt_u, ite_true, decide_true]
        rw [I2.idx_ok29 v1 0#usize (by decide), bind_ok, zero_usize_val,
            I2.idx_ok29 v1[0]! pOut hlt_u, bind_ok, hiv, bind_ok, hv2, bind_ok,
            guard_update_ok m pOut v2 hlt_u, bind_ok]
      have hstep : localChartModel platform raw alpha active laneU a b deps (fuel + 1) m j true =
          localChartModel platform raw alpha active laneU a b deps fuel (m.set pOut v2)
            (Usize.wrapping_add j 1#usize) true := by
        simp only [localChartModel, hj, and_self, ite_true]
        rw [hact, bind_ok]
        rfl
      rw [hstep]
      have hnotmem : PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows jf) ∉
          Submodule.span FieldInstance54.M31
            {w | ∃ k : Fin 112, k.val < j.val ∧
              w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows k)} := by
        rw [← hm.2.2.1, ← hv_own_eq]
        intro hmem
        have hv1mem : locBlockOwn v1 ∈ echelonSpan (locOwnRows m) (locUsed m) := by
          simpa using Submodule.add_mem _ hv1_diff hmem
        exact echelon_not_mem_span_of_pivot (locOwnRows m) (locUsed m) hm.2.1
          pf hpPre hpNe' hunused hv1mem
      -- Show LocalChartInv for m.set pOut v2
      have hm1 : LocalChartInv c laneF (j.val + 1) (m.set pOut v2) := by
        have hcan1 : ∀ p : Fin 112, LocalBlockCanon (m.set pOut v2)[p.val]! := by
          intro p
          by_cases hpp : p.val = pOut.val
          · rw [hpp, aeneas_array_set_self m pOut v2 (by simpa using hpLt)]; exact hv2c
          · rw [aeneas_array_set_ne m pOut v2 p.val hpp (by simpa using p.isLt)]; exact hm.1 p
        have hrows1 : locOwnRows (m.set pOut v2) =
            Function.update (locOwnRows m) pf
              (fun k => if pf.val ≤ k.val then (locBlockOwn v1 pf)⁻¹ * locBlockOwn v1 k
                else locBlockOwn v1 k) := by
          funext q k
          by_cases hqp : q = pf
          · subst hqp
            simp only [locOwnRows, locBlockOwn, Function.update_self, pf]
            rw [aeneas_array_set_self m pOut v2 (by simpa using hpLt), hv2e ⟨0, by decide⟩ k, eiv]
            simp only [ne_eq, not_true_eq_false, false_or]
            split
            · exact mul_comm _ _
            · rfl
          · have hne : q.val ≠ pOut.val := fun h => hqp (Fin.ext h)
            simp only [locOwnRows, Function.update_of_ne hqp]
            rw [aeneas_array_set_ne m pOut v2 q.val hne (by simpa using q.isLt)]
        have hused1 : locUsed (m.set pOut v2) = Function.update (locUsed m) pf true := by
          funext q
          by_cases hqp : q = pf
          · subst hqp
            simp only [locUsed, hrows1, Function.update_self, le_refl, ite_true, pf]
            have hne_pf : locBlockOwn v1 pf ≠ 0 := hpNe'
            rw [inv_mul_cancel₀ hne_pf]
            exact decide_eq_true one_ne_zero
          · simp only [locUsed, hrows1, Function.update_of_ne hqp]
        have hins := echelon_insert_step (locOwnRows m) (locUsed m) hm.2.1
          (locBlockOwn v) (locBlockOwn v1) hv1_diff pf hunused hpPre hpNe'
        refine ⟨hcan1, ?_, ?_, ?_⟩
        · rw [hrows1, hused1]; exact hins.1
        · rw [hrows1, hused1, hins.2, hm.2.2.1, hv_own_eq, ← Submodule.span_union]
          congr 1; ext w
          simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro (⟨k, hk, rfl⟩ | rfl)
            · exact ⟨k, by omega, rfl⟩
            · exact ⟨jf, by change j.val < j.val + 1; omega, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            by_cases hkj : k.val < j.val
            · exact Or.inl ⟨k, hkj, rfl⟩
            · have : k = jf := Fin.ext (by change k.val = j.val; omega)
              subst this; exact Or.inr rfl
        · intro q hq
          by_cases hqp : q = pf
          · subst hqp
            let s : FieldInstance54.M31 := (locBlockOwn v1 pf)⁻¹
            let coeff : Fin 112 → FieldInstance54.M31 :=
              fun i => s * ((if i = jf then 1 else 0) - c1 i)
            refine ⟨coeff, ?_, ?_⟩
            · have hnew_own : locOwnRows (m.set pOut v2) pf = s • locBlockOwn v1 := by
                rw [hrows1, Function.update_self]
                funext k
                simp only [Pi.smul_apply, smul_eq_mul, s]
                split
                · rfl
                · next h => rw [hpPre k (by show k.val < pOut.val; dsimp only [pf] at h; omega), mul_zero]
              rw [hnew_own, hv1_own, hv_own_eq]
              funext k
              simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, coeff, mul_assoc]
              rw [← Finset.mul_sum]
              apply congrArg (s * ·)
              rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib]
              apply congrArg (· - _)
              rw [Finset.sum_eq_single jf (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ jf) h)]
              simp
            · have hnew_comp : locCompRows (m.set pOut v2) pf = s • locBlockComp v1 := by
                funext k
                simp only [locCompRows, locBlockComp, Pi.smul_apply, smul_eq_mul, s, pf]
                rw [aeneas_array_set_self m pOut v2 (by simpa using hpLt),
                    hv2e ⟨1 + k.val / 112, by have := k.isLt; omega⟩ ⟨k.val % 112, Nat.mod_lt _ (by decide)⟩, eiv]
                have hne0 : 1 + k.val / 112 ≠ 0 := by omega
                simp only [hne0, ne_eq, not_false_eq_true, true_or, ite_true]
                exact mul_comm _ _
              rw [hnew_comp, hv1_comp, hv_comp_eq]
              funext k
              simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, coeff, mul_assoc]
              rw [← Finset.mul_sum]
              apply congrArg (s * ·)
              rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib]
              apply congrArg (· - _)
              rw [Finset.sum_eq_single jf (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ jf) h)]
              simp
          · have hne : q.val ≠ pOut.val := fun h => hqp (Fin.ext h)
            rw [hused1, Function.update_of_ne hqp] at hq
            obtain ⟨coeff, hco, hcc⟩ := hm.2.2.2 q hq
            refine ⟨coeff, ?_, ?_⟩
            · rw [hrows1, Function.update_of_ne hqp]; exact hco
            · simp only [locCompRows, aeneas_array_set_ne m pOut v2 q.val hne (by simpa using q.isLt)]
              exact hcc
      have hm1' : LocalChartInv c laneF (Usize.wrapping_add j 1#usize).val (m.set pOut v2) := by
        rw [hjn]; exact hm1
      obtain ⟨okOut, mOut, hrec, hiff, hpost⟩ := ih (m.set pOut v2) (Usize.wrapping_add j 1#usize)
        (by omega) hm1'
      refine ⟨okOut, mOut, hrec, ?_, hpost⟩
      rw [hiff, hjn]
      constructor
      · intro hall i hi
        rcases Nat.eq_or_lt_of_le hi with heq | hgt
        · have : i = jf := Fin.ext heq.symm; rw [this]; exact hnotmem
        · exact hall i hgt
      · intro hall i hi; exact hall i (by omega)
    · have hp112 : pOut.val = 112 := by omega
      have hact : localChartAction platform raw alpha active laneU a b deps m j = ok (m, false) := by
        dsimp only [localChartAction]
        have hrow_eq : UScalar.cast .Usize prover.guard4.OWN[j.val]! = rowU := rfl
        rw [hrow_eq, hv, bind_ok, hv1, bind_ok, hpOut, bind_ok]
        have hnot_u : ¬pOut < 112#usize := by change ¬pOut.val < 112; omega
        simp only [hnot_u, ite_false, decide_false, bind_ok]
      have hdone : localChartModel platform raw alpha active laneU a b deps (fuel + 1) m j true =
          ok (false, m) := by
        simp only [localChartModel, hj, and_self, ite_true]
        rw [hact, bind_ok]
        cases fuel with
        | zero => rfl
        | succ fuel' =>
          change localChartModel platform raw alpha active laneU a b deps (fuel' + 1) m
            (Usize.wrapping_add j 1#usize) false = ok (false, m)
          simp only [localChartModel, Bool.false_eq_true, and_false, ite_false]
      have hv1zero : locBlockOwn v1 = 0 := by funext k; exact hpPre k (by omega)
      have hmem : PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows jf) ∈
          Submodule.span FieldInstance54.M31
            {w | ∃ k : Fin 112, k.val < j.val ∧
              w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows k)} := by
        rw [← hm.2.2.1, ← hv_own_eq]
        rw [hv1zero, zero_sub] at hv1_diff
        simpa using Submodule.neg_mem _ hv1_diff
      refine ⟨false, m, hdone, ?_, fun h => absurd h Bool.false_ne_true⟩
      constructor
      · intro h; exact absurd h Bool.false_ne_true
      · intro hall; exact absurd hmem (hall jf le_rfl)

/-- When `LocalChartInv c laneF 112 m` holds and `ownMatrix c` has rank 112,
every pivot `p : Fin 112` is used, so `localReduceAction m` annihilates block 0
and produces the exact `PTOP.GuardModel.semanticResidual c idx` on blocks 1..10! -/
theorem local_reduce_gives_residual {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (laneF : Fin 10)
    (m : LocalMatrix) (hm : LocalChartInv c laneF 112 m)
    (hrank : (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
      PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112)
    (row : Fin 1024) (v : LocalBlock) (hv : LocalBlockCanon v)
    (hv_own : locBlockOwn v = PTOP.GuardModel.balancedRaw c 0 row)
    (hv_comp : locBlockComp v = PTOP.GuardModel.compensated c laneF row) :
    ∃ v1, indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (localReduceAction m) 112 v 0#usize = ok v1 ∧
      LocalBlockCanon v1 ∧
      locBlockComp v1 = PTOP.GuardModel.compensated c laneF row -
        ∑ i : Fin 112,
          ((PTOP.GuardModel.ownMatrix c)⁻¹.mulVec (PTOP.GuardModel.balancedRaw c 0 row) i) •
            PTOP.GuardModel.compensated c laneF (PTOP.GuardModel.ownRows i) := by
  obtain ⟨v1, coeff, hv1, hv1c, hv1_own, hv1_comp, _, hv1_zero⟩ :=
    local_reduce_loop_abs platform c laneF 112 m hm 112 v 0#usize rfl hv (fun _ h _ => by simp at h)
  -- All 112 pivots are used because finrank(echelonSpan) = 112 = Fintype.card (Fin 112)
  have hcard : (Finset.univ.filter (fun p : Fin 112 => locUsed m p = true)).card = 112 := by
    rw [← echelon_finrank (locOwnRows m) (locUsed m) hm.2.1, hm.2.2.1]
    have hset : {w | ∃ i : Fin 112, i.val < 112 ∧
        w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i)} =
        Set.range (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
          PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).col := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, i.isLt, rfl⟩
    rw [hset, ← Matrix.rank_eq_finrank_span_cols]
    exact hrank
  have hall_used : ∀ p : Fin 112, locUsed m p = true := by
    have hfeq : Finset.univ.filter (fun p : Fin 112 => locUsed m p = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    intro p
    have hmem : p ∈ Finset.univ.filter (fun p : Fin 112 => locUsed m p = true) := by
      rw [hfeq]; exact Finset.mem_univ p
    exact (Finset.mem_filter.mp hmem).2
  have hv1_own_zero : locBlockOwn v1 = 0 := funext fun p => hv1_zero p (hall_used p)
  have hmul : (PTOP.GuardModel.ownMatrix c).mulVec coeff = PTOP.GuardModel.balancedRaw c 0 row := by
    funext r
    have h0 := congrFun hv1_own r
    rw [hv1_own_zero, hv_own] at h0
    simp only [Pi.zero_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    have heq := eq_of_sub_eq_zero h0.symm
    simp only [Matrix.mulVec, dotProduct, PTOP.GuardModel.ownMatrix]
    rw [heq]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hdet : IsUnit (PTOP.GuardModel.ownMatrix c).det := by
    have hli : LinearIndependent FieldInstance54.M31
        (fun j : Fin 112 => PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j)) := by
      have hcard' : Fintype.card (Fin 112) =
          Module.finrank FieldInstance54.M31 (Submodule.span FieldInstance54.M31
            (Set.range (fun j : Fin 112 => PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j)))) := by
        rw [Fintype.card_fin]
        have hcol : (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
            PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).col =
            (fun j : Fin 112 => PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j)) := rfl
        rw [← hcol]
        simpa [Matrix.rank_eq_finrank_span_cols] using hrank.symm
      exact linearIndependent_iff_card_eq_finrank_span.mpr hcard'
    exact matrix_isUnit_det_of_linearIndependent_cols (PTOP.GuardModel.ownMatrix c) hli
  have hcoeff : coeff = (PTOP.GuardModel.ownMatrix c)⁻¹.mulVec (PTOP.GuardModel.balancedRaw c 0 row) := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨v1, hv1, hv1c, ?_⟩
  rw [hv1_comp, hv_comp, hcoeff]

/-! ### `semanticCopyAction`, `semanticRankInnerModel`, `semanticRankOuterModel`, and `G4b ∧ G4c ∧ G4d` -/

theorem semantic_copy_abs (platform : I1.PlatformWord64)
    (v : LocalBlock) (hv : LocalBlockCanon v)
    (fuel : Nat) (sem : SemanticRow) (bl : Usize) (hfuel : bl.val + fuel = 10)
    (hlow : ∀ (b : Fin 10), b.val < bl.val → sem[b.val]! = v[b.val + 1]!) :
    ∃ sem1, indexedModel 10 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (semanticCopyAction v) fuel sem bl = ok sem1 ∧
      SemRowCanon sem1 ∧
      semVec sem1 = locBlockComp v := by
  induction fuel generalizing sem bl with
  | zero =>
    refine ⟨sem, rfl, ?_, ?_⟩
    · intro b i
      rw [hlow b (by omega)]
      exact hv ⟨b.val + 1, by have := b.isLt; omega⟩ i
    · funext k
      simp only [semVec, locBlockComp]
      have hb : k.val / 112 < 10 := by have := k.isLt; omega
      rw [hlow ⟨k.val / 112, hb⟩ (by omega), Nat.add_comm]
  | succ fuel ih =>
    have hbl : bl.val < 10 := by omega
    have hbl1 : (Usize.wrapping_add bl 1#usize).val = bl.val + 1 :=
      indexed_usize_progress platform 10 (by decide) bl hbl
    have h1bl : (Usize.wrapping_add 1#usize bl).val = bl.val + 1 := by
      have h1 : 1 + bl.val < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change (1 + bl.val) % 2 ^ System.Platform.numBits = bl.val + 1
      rw [Nat.mod_eq_of_lt h1]; omega
    have hact : semanticCopyAction v sem bl = ok (sem.set bl v[bl.val + 1]!) := by
      dsimp only [semanticCopyAction]
      rw [I2.idx_ok29 v (Usize.wrapping_add 1#usize bl) (by change (Usize.wrapping_add 1#usize bl).val < 11; omega),
          bind_ok, h1bl]
    have hstep : indexedModel 10 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (semanticCopyAction v) (fuel + 1) sem bl =
        indexedModel 10 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
          (semanticCopyAction v) fuel (sem.set bl v[bl.val + 1]!) (Usize.wrapping_add bl 1#usize) := by
      dsimp only [indexedModel]
      rw [if_pos hbl, hact, bind_ok]
    rw [hstep]
    apply ih (sem.set bl v[bl.val + 1]!) (Usize.wrapping_add bl 1#usize) (by omega)
    intro b hb
    by_cases hbb : b.val = bl.val
    · rw [hbb, aeneas_array_set_self sem bl _ (by simpa using hbl)]
    · rw [aeneas_array_set_ne sem bl _ b.val hbb (by simpa using b.isLt)]
      exact hlow b (by omega)

/-- Basis invariant for `prover.guard4.SemanticBasis` after `n` semantic residuals. -/
def SemBasisInv {Ch : Type} (c : PTOP.GuardModel.Public Ch) (n : Nat)
    (basis : prover.guard4.SemanticBasis) : Prop :=
  SemBasisCanon basis ∧
  EchelonRows (semRows basis) (semUsed basis) ∧
  basis.rank.val = n ∧
  echelonSpan (semRows basis) (semUsed basis) =
    Submodule.span FieldInstance54.M31
      {w | ∃ i : Fin 1080, i.val < n ∧ w = PTOP.GuardModel.semanticResidual c i}

theorem semantic_rank_inner_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace)
    (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (active : Aeneas.Std.Array U16 64#usize)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (hcov : CoverageSemanticsMatches c alpha) (hact : ActiveMasksMatch c active)
    (laneF : Fin 10) (a b : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b)
    (hae : absQ a = (PTOP.GuardModel.compensation c laneF).1)
    (hbe : absQ b = (PTOP.GuardModel.compensation c laneF).2)
    (deps : Aeneas.Std.Array SemanticVec 3#usize)
    (hdeps0 : (∀ k : Fin 271, CanonQM31 (deps[0]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[0]!)[k.val]! = PTOP.GuardModel.semantics c (16 + laneF.val) 0 k)
    (hdeps1 : (∀ k : Fin 271, CanonQM31 (deps[1]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[1]!)[k.val]! = PTOP.GuardModel.semantics c 27 0 k)
    (hdeps2 : (∀ k : Fin 271, CanonQM31 (deps[2]!)[k.val]!) ∧
      ∀ k : Fin 271, absQ (deps[2]!)[k.val]! = PTOP.GuardModel.semantics c 28 0 k)
    (local_ : LocalMatrix) (hloc : LocalChartInv c laneF 112 local_)
    (hrank : (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
      PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112)
    (fuel : Nat) (basis : prover.guard4.SemanticBasis) (next : Usize)
    (hfuel : next.val + fuel = 1080)
    (hge : semLaneStart (16 + laneF.val) ≤ next.val)
    (hle : next.val ≤ semLaneStart (16 + laneF.val + 1))
    (hinv : SemBasisInv c next.val basis) :
    let laneU : Usize := UScalar.ofNatCore (16 + laneF.val) (by have := laneF.isLt; scalar_tac)
    ∃ basis1 next1 ok1,
      semanticRankInnerModel platform raw alpha active laneU a b deps local_ fuel basis next true =
        ok (basis1, next1, ok1) ∧
      (ok1 = true ↔ ∀ i : Fin 1080, next.val ≤ i.val → i.val < semLaneStart (16 + laneF.val + 1) →
        PTOP.GuardModel.semanticResidual c i ∉
          Submodule.span FieldInstance54.M31
            {w | ∃ k : Fin 1080, k.val < i.val ∧ w = PTOP.GuardModel.semanticResidual c k}) ∧
      (ok1 = true → next1.val = semLaneStart (16 + laneF.val + 1) ∧
        SemBasisInv c (semLaneStart (16 + laneF.val + 1)) basis1) := by
  intro laneU
  induction fuel generalizing basis next with
  | zero =>
    have h1080 : next.val = 1080 := by omega
    have hbound : semLaneStart (16 + laneF.val + 1) ≤ 1080 := by
      have : ∀ x : Fin 10, semLaneStart (16 + x.val + 1) ≤ 1080 := by decide
      exact this laneF
    have heq : next.val = semLaneStart (16 + laneF.val + 1) := by omega
    refine ⟨basis, next, true, rfl,
      ⟨fun _ i hi1 hi2 => by omega, fun _ => rfl⟩,
      fun _ => ⟨heq, by rwa [← heq]⟩⟩
  | succ fuel ih =>
    have hnext_lt : next.val < 1080 := by omega
    let idx : Fin 1080 := ⟨next.val, hnext_lt⟩
    let rawEntry : U32 := prover.guard4.SEMANTIC[next.val]!
    have hshr_val : (Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr rawEntry 10#u32)) 16#usize).val =
        16 + rawEntry.val / 1024 := by
      have hshr : (U32.wrapping_shr rawEntry 10#u32).val = rawEntry.val / 1024 := by
        change (rawEntry.bv >>> (10 % 32)).toNat = rawEntry.bv.toNat / 1024
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hlt9 : rawEntry.val / 1024 < 9 := by
        have h1 : rawEntry.val = PTOP.GuardModel.Tables.semantic.getD idx.val 0 := guard4_semantic_entry_val idx
        rw [h1]; exact (guard4_semantic_lane_lt9 idx).1
      have hcast : (UScalar.cast .Usize (U32.wrapping_shr rawEntry 10#u32)).val = rawEntry.val / 1024 := by
        rw [PlatformWord.cast_u32_to_usize_val, hshr]
      have h1 : rawEntry.val / 1024 + 16 < 2 ^ System.Platform.numBits := PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
      change ((UScalar.cast .Usize (U32.wrapping_shr rawEntry 10#u32)).val + 16) %
        2 ^ System.Platform.numBits = 16 + rawEntry.val / 1024
      rw [hcast, Nat.mod_eq_of_lt h1]; omega
    by_cases hin_lane : next.val < semLaneStart (16 + laneF.val + 1)
    · have hl_eq_nat : 16 + rawEntry.val / 1024 = 16 + laneF.val :=
        (guard4_semantic_lane_eq_iff idx (16 + laneF.val) (by omega) (by have := laneF.isLt; omega)).mpr
          ⟨hge, hin_lane⟩
      have hl_eq : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr rawEntry 10#u32)) 16#usize = laneU :=
        UScalar.eq_of_val_eq (by rw [hshr_val, hl_eq_nat]; rfl)
      let rowU : Usize := UScalar.cast .Usize (rawEntry &&& 1023#u32)
      have hrow_val : rowU.val = (PTOP.GuardModel.semanticCell idx).2.val := by
        have hand : (rawEntry &&& 1023#u32).val = rawEntry.val % 1024 := by
          simp only [HAnd.hAnd, AndOp.and, UScalar.and, UScalar.val, BitVec.toNat_and]
          change (rawEntry.bv.toNat &&& (2 ^ 10 - 1)) = rawEntry.bv.toNat % 2 ^ 10
          exact Nat.and_two_pow_sub_one_eq_mod rawEntry.bv.toNat 10
        rw [show rowU.val = (rawEntry &&& 1023#u32).val from PlatformWord.cast_u32_to_usize_val _, hand]
        exact (guard4_semantic_cell_eq idx).2
      have hrow_lt : rowU.val < 1024 := by rw [hrow_val]; exact (PTOP.GuardModel.semanticCell idx).2.isLt
      have hrow_fin : (⟨rowU.val, hrow_lt⟩ : Fin 1024) = (PTOP.GuardModel.semanticCell idx).2 := Fin.ext hrow_val
      have hlane_fin : (PTOP.GuardModel.semanticCell idx).1 = laneF := by
        apply Fin.ext
        have hc : rawEntry.val / 1024 = (PTOP.GuardModel.semanticCell idx).1.val := (guard4_semantic_cell_eq idx).1
        omega
      obtain ⟨v, hv, hvc, hv_own, hv_comp⟩ := compensated_column_abs platform c raw alpha active
        hcanon hmatch hcov hact laneF rowU hrow_lt a b ha hb hae hbe deps hdeps0 hdeps1 hdeps2
      obtain ⟨v1, hv1, hv1c, hv1_comp⟩ := local_reduce_gives_residual platform c laneF local_ hloc hrank
        (PTOP.GuardModel.semanticCell idx).2 v hvc
        (by funext k; rw [locBlockOwn, hv_own k, hrow_fin])
        (by funext k; rw [locBlockComp, hv_comp k, hrow_fin])
      obtain ⟨sem1, hsem1, hsem1c, hsem1v⟩ := semantic_copy_abs platform v1 hv1c 10
        (Aeneas.Std.Array.repeat 10#usize (Aeneas.Std.Array.repeat 112#usize aspis_core.field.M31.ZERO))
        0#usize rfl (fun b hb => by simp at hb)
      have hsem1_res : semVec sem1 = PTOP.GuardModel.semanticResidual c idx := by
        rw [hsem1v, hv1_comp]
        unfold PTOP.GuardModel.semanticResidual
        simp only [hlane_fin]
      obtain ⟨ok2, basis1, _, hins, hok2_iff, hok2_post⟩ := semantic_insert_abs platform basis
        hinv.1 hinv.2.1 (by have := hinv.2.2.1; omega) sem1 hsem1c
      have hact_in : semanticRankInnerAction platform raw alpha active laneU a b deps local_ basis rawEntry =
          ok (basis1, ok2) := by
        dsimp only [semanticRankInnerAction]
        have hrow_eq : UScalar.cast .Usize (rawEntry &&& 1023#u32) = rowU := rfl
        rw [hrow_eq, hv, bind_ok, hv1, bind_ok, hsem1, bind_ok, hins, bind_ok]
        rfl
      have hstep : semanticRankInnerModel platform raw alpha active laneU a b deps local_ (fuel + 1) basis next true =
          semanticRankInnerModel platform raw alpha active laneU a b deps local_ fuel basis1
            (Usize.wrapping_add next 1#usize) ok2 := by
        simp only [semanticRankInnerModel, hnext_lt, and_self, ite_true]
        have hl_eq' : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = laneU := hl_eq
        simp only [hl_eq', ite_true]
        rw [hact_in, bind_ok]
        rfl
      rw [hstep]
      have hnext1 : (Usize.wrapping_add next 1#usize).val = next.val + 1 :=
        indexed_usize_progress platform 1080 (by decide) next hnext_lt
      cases ok2 with
      | false =>
        have hdone : semanticRankInnerModel platform raw alpha active laneU a b deps local_ fuel basis1
            (Usize.wrapping_add next 1#usize) false = ok (basis1, Usize.wrapping_add next 1#usize, false) := by
          cases fuel with
          | zero => rfl
          | succ fuel' => simp only [semanticRankInnerModel, Bool.false_eq_true, and_false, ite_false]
        rw [hdone]
        have hmem : PTOP.GuardModel.semanticResidual c idx ∈
            Submodule.span FieldInstance54.M31
              {w | ∃ k : Fin 1080, k.val < idx.val ∧ w = PTOP.GuardModel.semanticResidual c k} := by
          by_contra hnot
          have h1 : semVec sem1 ∉ echelonSpan (semRows basis) (semUsed basis) := by
            rw [hsem1_res, hinv.2.2.2]; exact hnot
          exact Bool.false_ne_true (hok2_iff.mpr h1)
        refine ⟨basis1, Usize.wrapping_add next 1#usize, false, rfl, ?_, fun h => absurd h Bool.false_ne_true⟩
        constructor
        · intro h; exact absurd h Bool.false_ne_true
        · intro hall; exact absurd hmem (hall idx le_rfl hin_lane)
      | true =>
        have hnotmem : PTOP.GuardModel.semanticResidual c idx ∉
            Submodule.span FieldInstance54.M31
              {w | ∃ k : Fin 1080, k.val < idx.val ∧ w = PTOP.GuardModel.semanticResidual c k} := by
          rw [← hinv.2.2.2, ← hsem1_res]
          exact hok2_iff.mp rfl
        obtain ⟨hbc1, hech1, hrank1, hspan1⟩ := hok2_post rfl
        have hinv1 : SemBasisInv c (Usize.wrapping_add next 1#usize).val basis1 := by
          rw [hnext1]
          refine ⟨hbc1, hech1, by have := hinv.2.2.1; omega, ?_⟩
          rw [hspan1, hinv.2.2.2, hsem1_res, ← Submodule.span_union]
          congr 1; ext w
          simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro (⟨k, hk, rfl⟩ | rfl)
            · exact ⟨k, by omega, rfl⟩
            · exact ⟨idx, by change next.val < next.val + 1; omega, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            by_cases hkn : k.val < next.val
            · exact Or.inl ⟨k, hkn, rfl⟩
            · have : k = idx := Fin.ext (by change k.val = next.val; omega)
              subst this; exact Or.inr rfl
        obtain ⟨basis2, next2, ok2', hrec, hiff, hpost⟩ :=
          ih basis1 (Usize.wrapping_add next 1#usize) (by omega) (by omega) (by omega) hinv1
        refine ⟨basis2, next2, ok2', hrec, ?_, hpost⟩
        rw [hiff, hnext1]
        constructor
        · intro hall i hi1 hi2
          rcases Nat.eq_or_lt_of_le hi1 with heq | hgt
          · have : i = idx := Fin.ext heq.symm; rw [this]; exact hnotmem
          · exact hall i hgt hi2
        · intro hall i hi1 hi2; exact hall i (by omega) hi2
    · have heq : next.val = semLaneStart (16 + laneF.val + 1) := by omega
      have hl_ne_nat : 16 + rawEntry.val / 1024 ≠ 16 + laneF.val := by
        intro h
        have hpart := (guard4_semantic_lane_eq_iff idx (16 + laneF.val) (by omega) (by have := laneF.isLt; omega)).mp h
        have hidx_val : idx.val = next.val := rfl
        omega
      have hl_ne : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr rawEntry 10#u32)) 16#usize ≠ laneU := by
        intro h
        apply hl_ne_nat
        have hv := congrArg UScalar.val h
        rw [hshr_val] at hv
        exact hv
      have hdone : semanticRankInnerModel platform raw alpha active laneU a b deps local_ (fuel + 1) basis next true =
          ok (basis, next, true) := by
        simp only [semanticRankInnerModel, hnext_lt, and_self, ite_true]
        have hl_ne' : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize ≠ laneU := hl_ne
        simp only [hl_ne', ite_false]
      refine ⟨basis, next, true, hdone,
        ⟨fun _ i hi1 hi2 => by omega, fun _ => rfl⟩,
        fun _ => ⟨heq, by rwa [← heq]⟩⟩

/-- Complete semantic-rank (`G4b ∧ G4c ∧ G4d`) correspondence theorem:
`prover.guard4.semantic_rank raw1 alpha active gamma` computes
`ok (decide (G4b (matricesFixed c) ∧ G4c (matricesFixed c) ∧ G4d (matricesFixed c)))`. -/
theorem guard4_semantic_rank_eq {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace)
    (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (active : Aeneas.Std.Array U16 64#usize)
    (gamma : aspis_core.field.wide_exact.WideExact)
    (hcanon : RawTraceCanon raw1) (hmatch : RawTraceMatches c raw1)
    (hcov : CoverageSemanticsMatches c alpha) (hact : ActiveMasksMatch c active)
    (hgamma_c : CanonWideExact gamma) (hgamma_e : absWide gamma = c.gamma) :
    prover.guard4.semantic_rank raw1 alpha active gamma =
      ok (decide (PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c))) := by
  rw [guard4_semantic_rank_spec platform]
  obtain ⟨g, hg, cg, eg⟩ := wide_pow_refines gamma 27#u64 hgamma_c
  obtain ⟨d, hd, cd, ed⟩ := wide_pow_refines gamma 28#u64 hgamma_c
  have eg' : absWide g = c.gamma ^ 27 := by rw [eg, hgamma_e]; rfl
  have ed' : absWide d = c.gamma ^ 28 := by rw [ed, hgamma_e]; rfl
  obtain ⟨q2, hq2, cq2, eq2⟩ := qm31_mul_refines g.c0 d.c1 cg.1 cd.2
  obtain ⟨q5, hq5, cq5, eq5⟩ := qm31_mul_refines g.c1 d.c0 cg.2 cd.1
  obtain ⟨det, hdet, cdet, edet⟩ := qm31_sub_refines q2 q5 cq2 cq5
  have edet' : absQ det = PTOP.GuardModel.gammaDet c := by
    rw [show absQ det = absQ q2 - absQ q5 from edet,
        show absQ q2 = absQ g.c0 * absQ d.c1 from eq2,
        show absQ q5 = absQ g.c1 * absQ d.c0 from eq5]
    have hg0 : absQ g.c0 = (c.gamma ^ 27).re := congrArg QuadraticAlgebra.re eg'
    have hg1 : absQ g.c1 = (c.gamma ^ 27).im := congrArg QuadraticAlgebra.im eg'
    have hd0 : absQ d.c0 = (c.gamma ^ 28).re := congrArg QuadraticAlgebra.re ed'
    have hd1 : absQ d.c1 = (c.gamma ^ 28).im := congrArg QuadraticAlgebra.im ed'
    rw [hg0, hg1, hd0, hd1]; rfl
  have hg4c_iff : absQ det ≠ 0 ↔ PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) := by
    rw [edet']
    simp [PTOP.EndLink.G4c, PTOP.GuardModel.matricesFixed, PTOP.GuardModel.matrices,
      PTOP.GuardModel.pair, PTOP.GuardModel.gammaDet]
  have heq_det := qm31_eq_refines det aspis_core.field.QM31.ZERO
  simp only [hg, hd, aspis_core.field.wide_exact.WideExact.impl.c0,
    aspis_core.field.wide_exact.WideExact.impl.c1, hq2, hq5, hdet, heq_det, bind_ok]
  by_cases hdet0 : absQ det = 0
  · have hdet_z : det = aspis_core.field.QM31.ZERO := (absQM31_eq_zero_iff det cdet).mp hdet0
    simp only [hdet_z, decide_true, ite_true]
    have hnc : ¬PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) := fun h => (hg4c_iff.mpr h) hdet0
    simp [hnc]
  · have hdet_nz : det ≠ aspis_core.field.QM31.ZERO := fun h => hdet0 ((absQM31_eq_zero_iff det cdet).mpr h)
    simp only [hdet_nz, decide_false, Bool.false_eq_true, ite_false]
    have hg4c : PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) := hg4c_iff.mp hdet0
    obtain ⟨iv, hiv, civ, eiv⟩ := qm31_inv_refines det cdet hdet0
    rw [hiv, bind_ok]
    -- Outer loop invariant across lanes 16..26
    let Inv : Nat → prover.guard4.SemanticBasis → Usize → Prop := fun lane basis next =>
      next.val = semLaneStart lane ∧ SemBasisInv c (semLaneStart lane) basis
    let laneProp : Nat → Prop := fun lane =>
      ∀ (h16 : 16 ≤ lane) (h26 : lane < 26),
        semLaneStart lane < semLaneStart (lane + 1) →
          (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
            PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112 ∧
          ∀ i : Fin 1080, semLaneStart lane ≤ i.val → i.val < semLaneStart (lane + 1) →
            PTOP.GuardModel.semanticResidual c i ∉
              Submodule.span FieldInstance54.M31
                {w | ∃ k : Fin 1080, k.val < i.val ∧ w = PTOP.GuardModel.semanticResidual c k}
    have hstep : ∀ (lane : Usize) (basis : prover.guard4.SemanticBasis) (next : Usize),
        lane.val < 26 → 16 ≤ lane.val → Inv lane.val basis next →
        ∃ basis1 next1 ok3,
          semanticRankOuterAction platform raw1 alpha active gamma g d iv basis next lane =
            ok (basis1, next1, ok3) ∧
          (ok3 = true ↔ laneProp lane.val) ∧
          (ok3 = true → Inv (lane.val + 1) basis1 next1) := by
      intro lane basis next hlt26 hge16 ⟨hnext_eq, hbinv⟩
      let laneF : Fin 10 := ⟨lane.val - 16, by omega⟩
      have hlane_eq : lane = UScalar.ofNatCore (16 + laneF.val) (by have := laneF.isLt; scalar_tac) :=
        UScalar.eq_of_val_eq (by change lane.val = 16 + (lane.val - 16); omega)
      by_cases hnonempty : semLaneStart lane.val < semLaneStart (lane.val + 1)
      · have hnext_lt1080 : next.val < 1080 := by
          have : ∀ x : Fin 10, semLaneStart (16 + x.val + 1) ≤ 1080 := by decide
          have h1 := this laneF
          have h2 : 16 + laneF.val + 1 = lane.val + 1 := by change 16 + (lane.val - 16) + 1 = _; omega
          rw [h2] at h1; omega
        let idx0 : Fin 1080 := ⟨next.val, hnext_lt1080⟩
        have hshr_eq : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = lane := by
          apply UScalar.eq_of_val_eq
          have hshr : (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32).val =
              (prover.guard4.SEMANTIC[next.val]!).val / 1024 := by
            change ((prover.guard4.SEMANTIC[next.val]!).bv >>> (10 % 32)).toNat =
              (prover.guard4.SEMANTIC[next.val]!).bv.toNat / 1024
            simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have hlt9 : (prover.guard4.SEMANTIC[next.val]!).val / 1024 < 9 := by
            have h1 : (prover.guard4.SEMANTIC[next.val]!).val = PTOP.GuardModel.Tables.semantic.getD idx0.val 0 :=
              guard4_semantic_entry_val idx0
            rw [h1]; exact (guard4_semantic_lane_lt9 idx0).1
          have hcast : (UScalar.cast .Usize (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32)).val =
              (prover.guard4.SEMANTIC[next.val]!).val / 1024 := by
            rw [PlatformWord.cast_u32_to_usize_val, hshr]
          have h1 : (prover.guard4.SEMANTIC[next.val]!).val / 1024 + 16 < 2 ^ System.Platform.numBits :=
            PlatformWord.lt_two_pow_numBits_of_lt_2_32 (by omega)
          change ((UScalar.cast .Usize (U32.wrapping_shr prover.guard4.SEMANTIC[next.val]! 10#u32)).val + 16) %
            2 ^ System.Platform.numBits = lane.val
          rw [hcast, Nat.mod_eq_of_lt h1]
          have hidx0_val : idx0.val = next.val := rfl
          have h2 := (guard4_semantic_lane_eq_iff idx0 lane.val hge16 hlt26).mpr ⟨by omega, by omega⟩
          change 16 + (prover.guard4.SEMANTIC[next.val]!).val / 1024 = lane.val at h2
          omega
        -- Compute z = gamma^lane and compensation (a, b)
        obtain ⟨z, hz, cz, ez⟩ := wide_pow_refines gamma (UScalar.cast .U64 lane) hgamma_c
        have hz_val : (UScalar.cast .U64 lane).val = 16 + laneF.val := by
          rw [PlatformWord.cast_usize_to_u64_val lane]
          change lane.val = 16 + (lane.val - 16)
          omega
        have ez' : absWide z = c.gamma ^ (16 + laneF.val) := by rw [ez, hgamma_e, hz_val]
        obtain ⟨aq2, haq2, caq2, eaq2⟩ := qm31_mul_refines z.c0 d.c1 cz.1 cd.2
        obtain ⟨aq5, haq5, caq5, eaq5⟩ := qm31_mul_refines z.c1 d.c0 cz.2 cd.1
        obtain ⟨aq6, haq6, caq6, eaq6⟩ := qm31_sub_refines aq2 aq5 caq2 caq5
        obtain ⟨a, ha, ca, ea⟩ := qm31_mul_refines aq6 iv caq6 civ
        obtain ⟨bq8, hbq8, cbq8, ebq8⟩ := qm31_mul_refines g.c0 z.c1 cg.1 cz.2
        obtain ⟨bq10, hbq10, cbq10, ebq10⟩ := qm31_mul_refines g.c1 z.c0 cg.2 cz.1
        obtain ⟨bq11, hbq11, cbq11, ebq11⟩ := qm31_sub_refines bq8 bq10 cbq8 cbq10
        obtain ⟨b, hb, cb, eb⟩ := qm31_mul_refines bq11 iv cbq11 civ
        have ea' : absQ a = (PTOP.GuardModel.compensation c laneF).1 := by
          rw [show absQ a = absQ aq6 * absQ iv from ea,
              show absQ aq6 = absQ aq2 - absQ aq5 from eaq6,
              show absQ aq2 = absQ z.c0 * absQ d.c1 from eaq2,
              show absQ aq5 = absQ z.c1 * absQ d.c0 from eaq5,
              show absQ iv = (absQ det)⁻¹ from eiv, edet']
          have hz0 : absQ z.c0 = (c.gamma ^ (16 + laneF.val)).re := congrArg QuadraticAlgebra.re ez'
          have hz1 : absQ z.c1 = (c.gamma ^ (16 + laneF.val)).im := congrArg QuadraticAlgebra.im ez'
          have hd0 : absQ d.c0 = (c.gamma ^ 28).re := congrArg QuadraticAlgebra.re ed'
          have hd1 : absQ d.c1 = (c.gamma ^ 28).im := congrArg QuadraticAlgebra.im ed'
          rw [hz0, hz1, hd0, hd1, ← div_eq_mul_inv]; rfl
        have eb' : absQ b = (PTOP.GuardModel.compensation c laneF).2 := by
          rw [show absQ b = absQ bq11 * absQ iv from eb,
              show absQ bq11 = absQ bq8 - absQ bq10 from ebq11,
              show absQ bq8 = absQ g.c0 * absQ z.c1 from ebq8,
              show absQ bq10 = absQ g.c1 * absQ z.c0 from ebq10,
              show absQ iv = (absQ det)⁻¹ from eiv, edet']
          have hz0 : absQ z.c0 = (c.gamma ^ (16 + laneF.val)).re := congrArg QuadraticAlgebra.re ez'
          have hz1 : absQ z.c1 = (c.gamma ^ (16 + laneF.val)).im := congrArg QuadraticAlgebra.im ez'
          have hg0 : absQ g.c0 = (c.gamma ^ 27).re := congrArg QuadraticAlgebra.re eg'
          have hg1 : absQ g.c1 = (c.gamma ^ 27).im := congrArg QuadraticAlgebra.im eg'
          rw [hz0, hz1, hg0, hg1, ← div_eq_mul_inv]; rfl
        -- Compute deps
        obtain ⟨m0, hm0, cm0, em0⟩ := hcov lane 0#usize (Or.inl ⟨hge16, hlt26⟩) (by decide)
        obtain ⟨g0, hg0, cg0, eg0⟩ := hcov 27#usize 0#usize (Or.inr (Or.inl rfl)) (by decide)
        obtain ⟨d0, hd0, cd0, ed0⟩ := hcov 28#usize 0#usize (Or.inr (Or.inr rfl)) (by decide)
        let deps : Aeneas.Std.Array SemanticVec 3#usize := Aeneas.Std.Array.make 3#usize [m0, g0, d0]
        have hdeps_eq : prover.guard4.semantic_dependencies alpha lane = ok deps := by
          rw [guard4_semantic_dependencies_spec alpha lane]
          dsimp only
          rw [hm0, bind_ok, hg0, bind_ok, hd0, bind_ok]
        -- Initial empty LocalMatrix satisfies LocalChartInv c laneF 0
        let n112 : Usize := 112#usize
        let n11 : Usize := 11#usize
        let locZ0 : RawRow := Aeneas.Std.Array.repeat n112 aspis_core.field.M31.ZERO
        let locZ1 : LocalBlock := Aeneas.Std.Array.repeat n11 locZ0
        let locZ2 : LocalMatrix := Aeneas.Std.Array.repeat n112 locZ1
        have hlocZ_get : ∀ (p : Fin 112) (bl : Fin 11) (i : Fin 112),
            ((locZ2[p.val]!)[bl.val]!)[i.val]! = aspis_core.field.M31.ZERO := by
          intro p bl i
          have h1 : locZ2[p.val]! = locZ1 := aeneas_array_repeat_get (n := n112) locZ1 p.val p.isLt
          have h2 : locZ1[bl.val]! = locZ0 := aeneas_array_repeat_get (n := n11) locZ0 bl.val bl.isLt
          have h3 : locZ0[i.val]! = aspis_core.field.M31.ZERO :=
            aeneas_array_repeat_get (n := n112) aspis_core.field.M31.ZERO i.val i.isLt
          rw [h1, h2, h3]
        have hloc0 : LocalChartInv c laneF 0 locZ2 := by
          refine ⟨fun p bl i => by rw [hlocZ_get p bl i]; exact m31_zero_canon, ?_, ?_, ?_⟩
          · intro p hp
            have h0 : locOwnRows locZ2 p p = 0 := by
              simp only [locOwnRows, locBlockOwn, hlocZ_get p ⟨0, by decide⟩ p]; exact absM31_zero
            simp [locUsed, h0] at hp
          · have h1 : echelonSpan (locOwnRows locZ2) (locUsed locZ2) = ⊥ := by
              rw [echelonSpan, Submodule.span_eq_bot]
              rintro w ⟨p, hp, _⟩
              have h0 : locOwnRows locZ2 p p = 0 := by
                simp only [locOwnRows, locBlockOwn, hlocZ_get p ⟨0, by decide⟩ p]; exact absM31_zero
              simp [locUsed, h0] at hp
            have h2 : Submodule.span FieldInstance54.M31
                {w | ∃ i : Fin 112, i.val < 0 ∧ w = PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows i)} = ⊥ := by
              rw [Submodule.span_eq_bot]; rintro w ⟨i, hi, _⟩; omega
            exact h1.trans h2.symm
          · intro p hp
            have h0 : locOwnRows locZ2 p p = 0 := by
              simp only [locOwnRows, locBlockOwn, hlocZ_get p ⟨0, by decide⟩ p]; exact absM31_zero
            simp [locUsed, h0] at hp
        have hdeps0 : (∀ k : Fin 271, CanonQM31 (deps[0]!)[k.val]!) ∧
            ∀ k : Fin 271, absQ (deps[0]!)[k.val]! = PTOP.GuardModel.semantics c (16 + laneF.val) 0 k :=
          ⟨cm0, fun k => by rw [show (16 + laneF.val) = lane.val by change 16 + (lane.val - 16) = _; omega]; exact em0 k⟩
        have hdeps1 : (∀ k : Fin 271, CanonQM31 (deps[1]!)[k.val]!) ∧
            ∀ k : Fin 271, absQ (deps[1]!)[k.val]! = PTOP.GuardModel.semantics c 27 0 k := ⟨cg0, eg0⟩
        have hdeps2 : (∀ k : Fin 271, CanonQM31 (deps[2]!)[k.val]!) ∧
            ∀ k : Fin 271, absQ (deps[2]!)[k.val]! = PTOP.GuardModel.semantics c 28 0 k := ⟨cd0, ed0⟩
        obtain ⟨ok2, local1, hchart, hok2_iff, hok2_post⟩ := local_chart_model_abs platform c raw1
          alpha active hcanon hmatch hcov hact laneF a b ca cb ea' eb' deps hdeps0 hdeps1 hdeps2
          112 locZ2 0#usize rfl hloc0
        have hrank_iff : ok2 = true ↔
            (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
              PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112 := by
          rw [hok2_iff, matrix_rank_eq_cols_iff_not_mem_prev_span]
          simp
        cases ok2 with
        | false =>
          have hinner_f : semanticRankInnerModel platform raw1 alpha active lane a b deps local1
              (1080 - next.val) basis next false = ok (basis, next, false) := by
            cases hsub : 1080 - next.val with
            | zero => rfl
            | succ f' => simp only [semanticRankInnerModel, Bool.false_eq_true, and_false, ite_false]
          refine ⟨basis, next, false, ?_, ?_, fun h => absurd h Bool.false_ne_true⟩
          · dsimp only [semanticRankOuterAction]
            have hlt_u : next < 1080#usize := hnext_lt1080
            simp only [hlt_u, ite_true, hshr_eq, hz, aspis_core.field.wide_exact.WideExact.impl.c0,
              aspis_core.field.wide_exact.WideExact.impl.c1, haq2, haq5, haq6, ha, hbq8, hbq10, hbq11, hb,
              hdeps_eq, bind_ok]
            rw [hlane_eq]
            rw [hchart, bind_ok]
            simpa [← hlane_eq] using hinner_f
          · constructor
            · intro h; exact absurd h Bool.false_ne_true
            · intro hlp
              have hr := (hlp hge16 hlt26 hnonempty).1
              exact absurd (hrank_iff.mpr hr) Bool.false_ne_true
        | true =>
          have hr112 : (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
              PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112 := hrank_iff.mp rfl
          have hloc1 : LocalChartInv c laneF 112 local1 := hok2_post rfl
          have hlane_add : 16 + laneF.val = lane.val := by change 16 + (lane.val - 16) = _; omega
          obtain ⟨basis1, next1, ok3, hinner, hok3_iff, hok3_post⟩ := semantic_rank_inner_abs
            platform c raw1 alpha active hcanon hmatch hcov hact laneF a b ca cb ea' eb' deps
            hdeps0 hdeps1 hdeps2 local1 hloc1 hr112 (1080 - next.val) basis next (by omega)
            (by rw [hlane_add, hnext_eq]) (by rw [hlane_add, hnext_eq]; omega)
            (by rwa [hnext_eq])
          refine ⟨basis1, next1, ok3, ?_, ?_, ?_⟩
          · dsimp only [semanticRankOuterAction]
            have hlt_u : next < 1080#usize := hnext_lt1080
            simp only [hlt_u, ite_true, hshr_eq, hz, aspis_core.field.wide_exact.WideExact.impl.c0,
              aspis_core.field.wide_exact.WideExact.impl.c1, haq2, haq5, haq6, ha, hbq8, hbq10, hbq11, hb,
              hdeps_eq, bind_ok]
            rw [hlane_eq]
            rw [hchart, bind_ok]
            exact hinner
          · rw [hok3_iff, hnext_eq, hlane_add]
            constructor
            · intro h _ _ _; exact ⟨hr112, h⟩
            · intro h; exact (h hge16 hlt26 hnonempty).2
          · intro hok3
            obtain ⟨hn1, hb1⟩ := hok3_post hok3
            rw [hlane_add] at hn1 hb1
            exact ⟨hn1, hb1⟩
      · -- Empty lane (only lane 25, where next = 1080)
        have hstart_eq : semLaneStart lane.val = semLaneStart (lane.val + 1) := by
          have : ∀ x : Fin 10, semLaneStart (16 + x.val) ≤ semLaneStart (16 + x.val + 1) := by decide
          have h1 := this laneF
          have h2 : 16 + laneF.val = lane.val := by change 16 + (lane.val - 16) = _; omega
          rw [h2] at h1; omega
        have h25 : lane.val = 25 := by
          have : ∀ x : Fin 9, semLaneStart (16 + x.val) < semLaneStart (16 + x.val + 1) := by decide
          by_contra hne25
          have h1 := this ⟨lane.val - 16, by omega⟩
          have h2 : 16 + (lane.val - 16) = lane.val := by omega
          rw [h2] at h1; exact hnonempty h1
        have hnext1080 : next.val = 1080 := by rw [hnext_eq, h25]; rfl
        have hnot_lt : ¬next < 1080#usize := by change ¬next.val < 1080; omega
        refine ⟨basis, next, true, ?_, ?_, ?_⟩
        · simp only [semanticRankOuterAction, hnot_lt, ite_false]
        · simp only [true_iff, laneProp]; intro _ _ hne; exact absurd hne hnonempty
        · intro _; exact ⟨by rw [← hstart_eq]; exact hnext_eq, by rw [← hstart_eq]; exact hbinv⟩
    -- Initial empty SemanticBasis satisfies Inv 16
    let n1084 : Usize := 1084#usize
    let n10 : Usize := 10#usize
    let n112 : Usize := 112#usize
    let semZ0 : RawRow := Aeneas.Std.Array.repeat n112 aspis_core.field.M31.ZERO
    let semZ1 : SemanticRow := Aeneas.Std.Array.repeat n10 semZ0
    let basis0 : prover.guard4.SemanticBasis :=
      { columns := Aeneas.Std.Array.repeat n1084 semZ1,
        used := Aeneas.Std.Array.repeat n1084 false,
        rank := 0#usize }
    have hinv16 : Inv 16 basis0 0#usize := by
      refine ⟨rfl, ?_, ?_, rfl, ?_⟩
      · intro p bl i
        dsimp only [basis0]
        rw [aeneas_array_repeat_get semZ1 p.val (by change p.val < 1084; exact p.isLt),
            aeneas_array_repeat_get semZ0 bl.val (by change bl.val < 10; exact bl.isLt),
            aeneas_array_repeat_get aspis_core.field.M31.ZERO i.val (by change i.val < 112; exact i.isLt)]
        exact m31_zero_canon
      · intro p hp
        simp only [semUsed, basis0] at hp
        rw [aeneas_array_repeat_get false p.val (by change p.val < 1084; exact p.isLt)] at hp
        exact absurd hp Bool.false_ne_true
      · have h1 : echelonSpan (semRows basis0) (semUsed basis0) = ⊥ := by
          rw [echelonSpan, Submodule.span_eq_bot]
          rintro w ⟨p, hp, _⟩
          simp only [semUsed, basis0] at hp
          rw [aeneas_array_repeat_get false p.val (by change p.val < 1084; exact p.isLt)] at hp
          exact absurd hp Bool.false_ne_true
        have h2 : Submodule.span FieldInstance54.M31
            {w | ∃ i : Fin 1080, i.val < semLaneStart 16 ∧ w = PTOP.GuardModel.semanticResidual c i} = ⊥ := by
          rw [Submodule.span_eq_bot]
          rintro w ⟨i, hi, _⟩; change i.val < 0 at hi; omega
        exact h1.trans h2.symm
    -- Run semanticRankOuterModel for 10 steps (lanes 16..25)
    have houter_ind : ∀ (fuel : Nat) (basis : prover.guard4.SemanticBasis) (next lane : Usize),
        16 ≤ lane.val → lane.val + fuel = 26 → Inv lane.val basis next →
        ∃ basis' next' ok',
          semanticRankOuterModel platform raw1 alpha active gamma g d iv fuel basis next lane true =
            ok (basis', next', ok') ∧
          (ok' = true ↔ ∀ k : Nat, lane.val ≤ k → k < 26 → laneProp k) ∧
          (ok' = true → Inv 26 basis' next') := by
      intro fuel
      induction fuel with
      | zero =>
        intro basis next lane h16 h26 hinv
        have hl26 : lane.val = 26 := by omega
        refine ⟨basis, next, true, rfl,
          ⟨fun _ k hk1 hk2 => absurd hk2 (by omega), fun _ => rfl⟩,
          fun _ => by rwa [← hl26]⟩
      | succ fuel ih =>
        intro basis next lane h16 h26 hinv
        have hl : lane.val < 26 := by omega
        obtain ⟨basis1, next1, ok3, hact_o, hok3, hinv1⟩ := hstep lane basis next hl h16 hinv
        simp only [semanticRankOuterModel, hl, and_self, ite_true]
        rw [hact_o, bind_ok]
        cases ok3 with
        | false =>
          change ∃ basis' next' ok',
            semanticRankOuterModel platform raw1 alpha active gamma g d iv fuel basis1 next1
              (Usize.wrapping_add lane 1#usize) false = ok (basis', next', ok') ∧ _
          rw [semanticRankOuterModel_false]
          refine ⟨basis1, next1, false, rfl, ?_, fun h => absurd h Bool.false_ne_true⟩
          constructor
          · intro h; exact absurd h Bool.false_ne_true
          · intro hall; exact absurd (hok3.mpr (hall lane.val le_rfl hl)) Bool.false_ne_true
        | true =>
          have hln : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
            indexed_usize_progress platform 26 (by decide) lane hl
          obtain ⟨basis', next', ok', hrec, hiff, hpost⟩ :=
            ih basis1 next1 (Usize.wrapping_add lane 1#usize) (by omega) (by omega) (by rw [hln]; exact hinv1 rfl)
          refine ⟨basis', next', ok', hrec, ?_, hpost⟩
          rw [hiff, hln]
          constructor
          · intro hall k hk1 hk2
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
            · exact hok3.mp rfl
            · exact hall k hgt hk2
          · intro hall k hk1 hk2; exact hall k (by omega) hk2
    obtain ⟨basis', next', ok1, houter, hok1, hinv26⟩ :=
      houter_ind 10 basis0 0#usize 16#usize (by decide) rfl hinv16
    rw [houter, bind_ok]
    -- Equivalence between (∀ k ∈ [16, 26), laneProp k) and (G4b ∧ G4d)
    have hbd_iff : (∀ k : Nat, (16#usize).val ≤ k → k < 26 → laneProp k) ↔
        (PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
         PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c)) := by
      rw [PTOP.SearchRank.G4b_iff_linear, PTOP.SearchRank.G4d_iff_linear]
      change (∀ k : Nat, 16 ≤ k → k < 26 → laneProp k) ↔
        (∀ l : Fin 10, (∃ i : Fin 1080, (PTOP.GuardModel.semanticCell i).1 = l) →
          (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
            PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112) ∧
        (Matrix.of fun (r : Fin 1084) (j : Fin 1080) =>
          PTOP.GuardModel.semanticResidual c j r).rank = 1080
      rw [matrix_rank_eq_cols_iff_not_mem_prev_span (PTOP.GuardModel.semanticResidual c)]
      constructor
      · intro hall
        constructor
        · intro l _
          have h0 : semLaneStart 16 < semLaneStart 17 := by decide
          exact (hall 16 le_rfl (by decide) le_rfl (by decide) h0).1
        · intro i
          have hpart := guard4_semantic_lane_lt9 i
          set l := PTOP.GuardModel.Tables.semantic.getD i.val 0 / 1024
          have h17 : 16 + l + 1 = 17 + l := by omega
          have hne : semLaneStart (16 + l) < semLaneStart (16 + l + 1) := by rw [h17]; omega
          exact (hall (16 + l) (by omega) (by omega) (by omega) (by omega) hne).2 i hpart.2.1
            (by rw [h17]; exact hpart.2.2)
      · rintro ⟨hg4b, hg4d⟩ k hk16 hk26 _ _ hne
        have hr112 : (Matrix.of fun (r : Fin 112) (j : Fin 112) =>
            PTOP.GuardModel.balancedRaw c 0 (PTOP.GuardModel.ownRows j) r).rank = 112 :=
          hg4b ⟨0, by decide⟩ ((guard4_semantic_lane_nonempty ⟨0, by decide⟩).mpr (by decide))
        exact ⟨hr112, fun i _ _ => hg4d i⟩
    cases ok1 with
    | false =>
      change (if false = true then
        if next' = 1080#usize then ok (decide (basis'.rank = 1080#usize)) else ok false
        else ok false) = _
      rw [if_neg Bool.false_ne_true]
      have hnbd : ¬(PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
          PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c)) := fun h =>
        Bool.false_ne_true (hok1.mpr (hbd_iff.mpr h))
      have hfalse : ¬(PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
          PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
          PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c)) := fun ⟨hb, _, hd⟩ => hnbd ⟨hb, hd⟩
      rw [decide_eq_false hfalse]
    | true =>
      obtain ⟨hnext26, hbinv26⟩ := hinv26 rfl
      have hnext_eq : next' = 1080#usize := UScalar.eq_of_val_eq (by simpa [semLaneStart] using hnext26)
      have hrank_eq : basis'.rank = 1080#usize :=
        UScalar.eq_of_val_eq (by simpa [semLaneStart] using hbinv26.2.2.1)
      have hbd := hbd_iff.mp (hok1.mp rfl)
      change (if true = true then
        if next' = 1080#usize then ok (decide (basis'.rank = 1080#usize)) else ok false
        else ok false) = _
      rw [if_pos rfl, if_pos hnext_eq, decide_eq_true hrank_eq,
          decide_eq_true ⟨hbd.1, hg4c, hbd.2⟩]

#print axioms guard4_semantic_rank_eq

end PTOP.R2L.C
end
