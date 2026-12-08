import R2LBridge4AggOps
import R2LBridge4Semantic
import R2LBridgeGuard4

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ### Abstract helpers for `InterpolationPrefix`, `InterpolationTails`, and `TailBasis` -/

def interpVec (v : InterpolationColumn) : Fin 22 → FieldInstance54.M31 :=
  fun i => absM31 v[i.val]!

def interpRows (m : InterpolationPrefix) : Fin 22 → Fin 22 → FieldInstance54.M31 :=
  fun p => interpVec m[p.val]!

def tailVec (v : TailVector) : Fin 21 → FieldInstance54.WideE :=
  fun k => absWide v[k.val]!

def tailRows (b : prover.guard4.TailBasis) : Fin 21 → Fin 21 → FieldInstance54.WideE :=
  fun p => tailVec b.columns[p.val]!

def tailUsed (b : prover.guard4.TailBasis) : Fin 21 → Bool :=
  fun p => b.used[p.val]!

def TailBasisCanon (b : prover.guard4.TailBasis) : Prop :=
  ∀ (p k : Fin 21), CanonWideExact (b.columns[p.val]!)[k.val]!

/-- Scheduled reduction step matching `PTOP.EndLink.scheduledChart`. -/
def schedStep (pivots : Fin 22 → Fin 22 → FieldInstance54.M31)
    (v : Fin 22 → FieldInstance54.M31) (p : Fin 22) : Fin 22 → FieldInstance54.M31 :=
  fun j => if p.val ≤ j.val then v j - v p * pivots p j else v j

/-- Coupled invariant for the first `d` pivots of `interpolationChartModel`. -/
def InterpChartInv {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (family : Fin 2) (ch : Fin 3) (d : Nat)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) : Prop :=
  (∀ p : Fin 22, p.val < d → ∀ k : Fin 22, CanonM31 (prefix_[p.val]!)[k.val]!) ∧
  (∀ p : Fin 22, p.val < d → ∀ k : Fin 21, CanonWideExact (tails[p.val]!)[k.val]!) ∧
  (∀ p : Fin 22, p.val < d →
    interpRows prefix_ p p = 1 ∧ ∀ q : Fin 22, q.val < p.val → interpRows prefix_ p q = 0) ∧
  (∀ p : Fin 22, p.val < d →
    let w := (List.finRange p.val).foldl (fun v q =>
      fun j => if q.val ≤ j.val then v j - v ⟨q.val, by omega⟩ * interpRows prefix_ ⟨q.val, by omega⟩ j else v j)
      (PTOP.GuardModel.interpolation c family p.val)
    w p ≠ 0 ∧ interpRows prefix_ p = fun j => if p.val ≤ j.val then (w p)⁻¹ * w j else w j) ∧
  (∀ p : Fin 22, p.val < d →
    ∃ coeff : Fin 22 → FieldInstance54.M31,
      interpRows prefix_ p = ∑ i : Fin 22, coeff i • PTOP.GuardModel.interpolation c family i.val ∧
      tailVec tails[p.val]! = ∑ i : Fin 22,
        (algebraMap FieldInstance54.M31 FieldInstance54.WideE (coeff i)) •
          PTOP.GuardModel.familyTailFixed c family ch i.val)

/-! ### `interpolationChartInnerModel` and `interpolationChartModel` -/

theorem list_foldl_congr {α β : Type*} (l : List β) (f g : α → β → α) (init : α)
    (h : ∀ a b, b ∈ l → f a b = g a b) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih _ (fun a b hb => h a b (List.mem_cons_of_mem x hb))

theorem foldl_finRange_succ {α : Type*} (f : α → Nat → α) (init : α) (n : Nat) :
    (List.finRange (n + 1)).foldl (fun a i => f a i.val) init =
      f ((List.finRange n).foldl (fun a i => f a i.val) init) n := by
  have hmap : ∀ m, (List.finRange m).map Fin.val = List.range m := by
    intro m; apply List.ext_getElem <;> simp
  have h1 : (List.finRange (n + 1)).foldl (fun a i => f a i.val) init =
      (List.range (n + 1)).foldl f init := by
    rw [← hmap (n + 1), List.foldl_map]
  have h2 : (List.finRange n).foldl (fun a i => f a i.val) init =
      (List.range n).foldl f init := by
    rw [← hmap n, List.foldl_map]
  rw [h1, h2, List.range_succ, List.foldl_append]
  rfl

theorem interpolation_chart_inner_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (family : Fin 2) (ch : Fin 3)
    (d : Usize) (hd : d.val ≤ 22)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (hinv : InterpChartInv c family ch d.val prefix_ tails)
    (fuel : Nat) (v : InterpolationColumn) (t : TailVector) (p : Usize)
    (hfuel : p.val + fuel = d.val)
    (hvc : ∀ k : Fin 22, CanonM31 v[k.val]!)
    (htc : ∀ k : Fin 21, CanonWideExact t[k.val]!) :
    ∃ (v1 : InterpolationColumn) (t1 : TailVector) (coeff : Fin 22 → FieldInstance54.M31),
      interpolationChartInnerModel platform prefix_ tails d fuel v t p = ok (v1, t1) ∧
      (∀ k : Fin 22, CanonM31 v1[k.val]!) ∧
      (∀ k : Fin 21, CanonWideExact t1[k.val]!) ∧
      interpVec v1 = (List.finRange fuel).foldl
        (fun w (offset : Fin fuel) =>
          let idx : Fin 22 := ⟨p.val + offset.val, by have := offset.isLt; omega⟩
          fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
        (interpVec v) ∧
      interpVec v1 = interpVec v - ∑ i : Fin 22, coeff i • PTOP.GuardModel.interpolation c family i.val ∧
      tailVec t1 = tailVec t - ∑ i : Fin 22,
        (algebraMap FieldInstance54.M31 FieldInstance54.WideE (coeff i)) •
          PTOP.GuardModel.familyTailFixed c family ch i.val := by
  induction fuel generalizing v t p with
  | zero =>
    refine ⟨v, t, fun _ => 0, rfl, hvc, htc, rfl, ?_, ?_⟩
    · simp
    · simp
  | succ fuel ih =>
    have hp : p.val < d.val := by omega
    have hp22 : p.val < 22 := by omega
    let pf : Fin 22 := ⟨p.val, hp22⟩
    obtain ⟨v', hv', hv'c, hv'e⟩ := interpolation_reduce_abs platform prefix_[p.val]! v v[p.val]!
      (hinv.1 pf hp) hvc (hvc pf) p (by omega)
    obtain ⟨t', ht', ht'c, ht'e⟩ := tail_subtract_base_abs platform tails[p.val]! t v[p.val]!
      (hinv.2.1 pf hp) htc (hvc pf)
    have hact : interpolationChartInnerAction platform prefix_ tails (v, t) p = ok (v', t') := by
      unfold interpolationChartInnerAction
      rw [I2.idx_ok29 v p hp22, bind_ok,
          I2.idx_ok29 prefix_ p hp22, bind_ok, hv', bind_ok,
          I2.idx_ok29 tails p hp22, bind_ok, ht', bind_ok]
    have hstep : interpolationChartInnerModel platform prefix_ tails d (fuel + 1) v t p =
        interpolationChartInnerModel platform prefix_ tails d fuel v' t'
          (Usize.wrapping_add p 1#usize) := by
      simp only [interpolationChartInnerModel, hp, ite_true]
      rw [hact, bind_ok]
    rw [hstep]
    have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
      indexed_usize_progress platform 22 (by decide) p hp22
    obtain ⟨v1, t1, c1, hrec, hv1c, ht1c, hv1fold, hv1v, ht1t⟩ :=
      ih v' t' (Usize.wrapping_add p 1#usize) (by omega) hv'c ht'c
    obtain ⟨cp, hcp_v, hcp_t⟩ := hinv.2.2.2.2 pf hp
    have hv'_step : interpVec v' =
        fun j => if pf.val ≤ j.val then interpVec v j - interpVec v pf * interpRows prefix_ pf j
        else interpVec v j := by
      funext j; exact hv'e j
    have hv'_sub : interpVec v' = interpVec v - interpVec v pf • interpRows prefix_ pf := by
      funext j
      rw [hv'_step]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hle : pf.val ≤ j.val
      · simp [hle]
      · simp only [hle, ite_false]
        have hz : interpRows prefix_ pf j = 0 := (hinv.2.2.1 pf hp).2 j (by show j.val < p.val; dsimp only [pf] at hle; omega)
        rw [hz, mul_zero, sub_zero]
    have ht'_sub : tailVec t' = tailVec t -
        (algebraMap FieldInstance54.M31 FieldInstance54.WideE (interpVec v pf)) • tailVec tails[p.val]! := by
      funext k; exact ht'e k
    refine ⟨v1, t1, fun i => c1 i + interpVec v pf * cp i, hrec, hv1c, ht1c, ?_, ?_, ?_⟩
    · rw [hv1fold, List.finRange_succ, List.foldl_cons, List.foldl_map]
      have h0 : (⟨p.val + (0 : Fin (fuel + 1)).val, by omega⟩ : Fin 22) = pf := Fin.ext (by simp [pf])
      have hinit : (fun j => if (⟨p.val + (0 : Fin (fuel + 1)).val, by omega⟩ : Fin 22).val ≤ j.val then
          interpVec v j - interpVec v ⟨p.val + (0 : Fin (fuel + 1)).val, by omega⟩ *
            interpRows prefix_ ⟨p.val + (0 : Fin (fuel + 1)).val, by omega⟩ j
          else interpVec v j) = interpVec v' := by
        rw [hv'_step]; funext j; rw [h0]
      rw [hinit]
      apply list_foldl_congr
      intro w offset _
      funext j
      have hidx : (⟨(Usize.wrapping_add p 1#usize).val + offset.val, by have := offset.isLt; omega⟩ : Fin 22) =
          ⟨p.val + offset.succ.val, by have := offset.isLt; omega⟩ := by
        apply Fin.ext; dsimp only; rw [hpn]; simp only [Fin.val_succ]; omega
      simp only [hidx]
      rw [hpn]; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    · rw [hv1v, hv'_sub, hcp_v]
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      ring
    · rw [ht1t, ht'_sub, hcp_t]
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_add, map_mul,
        add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      rw [sub_sub, add_comm]

theorem interpolation_chart_model_false (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Aeneas.Std.Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (fuel : Nat) (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) :
    interpolationChartModel platform table fb queries family channel scale fuel prefix_ tails d false =
      ok (false, prefix_, tails) := by
  cases fuel with
  | zero => rfl
  | succ f => simp [interpolationChartModel]

theorem interpolation_chart_model_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (table : TailTable) (fb : FbTable)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hql : ∀ q : Fin 22, (queries[q.val]!).val < 2 ^ 18)
    (hqe : ∀ q : Fin 22, (queries[q.val]!).val = c.queries q)
    (hfbc : ∀ (i : Fin 88) (d : Fin 256), CanonM31 (fb[i.val]!)[d.val]!)
    (hfbe : ∀ (q : Fin 22) (s : Fin 4) (d : Fin 256),
      absM31 (fb[4 * q.val + s.val]!)[d.val]! =
        PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb (c.node (4 * (c.queries q / 4) + s.val)).re 0))
    (htabc : ∀ (j : Fin 1024) (k : Fin 21), CanonWideExact (table[j.val]!)[k.val]!)
    (htabe : ∀ (j : Fin 1024) (k : Fin 21),
      absWide (table[j.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c j k)
    (family : Fin 2) (ch : Fin 3)
    (scale : aspis_core.field.wide_exact.WideExact)
    (hscalec : CanonWideExact scale)
    (hscalee : absWide scale = (if family = 0 then c.alpha0 else c.alpha1) ^ (ch.val + 1)) :
    let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
    let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
    let prefix0 := Aeneas.Std.Array.repeat 22#usize (Aeneas.Std.Array.repeat 22#usize aspis_core.field.M31.ZERO)
    let tails0 := Aeneas.Std.Array.repeat 22#usize
      (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)
    ∃ ok1 prefix1 tails1,
      interpolationChartModel platform table fb queries famU chU scale 22 prefix0 tails0 0#usize true =
        ok (ok1, prefix1, tails1) ∧
      (ok1 = true ↔ PTOP.EndLink.scheduledChart ((PTOP.GuardModel.matricesFixed c).interpolation family)) ∧
      (ok1 = true → InterpChartInv c family ch 22 prefix1 tails1) := by
  dsimp only
  let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
  let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
  have hcol_eq : (PTOP.GuardModel.matricesFixed c).interpolation family =
      fun d : Fin 22 => PTOP.GuardModel.interpolation c family d.val := rfl
  -- Uniqueness: any witness to scheduledChart must agree with any partial InterpChartInv prefix on p < d
  have huniq : ∀ (d : Nat) (prefix_ : InterpolationPrefix) (tails : InterpolationTails),
      InterpChartInv c family ch d prefix_ tails →
      ∀ (pivots : Fin 22 → Fin 22 → FieldInstance54.M31),
        (∀ p : Fin 22,
          let w := (List.finRange p.val).foldl (fun v q =>
            fun j => if q.val ≤ j.val then v j - v ⟨q.val, by omega⟩ * pivots ⟨q.val, by omega⟩ j else v j)
            (PTOP.GuardModel.interpolation c family p.val)
          w p ≠ 0 ∧ pivots p = fun j => if p.val ≤ j.val then (w p)⁻¹ * w j else w j) →
        ∀ p : Fin 22, p.val < d → pivots p = interpRows prefix_ p := by
    intro d prefix_ tails hinv pivots hpiv p hpd
    have hnat : ∀ n (hn : n < 22), n < d → pivots ⟨n, hn⟩ = interpRows prefix_ ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn hnd
        have hfold_eq :
            (List.finRange n).foldl (fun v q =>
              fun j => if q.val ≤ j.val then v j - v ⟨q.val, by omega⟩ * pivots ⟨q.val, by omega⟩ j else v j)
              (PTOP.GuardModel.interpolation c family n) =
            (List.finRange n).foldl (fun v q =>
              fun j => if q.val ≤ j.val then v j - v ⟨q.val, by omega⟩ * interpRows prefix_ ⟨q.val, by omega⟩ j else v j)
              (PTOP.GuardModel.interpolation c family n) := by
          apply list_foldl_congr
          intro v q _
          rw [ih q.val q.isLt (by omega) (by omega)]
        have h1 := (hpiv ⟨n, hn⟩).2
        have h2 := (hinv.2.2.2.1 ⟨n, hn⟩ hnd).2
        rw [h1, h2, hfold_eq]
    exact hnat p.val p.isLt hpd
  have hind : ∀ (fuel : Nat) (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize),
      d.val + fuel = 22 → InterpChartInv c family ch d.val prefix_ tails →
      ∃ ok1 prefix1 tails1,
        interpolationChartModel platform table fb queries famU chU scale fuel prefix_ tails d true =
          ok (ok1, prefix1, tails1) ∧
        (ok1 = true ↔ PTOP.EndLink.scheduledChart ((PTOP.GuardModel.matricesFixed c).interpolation family)) ∧
        (ok1 = true → InterpChartInv c family ch 22 prefix1 tails1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro prefix_ tails d hfuel hinv
      have hd22 : d.val = 22 := by omega
      rw [hd22] at hinv
      refine ⟨true, prefix_, tails, rfl, ?_, fun _ => hinv⟩
      simp only [true_iff, hcol_eq, PTOP.EndLink.scheduledChart]
      exact ⟨interpRows prefix_, fun p => hinv.2.2.2.1 p p.isLt⟩
    | succ fuel ih =>
      intro prefix_ tails d hfuel hinv
      have hd : d.val < 22 := by omega
      let df : Fin 22 := ⟨d.val, hd⟩
      have hd_fam : if family = 0 then d.val < 256 else d.val < 64 := by
        by_cases hf : family = 0 <;> simp [hf] <;> omega
      obtain ⟨v, hv, hvc, hve⟩ := interpolation_column_abs platform c fb queries hql hqe hfbc hfbe
        family d hd_fam
      obtain ⟨t, ht, htc, hte⟩ := family_tail_abs platform c table htabc htabe family ch d hd_fam
        scale hscalec hscalee
      obtain ⟨v1, t1, c1, hinner, hv1c, ht1c, hv1fold, hv1v, ht1t⟩ :=
        interpolation_chart_inner_abs platform c family ch d (by omega) prefix_ tails hinv
          d.val v t 0#usize (by change 0 + d.val = d.val; omega) hvc htc
      have hv_eq : interpVec v = PTOP.GuardModel.interpolation c family d.val := funext hve
      have ht_eq : tailVec t = PTOP.GuardModel.familyTailFixed c family ch d.val := funext hte
      have hv1_sched : interpVec v1 =
          (List.finRange d.val).foldl (fun w q =>
            fun j => if q.val ≤ j.val then w j - w ⟨q.val, by omega⟩ * interpRows prefix_ ⟨q.val, by omega⟩ j else w j)
            (PTOP.GuardModel.interpolation c family d.val) := by
        rw [hv1fold, hv_eq]
        apply list_foldl_congr
        intro w q _
        funext j
        simp only [show (0#usize).val + q.val = q.val from Nat.zero_add q.val]
      have hne := m31_ne_zero_refines v1[d.val]! (hv1c df)
      by_cases hv1d : absM31 v1[d.val]! = 0
      · have hact : interpolationChartAction platform table fb queries famU chU scale prefix_ tails d =
            ok (prefix_, tails, false) := by
          unfold interpolationChartAction; dsimp only [famU, chU]
          rw [hv, bind_ok, ht, bind_ok, hinner, bind_ok]
          change (do
            let ok2 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              v1[d.val]! aspis_core.field.M31.ZERO
            if ok2 = true then do
              let iv ← v1[d.val]!.inv
              let v2 ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
                (interpolationScaleAction iv) (22 - d.val) v1 d
              let t2 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
                (tailScaleBaseAction iv) 21 t1 0#usize
              ok (prefix_.set d v2, tails.set d t2, true)
            else ok (prefix_, tails, false)) = ok (prefix_, tails, false)
          rw [hne, bind_ok]
          simp only [hv1d, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        have hstep : interpolationChartModel platform table fb queries famU chU scale (fuel + 1)
            prefix_ tails d true = ok (false, prefix_, tails) := by
          unfold interpolationChartModel
          rw [if_pos ⟨hd, rfl⟩, hact, bind_ok]
          exact interpolation_chart_model_false platform table fb queries famU chU scale fuel
            prefix_ tails (Usize.wrapping_add d 1#usize)
        refine ⟨false, prefix_, tails, hstep, ?_, fun h => absurd h Bool.false_ne_true⟩
        simp only [Bool.false_eq_true, false_iff, hcol_eq, PTOP.EndLink.scheduledChart]
        rintro ⟨pivots, hpiv⟩
        have hfold_eq :
            (List.finRange d.val).foldl (fun w q =>
              fun j => if q.val ≤ j.val then w j - w ⟨q.val, by omega⟩ * pivots ⟨q.val, by omega⟩ j else w j)
              (PTOP.GuardModel.interpolation c family d.val) = interpVec v1 := by
          rw [hv1_sched]
          apply list_foldl_congr
          intro w q _
          rw [huniq d.val prefix_ tails hinv pivots hpiv ⟨q.val, by omega⟩ q.isLt]
        have hnz := (hpiv df).1
        rw [hfold_eq] at hnz
        exact hnz hv1d
      · obtain ⟨iv, hiv, civ, eiv⟩ := m31_inv_refines v1[d.val]! (hv1c df) hv1d
        obtain ⟨v2, hv2, hv2c, hv2e⟩ := interpolation_scale_abs platform v1 iv hv1c civ d (by omega)
        obtain ⟨t2, ht2, ht2c, ht2e⟩ := tail_scale_base_abs platform t1 iv ht1c civ
        have hact : interpolationChartAction platform table fb queries famU chU scale prefix_ tails d =
            ok (prefix_.set d v2, tails.set d t2, true) := by
          unfold interpolationChartAction; dsimp only [famU, chU]
          rw [hv, bind_ok, ht, bind_ok, hinner, bind_ok]
          change (do
            let ok2 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              v1[d.val]! aspis_core.field.M31.ZERO
            if ok2 = true then do
              let iv ← v1[d.val]!.inv
              let v2 ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
                (interpolationScaleAction iv) (22 - d.val) v1 d
              let t2 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
                (tailScaleBaseAction iv) 21 t1 0#usize
              ok (prefix_.set d v2, tails.set d t2, true)
            else ok (prefix_, tails, false)) = ok (prefix_.set d v2, tails.set d t2, true)
          rw [hne, bind_ok, if_pos (decide_eq_true hv1d), hiv, bind_ok, hv2, bind_ok, ht2, bind_ok]
        have hstep : interpolationChartModel platform table fb queries famU chU scale (fuel + 1)
            prefix_ tails d true =
            interpolationChartModel platform table fb queries famU chU scale fuel
              (prefix_.set d v2) (tails.set d t2) (Usize.wrapping_add d 1#usize) true := by
          conv_lhs => unfold interpolationChartModel
          rw [if_pos ⟨hd, rfl⟩, hact, bind_ok]; rfl
        rw [hstep]
        have hdn : (Usize.wrapping_add d 1#usize).val = d.val + 1 :=
          indexed_usize_progress platform 22 (by decide) d hd
        -- Show v1[q] = 0 for all q < d
        have hv1_zero_below : ∀ q : Fin 22, q.val < d.val → interpVec v1 q = 0 := by
          have hfold_z : ∀ m (hm : m ≤ d.val),
              ∀ q : Fin 22, q.val < m →
                ((List.finRange m).foldl (fun w (offset : Fin m) =>
                  let idx : Fin 22 := ⟨offset.val, by have := offset.isLt; omega⟩
                  fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
                  (interpVec v)) q = 0 := by
            intro m
            induction m with
            | zero => intro _ q hq; omega
            | succ m ihm =>
              intro hm q hq
              have hstep_f : (List.finRange (m + 1)).foldl (fun w (offset : Fin (m + 1)) =>
                  let idx : Fin 22 := ⟨offset.val, by have := offset.isLt; omega⟩
                  fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
                  (interpVec v) =
                (let w := (List.finRange m).foldl (fun w (offset : Fin m) =>
                  let idx : Fin 22 := ⟨offset.val, by have := offset.isLt; omega⟩
                  fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
                  (interpVec v)
                 let idx : Fin 22 := ⟨m, by omega⟩
                 fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j) := by
                have hcast := foldl_finRange_succ
                  (fun w (n : Nat) =>
                    if h : n < 22 then
                      let idx : Fin 22 := ⟨n, h⟩
                      fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j
                    else w) (interpVec v) m
                have hlhs : (List.finRange (m + 1)).foldl (fun w (offset : Fin (m + 1)) =>
                    let idx : Fin 22 := ⟨offset.val, by have := offset.isLt; omega⟩
                    fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
                    (interpVec v) =
                  (List.finRange (m + 1)).foldl (fun w (offset : Fin (m + 1)) =>
                    if h : offset.val < 22 then
                      let idx : Fin 22 := ⟨offset.val, h⟩
                      fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j
                    else w) (interpVec v) := by
                  apply list_foldl_congr; intro w offset _
                  have hlt : offset.val < 22 := by have := offset.isLt; omega
                  simp only [hlt, _root_.dite_true]
                have hrhs : (List.finRange m).foldl (fun w (offset : Fin m) =>
                    let idx : Fin 22 := ⟨offset.val, by have := offset.isLt; omega⟩
                    fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j)
                    (interpVec v) =
                  (List.finRange m).foldl (fun w (offset : Fin m) =>
                    if h : offset.val < 22 then
                      let idx : Fin 22 := ⟨offset.val, h⟩
                      fun j => if idx.val ≤ j.val then w j - w idx * interpRows prefix_ idx j else w j
                    else w) (interpVec v) := by
                  apply list_foldl_congr; intro w offset _
                  have hlt : offset.val < 22 := by have := offset.isLt; omega
                  simp only [hlt, _root_.dite_true]
                rw [hlhs, hcast, ← hrhs]
                have hm22 : m < 22 := by omega
                simp only [hm22, _root_.dite_true]
              rw [hstep_f]
              dsimp only
              by_cases hqm : q.val = m
              · have hle : m ≤ q.val := by omega
                rw [if_pos hle]
                have hqf : q = ⟨m, by omega⟩ := Fin.ext hqm
                rw [hqf, (hinv.2.2.1 ⟨m, by omega⟩ (by omega)).1, mul_one, sub_self]
              · have hlt : q.val < m := by omega
                have hnle : ¬m ≤ q.val := by omega
                rw [if_neg hnle]
                exact ihm (by omega) q hlt
          intro q hq
          rw [hv1fold]
          have h := hfold_z d.val le_rfl q hq
          simpa using h
        have hinv' : InterpChartInv c family ch (Usize.wrapping_add d 1#usize).val
            (prefix_.set d v2) (tails.set d t2) := by
          rw [hdn]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro p hp k
            by_cases hpd : p.val = d.val
            · rw [hpd, aeneas_array_set_self prefix_ d v2 hd]; exact hv2c k
            · rw [aeneas_array_set_ne prefix_ d v2 p.val hpd p.isLt]; exact hinv.1 p (by omega) k
          · intro p hp k
            by_cases hpd : p.val = d.val
            · rw [hpd, aeneas_array_set_self tails d t2 hd]; exact ht2c k
            · rw [aeneas_array_set_ne tails d t2 p.val hpd p.isLt]; exact hinv.2.1 p (by omega) k
          · intro p hp
            by_cases hpd : p.val = d.val
            · have hpf : p = df := Fin.ext hpd
              subst hpf
              constructor
              · simp only [interpRows, interpVec, df]
                rw [aeneas_array_set_self prefix_ d v2 hd, hv2e df, if_pos le_rfl, eiv, mul_inv_cancel₀ hv1d]
              · intro q hq
                simp only [interpRows, interpVec, df]
                rw [aeneas_array_set_self prefix_ d v2 hd, hv2e q, if_neg (by show ¬d.val ≤ q.val; dsimp only [df] at hq; omega)]
                exact hv1_zero_below q (by show q.val < d.val; dsimp only [df] at hq; omega)
            · have hr : interpRows (prefix_.set d v2) p = interpRows prefix_ p := by
                funext k; simp only [interpRows, interpVec]
                rw [aeneas_array_set_ne prefix_ d v2 p.val hpd p.isLt]
              rw [hr]; exact hinv.2.2.1 p (by omega)
          · intro p hp
            have hfold_set :
                (List.finRange p.val).foldl (fun w q =>
                  fun j => if q.val ≤ j.val then
                    w j - w ⟨q.val, by omega⟩ * interpRows (prefix_.set d v2) ⟨q.val, by omega⟩ j else w j)
                  (PTOP.GuardModel.interpolation c family p.val) =
                (List.finRange p.val).foldl (fun w q =>
                  fun j => if q.val ≤ j.val then
                    w j - w ⟨q.val, by omega⟩ * interpRows prefix_ ⟨q.val, by omega⟩ j else w j)
                  (PTOP.GuardModel.interpolation c family p.val) := by
              apply list_foldl_congr
              intro w q _
              have hne : q.val ≠ d.val := by have := q.isLt; omega
              funext j
              simp only [interpRows, interpVec, aeneas_array_set_ne prefix_ d v2 q.val hne (by show q.val < 22; have hq := q.isLt; have hp' := p.isLt; omega)]
            by_cases hpd : p.val = d.val
            · have hpf : p = df := Fin.ext hpd
              subst hpf
              dsimp only
              rw [hfold_set, ← hv1_sched]
              refine ⟨hv1d, ?_⟩
              funext j
              simp only [interpRows, interpVec, df]
              rw [aeneas_array_set_self prefix_ d v2 hd, hv2e j, eiv]
              by_cases hle : d.val ≤ j.val
              · simp [hle, mul_comm]
              · simp [hle]
            · dsimp only
              rw [hfold_set]
              have hr : interpRows (prefix_.set d v2) p = interpRows prefix_ p := by
                funext k; simp only [interpRows, interpVec]
                rw [aeneas_array_set_ne prefix_ d v2 p.val hpd p.isLt]
              rw [hr]; exact hinv.2.2.2.1 p (by omega)
          · intro p hp
            by_cases hpd : p.val = d.val
            · have hpf : p = df := Fin.ext hpd
              subst hpf
              let s : FieldInstance54.M31 := (absM31 v1[d.val]!)⁻¹
              let coeff : Fin 22 → FieldInstance54.M31 := fun i => s * ((if i = df then 1 else 0) - c1 i)
              refine ⟨coeff, ?_, ?_⟩
              · funext j
                simp only [interpRows, interpVec, df]
                rw [aeneas_array_set_self prefix_ d v2 hd, hv2e j, eiv]
                have hv2j : (if d.val ≤ j.val then absM31 v1[j.val]! * s else absM31 v1[j.val]!) =
                    s * interpVec v1 j := by
                  by_cases hle : d.val ≤ j.val
                  · rw [if_pos hle, mul_comm]; rfl
                  · rw [if_neg hle]; change interpVec v1 j = s * interpVec v1 j
                    rw [hv1_zero_below j (by omega), mul_zero]
                rw [hv2j, hv1v, hv_eq]
                simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, mul_assoc]
                rw [← Finset.mul_sum]
                apply congrArg (s * ·)
                rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib]
                apply congrArg (· - _)
                rw [Finset.sum_eq_single df (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ df) h)]
                simp [df]
              · funext k
                simp only [tailVec, df]
                rw [aeneas_array_set_self tails d t2 hd, ht2e k, eiv]
                have ht1k := congrFun ht1t k
                rw [ht_eq] at ht1k
                simp only [tailVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht1k
                rw [ht1k]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, map_mul, map_sub, mul_assoc]
                rw [← Finset.mul_sum]
                apply congrArg (algebraMap FieldInstance54.M31 FieldInstance54.WideE s * ·)
                rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib]
                apply congrArg (· - _)
                rw [Finset.sum_eq_single df (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ df) h)]
                simp [df]
            · obtain ⟨coeff, hcv, hct⟩ := hinv.2.2.2.2 p (by omega)
              refine ⟨coeff, ?_, ?_⟩
              · have hr : interpRows (prefix_.set d v2) p = interpRows prefix_ p := by
                  funext k; simp only [interpRows, interpVec]
                  rw [aeneas_array_set_ne prefix_ d v2 p.val hpd p.isLt]
                rw [hr]; exact hcv
              · rw [aeneas_array_set_ne tails d t2 p.val hpd p.isLt]; exact hct
        exact ih (prefix_.set d v2) (tails.set d t2) (Usize.wrapping_add d 1#usize) (by omega) hinv'
  have hinv0 : InterpChartInv c family ch 0
      (Aeneas.Std.Array.repeat 22#usize (Aeneas.Std.Array.repeat 22#usize aspis_core.field.M31.ZERO))
      (Aeneas.Std.Array.repeat 22#usize
        (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)) :=
    ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  exact hind 22 _ _ 0#usize rfl hinv0

/-! ### `familyRankInnerModel` produces `PTOP.GuardModel.reducedTailFixed` -/

theorem family_rank_inner_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (family : Fin 2) (ch : Fin 3)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (hinv : InterpChartInv c family ch 22 prefix_ tails)
    (d : Nat) (v : InterpolationColumn) (t : TailVector)
    (hvc : ∀ k : Fin 22, CanonM31 v[k.val]!)
    (htc : ∀ k : Fin 21, CanonWideExact t[k.val]!)
    (hve : interpVec v = PTOP.GuardModel.interpolation c family d)
    (hte : tailVec t = PTOP.GuardModel.familyTailFixed c family ch d) :
    ∃ t1 : TailVector,
      familyRankInnerModel platform prefix_ tails 22 v t 0#usize = ok t1 ∧
      (∀ k : Fin 21, CanonWideExact t1[k.val]!) ∧
      tailVec t1 = PTOP.GuardModel.reducedTailFixed c family ch d := by
  have hind : ∀ (fuel : Nat) (w : InterpolationColumn) (tw : TailVector) (p : Usize),
      p.val + fuel = 22 →
      (∀ k : Fin 22, CanonM31 w[k.val]!) →
      (∀ k : Fin 21, CanonWideExact tw[k.val]!) →
      (∀ q : Fin 22, q.val < p.val → interpVec w q = 0) →
      ∃ (t1 : TailVector) (coeff : Fin 22 → FieldInstance54.M31),
        familyRankInnerModel platform prefix_ tails fuel w tw p = ok t1 ∧
        (∀ k : Fin 21, CanonWideExact t1[k.val]!) ∧
        interpVec w = ∑ i : Fin 22, coeff i • PTOP.GuardModel.interpolation c family i.val ∧
        tailVec t1 = tailVec tw - ∑ i : Fin 22,
          (algebraMap FieldInstance54.M31 FieldInstance54.WideE (coeff i)) •
            PTOP.GuardModel.familyTailFixed c family ch i.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro w tw p hfuel _ htwc hzero
      have hp : p.val = 22 := by omega
      refine ⟨tw, fun _ => 0, rfl, htwc, ?_, ?_⟩
      · funext q; simp [hzero q (by omega)]
      · simp
    | succ fuel ih =>
      intro w tw p hfuel hwc htwc hzero
      have hp : p.val < 22 := by omega
      let pf : Fin 22 := ⟨p.val, hp⟩
      obtain ⟨w', hw', hw'c, hw'e⟩ := interpolation_reduce_abs platform prefix_[p.val]! w w[p.val]!
        (hinv.1 pf hp) hwc (hwc pf) p (by omega)
      obtain ⟨tw', htw', htw'c, htw'e⟩ := tail_subtract_base_abs platform tails[p.val]! tw w[p.val]!
        (hinv.2.1 pf hp) htwc (hwc pf)
      have hact : familyRankInnerAction platform prefix_ tails (w, tw) p = ok (w', tw') := by
        unfold familyRankInnerAction; dsimp only; rw [hw', bind_ok, htw', bind_ok]
      have hstep : familyRankInnerModel platform prefix_ tails (fuel + 1) w tw p =
          familyRankInnerModel platform prefix_ tails fuel w' tw' (Usize.wrapping_add p 1#usize) := by
        simp only [familyRankInnerModel, hp, ite_true]
        rw [hact, bind_ok]
      rw [hstep]
      have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
        indexed_usize_progress platform 22 (by decide) p hp
      have hw'_sub : interpVec w' = interpVec w - interpVec w pf • interpRows prefix_ pf := by
        funext j
        rw [show interpVec w' j = _ from hw'e j]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hle : p.val ≤ j.val
        · simp only [hle, ite_true]; rfl
        · simp only [hle, ite_false]
          have hz := (hinv.2.2.1 pf hp).2 j (by show j.val < p.val; omega)
          rw [hz, mul_zero, sub_zero]; rfl
      have htw'_sub : tailVec tw' = tailVec tw -
          (algebraMap FieldInstance54.M31 FieldInstance54.WideE (interpVec w pf)) • tailVec tails[p.val]! := by
        funext k; exact htw'e k
      have hzero' : ∀ q : Fin 22, q.val < (Usize.wrapping_add p 1#usize).val → interpVec w' q = 0 := by
        intro q hq
        rw [hw'_sub]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hqp : q.val = p.val
        · have hqf : q = pf := Fin.ext hqp
          rw [hqf, (hinv.2.2.1 pf hp).1, mul_one, sub_self]
        · rw [hzero q (by omega), (hinv.2.2.1 pf hp).2 q (by show q.val < p.val; omega), mul_zero, sub_zero]
      obtain ⟨t1, c1, hrec, ht1c, hw'sum, ht1t⟩ :=
        ih w' tw' (Usize.wrapping_add p 1#usize) (by omega) hw'c htw'c hzero'
      obtain ⟨cp, hcp_v, hcp_t⟩ := hinv.2.2.2.2 pf hp
      refine ⟨t1, fun i => c1 i + interpVec w pf * cp i, hrec, ht1c, ?_, ?_⟩
      · have hsum : interpVec w = interpVec w' + interpVec w pf • interpRows prefix_ pf := by
          rw [hw'_sub]; funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
        conv_lhs => rw [hsum, hw'sum, hcp_v]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      · rw [ht1t, htw'_sub, hcp_t]
        funext k
        simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_add, map_mul,
          add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        rw [sub_sub, add_comm]
  obtain ⟨t1, coeff, ht1, ht1c, hv_sum, ht1_eq⟩ := hind 22 v t 0#usize rfl hvc htc (fun _ h => by simp at h)
  -- Show interpolationMatrix c family is nonsingular (columns span all of Fin 22 → M31)
  have hli : LinearIndependent FieldInstance54.M31 (PTOP.GuardModel.interpolationMatrix c family).col := by
    have hech : EchelonRows (interpRows prefix_) (fun _ => true) :=
      fun p _ => ⟨(hinv.2.2.1 p p.isLt).1, fun q hq => (hinv.2.2.1 p p.isLt).2 q hq⟩
    have hfin : Module.finrank FieldInstance54.M31 (echelonSpan (interpRows prefix_) (fun _ => true)) = 22 := by
      rw [echelon_finrank _ _ hech]; simp
    have hle_span : echelonSpan (interpRows prefix_) (fun _ => true) ≤
        Submodule.span FieldInstance54.M31 (Set.range (PTOP.GuardModel.interpolationMatrix c family).col) := by
      rw [echelonSpan, Submodule.span_le]
      rintro w ⟨p, _, rfl⟩
      obtain ⟨cp, hcp_v, _⟩ := hinv.2.2.2.2 p p.isLt
      rw [hcp_v]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (cp i) (Submodule.subset_span ⟨i, rfl⟩))
    have htop_le : 22 ≤ Module.finrank FieldInstance54.M31
        (Submodule.span FieldInstance54.M31 (Set.range (PTOP.GuardModel.interpolationMatrix c family).col)) :=
      hfin.symm.le.trans (Submodule.finrank_mono hle_span)
    have hle_top : Module.finrank FieldInstance54.M31
        (Submodule.span FieldInstance54.M31 (Set.range (PTOP.GuardModel.interpolationMatrix c family).col)) ≤ 22 := by
      have h1 := Submodule.finrank_le (Submodule.span FieldInstance54.M31
        (Set.range (PTOP.GuardModel.interpolationMatrix c family).col))
      rwa [Module.finrank_fin_fun] at h1
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Fintype.card_fin]
      change 22 = Module.finrank FieldInstance54.M31
        (Submodule.span FieldInstance54.M31 (Set.range (PTOP.GuardModel.interpolationMatrix c family).col))
      omega)
  have hdet : IsUnit (PTOP.GuardModel.interpolationMatrix c family).det :=
    matrix_isUnit_det_of_linearIndependent_cols (PTOP.GuardModel.interpolationMatrix c family) hli
  have hmul : (PTOP.GuardModel.interpolationMatrix c family).mulVec coeff =
      PTOP.GuardModel.interpolation c family d := by
    funext q
    have hq := congrFun (hve.symm.trans hv_sum) q
    simp only [Matrix.mulVec, dotProduct, PTOP.GuardModel.interpolationMatrix]
    rw [hq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcoeff : coeff = (PTOP.GuardModel.interpolationMatrix c family)⁻¹.mulVec
      (PTOP.GuardModel.interpolation c family d) := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨t1, ht1, ht1c, ?_⟩
  rw [ht1_eq, hte, hcoeff]
  rfl

/-! ### `tailInsertModel` echelon-span invariant over `FieldInstance54.WideE` -/

private theorem echelon_insert_step_of_mul_one {K : Type*} [Field K] {n : ℕ}
    (rows : Fin n → Fin n → K) (used : Fin n → Bool)
    (hech : EchelonRows rows used)
    (v_orig v_red : Fin n → K)
    (hdiff : v_red - v_orig ∈ echelonSpan rows used)
    (p : Fin n) (hunused : used p = false)
    (hpre : ∀ k : Fin n, k.val < p.val → v_red k = 0)
    (hne : v_red p ≠ 0)
    (inv_val : K) (hinv : inv_val * v_red p = 1) :
    let newRow : Fin n → K := fun k => if p.val ≤ k.val then v_red k * inv_val else v_red k
    let rows' := Function.update rows p newRow
    let used' := Function.update used p true
    EchelonRows rows' used' ∧
    echelonSpan rows' used' = echelonSpan rows used ⊔ Submodule.span K {v_orig} := by
  have heq : (fun k : Fin n => if p.val ≤ k.val then v_red k * inv_val else v_red k) =
      (fun k : Fin n => if p.val ≤ k.val then (v_red p)⁻¹ * v_red k else v_red k) := by
    funext k
    split
    · rw [eq_inv_of_mul_eq_one_left hinv, mul_comm]
    · rfl
  dsimp only
  rw [heq]
  exact echelon_insert_step rows used hech v_orig v_red hdiff p hunused hpre hne

theorem tail_insert_abs (platform : I1.PlatformWord64)
    (hbranch : OptionTryBranchSome)
    (basis : prover.guard4.TailBasis)
    (hbc : TailBasisCanon basis)
    (hbech : EchelonRows (tailRows basis) (tailUsed basis))
    (hbrank : basis.rank.val = (Finset.univ.filter (fun p : Fin 21 => tailUsed basis p = true)).card)
    (v : TailVector) (hvc : ∀ k : Fin 21, CanonWideExact v[k.val]!) :
    ∃ basis1 vOut,
      tailInsertModel 21 basis v 0#usize false true = ok (true, basis1, vOut) ∧
      TailBasisCanon basis1 ∧
      EchelonRows (tailRows basis1) (tailUsed basis1) ∧
      echelonSpan (tailRows basis1) (tailUsed basis1) =
        echelonSpan (tailRows basis) (tailUsed basis) ⊔ Submodule.span FieldInstance54.WideE {tailVec v} ∧
      basis1.rank.val = (Finset.univ.filter (fun p : Fin 21 => tailUsed basis1 p = true)).card := by
  have hind : ∀ (fuel : Nat) (w : TailVector) (p : Usize),
      p.val + fuel = 21 →
      (∀ k : Fin 21, CanonWideExact w[k.val]!) →
      tailVec w - tailVec v ∈ echelonSpan (tailRows basis) (tailUsed basis) →
      (∀ q : Fin 21, q.val < p.val → tailVec w q = 0) →
      ∃ basis1 vOut,
        tailInsertModel fuel basis w p false true = ok (true, basis1, vOut) ∧
        TailBasisCanon basis1 ∧
        EchelonRows (tailRows basis1) (tailUsed basis1) ∧
        echelonSpan (tailRows basis1) (tailUsed basis1) =
          echelonSpan (tailRows basis) (tailUsed basis) ⊔ Submodule.span FieldInstance54.WideE {tailVec v} ∧
        basis1.rank.val = (Finset.univ.filter (fun p : Fin 21 => tailUsed basis1 p = true)).card := by
    intro fuel
    induction fuel with
    | zero =>
      intro w p hfuel _ hdiff hpre
      have hp : p.val = 21 := by omega
      have hw0 : tailVec w = 0 := funext fun q => hpre q (by omega)
      have hv_mem : tailVec v ∈ echelonSpan (tailRows basis) (tailUsed basis) := by
        rw [hw0, zero_sub] at hdiff
        exact (Submodule.neg_mem_iff _).mp hdiff
      refine ⟨basis, w, rfl, hbc, hbech, ?_, hbrank⟩
      symm; exact sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv_mem)
    | succ fuel ih =>
      intro w p hfuel hwc hdiff hpre
      have hp : p.val < 21 := by omega
      let pf : Fin 21 := ⟨p.val, hp⟩
      have hne := wide_ne_zero_refines w[p.val]! (hwc pf)
      have hpn : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
        indexed_usize_progress platform 21 (by decide) p hp
      by_cases hwp : absWide w[p.val]! = 0
      · have hact : tailInsertAction basis w p = ok (basis, w, false, true) := by
          unfold tailInsertAction; dsimp only; rw [hne, bind_ok]
          simp only [hwp, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        have hstep : tailInsertModel (fuel + 1) basis w p false true =
            tailInsertModel fuel basis w (Usize.wrapping_add p 1#usize) false true := by
          conv_lhs => unfold tailInsertModel
          rw [if_pos ⟨hp, rfl, rfl⟩, hact, bind_ok]; rfl
        rw [hstep]
        apply ih w (Usize.wrapping_add p 1#usize) (by omega) hwc hdiff
        intro q hq
        by_cases hqp : q.val = p.val
        · have : q = pf := Fin.ext hqp; rw [this]; exact hwp
        · exact hpre q (by omega)
      · by_cases hused : basis.used[p.val]! = true
        · obtain ⟨w1, hw1, hw1c, hw1e⟩ := tail_subtract_abs platform basis.columns[p.val]! w w[p.val]!
            (hbc pf) hwc (hwc pf) p (by omega)
          have hact : tailInsertAction basis w p = ok (basis, w1, false, true) := by
            unfold tailInsertAction; dsimp only
            rw [hne, bind_ok, if_pos (decide_eq_true hwp), if_pos hused, hw1, bind_ok]
          have hstep : tailInsertModel (fuel + 1) basis w p false true =
              tailInsertModel fuel basis w1 (Usize.wrapping_add p 1#usize) false true := by
            conv_lhs => unfold tailInsertModel
            rw [if_pos ⟨hp, rfl, rfl⟩, hact, bind_ok]; rfl
          rw [hstep]
          have hw1_sub : tailVec w1 = tailVec w - tailVec w pf • tailRows basis pf := by
            funext k
            rw [show tailVec w1 k = _ from hw1e k]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hle : p.val ≤ k.val
            · rw [if_pos hle]; rfl
            · rw [if_neg hle]
              have hz := (hbech pf hused).2 k (by show k.val < p.val; omega)
              rw [hz, mul_zero, sub_zero]; rfl
          have hdiff1 : tailVec w1 - tailVec v ∈ echelonSpan (tailRows basis) (tailUsed basis) := by
            have hrow_mem : tailRows basis pf ∈ echelonSpan (tailRows basis) (tailUsed basis) :=
              Submodule.subset_span ⟨pf, hused, rfl⟩
            have hsub := Submodule.sub_mem _ hdiff (Submodule.smul_mem _ (tailVec w pf) hrow_mem)
            convert hsub using 1
            rw [hw1_sub]; funext k; simp only [Pi.sub_apply]; exact sub_right_comm _ _ _
          have hpre1 : ∀ q : Fin 21, q.val < (Usize.wrapping_add p 1#usize).val → tailVec w1 q = 0 := by
            intro q hq
            rw [hw1_sub]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hqp : q.val = p.val
            · have : q = pf := Fin.ext hqp
              rw [this, (hbech pf hused).1, mul_one, sub_self]
            · rw [hpre q (by omega), (hbech pf hused).2 q (by show q.val < p.val; omega), mul_zero, sub_zero]
          exact ih w1 (Usize.wrapping_add p 1#usize) (by omega) hw1c hdiff1 hpre1
        · have hused_f : basis.used[p.val]! = false := Bool.eq_false_iff.mpr hused
          obtain ⟨iv, hiv, civ, eiv⟩ := wide_try_inv_refines hbranch w[p.val]! (hwc pf) hwp
          obtain ⟨w1, hw1, hw1c, hw1e⟩ := tail_scale_abs platform w iv hwc civ p (by omega)
          let basis1 : prover.guard4.TailBasis :=
            { columns := basis.columns.set p w1,
              used := basis.used.set p true,
              rank := Usize.wrapping_add basis.rank 1#usize }
          have hact : tailInsertAction basis w p = ok (basis1, w1, true, true) := by
            unfold tailInsertAction; dsimp only
            rw [hne, bind_ok, if_pos (decide_eq_true hwp), if_neg hused, hiv, bind_ok]
            dsimp only
            rw [hw1, bind_ok]
          have hstep : tailInsertModel (fuel + 1) basis w p false true = ok (true, basis1, w1) := by
            unfold tailInsertModel
            rw [if_pos ⟨hp, rfl, rfl⟩, hact, bind_ok]
            cases fuel with
            | zero => rfl
            | succ f => simp [tailInsertModel]
          have hrows1 : tailRows basis1 =
              Function.update (tailRows basis) pf
                (fun k => if pf.val ≤ k.val then tailVec w k * absWide iv else tailVec w k) := by
            funext q k
            by_cases hqp : q = pf
            · subst hqp
              rw [Function.update_self]
              have hlhs : tailRows basis1 pf k = absWide w1[k.val]! :=
                congrArg (fun row => absWide row[k.val]!) (aeneas_array_set_self basis.columns p w1 hp)
              rw [hlhs, hw1e k]
              rfl
            · have hne_q : q.val ≠ p.val := fun h => hqp (Fin.ext h)
              rw [Function.update_of_ne hqp]
              exact congrArg (fun row => absWide row[k.val]!) (aeneas_array_set_ne basis.columns p w1 q.val hne_q q.isLt)
          have hused1 : tailUsed basis1 = Function.update (tailUsed basis) pf true := by
            funext q
            by_cases hqp : q = pf
            · subst hqp
              simp only [tailUsed, basis1, Function.update_self, pf]
              exact aeneas_array_set_self basis.used p true hp
            · have hne_q : q.val ≠ p.val := fun h => hqp (Fin.ext h)
              simp only [tailUsed, basis1, Function.update_of_ne hqp]
              exact aeneas_array_set_ne basis.used p true q.val hne_q q.isLt
          have hmul1 : absWide iv * tailVec w pf = 1 := by
            change absWide iv * absWide w[p.val]! = 1
            rw [eiv]
            exact inv_mul_cancel₀ hwp
          have hins := echelon_insert_step_of_mul_one (tailRows basis) (tailUsed basis) hbech
            (tailVec v) (tailVec w) hdiff pf hused_f hpre hwp (absWide iv) hmul1
          have hpf_u : tailUsed basis pf = false := hused_f
          have hbrank_lt : basis.rank.val < 21 := by
            rw [hbrank]
            have hss : Finset.univ.filter (fun q : Fin 21 => tailUsed basis q = true) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : pf ∈ Finset.univ.filter (fun q : Fin 21 => tailUsed basis q = true) := by
                rw [heq]; exact Finset.mem_univ pf
              simp [hpf_u] at hmem
            have := Finset.card_lt_card hss
            simpa using this
          have hrank1 : basis1.rank.val =
              (Finset.univ.filter (fun q : Fin 21 => tailUsed basis1 q = true)).card := by
            have hinc : basis1.rank.val = basis.rank.val + 1 :=
              indexed_usize_progress platform 21 (by decide) basis.rank hbrank_lt
            rw [hinc, hbrank, hused1]
            have hset : Finset.univ.filter (fun q : Fin 21 => Function.update (tailUsed basis) pf true q = true) =
                insert pf (Finset.univ.filter (fun q : Fin 21 => tailUsed basis q = true)) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hqp : q = pf
              · subst hqp; simp
              · simp [Function.update_of_ne hqp, hqp]
            rw [hset, Finset.card_insert_of_notMem (by simp [hpf_u])]
          refine ⟨basis1, w1, hstep, ?_, ?_, ?_, hrank1⟩
          · intro q k
            by_cases hqp : q.val = p.val
            · simp only [basis1]; rw [hqp, aeneas_array_set_self basis.columns p w1 hp]; exact hw1c k
            · simp only [basis1]; rw [aeneas_array_set_ne basis.columns p w1 q.val hqp q.isLt]; exact hbc q k
          · rw [hrows1, hused1]; exact hins.1
          · rw [hrows1, hused1]; exact hins.2
  exact hind 21 v 0#usize rfl hvc (by simp) (fun _ h => by simp at h)

/-! ### `TailMatch` relation and `guard4_agg_corr` (`Guard4AggCorr`) -/

def TailMatch (r : prover.guard4.TailBasis)
    (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21) : Prop :=
  TailBasisCanon r ∧
  EchelonRows (tailRows r) (tailUsed r) ∧
  r.rank.val = (Finset.univ.filter (fun p : Fin 21 => tailUsed r p = true)).card ∧
  PTOP.SearchRank.Inv b ∧
  echelonSpan (tailRows r) (tailUsed r) = PTOP.SearchRank.bspan b

theorem tailMatch_rank (r : prover.guard4.TailBasis)
    (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21)
    (hm : TailMatch r b) : r.rank.val = b.rank := by
  rw [hm.2.2.1, ← echelon_finrank (tailRows r) (tailUsed r) hm.2.1, hm.2.2.2.2,
      ← PTOP.SearchRank.inv_rank hm.2.2.2.1]

theorem tailMatch_used0 (r : prover.guard4.TailBasis)
    (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21)
    (hm : TailMatch r b) :
    Aeneas.Std.Array.index_usize r.used 0#usize = ok (b.used 0) := by
  rw [I2.idx_ok29 r.used 0#usize (by decide)]
  congr 1
  have hr_iff : tailUsed r 0 = true ↔ ∃ v ∈ echelonSpan (tailRows r) (tailUsed r), v 0 ≠ 0 :=
    echelon_used_zero_iff (by decide : 0 < 21) (tailRows r) (tailUsed r) hm.2.1
  have hb_iff : b.used 0 = true ↔ ∃ v ∈ PTOP.SearchRank.bspan b, v 0 ≠ 0 := by
    have hsp : PTOP.SearchRank.bspan b = echelonSpan b.basis b.used := by
      unfold PTOP.SearchRank.bspan echelonSpan
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_setOf_eq]
      exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩⟩
    rw [hsp]
    exact echelon_used_zero_iff (by decide : 0 < 21) b.basis b.used hm.2.2.2.1.lead
  have heq : tailUsed r 0 = b.used 0 := by
    rw [← Bool.coe_iff_coe, hr_iff, hb_iff, hm.2.2.2.2]
  exact heq

theorem family_rank_model_abs {Ch : Type} (platform : I1.PlatformWord64)
    (hbranch : OptionTryBranchSome)
    (c : PTOP.GuardModel.Public Ch) (table : TailTable) (fb : FbTable)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hql : ∀ q : Fin 22, (queries[q.val]!).val < 2 ^ 18)
    (hqe : ∀ q : Fin 22, (queries[q.val]!).val = c.queries q)
    (hfbc : ∀ (i : Fin 88) (d : Fin 256), CanonM31 (fb[i.val]!)[d.val]!)
    (hfbe : ∀ (q : Fin 22) (s : Fin 4) (d : Fin 256),
      absM31 (fb[4 * q.val + s.val]!)[d.val]! =
        PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb (c.node (4 * (c.queries q / 4) + s.val)).re 0))
    (htabc : ∀ (j : Fin 1024) (k : Fin 21), CanonWideExact (table[j.val]!)[k.val]!)
    (htabe : ∀ (j : Fin 1024) (k : Fin 21),
      absWide (table[j.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c j k)
    (family : Fin 2) (ch : Fin 3)
    (scale : aspis_core.field.wide_exact.WideExact)
    (hscalec : CanonWideExact scale)
    (hscalee : absWide scale = (if family = 0 then c.alpha0 else c.alpha1) ^ (ch.val + 1))
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (hinv : InterpChartInv c family ch 22 prefix_ tails)
    (r : prover.guard4.TailBasis) (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21)
    (hm : TailMatch r b) :
    let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
    let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
    let n : Usize := if famU = 0#usize then 256#usize else 64#usize
    ∃ r1 : prover.guard4.TailBasis,
      familyRankModel platform table fb queries famU chU scale prefix_ tails n (n.val - 22) r true 22#usize =
        ok (true, r1) ∧
      TailMatch r1 (PTOP.EndLink.tailColumns b
        (if family = 0 then List.ofFn ((PTOP.GuardModel.matricesFixed c).tails0 ch)
         else List.ofFn ((PTOP.GuardModel.matricesFixed c).tails1 ch))) := by
  dsimp only
  let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
  let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
  let n : Usize := if famU = 0#usize then 256#usize else 64#usize
  have hn_val : n.val = if family = 0 then 256 else 64 := by
    by_cases hf : family = 0
    · have hfu : famU = 0#usize := UScalar.eq_of_val_eq (by simp [famU, hf])
      simp [n, hfu, hf]
    · have hfu : famU ≠ 0#usize := by
        intro heq; apply hf; exact Fin.ext (by have := congrArg UScalar.val heq; simpa [famU] using this)
      simp [n, hfu, hf]
  have hind : ∀ (fuel : Nat) (r : prover.guard4.TailBasis)
      (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21) (d : Usize),
      d.val + fuel = n.val → 22 ≤ d.val → TailMatch r b →
      ∃ r1 : prover.guard4.TailBasis,
        familyRankModel platform table fb queries famU chU scale prefix_ tails n fuel r true d =
          ok (true, r1) ∧
        TailMatch r1 (PTOP.EndLink.tailColumns b
          ((List.range fuel).map (fun offset => PTOP.GuardModel.reducedTailFixed c family ch (d.val + offset)))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r b d _ _ hm
      exact ⟨r, rfl, hm⟩
    | succ fuel ih =>
      intro r b d hfuel hd22 hm
      have hd : d.val < n.val := by omega
      have hrank_eq := tailMatch_rank r b hm
      by_cases hlt18 : b.rank < 18
      · have hr18 : r.rank.val < 18 := by omega
        have hd_fam : if family = 0 then d.val < 256 else d.val < 64 := by
          by_cases hf : family = 0 <;> simp only [hf, ite_true, ite_false] at hn_val ⊢ <;> omega
        obtain ⟨v, hv, hvc, hve⟩ := interpolation_column_abs platform c fb queries hql hqe hfbc hfbe
          family d hd_fam
        obtain ⟨t, ht, htc, hte⟩ := family_tail_abs platform c table htabc htabe family ch d hd_fam
          scale hscalec hscalee
        obtain ⟨t1, ht1, ht1c, ht1e⟩ := family_rank_inner_abs platform c family ch prefix_ tails hinv
          d.val v t hvc htc (funext hve) (funext hte)
        obtain ⟨r', vOut, hins, hr'c, hr'ech, hr'span, hr'rank⟩ :=
          tail_insert_abs platform hbranch r hm.1 hm.2.1 hm.2.2.1 t1 ht1c
        have hact : familyRankAction platform table fb queries famU chU scale prefix_ tails r d =
            ok (r', true) := by
          unfold familyRankAction
          dsimp only [famU, chU]
          rw [hv, bind_ok, ht, bind_ok, ht1, bind_ok, hins, bind_ok]; rfl
        have hstep : familyRankModel platform table fb queries famU chU scale prefix_ tails n
            (fuel + 1) r true d =
            familyRankModel platform table fb queries famU chU scale prefix_ tails n
              fuel r' true (Usize.wrapping_add d 1#usize) := by
          simp only [familyRankModel, hd, hr18, and_self, ite_true]
          rw [hact, bind_ok]; rfl
        rw [hstep]
        have hdn : (Usize.wrapping_add d 1#usize).val = d.val + 1 :=
          indexed_usize_progress platform n.val (by by_cases hf : family = 0 <;> simp [hf] at hn_val <;> omega) d hd
        let col := PTOP.GuardModel.reducedTailFixed c family ch d.val
        have hbs := PTOP.SearchRank.insert_step hm.2.2.2.1 col
        have hm' : TailMatch r' (PTOP.EndLink.insertColumn b col) :=
          ⟨hr'c, hr'ech, hr'rank, hbs.1, by rw [hr'span, ht1e, hm.2.2.2.2, hbs.2]⟩
        obtain ⟨r1, hrec, hm1⟩ := ih r' (PTOP.EndLink.insertColumn b col)
          (Usize.wrapping_add d 1#usize) (by omega) (by omega) hm'
        refine ⟨r1, hrec, ?_⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, PTOP.EndLink.tailColumns, if_pos hlt18]
        have hfn : (fun offset => PTOP.GuardModel.reducedTailFixed c family ch (d.val + offset)) ∘ Nat.succ =
            (fun offset => PTOP.GuardModel.reducedTailFixed c family ch ((Usize.wrapping_add d 1#usize).val + offset)) := by
          funext offset
          simp only [Function.comp, hdn]
          congr 1; omega
        rw [hfn]
        exact hm1
      · have hr18 : ¬r.rank.val < 18 := by omega
        have hstop : familyRankModel platform table fb queries famU chU scale prefix_ tails n
            (fuel + 1) r true d = ok (true, r) := by
          simp [familyRankModel, hr18]
        refine ⟨r, hstop, ?_⟩
        rw [List.range_succ_eq_map, List.map_cons, PTOP.EndLink.tailColumns, if_neg hlt18]
        exact hm
  obtain ⟨r1, hr1, hm1⟩ := hind (n.val - 22) r b 22#usize (by change 22 + (n.val - 22) = n.val; by_cases hf : family = 0 <;> simp [hf] at hn_val <;> omega) (by decide) hm
  refine ⟨r1, hr1, ?_⟩
  have hlist : (List.range (n.val - 22)).map (fun offset => PTOP.GuardModel.reducedTailFixed c family ch ((22#usize).val + offset)) =
      (if family = 0 then List.ofFn ((PTOP.GuardModel.matricesFixed c).tails0 ch)
       else List.ofFn ((PTOP.GuardModel.matricesFixed c).tails1 ch)) := by
    by_cases hf : family = 0
    · subst hf
      have hn256 : n.val - 22 = 234 := by simp at hn_val; omega
      simp only [ite_true, hn256, PTOP.GuardModel.matricesFixed]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, List.length_ofFn]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; rfl
    · have hf1 : family = 1 := by fin_cases family <;> simp_all
      subst hf1
      have hn64 : n.val - 22 = 42 := by simp at hn_val; omega
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, hn64, PTOP.GuardModel.matricesFixed]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, List.length_ofFn]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; rfl
  rwa [← hlist]

/-- Complete proof of `Guard4AggCorr` (`G4e` correspondence) from `AggregateInputsMatch`
    and `OptionTryBranchSome` (the `?` contract for `WideExact.try_inv`). -/
theorem guard4_agg_corr {Ch : Type} (platform : I1.PlatformWord64)
    (hbranch : OptionTryBranchSome)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (w : weights.Weights)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hagg : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries) :
    Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries := by
  obtain ⟨fb, hfb, hfbc, hfbe⟩ := fold_bases_model_abs platform c raw1 w publicWeights alpha0 alpha1 queries hagg
  obtain ⟨w1, hw1, hw1_len, hw1c, hw1e⟩ := prover_fold_abs platform c publicWeights alpha0
    hagg.pubw_len hagg.pubw_canon hagg.pubw_eq hagg.alpha0_canon hagg.alpha0_eq
  obtain ⟨a0, ha0, ha0c, ha0e⟩ := weights_powers_4_abs platform alpha0 hagg.alpha0_canon
  obtain ⟨a1, ha1, ha1c, ha1e⟩ := weights_powers_4_abs platform alpha1 hagg.alpha1_canon
  have ha0e' : ∀ k : Fin 4, absWide a0[k.val]! = c.alpha0 ^ k.val := fun k => by rw [ha0e k, hagg.alpha0_eq]
  have ha1e' : ∀ k : Fin 4, absWide a1[k.val]! = c.alpha1 ^ k.val := fun k => by rw [ha1e k, hagg.alpha1_eq]
  obtain ⟨table1, htbl, htabc, htabe⟩ := aggregate_rank0_abs platform c raw1 w publicWeights alpha0 alpha1 queries
    hagg w1 hw1_len hw1c hw1e a0 ha0c ha0e'
  refine ⟨fb, w1, a0, a1, table1, TailMatch, hfb, hw1, ha0, ha1, htbl, ?_, tailMatch_rank,
    fun r b hm _ => tailMatch_used0 r b hm, ?_⟩
  · -- Empty TailBasis matches emptyState
    refine ⟨?_, ?_, ?_, PTOP.SearchRank.inv_empty, ?_⟩
    · intro p k
      rw [aeneas_array_repeat_get _ p.val (by change p.val < 21; exact p.isLt),
          aeneas_array_repeat_get _ k.val (by change k.val < 21; exact k.isLt)]
      exact wide_zero_canon
    · intro p hp
      simp only [tailUsed] at hp
      rw [aeneas_array_repeat_get false p.val (by change p.val < 21; exact p.isLt)] at hp
      exact absurd hp Bool.false_ne_true
    · change 0 = _
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      simp only [tailUsed]
      rw [aeneas_array_repeat_get false p.val (by change p.val < 21; exact p.isLt)]
      exact Bool.false_ne_true
    · rw [PTOP.SearchRank.bspan_empty, echelonSpan, Submodule.span_eq_bot]
      rintro v ⟨p, hp, _⟩
      simp only [tailUsed] at hp
      rw [aeneas_array_repeat_get false p.val (by change p.val < 21; exact p.isLt)] at hp
      exact absurd hp Bool.false_ne_true
  · -- Step for each (family, ch)
    intro family ch r b hm _
    let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
    let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
    let scale := if family = 0 then a0[ch.val + 1]! else a1[ch.val + 1]!
    have hscale_idx : (if famU = 0#usize then Aeneas.Std.Array.index_usize a0 chU
        else Aeneas.Std.Array.index_usize a1 chU) = ok scale := by
      have hchlt : chU < 4#usize := by change ch.val + 1 < 4; have := ch.isLt; omega
      by_cases hf : family = 0
      · have hfu : famU = 0#usize := UScalar.eq_of_val_eq (by simp [famU, hf])
        rw [if_pos hfu, I2.idx_ok29 a0 chU hchlt]; simp [scale, hf, chU]
      · have hfu : famU ≠ 0#usize := by
          intro heq; apply hf; exact Fin.ext (by have := congrArg UScalar.val heq; simpa [famU] using this)
        rw [if_neg hfu, I2.idx_ok29 a1 chU hchlt]; simp [scale, hf, chU]
    have hscalec : CanonWideExact scale := by
      by_cases hf : family = 0
      · simp only [scale, hf, ite_true]; exact ha0c ⟨ch.val + 1, by have := ch.isLt; omega⟩
      · simp only [scale, hf, ite_false]; exact ha1c ⟨ch.val + 1, by have := ch.isLt; omega⟩
    have hscalee : absWide scale = (if family = 0 then c.alpha0 else c.alpha1) ^ (ch.val + 1) := by
      by_cases hf : family = 0
      · simp only [scale, hf, ite_true]; exact ha0e' ⟨ch.val + 1, by have := ch.isLt; omega⟩
      · simp only [scale, hf, ite_false]; exact ha1e' ⟨ch.val + 1, by have := ch.isLt; omega⟩
    obtain ⟨ok1, prefix1, tails1, hchart, hchart_iff, hchart_post⟩ :=
      interpolation_chart_model_abs platform c table1 fb queries hagg.queries_lt hagg.queries_eq
        hfbc hfbe htabc htabe family ch scale hscalec hscalee
    cases ok1 with
    | false =>
      have hfr_f : familyRankModel platform table1 fb queries famU chU scale prefix1 tails1
          (if famU = 0#usize then 256#usize else 64#usize)
          ((if famU = 0#usize then 256#usize else 64#usize).val - 22) r false 22#usize = ok (false, r) := by
        by_cases hf : famU = 0#usize <;> simp [hf, familyRankModel]
      refine ⟨r, false, ?_, hchart_iff, fun h => absurd h Bool.false_ne_true⟩
      unfold aggregateRankInnerAction
      rw [hscale_idx, bind_ok, guard4_family_rank_spec platform]
      dsimp only
      rw [hchart, bind_ok]
      dsimp only [famU, chU] at hfr_f
      exact (congrArg (fun x => x >>= fun (ok2, result1) => ok (result1, ok2)) hfr_f).trans (bind_ok _ _)
    | true =>
      obtain ⟨r1, hfr, hm1⟩ := family_rank_model_abs platform hbranch c table1 fb queries
        hagg.queries_lt hagg.queries_eq hfbc hfbe htabc htabe family ch scale hscalec hscalee
        prefix1 tails1 (hchart_post rfl) r b hm
      refine ⟨r1, true, ?_, hchart_iff, fun _ => hm1⟩
      unfold aggregateRankInnerAction
      rw [hscale_idx, bind_ok, guard4_family_rank_spec platform]
      dsimp only
      rw [hchart, bind_ok]
      exact (congrArg (fun x => x >>= fun (ok2, result1) => ok (result1, ok2)) hfr).trans (bind_ok _ _)

#print axioms guard4_agg_corr

end PTOP.R2L.C
end
