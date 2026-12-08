import R2LGlueApplyVals
import R2LS57Interface

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.S57
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot PTOP.ConcreteSources PTOP.ConcreteSources2 PTOP.ConcreteSources2Pivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev MF := FieldInstance54.QM31
abbrev MBase := FieldInstanceVb.baseF
abbrev MWords := FieldInstanceVb.words54
abbrev MTower := FieldInstanceVb.tower54
abbrev MRep := canonicalRep22 MBase MWords MTower

/-!
# Model Alignment of All 28 Non-Helper Masked Columns and H1 Padding

Proves that for any `g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22`
with `g.inactive = modelInactiveCode.erase modelPivot`, any `layout` with
`layout.phys = TracePhysP.physEquiv`, any `pre` matching `compiled.semantic_c1` on lanes `0..15`,
and any `r21 : Ready21` carrying the accepted stream words `(ms, ds)` (`ms.length = 21345`,
`ds.length = 4096`, all `< pM31`), the emitted Stage 2–4 arrays match the model's
`padding23` and `columnsAt23` on EVERY row `i : Fin 1024`:
1. `model_pad_active_eq` & `model_pad_values_eq`: `h1_pad_arr` = `pad.values`, `pad.active`.
2. `model_g_col_eq`: `g_arr` = `columnsAt23 ... 27`.
3. `model_d_col_eq`: `d_arr` = `columnsAt23 ... 28`.
4. `model_mask_only_col_eq`: `mask_only_c1[c]` = `columnsAt23 ... (16 + c)`.
5. `model_noised_c1_col_eq`: `noised_c1.c1[l]` = `columnsAt23 ... l`.
-/

/-! ## 1. Uniqueness of Dependent Row Given Zero Inactive Sum -/

theorem eq_of_eq_off_dep_and_sum_zero {α : Type} [DecidableEq α]
    (I : Finset α) (dep : α) (hdep : dep ∈ I)
    (f g : α → MF)
    (hoff : ∀ r, r ≠ dep → f r = g r)
    (hf : ∑ r ∈ I, f r = 0)
    (hg : ∑ r ∈ I, g r = 0) :
    ∀ r, f r = g r := by
  intro r
  by_cases hr : r = dep
  · rw [hr]
    have hf' : f dep + ∑ x ∈ I.erase dep, f x = 0 := by
      rw [Finset.add_sum_erase _ _ hdep]; exact hf
    have hg' : g dep + ∑ x ∈ I.erase dep, g x = 0 := by
      rw [Finset.add_sum_erase _ _ hdep]; exact hg
    have hsum : ∑ x ∈ I.erase dep, f x = ∑ x ∈ I.erase dep, g x :=
      Finset.sum_congr rfl (fun x hx => hoff x (Finset.ne_of_mem_erase hx))
    rw [hsum] at hf'
    exact add_right_cancel (hf'.trans hg'.symm)
  · exact hoff r hr

/-! ## 2. Representation Helpers for `canonicalRep22` and `qm31ToQ4` -/

private theorem qm31ToQ4_coord_val_mc (q : aspis_core.field.QM31) (hq : CanonQM31 q) (c : Fin 4) :
    (qm31ToQ4 q c).val =
      match c.val with
      | 0 => q.c0.a.val
      | 1 => q.c0.b.val
      | 2 => q.c1.a.val
      | _ => q.c1.b.val := by
  fin_cases c
  · change (q.c0.a.val % pM31) = q.c0.a.val; exact Nat.mod_eq_of_lt hq.1
  · change (q.c0.b.val % pM31) = q.c0.b.val; exact Nat.mod_eq_of_lt hq.2.1
  · change (q.c1.a.val % pM31) = q.c1.a.val; exact Nat.mod_eq_of_lt hq.2.2.1
  · change (q.c1.b.val % pM31) = q.c1.b.val; exact Nat.mod_eq_of_lt hq.2.2.2

private theorem rep_eq_of_coords {x y : MF}
    (h : ∀ k : Fin 4, MTower.coords x k = MTower.coords y k) : x = y :=
  MTower.coords.injective (funext h)

private theorem tower_coords_rep (q : Q4) (k : Fin 4) :
    MTower.coords (MRep q) k = MWords.decode (q k) := by
  change MTower.coords (MTower.coords.toEquiv.symm (fun i => MWords.decode (q i))) k = _
  exact congrFun (MTower.coords.apply_symm_apply _) k

theorem words_decode_val (w : Fin 2147483647) :
    ((MWords.decode w : MBase) : MF) = (w.val : MF) :=
  MWords.value w

theorem natCast_F_eq_embed (n : Nat) :
    (n : MF) = FieldInstanceVb.embed (n : FieldInstance54.M31) := by
  rw [map_natCast]

private theorem limb_rep_qm31ToQ4 (q : aspis_core.field.QM31) (hq : CanonQM31 q) (k : Fin 4) :
    FieldInstanceVb.limb (MRep (qm31ToQ4 q)) k =
      ((match k.val with
        | 0 => q.c0.a.val
        | 1 => q.c0.b.val
        | 2 => q.c1.a.val
        | _ => q.c1.b.val : Nat) : FieldInstance54.M31) := by
  have h1 := tower_coords_rep (qm31ToQ4 q) k
  have h2 : ((MTower.coords (MRep (qm31ToQ4 q)) k : MBase) : MF) =
      ((MWords.decode (qm31ToQ4 q k) : MBase) : MF) := congrArg Subtype.val h1
  rw [words_decode_val, qm31ToQ4_coord_val_mc q hq k, natCast_F_eq_embed] at h2
  exact FieldInstanceVb.embed_injective h2

/-! ## 3. Emitted `inactive_sum = 0` → Model `Finset.sum = 0` -/

private theorem natSumFrom_cast_m31 {A : Type} [Inhabited A]
    (f : A → Nat) (xs : List A) (pred : Nat → Bool) :
    ∀ (n r acc : Nat),
      ((natSumFrom f xs pred n r acc : Nat) : FieldInstance54.M31) =
        (acc : FieldInstance54.M31) +
        ∑ i : Fin n, if pred (r + i.val) then (f xs[r + i.val]! : FieldInstance54.M31) else 0 := by
  intro n
  induction n with
  | zero =>
    intro r acc; simp [natSumFrom]
  | succ m ih =>
    intro r acc
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hshift : ∀ i : Fin m, r + (i.val + 1) = (r + 1) + i.val := fun i => by omega
    simp_rw [hshift]
    cases hp : pred r
    · rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ih (r + 1) acc]
      simp
    · rw [natSumFrom_succ_true _ _ _ _ _ _ hp, ih (r + 1) ((acc + f xs[r]!) % pM31)]
      have hmod : (((acc + f xs[r]!) % pM31 : Nat) : FieldInstance54.M31) =
          (acc : FieldInstance54.M31) + (f xs[r]! : FieldInstance54.M31) := by
        rw [show pM31 = FieldInstance54.P from rfl, ZMod.natCast_mod, Nat.cast_add]
      rw [hmod]
      simp [add_assoc]

private theorem m31_add_canon_mc (a b : aspis_core.field.M31)
    (ha : CanonM31 a) (hb : CanonM31 b) :
    ∃ c, aspis_core.field.M31.add a b = ok c ∧
      c.val = (a.val + b.val) % pM31 ∧ CanonM31 c := by
  unfold aspis_core.field.M31.add
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hpv : (2147483647#u32).val = 2147483647 := rfl
  have hadd : (Std.U32.wrapping_add a b).val = a.val + b.val := by
    change (a.val + b.val) % (2 ^ 32) = a.val + b.val
    exact Nat.mod_eq_of_lt (by unfold CanonM31 pM31 at ha hb; omega)
  simp only [lift, bind_ok]
  by_cases hge : Std.U32.wrapping_add a b ≥ aspis_core.field.P
  · have hge_nat : 2147483647 ≤ a.val + b.val := by
      have := (UScalar.le_equiv _ _).mp hge
      rw [hp, hpv, hadd] at this; exact this
    have hsub : (Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P).val =
        a.val + b.val - 2147483647 := by
      have h1 : (Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P).val =
          (2 ^ 32 - aspis_core.field.P.val + (Std.U32.wrapping_add a b).val) % 2 ^ 32 :=
        BitVec.toNat_sub (Std.U32.wrapping_add a b).bv aspis_core.field.P.bv
      rw [h1, hp, hpv, hadd]
      unfold CanonM31 pM31 at ha hb; omega
    refine ⟨_, by rw [ite_eq_left hge], ?_, ?_⟩
    · rw [hsub]; unfold pM31; unfold CanonM31 pM31 at ha hb; omega
    · unfold CanonM31 pM31 at ha hb ⊢; rw [hsub]; omega
  · have hlt_nat : a.val + b.val < 2147483647 := by
      have : ¬ (aspis_core.field.P.val ≤ (Std.U32.wrapping_add a b).val) :=
        fun h => hge ((UScalar.le_equiv _ _).mpr h)
      rw [hp, hpv, hadd] at this; omega
    refine ⟨_, by rw [ite_eq_right hge], ?_, ?_⟩
    · rw [hadd]; unfold pM31; exact (Nat.mod_eq_of_lt hlt_nat).symm
    · unfold CanonM31 pM31; rw [hadd]; exact hlt_nat

private theorem inactive_sum_m31_loop_val_mc (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ x ∈ values.val, CanonM31 x)
    (masks : Array U16 64#usize) :
    ∀ n (sum : aspis_core.field.M31) (row : Usize) (bit : U32),
      row.val + n = 1024 → bit.val = row.val → CanonM31 sum →
      ∃ res, prover.inactive_sum_m31_loop values masks sum row bit = ok res ∧
        CanonM31 res ∧
        res.val = natSumFrom (fun x : aspis_core.field.M31 => x.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.val := by
  intro n
  induction n with
  | zero =>
    intro sum row bit hrow _ hcs
    have hnot : ¬ (row < Slice.len values) := by
      change ¬ (row.val < values.val.length); omega
    refine ⟨sum, ?_, hcs, rfl⟩
    unfold prover.inactive_sum_m31_loop
    rw [loop]
    have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
        ok (ControlFlow.done sum) := by
      unfold prover.inactive_sum_m31_loop.body
      simp [hnot]
    simp [hbody, bind_ok]
  | succ m ih =>
    intro sum row bit hrow hbit hcs
    have hlt : row < Slice.len values := by
      change row.val < values.val.length; omega
    obtain ⟨i2, hi2, hchk⟩ := mask_bit_check_eq platform masks row bit (by omega) hbit
    have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : values.val[row.val]! = values.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hcv : CanonM31 (values.val[row.val]'(by omega)) := hcanon _ (List.getElem_mem _)
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hbit1 := u32_add_one_lt bit (by omega)
    by_cases hpred : !Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true
    · have h0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) = 0#u16 := hchk.mpr hpred
      obtain ⟨sum1, hadd, hsum1_val, hcs1⟩ := m31_add_canon_mc sum (values.val[row.val]'(by omega)) hcs hcv
      obtain ⟨res, hloop, hcr, hrv⟩ :=
        ih sum1 (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs1
      refine ⟨res, ?_, hcr, ?_⟩
      · unfold prover.inactive_sum_m31_loop
        rw [loop]
        have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum1, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_m31_loop.body
          simp only [ite_eq_left hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, ite_eq_left h0, hget_v, hadd]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← hsum1_val, ← hrow1, ← hrv]
    · have hpredf : (!Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)) = false :=
        Bool.eq_false_iff.mpr hpred
      have hne0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) ≠ 0#u16 :=
        fun h0 => hpred (hchk.mp h0)
      obtain ⟨res, hloop, hcr, hrv⟩ :=
        ih sum (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs
      refine ⟨res, ?_, hcr, ?_⟩
      · unfold prover.inactive_sum_m31_loop
        rw [loop]
        have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_m31_loop.body
          simp only [ite_eq_left hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, ite_eq_right hne0]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← hrv]

theorem inactive_sum_m31_eq_zero_imp_sum {E Ch : Type} [Field E]
    (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (s : Slice aspis_core.field.M31) (hlen : s.val.length = 1024)
    (hcan : ∀ i, i < 1024 → CanonM31 s.val[i]!)
    (hzero : prover.inactive_sum_m31 s aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS =
      ok aspis_core.field.M31.ZERO) :
    ∑ r ∈ allInactive modelPivot g,
      ((s.val[(TracePhysP.physEquiv.symm r).val]!.val : Nat) : MF) = 0 := by
  have hcan_mem : ∀ x ∈ s.val, CanonM31 x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 := hcan i (by omega)
    rwa [getElem!_pos s.val i hi] at h1
  obtain ⟨res, hloop, _, hres_val⟩ := inactive_sum_m31_loop_val_mc platform s hlen hcan_mem
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS 1024 aspis_core.field.M31.ZERO 0#usize 0#u32
    (by decide) rfl m31_zero_canon
  have hres_eq : res = aspis_core.field.M31.ZERO := by
    have h1 : ok res = ok aspis_core.field.M31.ZERO := by
      unfold prover.inactive_sum_m31 at hzero
      exact hloop.symm.trans hzero
    simpa only [Result.ok.injEq] using h1
  subst hres_eq
  rw [m31_zero_val] at hres_val
  have hres_val' : 0 = natSumFrom (fun x : aspis_core.field.M31 => x.val) s.val
      (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
      1024 0 0 := hres_val
  have hm0 : ((natSumFrom (fun x : aspis_core.field.M31 => x.val) s.val
      (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
      1024 0 0 : Nat) : FieldInstance54.M31) = 0 := by
    rw [← hres_val']; simp
  rw [natSumFrom_cast_m31] at hm0
  simp only [Nat.cast_zero, zero_add] at hm0
  have hF0 : (∑ i : Fin 1024, if !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
      then ((s.val[i.val]!.val : Nat) : MF) else 0) = 0 := by
    have h1 := congrArg FieldInstanceVb.embed hm0
    rw [map_zero, map_sum] at h1
    trans (∑ i : Fin 1024, FieldInstanceVb.embed
        (if !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[(0 + i.val) / 16]!).val ((0 + i.val) % 16)
         then ((s.val[0 + i.val]!.val : Nat) : FieldInstance54.M31) else 0))
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Nat.zero_add]
      split_ifs
      · exact natCast_F_eq_embed _
      · exact (map_zero FieldInstanceVb.embed).symm
    · exact h1
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin 1024 =>
      TracePhysP.physEquiv i ∈ allInactive modelPivot g),
      ((s.val[i.val]!.val : Nat) : MF)) =
    ∑ r ∈ allInactive modelPivot g,
      ((s.val[(TracePhysP.physEquiv.symm r).val]!.val : Nat) : MF) := by
    refine Finset.sum_bij (fun i _ => TracePhysP.physEquiv i) ?_ ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ hab; exact TracePhysP.physEquiv.injective hab
    · intro r hr
      refine ⟨TracePhysP.physEquiv.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        TracePhysP.physEquiv.apply_symm_apply r⟩
      rw [TracePhysP.physEquiv.apply_symm_apply]; exact hr
    · intro i _; simp [TracePhysP.physEquiv.symm_apply_apply]
  rw [← hbij, Finset.sum_filter]
  trans (∑ i : Fin 1024, if !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
      then ((s.val[i.val]!.val : Nat) : MF) else 0)
  · apply Finset.sum_congr rfl
    intro i _
    rw [copyActiveMask_eq_decide_not_allInactive g hg i]
    by_cases hm : TracePhysP.physEquiv i ∈ allInactive modelPivot g <;> simp [hm]
  · exact hF0

theorem inactive_sum_k_eq_zero_imp_sum {E Ch : Type} [Field E]
    (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (s : Slice aspis_core.field.QM31) (hlen : s.val.length = 1024)
    (hcan : ∀ i, i < 1024 → CanonQM31 s.val[i]!)
    (hzero : prover.inactive_sum_k s aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS =
      ok aspis_core.field.QM31.ZERO) :
    ∑ r ∈ allInactive modelPivot g,
      MRep (qm31ToQ4 s.val[(TracePhysP.physEquiv.symm r).val]!) = 0 := by
  have hcan_mem : ∀ q ∈ s.val, CanonQM31 q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have h1 := hcan i (by omega)
    rwa [getElem!_pos s.val i hi] at h1
  obtain ⟨res, hloop, _, hc0a, hc0b, hc1a, hc1b⟩ := inactive_sum_k_loop_val platform s hlen hcan_mem
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS 1024 aspis_core.field.QM31.ZERO 0#usize 0#u32
    (by decide) rfl qm31_zero_canon
  have hres_eq : res = aspis_core.field.QM31.ZERO := by
    have h1 : ok res = ok aspis_core.field.QM31.ZERO := by
      unfold prover.inactive_sum_k at hzero
      exact hloop.symm.trans hzero
    simpa only [Result.ok.injEq] using h1
  subst hres_eq
  have hlimb_zero : ∀ k : Fin 4,
      FieldInstanceVb.limb
        (∑ r ∈ allInactive modelPivot g,
          MRep (qm31ToQ4 s.val[(TracePhysP.physEquiv.symm r).val]!)) k = 0 := by
    intro k
    have hmap : FieldInstanceVb.limb
        (∑ r ∈ allInactive modelPivot g,
          MRep (qm31ToQ4 s.val[(TracePhysP.physEquiv.symm r).val]!)) k =
        ∑ r ∈ allInactive modelPivot g,
          FieldInstanceVb.limb (MRep (qm31ToQ4 s.val[(TracePhysP.physEquiv.symm r).val]!)) k := by
      change (FieldInstanceVb.limbEquiv (∑ r ∈ _, _)) k = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hmap]
    have hcoord_sum : ∀ (f : aspis_core.field.QM31 → Nat),
        natSumFrom f s.val
          (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
          1024 0 0 = 0 →
        ∑ r ∈ allInactive modelPivot g,
          ((f s.val[(TracePhysP.physEquiv.symm r).val]! : Nat) : FieldInstance54.M31) = 0 := by
      intro f hf0
      have hm0 : ((natSumFrom f s.val
          (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
          1024 0 0 : Nat) : FieldInstance54.M31) = 0 := by rw [hf0]; simp
      rw [natSumFrom_cast_m31] at hm0
      simp only [Nat.cast_zero, zero_add, Nat.zero_add] at hm0
      have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin 1024 =>
          TracePhysP.physEquiv i ∈ allInactive modelPivot g),
          ((f s.val[i.val]! : Nat) : FieldInstance54.M31)) =
        ∑ r ∈ allInactive modelPivot g,
          ((f s.val[(TracePhysP.physEquiv.symm r).val]! : Nat) : FieldInstance54.M31) := by
        refine Finset.sum_bij (fun i _ => TracePhysP.physEquiv i) ?_ ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro a _ b _ hab; exact TracePhysP.physEquiv.injective hab
        · intro r hr
          refine ⟨TracePhysP.physEquiv.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            TracePhysP.physEquiv.apply_symm_apply r⟩
          rw [TracePhysP.physEquiv.apply_symm_apply]; exact hr
        · intro i _; simp [TracePhysP.physEquiv.symm_apply_apply]
      rw [← hbij, Finset.sum_filter]
      trans (∑ i : Fin 1024,
        if !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[(0 + i.val) / 16]!).val ((0 + i.val) % 16)
        then ((f s.val[0 + i.val]! : Nat) : FieldInstance54.M31) else 0)
      · apply Finset.sum_congr rfl
        intro i _
        simp only [Nat.zero_add]
        rw [copyActiveMask_eq_decide_not_allInactive g hg i]
        by_cases hm : TracePhysP.physEquiv i ∈ allInactive modelPivot g <;> simp [hm]
      · exact hm0
    have hrew : ∀ r ∈ allInactive modelPivot g,
        FieldInstanceVb.limb (MRep (qm31ToQ4 s.val[(TracePhysP.physEquiv.symm r).val]!)) k =
          ((match k.val with
            | 0 => (s.val[(TracePhysP.physEquiv.symm r).val]!).c0.a.val
            | 1 => (s.val[(TracePhysP.physEquiv.symm r).val]!).c0.b.val
            | 2 => (s.val[(TracePhysP.physEquiv.symm r).val]!).c1.a.val
            | _ => (s.val[(TracePhysP.physEquiv.symm r).val]!).c1.b.val : Nat) : FieldInstance54.M31) :=
      fun r _ => limb_rep_qm31ToQ4 _ (hcan _ (TracePhysP.physEquiv.symm r).isLt) k
    rw [Finset.sum_congr rfl hrew]
    fin_cases k
    · exact hcoord_sum (fun q => q.c0.a.val) (by simpa [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, m31_zero_val] using hc0a.symm)
    · exact hcoord_sum (fun q => q.c0.b.val) (by simpa [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, m31_zero_val] using hc0b.symm)
    · exact hcoord_sum (fun q => q.c1.a.val) (by simpa [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, m31_zero_val] using hc1a.symm)
    · exact hcoord_sum (fun q => q.c1.b.val) (by simpa [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, m31_zero_val] using hc1b.symm)
  exact FieldInstanceVb.limbEquiv.injective (by
    funext k
    change FieldInstanceVb.limb _ k = FieldInstanceVb.limb 0 k
    rw [hlimb_zero k]
    fin_cases k <;> rfl)

/-! ## 4. `parseRaw23` for Accepted `(ms, ds)` -/

theorem parseRaw23_of_lists (r21 : Ready21)
    (ms ds : List Nat)
    (hms_eq : r21.maskWords = ms) (hds_eq : r21.dWords = ds)
    (hms_len : ms.length = 21345) (hms_lt : ∀ w ∈ ms, w < pM31)
    (hds_len : ds.length = 4096) (hds_lt : ∀ w ∈ ds, w < pM31) :
    ∃ raw : RawWords18,
      parseRaw23 r21 = some raw ∧
      (∀ i : Fin 21345, (raw.1 i).val = ms[i.val]!) ∧
      (∀ i : Fin 4096, (raw.2 i).val = ds[i.val]!) := by
  let raw : RawWords18 :=
    (fun i => ⟨ms[i.val]!, by
        have hmem : ms[i.val]! ∈ ms := by
          rw [getElem!_pos ms i.val (by omega)]; exact List.getElem_mem _
        exact hms_lt _ hmem⟩,
     fun i => ⟨ds[i.val]!, by
        have hmem : ds[i.val]! ∈ ds := by
          rw [getElem!_pos ds i.val (by omega)]; exact List.getElem_mem _
        exact hds_lt _ hmem⟩)
  refine ⟨raw, ?_, fun _ => rfl, fun _ => rfl⟩
  have hms_ofFn : ms = List.ofFn (fun i : Fin 21345 => (raw.1 i).val) := by
    apply List.ext_getElem (by rw [hms_len, List.length_ofFn])
    intro n h1 h2
    rw [List.getElem_ofFn]
    exact (getElem!_pos ms n h1).symm
  have hds_ofFn : ds = List.ofFn (fun i : Fin 4096 => (raw.2 i).val) := by
    apply List.ext_getElem (by rw [hds_len, List.length_ofFn])
    intro n h1 h2
    rw [List.getElem_ofFn]
    exact (getElem!_pos ds n h1).symm
  cases r21 with
  | mk pay mw dw =>
    dsimp at hms_eq hds_eq
    subst hms_eq; subst hds_eq
    rw [hms_ofFn, hds_ofFn]
    exact parseRaw_words23 raw pay

/-! ## 5. Helper: `inactiveLAt` = `Finset.sum` over `allInactive` -/

theorem inactiveLAt_eq_sum_allInactive {E Ch : Type} [Field E]
    (g : PTOP.SpecAttempt.Public MF E Ch 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot) (v : Column MF 10) :
    inactiveLAt modelPivot g.inactive v = ∑ r ∈ allInactive modelPivot g, v r := by
  have hpv : modelPivot ∉ g.inactive := by
    rw [hg]; exact Finset.notMem_erase _ _
  exact ConcreteSources2Pivot.inactive_sum modelPivot g hpv v

theorem balancedAt_of_inactiveLAt_zero {n : ℕ} (pivot : Fin n → Bool)
    (inactive : Finset (Fin n → Bool)) (v : Column MF n)
    (hz : inactiveLAt pivot inactive v = 0) :
    balancedAt pivot inactive v = v := by
  funext r
  simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r = pivot
  · rw [hr]
    simp only [↓reduceIte]
    have h : v pivot + ∑ j ∈ inactive, v j = 0 := hz
    exact (eq_neg_of_add_eq_zero_left h).symm
  · simp [hr]

/-! ## 6. Main Column Alignment Theorems -/

/-- **1a. H1 padding active mask**: `pad.active i` equals `COPY_ACTIVE_ROW_MASKS` bit `i`. -/
theorem model_pad_active_eq {E : Type} [Field E]
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (r21 : Ready21) :
    ∀ i : Fin 1024,
      (padding23 modelPivot g MBase layout MWords MTower MRep r21).active i =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) := by
  intro i
  change decide (layout.phys i ∉ allInactive modelPivot g) = _
  rw [hphys, copyActiveMask_eq_decide_not_allInactive g hg i]

/-- **1b. H1 padding values**: `qm31ToQ4 h1_pad_arr[i] = pad.values i` for all 1024 rows. -/
theorem model_pad_values_eq {E : Type} [Field E] (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (r21 : Ready21) (ms ds : List Nat)
    (hms_eq : r21.maskWords = ms) (hds_eq : r21.dWords = ds)
    (hms_len : ms.length = 21345) (hms_lt : ∀ w ∈ ms, w < pM31)
    (hds_len : ds.length = 4096) (hds_lt : ∀ w ∈ ds, w < pM31)
    (h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r, r < 1024 → CanonQM31 h1_pad_arr.val[r]!)
    (hactz : ∀ i : Fin 1024,
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
      h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO)
    (hfree : ∀ j : Fin 809,
      let r := (emittedPaddingRow j).val
      (h1_pad_arr.val[r]!).c0.a.val = ms[18109 + 4 * j.val]! ∧
      (h1_pad_arr.val[r]!).c0.b.val = ms[18109 + 4 * j.val + 1]! ∧
      (h1_pad_arr.val[r]!).c1.a.val = ms[18109 + 4 * j.val + 2]! ∧
      (h1_pad_arr.val[r]!).c1.b.val = ms[18109 + 4 * j.val + 3]!)
    (hsum0 : prover.inactive_sum_k (Array.to_slice h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO) :
    ∀ i : Fin 1024,
      qm31ToQ4 h1_pad_arr.val[i.val]! =
        (padding23 modelPivot g MBase layout MWords MTower MRep r21).values i := by
  obtain ⟨raw, hparse, hraw1, _⟩ := parseRaw23_of_lists r21 ms ds hms_eq hds_eq hms_len hms_lt hds_len hds_lt
  have hpair : readyPair23 modelPivot g MBase layout MWords MTower r21 =
      (jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1 := by
    simp [readyPair23, readySources23, hparse]
  have hpv_notin : modelPivot ∉ g.inactive := by rw [hg]; exact Finset.notMem_erase _ _
  have hpv_in : modelPivot ∈ allInactive modelPivot g := Finset.mem_insert_self _ _
  set fE : (Fin 10 → Bool) → MF := fun r => MRep (qm31ToQ4 h1_pad_arr.val[(TracePhysP.physEquiv.symm r).val]!)
  set fM : (Fin 10 → Bool) → MF := fun r =>
    balanceColumnsAt modelPivot g.inactive
      (ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2) 26 r
  have hfE_sum : ∑ r ∈ allInactive modelPivot g, fE r = 0 := by
    simpa [fE, Array.to_slice] using inactive_sum_k_eq_zero_imp_sum platform g hg
      (Array.to_slice h1_pad_arr) (by simp [Array.to_slice]) (by simpa [Array.to_slice] using hcan) hsum0
  have hfM_sum : ∑ r ∈ allInactive modelPivot g, fM r = 0 := by
    rw [← inactiveLAt_eq_sum_allInactive g hg fM]
    have hfM_eq : fM = balancedAt modelPivot g.inactive
        (ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g)
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2 26) := funext fun _ => by simp only [fM, balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hfM_eq]
    exact inactive_balancedAt modelPivot g.inactive hpv_notin _
  have hoff : ∀ r, r ≠ modelPivot → fE r = fM r := by
    intro r hr_ne
    set i := TracePhysP.physEquiv.symm r
    have hr_eq : r = TracePhysP.physEquiv i := (TracePhysP.physEquiv.apply_symm_apply r).symm
    have hfM_r : fM r = eligibleColumn ((allInactive modelPivot g).erase modelPivot)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2.2 r := by
      simp only [fM, balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, balancedAt,
        LinearMap.coe_mk, AddHom.coe_mk, hr_ne, ↓reduceIte, ConcreteSources2Pivot.bSource2, balanceAt]
      simp [hr_ne]
    rw [hfM_r]
    by_cases hinact : r ∈ allInactive modelPivot g
    · have hpad : r ∈ PaddingRows18 modelPivot g := Finset.mem_erase.mpr ⟨hr_ne, hinact⟩
      set j : Fin 809 := layout.paddingOrder.symm ⟨r, hpad⟩
      have hi_eq : i = emittedPaddingRow j := by
        have h1 := emittedPaddingRow_eq_modelPaddingOrder g hg layout hphys j
        rw [h1, hphys, Equiv.apply_symm_apply]
      have hfM_val : eligibleColumn ((allInactive modelPivot g).erase modelPivot)
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2.2 r =
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2.2 ⟨r, hpad⟩ := by
        unfold eligibleColumn
        exact dif_pos hpad
      rw [hfM_val, hpair]
      apply rep_eq_of_coords
      intro k
      rw [tower_coords_rep]
      change MWords.decode (qm31ToQ4 h1_pad_arr.val[i.val]! k) =
        MTower.coords ((sourceEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).2.1.2 ⟨r, hpad⟩) k
      rw [b_padding23]
      have hblk := (blocks_values18 (fun t => MWords.decode (raw.1 t))).2.2.2
        (finProdFinEquiv (j, k))
      change MWords.decode (qm31ToQ4 h1_pad_arr.val[i.val]! k) =
        (blocks18 (fun t => MWords.decode (raw.1 t))).2.2.2 (finProdFinEquiv (j, k))
      rw [hblk]
      congr 1
      apply Fin.ext
      rw [qm31ToQ4_coord_val_mc _ (hcan i.val i.isLt) k, hraw1, hi_eq]
      have hfj := hfree j
      fin_cases k
      · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero]
        rw [hfj.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
      · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_one]
        rw [hfj.2.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
      · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_two]
        rw [hfj.2.2.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
      · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
        rw [hfj.2.2.2]; exact congrArg (fun idx => ms[idx]!) (by omega)
    · have hfM_0 : eligibleColumn ((allInactive modelPivot g).erase modelPivot)
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2.2 r = 0 := by
        have hnot : r ∉ (allInactive modelPivot g).erase modelPivot :=
          fun h => hinact (Finset.mem_of_mem_erase h)
        unfold eligibleColumn
        exact dif_neg hnot
      rw [hfM_0]
      have hbit : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true := by
        rw [copyActiveMask_eq_decide_not_allInactive g hg i, ← hr_eq]
        exact decide_eq_true hinact
      have hzero_i : h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO := hactz i hbit
      apply rep_eq_of_coords
      intro k
      rw [tower_coords_rep, map_zero]
      apply Subtype.ext
      rw [words_decode_val, qm31ToQ4_coord_val_mc _ (hcan i.val i.isLt) k, hzero_i]
      fin_cases k <;> simp [aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, m31_zero_val]
  have hall := eq_of_eq_off_dep_and_sum_zero (allInactive modelPivot g)
    modelPivot hpv_in fE fM hoff hfE_sum hfM_sum
  intro i
  have hi := hall (TracePhysP.physEquiv i)
  have h1 : MRep (qm31ToQ4 h1_pad_arr.val[i.val]!) = fM (TracePhysP.physEquiv i) := by
    simpa [fE, TracePhysP.physEquiv.symm_apply_apply] using hi
  change qm31ToQ4 h1_pad_arr.val[i.val]! = MRep.symm (fM (layout.phys i))
  rw [hphys, ← h1, MRep.symm_apply_apply]

/-- **2. G column alignment**: `g_arr` matches `columnsAt23 ... 27` on all 1024 rows. -/
theorem model_g_col_eq {E : Type} [Field E] (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (r21 : Ready21) (ms ds : List Nat)
    (hms_eq : r21.maskWords = ms) (hds_eq : r21.dWords = ds)
    (hms_len : ms.length = 21345) (hms_lt : ∀ w ∈ ms, w < pM31)
    (hds_len : ds.length = 4096) (hds_lt : ∀ w ∈ ds, w < pM31)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r, r < 1024 → CanonQM31 g_arr.val[r]!)
    (hvals : ∀ r : Fin 1024, r.val ≠ 0 →
      (g_arr.val[r.val]!).c0.a.val = ms[14013 + 4 * r.val]! ∧
      (g_arr.val[r.val]!).c0.b.val = ms[14013 + 4 * r.val + 1]! ∧
      (g_arr.val[r.val]!).c1.a.val = ms[14013 + 4 * r.val + 2]! ∧
      (g_arr.val[r.val]!).c1.b.val = ms[14013 + 4 * r.val + 3]!)
    (hsum0 : prover.inactive_sum_k (Array.to_slice g_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO)
    (lambda chi : MF) :
    ∀ i : Fin 1024,
      MRep (qm31ToQ4 g_arr.val[i.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          r21 lambda chi 27 (TracePhysP.physEquiv i) := by
  obtain ⟨raw, hparse, hraw1, _⟩ := parseRaw23_of_lists r21 ms ds hms_eq hds_eq hms_len hms_lt hds_len hds_lt
  have hpair : readyPair23 modelPivot g MBase layout MWords MTower r21 =
      (jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1 := by
    simp [readyPair23, readySources23, hparse]
  have hpv_notin : modelPivot ∉ g.inactive := by rw [hg]; exact Finset.notMem_erase _ _
  have hpv_in : modelPivot ∈ allInactive modelPivot g := Finset.mem_insert_self _ _
  set fE : (Fin 10 → Bool) → MF := fun r => MRep (qm31ToQ4 g_arr.val[(TracePhysP.physEquiv.symm r).val]!)
  set fM : (Fin 10 → Bool) → MF := fun r =>
    columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 lambda chi 27 r
  have hfM_eq : fM = balancedAt modelPivot g.inactive
      ((readyPair23 modelPivot g MBase layout MWords MTower r21).1.2.1) := by
    funext r
    simp [fM, columnsAt23, sourceColumns, aColumns, bColumns, aLane, balanceColumnsAt, aSource]
  have hfE_sum : ∑ r ∈ allInactive modelPivot g, fE r = 0 := by
    simpa [fE, Array.to_slice] using inactive_sum_k_eq_zero_imp_sum platform g hg
      (Array.to_slice g_arr) (by simp [Array.to_slice]) (by simpa [Array.to_slice] using hcan) hsum0
  have hfM_sum : ∑ r ∈ allInactive modelPivot g, fM r = 0 := by
    rw [← inactiveLAt_eq_sum_allInactive g hg fM, hfM_eq]
    exact inactive_balancedAt modelPivot g.inactive hpv_notin _
  have hoff : ∀ r, r ≠ modelPivot → fE r = fM r := by
    intro r hr_ne
    set i := TracePhysP.physEquiv.symm r
    have hi_ne0 : i.val ≠ 0 := by
      intro h0
      have hi0 : i = 0 := Fin.ext h0
      have hrp : r = modelPivot := by
        rw [← TracePhysP.physEquiv.apply_symm_apply r]
        change TracePhysP.physEquiv i = modelPivot
        rw [hi0]; rfl
      exact hr_ne hrp
    rw [hfM_eq]
    simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk, hr_ne, ↓reduceIte, hpair]
    apply rep_eq_of_coords
    intro k
    rw [tower_coords_rep]
    change MWords.decode (qm31ToQ4 g_arr.val[i.val]! k) =
      MTower.coords ((sourceEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1.2.1 r) k
    rw [a_g23, hphys]
    have hblk := (blocks_values18 (fun t => MWords.decode (raw.1 t))).2.2.1 (finProdFinEquiv (i, k))
    change MWords.decode (qm31ToQ4 g_arr.val[i.val]! k) =
      (blocks18 (fun t => MWords.decode (raw.1 t))).2.2.1 (finProdFinEquiv (i, k))
    rw [hblk]
    congr 1
    apply Fin.ext
    rw [qm31ToQ4_coord_val_mc _ (hcan i.val i.isLt) k, hraw1]
    have hgi := hvals i hi_ne0
    fin_cases k
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero]
      rw [hgi.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_one]
      rw [hgi.2.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_two]
      rw [hgi.2.2.1]; exact congrArg (fun idx => ms[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
      rw [hgi.2.2.2]; exact congrArg (fun idx => ms[idx]!) (by omega)
  have hall := eq_of_eq_off_dep_and_sum_zero (allInactive modelPivot g)
    modelPivot hpv_in fE fM hoff hfE_sum hfM_sum
  intro i
  simpa [fE, fM, TracePhysP.physEquiv.symm_apply_apply] using hall (TracePhysP.physEquiv i)

/-- **3. D column alignment**: `d_arr` matches `columnsAt23 ... 28` on all 1024 rows. -/
theorem model_d_col_eq {E : Type} [Field E] (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (r21 : Ready21) (ms ds : List Nat)
    (hms_eq : r21.maskWords = ms) (hds_eq : r21.dWords = ds)
    (hms_len : ms.length = 21345) (hms_lt : ∀ w ∈ ms, w < pM31)
    (hds_len : ds.length = 4096) (hds_lt : ∀ w ∈ ds, w < pM31)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r, r < 1024 → CanonQM31 d_arr.val[r]!)
    (hvals : ∀ r : Fin 1024, r.val ≠ 0 →
      (d_arr.val[r.val]!).c0.a.val = ds[4 * r.val]! ∧
      (d_arr.val[r.val]!).c0.b.val = ds[4 * r.val + 1]! ∧
      (d_arr.val[r.val]!).c1.a.val = ds[4 * r.val + 2]! ∧
      (d_arr.val[r.val]!).c1.b.val = ds[4 * r.val + 3]!)
    (hsum0 : prover.inactive_sum_k (Array.to_slice d_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO)
    (lambda chi : MF) :
    ∀ i : Fin 1024,
      MRep (qm31ToQ4 d_arr.val[i.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          r21 lambda chi 28 (TracePhysP.physEquiv i) := by
  obtain ⟨raw, hparse, _, hraw2⟩ := parseRaw23_of_lists r21 ms ds hms_eq hds_eq hms_len hms_lt hds_len hds_lt
  have hpair : readyPair23 modelPivot g MBase layout MWords MTower r21 =
      (jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1 := by
    simp [readyPair23, readySources23, hparse]
  have hpv_notin : modelPivot ∉ g.inactive := by rw [hg]; exact Finset.notMem_erase _ _
  have hpv_in : modelPivot ∈ allInactive modelPivot g := Finset.mem_insert_self _ _
  set fE : (Fin 10 → Bool) → MF := fun r => MRep (qm31ToQ4 d_arr.val[(TracePhysP.physEquiv.symm r).val]!)
  set fM : (Fin 10 → Bool) → MF := fun r =>
    columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 lambda chi 28 r
  have hfM_eq : fM = balancedAt modelPivot g.inactive
      ((readyPair23 modelPivot g MBase layout MWords MTower r21).1.2.2) := by
    funext r
    simp [fM, columnsAt23, sourceColumns, aColumns, bColumns, aLane, balanceColumnsAt, aSource]
  have hfE_sum : ∑ r ∈ allInactive modelPivot g, fE r = 0 := by
    simpa [fE, Array.to_slice] using inactive_sum_k_eq_zero_imp_sum platform g hg
      (Array.to_slice d_arr) (by simp [Array.to_slice]) (by simpa [Array.to_slice] using hcan) hsum0
  have hfM_sum : ∑ r ∈ allInactive modelPivot g, fM r = 0 := by
    rw [← inactiveLAt_eq_sum_allInactive g hg fM, hfM_eq]
    exact inactive_balancedAt modelPivot g.inactive hpv_notin _
  have hoff : ∀ r, r ≠ modelPivot → fE r = fM r := by
    intro r hr_ne
    set i := TracePhysP.physEquiv.symm r
    have hi_ne0 : i.val ≠ 0 := by
      intro h0
      have hi0 : i = 0 := Fin.ext h0
      have hrp : r = modelPivot := by
        rw [← TracePhysP.physEquiv.apply_symm_apply r]
        change TracePhysP.physEquiv i = modelPivot
        rw [hi0]; rfl
      exact hr_ne hrp
    rw [hfM_eq]
    simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk, hr_ne, ↓reduceIte, hpair]
    apply rep_eq_of_coords
    intro k
    rw [tower_coords_rep]
    change MWords.decode (qm31ToQ4 d_arr.val[i.val]! k) =
      MTower.coords ((sourceEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1.2.2 r) k
    rw [a_d23, hphys]
    congr 1
    apply Fin.ext
    rw [qm31ToQ4_coord_val_mc _ (hcan i.val i.isLt) k, hraw2]
    have hdi := hvals i hi_ne0
    fin_cases k
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero]
      rw [hdi.1]; exact congrArg (fun idx => ds[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_one]
      rw [hdi.2.1]; exact congrArg (fun idx => ds[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_two]
      rw [hdi.2.2.1]; exact congrArg (fun idx => ds[idx]!) (by omega)
    · dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
      rw [hdi.2.2.2]; exact congrArg (fun idx => ds[idx]!) (by omega)
  have hall := eq_of_eq_off_dep_and_sum_zero (allInactive modelPivot g)
    modelPivot hpv_in fE fM hoff hfE_sum hfM_sum
  intro i
  simpa [fE, fM, TracePhysP.physEquiv.symm_apply_apply] using hall (TracePhysP.physEquiv i)

end PTOP.R2L.Glue
