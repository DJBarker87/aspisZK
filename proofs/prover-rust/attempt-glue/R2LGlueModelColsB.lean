import R2LGlueModelColsA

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

/-- **4. Mask-only C1 columns (lanes 16..25)**: `mask_only_c1[c]` matches `columnsAt23 ... (16 + c)`. -/
theorem model_mask_only_col_eq {E : Type} [Field E] (platform : I1.PlatformWord64)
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
    (mask_only_c1 : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (hlen : ∀ c, c < 10 → (mask_only_c1[c]!).val.length = 1024)
    (hcan : ∀ c, c < 10 → ∀ r, r < 1024 → CanonM31 (mask_only_c1[c]!).val[r]!)
    (hvals : ∀ c : Fin 10, ∀ r : Fin 1024, r.val ≠ 0 →
      ((mask_only_c1[c.val]!).val[r.val]!).val = ms[3773 + 1024 * c.val + r.val]!)
    (hsum0 : ∀ c, c < 10 →
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (mask_only_c1[c]!))
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO)
    (lambda chi : MF) :
    ∀ c : Fin 10, ∀ i : Fin 1024,
      (((mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          r21 lambda chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv i) := by
  obtain ⟨raw, hparse, hraw1, _⟩ := parseRaw23_of_lists r21 ms ds hms_eq hds_eq hms_len hms_lt hds_len hds_lt
  have hpair : readyPair23 modelPivot g MBase layout MWords MTower r21 =
      (jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1 := by
    simp [readyPair23, readySources23, hparse]
  have hpv_notin : modelPivot ∉ g.inactive := by rw [hg]; exact Finset.notMem_erase _ _
  have hpv_in : modelPivot ∈ allInactive modelPivot g := Finset.mem_insert_self _ _
  intro c
  set fE : (Fin 10 → Bool) → MF := fun r =>
    (((mask_only_c1[c.val]!).val[(TracePhysP.physEquiv.symm r).val]!.val : Nat) : MF)
  set fM : (Fin 10 → Bool) → MF := fun r =>
    columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 lambda chi
      ⟨16 + c.val, by omega⟩ r
  have hfM_eq : fM = balancedAt modelPivot g.inactive
      (fun r => ((readyPair23 modelPivot g MBase layout MWords MTower r21).1.1 c r : MF)) := by
    funext r
    have h16 : 16 ≤ (⟨16 + c.val, by omega⟩ : Fin 29).val ∧ (⟨16 + c.val, by omega⟩ : Fin 29).val < 26 := by
      dsimp; omega
    have hsub : (⟨16 + c.val - 16, by omega⟩ : Fin 10) = c := Fin.ext (by dsimp; omega)
    simp [fM, columnsAt23, sourceColumns, aColumns, bColumns, aLane, balanceColumnsAt, aSource, h16, hsub]
  have hfE_sum : ∑ r ∈ allInactive modelPivot g, fE r = 0 := by
    simpa [fE, alloc.vec.Vec.deref] using inactive_sum_m31_eq_zero_imp_sum platform g hg
      (alloc.vec.Vec.deref (mask_only_c1[c.val]!))
      (by simpa [alloc.vec.Vec.deref] using hlen c.val c.isLt)
      (by simpa [alloc.vec.Vec.deref] using hcan c.val c.isLt) (hsum0 c.val c.isLt)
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
    change (((mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
      (((sourceEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1.1 c r : MBase) : MF)
    rw [a_m23, hphys]
    have hblk := (blocks_values18 (fun t => MWords.decode (raw.1 t))).2.1 (finProdFinEquiv (c, i))
    change (((mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
      (((blocks18 (fun t => MWords.decode (raw.1 t))).2.1 (finProdFinEquiv (c, i)) : MBase) : MF)
    rw [hblk, words_decode_val, hraw1, hvals c i hi_ne0]
    congr 1
    dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
    exact congrArg (fun idx => ms[idx]!) (by omega)
  have hall := eq_of_eq_off_dep_and_sum_zero (allInactive modelPivot g)
    modelPivot hpv_in fE fM hoff hfE_sum hfM_sum
  intro i
  simpa [fE, fM, TracePhysP.physEquiv.symm_apply_apply] using hall (TracePhysP.physEquiv i)

/-- **5. Noised trace C1 columns (lanes 0..15)**: `noised_c1.c1[l]` matches `columnsAt23 ... l`. -/
theorem model_noised_c1_col_eq {E : Type} [Field E] (platform : I1.PlatformWord64)
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (hshape : TraceModelP.PublicShape modelPivot g)
    (compiled : I1.Compilation)
    (pre : Columns MF 10)
    (hpre : ∀ l : Fin 16, ∀ i : Fin 1024,
      pre ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) =
        (((compiled.semantic_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF))
    (index : Nat) (variant : R0P.Variant)
    (r21 : Ready21) (ms ds : List Nat)
    (hms_eq : r21.maskWords = ms) (hds_eq : r21.dWords = ds)
    (hms_len : ms.length = 21345) (hms_lt : ∀ w ∈ ms, w < pM31)
    (hds_len : ds.length = 4096) (hds_lt : ∀ w ∈ ds, w < pM31)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (hlen : ∀ l, l < 16 → (noised_c1.c1[l]!).val.length = 1024)
    (hcan : ∀ l, l < 16 → ∀ r, r < 1024 → CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hunmasked : ∀ l : Fin 16, ∀ r : Fin 1024, r ≠ emittedDepRow l →
      forestCellFreeNat r.val l.val = false →
      (noised_c1.c1[l.val]!).val[r.val]! = (compiled.semantic_c1.c1[l.val]!).val[r.val]!)
    (hmasked : ∀ j : Fin 3773,
      let p := emittedMaskCell j
      p.2 ≠ emittedDepRow p.1 →
      PVQM31.absM31 ((noised_c1.c1[p.1.val]!).val[p.2.val]!) =
        PVQM31.absM31 ((compiled.semantic_c1.c1[p.1.val]!).val[p.2.val]!) +
          (ms[j.val]! : FieldInstance54.M31))
    (hsum0 : ∀ l, l < 16 →
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (noised_c1.c1[l]!))
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO)
    (lambda chi : MF) :
    ∀ l : Fin 16, ∀ i : Fin 1024,
      (((noised_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          r21 lambda chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) := by
  obtain ⟨raw, hparse, hraw1, _⟩ := parseRaw23_of_lists r21 ms ds hms_eq hds_eq hms_len hms_lt hds_len hds_lt
  have hpair : readyPair23 modelPivot g MBase layout MWords MTower r21 =
      (jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1 := by
    simp [readyPair23, readySources23, hparse]
  have hpv_notin : modelPivot ∉ g.inactive := by rw [hg]; exact Finset.notMem_erase _ _
  intro l
  set dep := TraceModelP.depR modelPivot g l
  have hdep_in : dep ∈ allInactive modelPivot g := TraceModelP.dep_in_inactive modelPivot g l
  have hdep_eq : TracePhysP.physEquiv (emittedDepRow l) = dep :=
    emittedDepRow_eq_modelDepR g hg l
  set fE : (Fin 10 → Bool) → MF := fun r =>
    (((noised_c1.c1[l.val]!).val[(TracePhysP.physEquiv.symm r).val]!.val : Nat) : MF)
  set fM : (Fin 10 → Bool) → MF := fun r =>
    columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 lambda chi
      ⟨l.val, by omega⟩ r
  have hfM_sum0 : inactiveLAt modelPivot g.inactive
      (TraceValidityP.adjustedTrace modelPivot g pre ⟨l.val, by omega⟩ +
        ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g)
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2 ⟨l.val, by omega⟩) = 0 := by
    rw [map_add]
    have h1 := TraceValidityP.adjusted_trace_balanced modelPivot g hpv_notin pre l
    have h2 : inactiveLAt modelPivot g.inactive
        (ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g)
          (readyPair23 modelPivot g MBase layout MWords MTower r21).2 ⟨l.val, by omega⟩) = 0 := by
      have htr := ConcreteSources2Pivot.trace_eq modelPivot g MBase
        (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2 l
      have hul : (⟨l.val, by omega⟩ : Fin 29) = uLane ⟨l.val, by omega⟩ := by
        simp [uLane, l.isLt]
      rw [hul, htr]
      rw [ConcreteSources2Pivot.inactive_sum modelPivot g hpv_notin]
      have hsub : (∑ r ∈ allInactive modelPivot g,
          ((balanceAt (allInactive modelPivot g) dep
            (eligibleColumn (TraceModelP.elig modelPivot g l)
              ((readyPair23 modelPivot g MBase layout MWords MTower r21).2.1 l)) r : MBase) : MF)) =
          ((∑ r ∈ allInactive modelPivot g,
            balanceAt (allInactive modelPivot g) dep
              (eligibleColumn (TraceModelP.elig modelPivot g l)
                ((readyPair23 modelPivot g MBase layout MWords MTower r21).2.1 l)) r : MBase) : MF) := by
        exact (map_sum MBase.subtype _ _).symm
      rw [hsub, sum_balanceAt _ _ hdep_in _, ZeroMemClass.coe_zero]
    rw [h1, h2, add_zero]
  have hfM_eq : fM =
      TraceValidityP.adjustedTrace modelPivot g pre ⟨l.val, by omega⟩ +
      ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2 ⟨l.val, by omega⟩ := by
    have hbal := balancedAt_of_inactiveLAt_zero modelPivot g.inactive _ hfM_sum0
    funext r
    have hl26 : (⟨l.val, by omega⟩ : Fin 29) ≠ 26 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hna : aLane (⟨l.val, by omega⟩ : Fin 29) = false := by
      simp [aLane]; omega
    have hcol : fM r = balancedAt modelPivot g.inactive
        (TraceValidityP.adjustedTrace modelPivot g pre ⟨l.val, by omega⟩ +
          ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
            (TraceModelP.depR modelPivot g)
            (readyPair23 modelPivot g MBase layout MWords MTower r21).2 ⟨l.val, by omega⟩) r := by
      simp only [fM, columnsAt23, sourceColumns, Pi.add_apply, aColumns, bColumns, hna,
        Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add, balanceColumnsAt,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact congrArg (fun fn => balancedAt modelPivot g.inactive fn r)
        (funext fun x => by simp only [Pi.add_apply, witnessAt23, hl26, ↓reduceIte])
    rw [hcol, hbal]
  have hfE_sum : ∑ r ∈ allInactive modelPivot g, fE r = 0 := by
    simpa [fE, alloc.vec.Vec.deref] using inactive_sum_m31_eq_zero_imp_sum platform g hg
      (alloc.vec.Vec.deref (noised_c1.c1[l.val]!))
      (by simpa [alloc.vec.Vec.deref] using hlen l.val l.isLt)
      (by simpa [alloc.vec.Vec.deref] using hcan l.val l.isLt) (hsum0 l.val l.isLt)
  have hfM_sum : ∑ r ∈ allInactive modelPivot g, fM r = 0 := by
    rw [← inactiveLAt_eq_sum_allInactive g hg fM, hfM_eq]
    exact hfM_sum0
  have hoff : ∀ r, r ≠ dep → fE r = fM r := by
    intro r hr_ne
    set i := TracePhysP.physEquiv.symm r
    have hr_eq : r = TracePhysP.physEquiv i := (TracePhysP.physEquiv.apply_symm_apply r).symm
    have hi_ne_dep : i ≠ emittedDepRow l := by
      intro heq; apply hr_ne; rw [hr_eq, heq]; exact hdep_eq
    have hr_ne' : r ≠ TraceModelP.depR modelPivot g l := hr_ne
    have hadj : TraceValidityP.adjustedTrace modelPivot g pre ⟨l.val, by omega⟩ r =
        (((compiled.semantic_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF) := by
      have hcol := congrFun (TraceValidityP.adjusted_trace_column modelPivot g pre l) r
      rw [hcol]
      simp only [balanceAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hr_ne', ↓reduceIte]
      rw [hr_eq]
      exact hpre l i
    have hbtr : ConcreteSources2Pivot.bSource2 modelPivot g MBase (TraceModelP.elig modelPivot g)
        (TraceModelP.depR modelPivot g)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2 ⟨l.val, by omega⟩ r =
        if h : r ∈ TraceModelP.elig modelPivot g l then
          ((readyPair23 modelPivot g MBase layout MWords MTower r21).2.1 l ⟨r, h⟩ : MF)
        else 0 := by
      have htr := ConcreteSources2Pivot.trace_eq modelPivot g MBase
        (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g)
        (readyPair23 modelPivot g MBase layout MWords MTower r21).2 l
      have hul : (⟨l.val, by omega⟩ : Fin 29) = uLane ⟨l.val, by omega⟩ := by
        simp [uLane, l.isLt]
      rw [hul, htr]
      simp only [balanceAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hr_ne', ↓reduceIte, eligibleColumn]
      by_cases hel : r ∈ TraceModelP.elig modelPivot g l
      · rw [dif_pos hel, dif_pos hel]
      · rw [dif_neg hel, dif_neg hel, ZeroMemClass.coe_zero]
    rw [hfM_eq, Pi.add_apply, hadj, hbtr]
    by_cases hfree : forestCellFreeNat i.val l.val = true
    · have helig_nat : TraceLinkP.eligible i.val l.val :=
        (forestCellFreeNat_iff_eligible i.val l.val i.isLt l.isLt).mp hfree
      have helig : r ∈ TraceModelP.elig modelPivot g l := by
        rw [hr_eq]
        change TraceModelP.physicalRow i ∈ TraceModelP.elig modelPivot g l
        simp only [TraceModelP.elig, TraceModelP.eligR, Finset.mem_erase]
        refine ⟨by change TracePhysP.physEquiv i ≠ dep; rw [← hr_eq]; exact hr_ne, ?_⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, helig_nat⟩, rfl⟩
      rw [dif_pos helig, hpair]
      have hmem : (l, i) ∈ emittedMaskCellsList :=
        (mem_emittedMaskCellsList_iff (l, i)).mpr hfree
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      let j : Fin 3773 := ⟨idx, by rw [← emittedMaskCellsList_length]; exact hidx_lt⟩
      have hj_eq : emittedMaskCell j = (l, i) := by
        change emittedMaskCellsList[j.val]'(by rw [emittedMaskCellsList_length]; exact j.isLt) = (l, i)
        exact hidx_eq
      have hpos : layout.position ⟨l, ⟨r, Or.inl helig⟩⟩ = j := by
        have hmod := emittedMaskCell_eq_modelMaskCell modelPivot g layout hphys hshape j
        rw [hj_eq] at hmod
        have h1 : (modelMaskCell modelPivot g layout j).1 = l :=
          (congrArg Prod.fst hmod).symm
        have h2 : (modelMaskCell modelPivot g layout j).2 = i :=
          (congrArg Prod.snd hmod).symm
        apply layout.position.symm.injective
        rw [Equiv.symm_apply_apply]
        cases hsym : layout.position.symm j with
        | mk l' r' =>
          dsimp [modelMaskCell] at h1 h2
          rw [hsym] at h1 h2
          dsimp at h1 h2
          have hl' : l' = l := h1
          subst hl'
          have hr' : r'.val = r := by
            rw [hr_eq, ← h2, ← hphys, Equiv.apply_symm_apply]
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hr'.symm))
      have hbval : (((jointEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).1.2.1 l ⟨r, helig⟩ : MBase) : MF) =
          (ms[j.val]! : MF) := by
        change (((sourceEquiv23 modelPivot g (TraceModelP.elig modelPivot g)
          (TraceModelP.depR modelPivot g) MBase layout MWords MTower raw).2.1.1 l ⟨r, helig⟩ : MBase) : MF) = _
        rw [b_trace23, hpos]
        have hblk := (blocks_values18 (fun t => MWords.decode (raw.1 t))).1 j
        change (((blocks18 (fun t => MWords.decode (raw.1 t))).1 j : MBase) : MF) = _
        rw [hblk, words_decode_val, hraw1]
      rw [hbval]
      have hmask_j := hmasked j
      rw [hj_eq] at hmask_j
      have hm31 := hmask_j hi_ne_dep
      change (((noised_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF) = _
      rw [natCast_F_eq_embed, natCast_F_eq_embed, natCast_F_eq_embed, ← map_add]
      exact congrArg FieldInstanceVb.embed hm31
    · have hfree_f : forestCellFreeNat i.val l.val = false :=
        Bool.eq_false_iff.mpr hfree
      have hnot_elig : r ∉ TraceModelP.elig modelPivot g l := by
        intro hel
        rw [hr_eq] at hel
        have hnat : TraceLinkP.eligible i.val l.val := by
          have hmem : TracePhysP.physEquiv i ∈ TraceModelP.eligR g l := (Finset.mem_erase.mp hel).2
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hji : j = i := TracePhysP.physEquiv.injective hjeq
          subst hji
          exact (Finset.mem_filter.mp hj).2
        exact hfree ((forestCellFreeNat_iff_eligible i.val l.val i.isLt l.isLt).mpr hnat)
      rw [dif_neg hnot_elig, add_zero]
      change (((noised_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF) = _
      rw [hunmasked l i hi_ne_dep hfree_f]
  have hall := eq_of_eq_off_dep_and_sum_zero (allInactive modelPivot g)
    dep hdep_in fE fM hoff hfE_sum hfM_sum
  intro i
  simpa [fE, fM, TracePhysP.physEquiv.symm_apply_apply] using hall (TracePhysP.physEquiv i)

end PTOP.R2L.Glue
