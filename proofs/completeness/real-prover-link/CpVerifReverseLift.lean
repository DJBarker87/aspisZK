import PlatformWord
import CpLinkVerifyFinalParts

/-! # Reverse Cross-Emission Lifting Infrastructure & Diff-Free Stage Reverses (`AspisX1` → `ProverAspis`)

Provides the dual `RevLiftOkWith` / `RevLiftOk` combinators (mirroring `CpLinkVerifyLift`),
reverse loop induction (`loop_map_ok_rev` and `RevLiftOkWith.loop` via `loop.fixpoint_induct`
and `itree_admissible_ok`), reverse field-arithmetic bridges, and the missing `AspisX1` → `ProverAspis`
direction for the three diff-free loop stages of `verify_hooked`:
- Stage 2: `x1_canonical_scan_ok_implies_pa`
- Stage 4: `x1_queryGeometry_for_range_ok_implies_pa`
- Stage 10: `x1_merged_merkle_ok_implies_pa`

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge

/-! ## 1. Reverse Loop Induction & `RevLiftOkWith` Combinators -/

def mapCF2 {α₁ α₂ β₁ β₂ : Type} (fa : α₁ → α₂) (fb : β₁ → β₂) :
    ControlFlow α₁ β₁ → ControlFlow α₂ β₂
  | .cont a => .cont (fa a)
  | .done b => .done (fb b)

theorem mapRes_id {α : Type} (r : Result α) : mapRes id r = r := by
  unfold mapRes
  cases r with
  | ret a => simp only [bind_ok, id]
  | vis i k => obtain ⟨e, he⟩ := result_vis_eq_fail i k; rw [he]; simp only [bind_fail]
  | div => simp only [bind_div]

theorem eq_ok_of_mapRes_ok {α β : Type} {f : α → β} {r : Result α} {b : β}
    (h : mapRes f r = ok b) : ∃ a, r = ok a ∧ f a = b := by
  unfold mapRes at h
  obtain ⟨a, ha, hfb⟩ := res_bind_eq_ok h
  exact ⟨a, ha, Result.ok_injective hfb⟩

theorem loop_map_ok_rev {α β₁ β₂ : Type} (g : β₁ → β₂)
    (f₁ : α → Result (ControlFlow α β₁)) (f₂ : α → Result (ControlFlow α β₂))
    (hstep : ∀ a, f₂ a = mapRes (mapCF g) (f₁ a)) :
    ∀ a b₂, loop f₂ a = ok b₂ → ∃ b₁, loop f₁ a = ok b₁ ∧ g b₁ = b₂ := by
  apply loop.fixpoint_induct (body := f₂)
    (motive := fun F => ∀ a b₂, F a = ok b₂ → ∃ b₁, loop f₁ a = ok b₁ ∧ g b₁ = b₂)
  · exact itree_admissible_ok (fun a b₂ => ∃ b₁, loop f₁ a = ok b₁ ∧ g b₁ = b₂)
  · intro F ih a b₂ h
    obtain ⟨cf₂, hcf₂, hcont⟩ := res_bind_eq_ok h
    rw [hstep a] at hcf₂
    obtain ⟨cf₁, hcf₁, hmap⟩ := eq_ok_of_mapRes_ok hcf₂
    cases cf₁ with
    | cont a' =>
      subst hmap
      simp only [mapCF, bind_ok] at hcont
      obtain ⟨b₁, hb₁, hgb⟩ := ih a' b₂ hcont
      refine ⟨b₁, ?_, hgb⟩
      rw [loop.eq_1, hcf₁, bind_ok]; exact hb₁
    | done b₁ =>
      subst hmap
      simp only [mapCF, bind_ok] at hcont
      refine ⟨b₁, ?_, Result.ok_injective hcont⟩
      rw [loop.eq_1, hcf₁, bind_ok]

/-- Reverse result-level lifting relation (`AspisX1` → `ProverAspis`):
whenever `r2` succeeds with `b`, `r1` succeeds with some canonical `a` translating to `b`. -/
def RevLiftOkWith {α β : Type _} (tr : α → β) (P : α → Prop)
    (r1 : Result α) (r2 : Result β) : Prop :=
  ∀ b, r2 = ok b → ∃ a, r1 = ok a ∧ tr a = b ∧ P a

abbrev RevLiftOk {α β : Type _} [HasTr α β] [HasCanon α]
    (r1 : Result α) (r2 : Result β) : Prop :=
  RevLiftOkWith HasTr.tr HasCanon.canon r1 r2

theorem RevLiftOkWith.ok {α β : Type _} {tr : α → β} {P : α → Prop} {a : α} {b : β}
    (htr : tr a = b) (hp : P a) :
    RevLiftOkWith tr P (Result.ok a) (Result.ok b) := by
  intro b' hb'
  cases Result.ok_injective hb'
  exact ⟨a, rfl, htr, hp⟩

theorem RevLiftOkWith.of_eq {α : Type _} {r1 r2 : Result α} (h : r1 = r2) :
    RevLiftOkWith id (fun _ => True) r1 r2 := by
  intro b hb; exact ⟨b, h.trans hb, rfl, trivial⟩

theorem RevLiftOkWith.of_mapRes {α β : Type _} {tr : α → β} {P : α → Prop}
    {r1 : Result α} {r2 : Result β}
    (heq : r2 = mapRes tr r1) (hP : ∀ a, r1 = Result.ok a → P a) :
    RevLiftOkWith tr P r1 r2 := by
  intro b hb
  rw [heq] at hb
  obtain ⟨a, ha, htr⟩ := eq_ok_of_mapRes_ok hb
  exact ⟨a, ha, htr, hP a ha⟩

/-- Any forward `LiftOkWith` whose PA side is total immediately yields `RevLiftOkWith`! -/
theorem RevLiftOkWith.of_lift_total {α β : Type _} {tr : α → β} {P : α → Prop}
    {r1 : Result α} {r2 : Result β}
    (hl : LiftOkWith tr P r1 r2) (ht : ∃ a, r1 = Result.ok a) :
    RevLiftOkWith tr P r1 r2 := by
  intro b hb
  obtain ⟨a, ha⟩ := ht
  obtain ⟨hr2, hp⟩ := hl a ha
  exact ⟨a, ha, Result.ok_injective (hr2.symm.trans hb), hp⟩

theorem RevLiftOkWith.bind {α₁ α₂ β₁ β₂ : Type}
    {tr1 : α₁ → α₂} {P1 : α₁ → Prop} {tr2 : β₁ → β₂} {P2 : β₁ → Prop}
    {r1 : Result α₁} {r2 : Result α₂}
    {k1 : α₁ → Result β₁} {k2 : α₂ → Result β₂}
    (h1 : RevLiftOkWith tr1 P1 r1 r2)
    (h2 : ∀ a, P1 a → RevLiftOkWith tr2 P2 (k1 a) (k2 (tr1 a))) :
    RevLiftOkWith tr2 P2 (Aeneas.Std.bind r1 k1) (Aeneas.Std.bind r2 k2) := by
  intro b hb
  obtain ⟨a2, ha2, hk2⟩ := res_bind_eq_ok hb
  obtain ⟨a1, ha1, htr1, hp1⟩ := h1 a2 ha2
  subst htr1
  obtain ⟨b1, hb1, htr2, hp2⟩ := h2 a1 hp1 b hk2
  exact ⟨b1, by rw [ha1, bind_ok, hb1], htr2, hp2⟩

theorem RevLiftOkWith.bind_eq {α β₁ β₂ : Type}
    {tr2 : β₁ → β₂} {P2 : β₁ → Prop}
    {r : Result α} {k1 : α → Result β₁} {k2 : α → Result β₂}
    (h : ∀ a, RevLiftOkWith tr2 P2 (k1 a) (k2 a)) :
    RevLiftOkWith tr2 P2 (Aeneas.Std.bind r k1) (Aeneas.Std.bind r k2) :=
  RevLiftOkWith.bind (RevLiftOkWith.of_eq rfl) (fun a _ => h a)

theorem RevLiftOkWith.ite {α β : Type _} {tr : α → β} {P : α → Prop}
    {c : Prop} [Decidable c] {t1 e1 : Result α} {t2 e2 : Result β}
    (ht : c → RevLiftOkWith tr P t1 t2)
    (he : ¬c → RevLiftOkWith tr P e1 e2) :
    RevLiftOkWith tr P (if c then t1 else e1) (if c then t2 else e2) := by
  split_ifs with hc
  · exact ht hc
  · exact he hc

theorem RevLiftOkWith.loop {α₁ α₂ β₁ β₂ : Type}
    (trS : α₁ → α₂) (trR : β₁ → β₂) (PS : α₁ → Prop) (PR : β₁ → Prop)
    {f1 : α₁ → Result (ControlFlow α₁ β₁)} {f2 : α₂ → Result (ControlFlow α₂ β₂)}
    (hbody : ∀ s1, PS s1 →
      RevLiftOkWith (mapCF2 trS trR)
        (fun cf => match cf with | .cont s' => PS s' | .done r => PR r)
        (f1 s1) (f2 (trS s1))) :
    ∀ s1, PS s1 → RevLiftOkWith trR PR (Aeneas.Std.loop f1 s1) (Aeneas.Std.loop f2 (trS s1)) := by
  have hind : ∀ s2 b2, Aeneas.Std.loop f2 s2 = Result.ok b2 →
      ∀ s1, PS s1 → trS s1 = s2 → ∃ b1, Aeneas.Std.loop f1 s1 = Result.ok b1 ∧ trR b1 = b2 ∧ PR b1 := by
    apply Aeneas.Std.loop.fixpoint_induct (body := f2)
      (motive := fun F => ∀ s2 b2, F s2 = Result.ok b2 →
        ∀ s1, PS s1 → trS s1 = s2 → ∃ b1, Aeneas.Std.loop f1 s1 = Result.ok b1 ∧ trR b1 = b2 ∧ PR b1)
    · exact itree_admissible_ok (fun s2 b2 =>
        ∀ s1, PS s1 → trS s1 = s2 → ∃ b1, Aeneas.Std.loop f1 s1 = Result.ok b1 ∧ trR b1 = b2 ∧ PR b1)
    · intro F ih s2 b2 h s1 hs1 htr
      subst htr
      obtain ⟨cf2, hcf2, hcont⟩ := res_bind_eq_ok h
      obtain ⟨cf1, hcf1, hmap, hpcf1⟩ := hbody s1 hs1 cf2 hcf2
      cases cf1 with
      | cont s1' =>
        subst hmap
        simp only [mapCF2, bind_ok] at hcont
        obtain ⟨b1, hb1, htrb, hpr⟩ := ih (trS s1') b2 hcont s1' hpcf1 rfl
        refine ⟨b1, ?_, htrb, hpr⟩
        rw [Aeneas.Std.loop.eq_1, hcf1, bind_ok]; exact hb1
      | done b1 =>
        subst hmap
        simp only [mapCF2, bind_ok] at hcont
        refine ⟨b1, ?_, Result.ok_injective hcont, hpcf1⟩
        rw [Aeneas.Std.loop.eq_1, hcf1, bind_ok]
  intro s1 hs1 b2 hb2
  exact hind (trS s1) b2 hb2 s1 hs1 rfl

theorem RevLiftOk.try_branch {α β ε₁ ε₂ : Type _}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂]
    (r : core.result.Result α ε₁) (hr : HasCanon.canon r) :
    RevLiftOk (core.result.Result.Insts.CoreOpsTry.branch r)
      (core.result.Result.Insts.CoreOpsTry.branch (HasTr.tr r)) := by
  cases r with
  | Ok a =>
    intro b hb
    refine ⟨.Continue a, rfl, ?_, hr⟩
    simpa [HasTr.tr, mapCoreResult, mapOpsCF, core.result.Result.Insts.CoreOpsTry.branch] using (Result.ok_injective hb)
  | Err e =>
    intro b hb
    refine ⟨.Break (.Err e), rfl, ?_, trivial⟩
    simpa [HasTr.tr, mapCoreResult, mapOpsCF, core.result.Result.Insts.CoreOpsTry.branch] using (Result.ok_injective hb)

theorem RevLiftOk.from_residual {α β ε₁ ε₂ : Type _}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂] [HasCanon ε₁]
    (res : core.result.Result Never ε₁) :
    RevLiftOk (α := core.result.Result α ε₁) (β := core.result.Result β ε₂)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame ε₁) res)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β (core.convert.FromSame ε₂) (HasTr.tr res)) := by
  cases res with
  | Ok x => cases x
  | Err e =>
    intro b hb
    refine ⟨.Err e, ?_, ?_, trivial⟩
    · unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        core.convert.FromSame core.convert.FromSame.from
      simp [bind_ok]
    · simp only [HasTr.tr, mapCoreResult,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok] at hb
      exact Result.ok_injective hb

private theorem fail_ne_ok_r {α : Type _} {e : Error} {x : α} (h : (fail e : Result α) = Result.ok x) : False := by
  have hwp : (fail e : Result α) ⦃ fun _ => True ⦄ := h ▸ (Aeneas.Std.WP.spec_ok x).mpr trivial
  simp [Aeneas.Std.WP.spec_fail] at hwp

private theorem array_ext_val_r {α : Type _} {n : Usize} {a b : Array α n} (h : a.val = b.val) : a = b :=
  array_eq_of_val_eq_l h

theorem RevLiftOk.array_index_usize {α β : Type _} {N : Usize}
    [HasTr α β] [HasCanon α]
    (a : Array α N) (i : Usize) (ha : HasCanon.canon a) :
    RevLiftOk (Array.index_usize a i) (Array.index_usize (mapArray HasTr.tr a) i) := by
  intro b hb
  by_cases hi : i.val < N.val
  · have hpa : Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
      unfold Array.index_usize
      simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by rw [a.property]; exact hi)]
    obtain ⟨hx1, hc⟩ := LiftOk.array_index_usize a i ha _ hpa
    exact ⟨_, hpa, Result.ok_injective (hx1.symm.trans hb), hc⟩
  · have hx1 : Array.index_usize (mapArray HasTr.tr a) i = fail .arrayOutOfBounds := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_none (by rw [(mapArray HasTr.tr a).property]; omega)]
    rw [hx1] at hb; exact False.elim (fail_ne_ok_r hb)

theorem RevLiftOk.array_update {α β : Type _} {N : Usize}
    [HasTr α β] [HasCanon α]
    (a : Array α N) (i : Usize) (x : α) (ha : HasCanon.canon a) (hx : HasCanon.canon x) :
    RevLiftOk (Array.update a i x) (Array.update (mapArray HasTr.tr a) i (HasTr.tr x)) := by
  intro b hb
  by_cases hi : i.val < N.val
  · have hpa : Array.update a i x = Result.ok (a.set i x) := by
      unfold Array.update
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by rw [a.property]; exact hi)]; rfl
    obtain ⟨hx1, hc⟩ := LiftOk.array_update a i x ha hx _ hpa
    exact ⟨_, hpa, Result.ok_injective (hx1.symm.trans hb), hc⟩
  · have hx1 : Array.update (mapArray HasTr.tr a) i (HasTr.tr x) = fail .arrayOutOfBounds := by
      unfold Array.update
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_none (by rw [(mapArray HasTr.tr a).property]; omega)]
    rw [hx1] at hb; exact False.elim (fail_ne_ok_r hb)

theorem RevLiftOk.slice_index_usize {α β : Type _}
    [HasTr α β] [HasCanon α]
    (s : Slice α) (i : Usize) (hs : HasCanon.canon s) :
    RevLiftOk (Slice.index_usize s i) (Slice.index_usize (mapSlice HasTr.tr s) i) := by
  intro b hb
  by_cases hi : i.val < s.val.length
  · have hpa : Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
      unfold Slice.index_usize
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
    obtain ⟨hx1, hc⟩ := LiftOk.slice_index_usize s i hs _ hpa
    exact ⟨_, hpa, Result.ok_injective (hx1.symm.trans hb), hc⟩
  · have hx1 : Slice.index_usize (mapSlice HasTr.tr s) i = fail .arrayOutOfBounds := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_none (by simp [mapSlice]; omega)]
    rw [hx1] at hb; exact False.elim (fail_ne_ok_r hb)

theorem RevLiftOk.lift_to_slice {α β : Type _} {N : Usize}
    [HasTr α β] [HasCanon α]
    (a : Array α N) (ha : HasCanon.canon a) :
    RevLiftOk (Aeneas.Std.lift (Array.to_slice a))
      (Aeneas.Std.lift (Array.to_slice (mapArray HasTr.tr a))) := by
  apply RevLiftOkWith.of_lift_total (LiftOk.lift_to_slice a ha) ⟨Array.to_slice a, rfl⟩

theorem RevLiftOk.loop {α β γ δ : Type} [HasTr α β] [HasCanon α] [HasTr γ δ] [HasCanon γ]
    {f1 : α → Result (ControlFlow α γ)} {f2 : β → Result (ControlFlow β δ)}
    (hbody : ∀ s, HasCanon.canon s →
      RevLiftOkWith (mapCF2 HasTr.tr HasTr.tr)
        (fun cf => match cf with | .cont s' => HasCanon.canon s' | .done r => HasCanon.canon r)
        (f1 s) (f2 (HasTr.tr s)))
    (s0 : α) (hs0 : HasCanon.canon s0) :
    RevLiftOk (Aeneas.Std.loop f1 s0) (Aeneas.Std.loop f2 (HasTr.tr s0)) :=
  RevLiftOkWith.loop HasTr.tr HasTr.tr HasCanon.canon HasCanon.canon hbody s0 hs0

theorem RevLiftOk.array_index_mut_usize {α β γ δ : Type} {N : Usize}
    [HasTr α β] [HasCanon α] [HasTr γ δ] [HasCanon γ]
    (a : Array α N) (i : Usize)
    {k1 : α × (α → Array α N) → Result γ}
    {k2 : β × (β → Array β N) → Result δ}
    (ha : HasCanon.canon a)
    (hk : ∀ x (b1 : α → Array α N) (b2 : β → Array β N),
      HasCanon.canon x →
      (∀ y, HasCanon.canon y → HasTr.tr (b1 y) = b2 (HasTr.tr y) ∧ HasCanon.canon (b1 y)) →
      RevLiftOk (k1 (x, b1)) (k2 (HasTr.tr x, b2))) :
    RevLiftOk (Aeneas.Std.bind (Array.index_mut_usize a i) k1)
              (Aeneas.Std.bind (Array.index_mut_usize (HasTr.tr a) i) k2) := by
  intro d hd
  obtain ⟨⟨x2, b2⟩, hmut2, hkd⟩ := res_bind_eq_ok hd
  unfold Array.index_mut_usize at hmut2
  obtain ⟨x2', hx2', hret2⟩ := res_bind_eq_ok hmut2
  have hpeq2 : (x2', (HasTr.tr a).set i) = (x2, b2) := ok_inj_l hret2
  cases hpeq2
  obtain ⟨x1, hx1, htrx, hx1_c⟩ := RevLiftOk.array_index_usize a i ha x2 hx2'
  subst htrx
  have hm1 : Array.index_mut_usize a i = ok (x1, a.set i) := by
    unfold Array.index_mut_usize
    simp only [hx1, bind_tc_ok]
  have hback : ∀ y, HasCanon.canon y →
      HasTr.tr (a.set i y) = (HasTr.tr a).set i (HasTr.tr y) ∧ HasCanon.canon (a.set i y) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · apply array_ext_val_r
      change (mapArray HasTr.tr (a.set i y)).val = ((mapArray HasTr.tr a).set i (HasTr.tr y)).val
      rw [mapArray_val, Array.set_val_eq, Array.set_val_eq, mapArray_val, List.map_set]
    · intro z hz
      rw [Array.set_val_eq, List.mem_iff_getElem] at hz
      obtain ⟨k, hk, hkz⟩ := hz
      by_cases hik : k = i.val
      · subst hik; rw [List.getElem_set_self] at hkz; exact hkz ▸ hy
      · rw [List.getElem_set_ne (Ne.symm hik)] at hkz
        exact hkz ▸ ha _ (List.getElem_mem _)
  obtain ⟨c1, hc1, htrc, hc1_c⟩ := hk x1 (a.set i) ((HasTr.tr a).set i) hx1_c hback d hkd
  exact ⟨c1, by rw [hm1, bind_ok, hc1], htrc, hc1_c⟩

private theorem ofFnM_rev {T1 T2 F1 F2 : Type}
    (trT : T1 → T2) (PT : T1 → Prop) (trF : F1 → F2) (PF : F1 → Prop) :
    ∀ {n : Nat} (fm1 : Fin n → StateT F1 Result T1) (fm2 : Fin n → StateT F2 Result T2),
    (∀ i g, PF g →
      RevLiftOkWith (fun p => (trT p.1, trF p.2)) (fun p => PT p.1 ∧ PF p.2)
        ((fm1 i).run g) ((fm2 i).run (trF g))) →
    ∀ g, PF g →
      RevLiftOkWith (fun p => (p.1.map trT, trF p.2))
        (fun p => (∀ x ∈ p.1.toList, PT x) ∧ PF p.2)
        ((Vector.ofFnM fm1).run g) ((Vector.ofFnM fm2).run (trF g))
  | 0, fm1, fm2, _, g, hg => by
    intro p hp
    simp only [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq] at hp ⊢
    cases ok_inj_l hp
    exact ⟨(#v[], g), rfl, by simp, fun x hx => by simp at hx, hg⟩
  | k + 1, fm1, fm2, hfm, g, hg => by
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq]
    apply RevLiftOkWith.bind
      (ofFnM_rev trT PT trF PF (fun i => fm1 i.castSucc) (fun i => fm2 i.castSucc)
        (fun i => hfm i.castSucc) g hg)
    intro ⟨vs, g1⟩ ⟨hvs, hg1⟩
    apply RevLiftOkWith.bind (hfm (Fin.last k) g1 hg1)
    intro ⟨v, g2⟩ ⟨hv, hg2⟩
    simp only [StateT.run_pure, pure_tc_eq]
    intro p hp
    cases ok_inj_l hp
    refine ⟨(vs.push v, g2), rfl, ?_, ?_, hg2⟩
    · dsimp only; congr 1
      apply Vector.ext; intro j hj
      by_cases hjk : j < k
      · simp [Vector.getElem_push_lt hjk]
      · have hjeq : j = k := by omega
        subst hjeq; simp
    · intro x hx
      rw [Vector.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx1 | rfl
      · exact hvs x hx1
      · exact hv

theorem RevLiftOk.array_from_fn {T1 T2 F1 F2 : Type} (N : Usize)
    [HasTr T1 T2] [HasCanon T1] [HasTr F1 F2] [HasCanon F1]
    (inst1 : core.ops.function.FnMut F1 Usize T1)
    (inst2 : core.ops.function.FnMut F2 Usize T2)
    (hcall : ∀ g (i : Usize), HasCanon.canon g →
      RevLiftOk (inst1.call_mut g i) (inst2.call_mut (HasTr.tr g) i))
    (f : F1) (hf : HasCanon.canon f) :
    RevLiftOk (core.array.from_fn N inst1 f)
              (core.array.from_fn N inst2 (HasTr.tr f)) := by
  unfold core.array.from_fn
  simp only [bind_tc_eq]
  apply RevLiftOkWith.bind
    (ofFnM_rev HasTr.tr HasCanon.canon HasTr.tr HasCanon.canon
      (fun i g => inst1.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
      (fun i g => inst2.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
      (fun i g hg => hcall g _ hg) f hf)
  intro ⟨vs, g'⟩ ⟨hvs, _⟩
  intro arr harr
  cases ok_inj_l harr
  refine ⟨Array.from vs.toList (by simp), rfl, ?_, ?_⟩
  · apply array_ext_val_r
    change (mapArray HasTr.tr (Array.from vs.toList _)).val = (Array.from (vs.map HasTr.tr).toList _).val
    rw [mapArray_val, Array.from_val, Array.from_val, Vector.toList_map]
  · intro x hx
    rw [Array.from_val] at hx
    exact hvs x hx

/-! ## 2. Reverse Field & Fast-Pairing Bridges (`AspisX1` → `ProverAspis`) -/

theorem m31_add_rev (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.add a b)
      (AspisX1.aspis_core.field.M31.add a b) := by
  obtain ⟨z, hz, _⟩ := PVQM31.m31_add_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (m31_add_lift a b ha hb) ⟨z, hz⟩

theorem m31_sub_rev (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.sub a b)
      (AspisX1.aspis_core.field.M31.sub a b) := by
  obtain ⟨z, hz, _⟩ := PVQM31.m31_sub_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (m31_sub_lift a b ha hb) ⟨z, hz⟩

theorem m31_mul_rev (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.mul a b)
      (AspisX1.aspis_core.field.M31.mul a b) := by
  obtain ⟨z, hz, _⟩ := PVQM31.m31_mul_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (m31_mul_lift a b ha hb) ⟨z, hz⟩

theorem m31_double_rev (a : U32) (ha : PVQM31.CanonM31 a) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.double a)
      (AspisX1.aspis_core.field.M31.double a) := by
  obtain ⟨z, hz, _⟩ := PVQM31.m31_add_refines a a ha ha
  exact RevLiftOkWith.of_lift_total (m31_double_lift a ha) ⟨z, by unfold ProverAspis.aspis_core.field.M31.double; exact hz⟩

theorem cm31_add_rev (a b : ProverAspis.aspis_core.field.CM31)
    (ha : PVQM31.CanonCM31 a) (hb : PVQM31.CanonCM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.add a b)
      (AspisX1.aspis_core.field.CM31.add (trCM31 a) (trCM31 b)) := by
  obtain ⟨z, hz, _⟩ := PVQM31.cm31_add_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (cm31_add_lift a b ha hb) ⟨z, hz⟩

theorem cm31_sub_rev (a b : ProverAspis.aspis_core.field.CM31)
    (ha : PVQM31.CanonCM31 a) (hb : PVQM31.CanonCM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.sub a b)
      (AspisX1.aspis_core.field.CM31.sub (trCM31 a) (trCM31 b)) := by
  obtain ⟨z, hz, _⟩ := PVQM31.cm31_sub_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (cm31_sub_lift a b ha hb) ⟨z, hz⟩

theorem qm31_add_rev (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.add a b)
      (AspisX1.aspis_core.field.QM31.add (trQM31 a) (trQM31 b)) := by
  obtain ⟨z, hz, _⟩ := PVQM31.qm31_add_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (qm31_add_lift a b ha hb) ⟨z, hz⟩

theorem qm31_sub_rev (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.sub a b)
      (AspisX1.aspis_core.field.QM31.sub (trQM31 a) (trQM31 b)) := by
  obtain ⟨z, hz, _⟩ := PVQM31.qm31_sub_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (qm31_sub_lift a b ha hb) ⟨z, hz⟩

theorem qm31_mul_m31_rev (a : ProverAspis.aspis_core.field.QM31) (s : U32)
    (ha : PVQM31.CanonQM31 a) (hs : PVQM31.CanonM31 s) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.mul_m31 a s)
      (AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 a) s) := by
  obtain ⟨z, hz, _⟩ := PVQM31.qm31_mul_m31_refines a s ha hs
  exact RevLiftOkWith.of_lift_total (qm31_mul_m31_lift a s ha hs) ⟨z, hz⟩

theorem qm31_mul_rev (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.mul a b)
      (AspisX1.aspis_core.field.QM31.mul (trQM31 a) (trQM31 b)) := by
  obtain ⟨z, hz, _⟩ := PVQM31.qm31_mul_refines a b ha hb
  exact RevLiftOkWith.of_lift_total (qm31_mul_lift a b ha hb) ⟨z, hz⟩

theorem qm31_square_rev (a : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.square a)
      (AspisX1.aspis_core.field.QM31.square (trQM31 a)) := by
  obtain ⟨z, hz, _, _⟩ := pa_qm31_square_eq_x1 a ha
  exact RevLiftOkWith.of_lift_total (qm31_square_lift a ha) ⟨z, hz⟩

theorem wide_from_qm31_rev (q : ProverAspis.aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.from_qm31 q)
      (AspisX1.aspis_core.field.wide_exact.WideExact.from_qm31 (trQM31 q)) :=
  RevLiftOkWith.of_mapRes (pa_wide_from_qm31_eq_x1 q) (fun w hw => (wide_from_qm31_lift q hq w hw).2)

theorem wide_add_rev (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.add a b)
      (AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact a) (trWideExact b)) :=
  RevLiftOkWith.of_mapRes (pa_wide_add_eq_x1 a b) (fun w hw => (wide_add_lift a b ha hb w hw).2)

theorem wide_sub_rev (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.sub a b)
      (AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact a) (trWideExact b)) :=
  RevLiftOkWith.of_mapRes (pa_wide_sub_eq_x1 a b) (fun w hw => (wide_sub_lift a b ha hb w hw).2)

theorem wide_mul_m31_rev (a : ProverAspis.aspis_core.field.wide_exact.WideExact) (s : U32)
    (ha : CanonWide a) (hs : PVQM31.CanonM31 s) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 a s)
      (AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 (trWideExact a) s) :=
  RevLiftOkWith.of_mapRes (pa_wide_mul_m31_eq_x1 a s) (fun w hw => (wide_mul_m31_lift a s ha hs w hw).2)

theorem wide_mul_qm31_rev (a : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (s : ProverAspis.aspis_core.field.QM31)
    (ha : CanonWide a) (hs : PVQM31.CanonQM31 s) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul_qm31 a s)
      (AspisX1.aspis_core.field.wide_exact.WideExact.mul_qm31 (trWideExact a) (trQM31 s)) := by
  obtain ⟨w, hw, _, _⟩ := pa_wide_mul_qm31_eq_x1 a s ha hs
  exact RevLiftOkWith.of_lift_total (wide_mul_qm31_lift a s ha hs) ⟨w, hw⟩

theorem wide_mul_rev (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul a b)
      (AspisX1.aspis_core.field.wide_exact.WideExact.mul (trWideExact a) (trWideExact b)) := by
  obtain ⟨w, hw_pa, _, _⟩ := pa_wide_mul_eq_x1 a b ha hb
  exact RevLiftOkWith.of_lift_total (wide_mul_lift a b ha hb) ⟨w, hw_pa⟩

theorem cm31_new_rev (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.new a b)
      (AspisX1.aspis_core.field.CM31.new a b) := by
  unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  exact RevLiftOkWith.ok (a := (⟨a, b⟩ : ProverAspis.aspis_core.field.CM31)) rfl ⟨ha, hb⟩

theorem wide_from_le_bytes_rev (bytes : Slice U8) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes)
      (AspisX1.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes) := by
  intro o2 ho2
  rw [eq_WideExact_from_le_bytes] at ho2
  obtain ⟨o1, ho1, hmap⟩ := eq_ok_of_mapRes_ok ho2
  refine ⟨o1, ho1, hmap, ?_⟩
  cases o1 with
  | none => trivial
  | some w => exact pa_wide_from_le_bytes_canon bytes w ho1

theorem transcript_resume_rev {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (st : Array U8 32#usize) :
    RevLiftOkWith (trTranscript h2) (fun t => t.hash = h1)
      (ProverAspis.transcript.Transcript.resume d1 h1 st)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.resume d2 h2 st) := by
  intro t2 ht2
  have h2eq := ok_inj_l ht2
  subst h2eq
  exact ⟨⟨st, h1⟩, rfl, rfl, rfl⟩

theorem transcript_absorb_rev {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    RevLiftOkWith (trTranscript h2) (fun t' => t'.hash = h1)
      (ProverAspis.transcript.Transcript.absorb d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.absorb d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.absorb
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.absorb
  dsimp only [trTranscript]
  rw [ht]
  intro t2 ht2
  simp only [Aeneas.Std.lift, bind_ok] at ht2 ⊢
  obtain ⟨a1, ha1, hret⟩ := res_bind_eq_ok ht2
  rw [← hd.digest_eq] at ha1
  have h2eq := ok_inj_l hret
  subst h2eq
  exact ⟨⟨a1, h1⟩, by rw [ha1, bind_ok], rfl, rfl⟩

theorem transcript_block_rev {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    RevLiftOkWith (fun p => (p.1, trTranscript h2 p.2)) (fun p => p.2.hash = h1)
      (ProverAspis.transcript.Transcript.block d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.block d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.block
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.block
  apply RevLiftOkWith.bind (transcript_absorb_rev d1 d2 h1 h2 hd t ht row payload)
  intro t1 ht1
  dsimp only [trTranscript]
  rw [ht1]
  intro pair hpair
  simp only [Aeneas.Std.lift, bind_ok] at hpair ⊢
  obtain ⟨blk, hblk, hpair⟩ := res_bind_eq_ok hpair
  rw [← hd.digest_eq] at hblk
  obtain ⟨a, ha, hpair⟩ := res_bind_eq_ok hpair
  rw [← hd.digest_eq] at ha
  have heq := ok_inj_l hpair
  subst heq
  exact ⟨(blk, ⟨a, h1⟩), by rw [hblk, bind_ok, ha, bind_ok], rfl, rfl⟩

theorem sampler_qm31_sample_rev (block : Array U8 32#usize) :
    RevLiftOk (ProverAspis.sampler.qm31_sample block)
      (AspisX1.aspis_r1_cost_probe.sampler.qm31_sample block) := by
  intro q2 hq2
  have hpa_ex : ∃ q1, ProverAspis.sampler.qm31_sample block = ok q1 := by
    unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_sample at hq2
    obtain ⟨d, hd, _⟩ := res_bind_eq_ok hq2
    have hd_pa : ProverAspis.sampler.qm31_digits block = ok d := by
      rw [← sampler_qm31_digits_eq]; exact hd
    unfold ProverAspis.sampler.qm31_sample ProverAspis.aspis_core.field.CM31.new
    rw [hd_pa, bind_ok]
    have hi0 : Array.index_usize d 0#usize = ok (d.val[0]'(by rw [d.property]; decide)) := by simp [Array.index_usize]
    have hi1 : Array.index_usize d 1#usize = ok (d.val[1]'(by rw [d.property]; decide)) := by simp [Array.index_usize]
    have hi2 : Array.index_usize d 2#usize = ok (d.val[2]'(by rw [d.property]; decide)) := by simp [Array.index_usize]
    have hi3 : Array.index_usize d 3#usize = ok (d.val[3]'(by rw [d.property]; decide)) := by simp [Array.index_usize]
    simp only [hi0, hi1, hi2, hi3, bind_ok]
    exact ⟨_, rfl⟩
  exact RevLiftOkWith.of_lift_total (sampler_qm31_sample_lift block) hpa_ex q2 hq2

theorem transcript_scalar_k_rev {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    RevLiftOkWith (fun p => (trQM31 p.1, trTranscript h2 p.2))
      (fun p => PVQM31.CanonQM31 p.1 ∧ p.2.hash = h1)
      (ProverAspis.transcript.Transcript.scalar_k d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.scalar_k
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k
  apply RevLiftOkWith.bind (transcript_block_rev d1 d2 h1 h2 hd t ht row payload)
  intro ⟨blk, t1⟩ ht1
  apply RevLiftOkWith.bind (sampler_qm31_sample_rev blk)
  intro out hout
  simp only [Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind (wide_from_qm31_rev out hout)
  intro we _
  unfold ProverAspis.trace.value AspisX1.aspis_r1_cost_probe.trace.value
  simp only [bind_ok]
  exact RevLiftOkWith.ok (a := (out, t1)) rfl ⟨hout, ht1⟩

theorem claims_bytes_rev (claim rhs2 : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    RevLiftOkWith id (fun _ => True)
      (ProverAspis.verifier.candidate.one_tx.claims_bytes claim rhs2)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes
        (trWideExact claim) (trWideExact rhs2)) :=
  RevLiftOkWith.of_eq (CpLink.pa_claims_bytes_eq_x1 claim rhs2)

theorem pa_fast_dot_push_rev (d : ProverAspis.fast_pairing.canonical.Dot)
    (x y : Array U32 4#usize) :
    RevLiftOk (ProverAspis.fast_pairing.canonical.Dot.push d x y)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push (HasTr.tr d) x y) := by
  unfold ProverAspis.fast_pairing.canonical.Dot.push
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push
  rw [← pa_fast_pairing_raw_eq_x1]
  apply RevLiftOkWith.bind_eq; intro raw
  unfold ProverAspis.fast_pairing.canonical.Dot.push_loop
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), d) ⟨trivial, trivial⟩
  intro ⟨it1, d1⟩ _
  unfold ProverAspis.fast_pairing.canonical.Dot.push_loop.body
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body
  dsimp only [HasTr.tr, trFastDot]
  apply RevLiftOkWith.bind_eq; intro ⟨o, it2⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done d1) rfl trivial
  | some j =>
    apply RevLiftOkWith.bind_eq; intro i
    apply RevLiftOkWith.bind_eq; intro i1
    simp only [Aeneas.Std.lift, bind_ok, ← pa_fast_pairing_P_eq_x1]
    apply RevLiftOkWith.bind_eq; intro a
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it2, (⟨a⟩ : ProverAspis.fast_pairing.canonical.Dot)))
      rfl ⟨trivial, trivial⟩

theorem pa_eby_new_rev :
    RevLiftOk ProverAspis.fast_pairing.EbyKDot.new
      AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new := by
  have hpa : ∃ d, ProverAspis.fast_pairing.EbyKDot.new = ok d := by
    unfold ProverAspis.fast_pairing.EbyKDot.new ProverAspis.fast_pairing.canonical.Dot.new
    simp only [bind_ok]; exact ⟨_, rfl⟩
  exact RevLiftOkWith.of_lift_total pa_eby_new_lift hpa

theorem pa_eby_push_rev (d : ProverAspis.fast_pairing.EbyKDot)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (k : ProverAspis.aspis_core.field.QM31) :
    RevLiftOk (ProverAspis.fast_pairing.EbyKDot.push d w k)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.push (HasTr.tr d) (HasTr.tr w) (HasTr.tr k)) := by
  unfold ProverAspis.fast_pairing.EbyKDot.push AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.push
  dsimp only [HasTr.tr, trEbyKDot]
  rw [← pa_fast_pairing_MAX_TERMS_eq_x1]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok (a := (core.result.Result.Err (), d)) rfl ⟨trivial, trivial⟩
  · intro _
    rw [← pa_fast_pairing_from_wide_eq_x1]
    apply RevLiftOkWith.bind_eq; intro a
    apply RevLiftOkWith.bind_eq; intro v0
    apply RevLiftOkWith.bind_eq; intro v1
    rw [← pa_fast_pairing_checked_q_eq_x1]
    apply RevLiftOkWith.bind_eq; intro r
    apply RevLiftOkWith.bind_eq; intro cf
    cases cf with
    | Continue val =>
      apply RevLiftOkWith.bind (pa_fast_dot_push_rev d.c0 v0 val); intro c0' _
      apply RevLiftOkWith.bind (pa_fast_dot_push_rev d.c1 v1 val); intro c1' _
      simp only [Aeneas.Std.lift, bind_ok]
      exact RevLiftOkWith.ok
        (a := (core.result.Result.Ok (), (⟨c0', c1', Std.Usize.wrapping_add d.count 1#usize⟩ : ProverAspis.fast_pairing.EbyKDot)))
        rfl ⟨trivial, trivial⟩
    | Break residual =>
      apply RevLiftOkWith.bind_eq; intro r1
      intro p hp
      cases ok_inj_l hp
      exact ⟨(r1, d), rfl, by cases r1 <;> rfl, by cases r1 <;> exact trivial, trivial⟩

theorem pa_eby_finish_rev (d : ProverAspis.fast_pairing.EbyKDot) :
    RevLiftOk (ProverAspis.fast_pairing.EbyKDot.finish d)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (HasTr.tr d)) := by
  have hmap : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (trEbyKDot d) =
      mapRes trWideExact (ProverAspis.fast_pairing.EbyKDot.finish d) := by
    unfold AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish
      ProverAspis.fast_pairing.EbyKDot.finish trEbyKDot
    dsimp only
    simp only [pa_fast_dot_finish_eq_x1, mapRes_bind]
    congr 1; funext q
    unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs
      ProverAspis.fast_pairing.canonical.Q.limbs
    simp only [mapRes_bind, pa_wide_from_limbs_eq_x1, mapRes_bind_left]
    congr 1; funext a; congr 1; funext a1; congr 1; funext b; congr 1; funext c
    congr 1; funext d0; congr 1; funext q1; congr 1; funext a2; congr 1; funext e
    congr 1; funext f; congr 1; funext g; congr 1; funext h
    congr 1; funext o
    cases o with
    | none => unfold core.option.Option.unwrap; simp [mapRes]
    | some v => unfold core.option.Option.unwrap; simp [mapRes_ok]
  exact RevLiftOkWith.of_mapRes hmap (fun w hw => (pa_eby_finish_lift d w hw).2)

theorem pa_kby_new_rev :
    RevLiftOk ProverAspis.fast_pairing.KbyKDot.new
      AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.new := by
  have hpa : ∃ d, ProverAspis.fast_pairing.KbyKDot.new = ok d := by
    unfold ProverAspis.fast_pairing.KbyKDot.new ProverAspis.fast_pairing.canonical.Dot.new
    simp only [bind_ok]; exact ⟨_, rfl⟩
  exact RevLiftOkWith.of_lift_total pa_kby_new_lift hpa

theorem pa_kby_push_rev (d : ProverAspis.fast_pairing.KbyKDot)
    (l r : ProverAspis.aspis_core.field.QM31) :
    RevLiftOk (ProverAspis.fast_pairing.KbyKDot.push d l r)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.push (HasTr.tr d) (HasTr.tr l) (HasTr.tr r)) := by
  unfold ProverAspis.fast_pairing.KbyKDot.push AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.push
  dsimp only [HasTr.tr, trKbyKDot]
  rw [← pa_fast_pairing_MAX_TERMS_eq_x1]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok (a := (core.result.Result.Err (), d)) rfl ⟨trivial, trivial⟩
  · intro _
    rw [← pa_fast_pairing_checked_q_eq_x1, ← pa_fast_pairing_checked_q_eq_x1]
    apply RevLiftOkWith.bind_eq; intro r0
    apply RevLiftOkWith.bind_eq; intro cf0
    cases cf0 with
    | Continue val0 =>
      apply RevLiftOkWith.bind_eq; intro r1
      apply RevLiftOkWith.bind_eq; intro cf1
      cases cf1 with
      | Continue val1 =>
        apply RevLiftOkWith.bind (pa_fast_dot_push_rev d.dot val0 val1); intro d1 _
        simp only [Aeneas.Std.lift, bind_ok]
        exact RevLiftOkWith.ok
          (a := (core.result.Result.Ok (), (⟨d1, Std.Usize.wrapping_add d.count 1#usize⟩ : ProverAspis.fast_pairing.KbyKDot)))
          rfl ⟨trivial, trivial⟩
      | Break res1 =>
        apply RevLiftOkWith.bind_eq; intro r2
        intro p hp
        cases ok_inj_l hp
        exact ⟨(r2, d), rfl, by cases r2 <;> rfl, by cases r2 <;> exact trivial, trivial⟩
    | Break res0 =>
      apply RevLiftOkWith.bind_eq; intro r1
      intro p hp
      cases ok_inj_l hp
      exact ⟨(r1, d), rfl, by cases r1 <;> rfl, by cases r1 <;> exact trivial, trivial⟩

/-! ## 3. Stage 2 Reverse: `canonical_scan` (`AspisX1` → `ProverAspis`, 0 axioms) -/

private theorem x1_check_values_ok_implies_pa (s : Slice Std.U8)
    (hok : AspisX1.aspis_r1_cost_probe.compact.check_values s = ok (.Ok ())) :
    ProverAspis.compact.check_values s = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.compact.check_values at hok
  unfold ProverAspis.compact.check_values
  obtain ⟨iter, hc, hok⟩ := res_bind_eq_ok hok
  rw [hc, bind_ok]
  unfold AspisX1.aspis_r1_cost_probe.compact.check_values_loop at hok
  unfold ProverAspis.compact.check_values_loop
  obtain ⟨b1, hb1, hmap⟩ := loop_map_ok_rev (mapCoreRes id trCodecError)
    ProverAspis.compact.check_values_loop.body
    AspisX1.aspis_r1_cost_probe.compact.check_values_loop.body
    (fun it => by
      unfold ProverAspis.compact.check_values_loop.body
        AspisX1.aspis_r1_cost_probe.compact.check_values_loop.body
      simp only [eq_QM31_from_le_bytes, mapRes_bind, mapRes_bind_left]
      apply CpLink.VerifyBridge.bind_congr; rintro ⟨o, it1⟩
      cases o with
      | none => change ok _ = mapRes _ (ok _); simp only [mapRes_ok, mapCF, mapCoreRes, id]
      | some c =>
        change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
        simp only [mapRes_bind, mapRes_bind_left]
        apply CpLink.VerifyBridge.bind_congr; intro o1
        cases o1 <;> simp only [Option.map, mapRes_ok, mapCF, mapCoreRes, trCodecError, id])
    iter (.Ok ()) hok
  cases b1 with
  | Ok u => cases u; exact hb1
  | Err e => cases hmap

private theorem x1_echeck_ok_implies_pa (b : Slice Std.U8) (k : Bool)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.echeck b k = ok (.Ok ())) :
    ProverAspis.verifier.echeck b k = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.echeck at hok
  unfold ProverAspis.verifier.echeck
  obtain ⟨iter, hc, hok⟩ := res_bind_eq_ok hok
  rw [hc, bind_ok]
  unfold AspisX1.aspis_r1_cost_probe.verifier.echeck_loop at hok
  unfold ProverAspis.verifier.echeck_loop
  obtain ⟨b1, hb1, hmap⟩ := loop_map_ok_rev (mapCoreRes id trError)
    (ProverAspis.verifier.echeck_loop.body k)
    (AspisX1.aspis_r1_cost_probe.verifier.echeck_loop.body k)
    (fun it => by
      unfold ProverAspis.verifier.echeck_loop.body
        AspisX1.aspis_r1_cost_probe.verifier.echeck_loop.body
      simp only [eq_WideExact_from_le_bytes, mapRes_bind, mapRes_bind_left]
      apply CpLink.VerifyBridge.bind_congr; rintro ⟨o, it1⟩
      cases o with
      | none => change ok _ = mapRes _ (ok _); simp only [mapRes_ok, mapCF, mapCoreRes, id]
      | some c =>
        change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
        simp only [mapRes_bind, mapRes_bind_left]
        apply CpLink.VerifyBridge.bind_congr; intro o1
        cases o1 with
        | none => simp only [Option.map, mapRes_ok, mapCF, mapCoreRes, trError, id]
        | some x =>
          simp only [Option.map, ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c1,
            AspisX1.aspis_core.field.wide_exact.WideExact.impl.c1, trWideExact,
            bind_ok, eq_QM31_ne_zero, mapRes_bind, mapRes_ite, mapRes_ok, mapCF, mapCoreRes, trError, id])
    iter (.Ok ()) hok
  cases b1 with
  | Ok u => cases u; exact hb1
  | Err e => cases hmap

private theorem x1_scan_slot_base_ok_implies_pa (q : Slice Std.U8) (s : Std.Usize)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot_base q s = ok (.Ok ())) :
    ProverAspis.verifier.candidate.scan_slot_base q s = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot_base
    AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot_base_loop at hok
  unfold ProverAspis.verifier.candidate.scan_slot_base
    ProverAspis.verifier.candidate.scan_slot_base_loop
  obtain ⟨b1, hb1, hmap⟩ := loop_map_ok_rev (mapCoreRes id trError)
    (ProverAspis.verifier.candidate.scan_slot_base_loop.body q s)
    (AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot_base_loop.body q s)
    (fun it => by
      unfold ProverAspis.verifier.candidate.scan_slot_base_loop.body
        AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot_base_loop.body
      simp only [eq_aspis_core_field_M31_from_le_bytes, mapRes_bind]
      apply CpLink.VerifyBridge.bind_congr; rintro ⟨o, it1⟩
      cases o with
      | none => change ok _ = mapRes _ (ok _); simp only [mapRes_ok, mapCF, mapCoreRes, id]
      | some c =>
        change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
        simp only [eq_aspis_core_field_M31_from_le_bytes, mapRes_bind]
        apply CpLink.VerifyBridge.bind_congr; intro _; apply CpLink.VerifyBridge.bind_congr; intro _
        apply CpLink.VerifyBridge.bind_congr; intro _; apply CpLink.VerifyBridge.bind_congr; intro _
        apply CpLink.VerifyBridge.bind_congr; intro _; apply CpLink.VerifyBridge.bind_congr; intro _
        apply CpLink.VerifyBridge.bind_congr; intro _; apply CpLink.VerifyBridge.bind_congr; intro _
        apply CpLink.VerifyBridge.bind_congr; intro _; apply CpLink.VerifyBridge.bind_congr; intro _
        apply CpLink.VerifyBridge.bind_congr; intro o1
        cases o1 <;> simp only [mapRes_ok, mapCF, mapCoreRes, trError, id])
    _ (.Ok ()) hok
  cases b1 with
  | Ok u => cases u; exact hb1
  | Err e => cases hmap

private theorem x1_scan_slot_ok_implies_pa (q : Slice Std.U8) (s : Std.Usize)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot q s = ok (.Ok ())) :
    ProverAspis.verifier.candidate.scan_slot q s = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_slot at hok
  unfold ProverAspis.verifier.candidate.scan_slot
  obtain ⟨r, hr, hok⟩ := res_bind_eq_ok hok
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [x1_scan_slot_base_ok_implies_pa q s hr, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨i, hi, hok⟩ := res_bind_eq_ok hok; rw [hi] at hok ⊢; simp only [bind_ok] at hok ⊢
    obtain ⟨i1, hi1, hok⟩ := res_bind_eq_ok hok; rw [hi1, bind_ok]
    obtain ⟨i3, hi3, hok⟩ := res_bind_eq_ok hok; rw [hi3, bind_ok]
    obtain ⟨sl, hsl, hok⟩ := res_bind_eq_ok hok; rw [hsl, bind_ok]
    rw [eq_QM31_from_le_bytes] at hok
    obtain ⟨oq, hoq, hok⟩ := res_bind_eq_ok hok
    obtain ⟨oq1, hoq1, hmap1⟩ := eq_ok_of_mapRes_ok hoq
    rw [hoq1, bind_ok]
    cases oq1 with
    | none => subst hmap1; simp [Option.map] at hok
    | some _ =>
      subst hmap1; simp only [Option.map] at hok ⊢
      obtain ⟨i4, hi4, hok⟩ := res_bind_eq_ok hok; rw [hi4] at hok ⊢; simp only [bind_ok] at hok ⊢
      obtain ⟨i5, hi5, hok⟩ := res_bind_eq_ok hok; rw [hi5] at hok ⊢; simp only [bind_ok] at hok ⊢
      obtain ⟨i8, hi8, hok⟩ := res_bind_eq_ok hok; rw [hi8] at hok ⊢; simp only [bind_ok] at hok ⊢
      obtain ⟨s2, hs2, hok⟩ := res_bind_eq_ok hok; rw [hs2, bind_ok]
      rw [eq_QM31_from_le_bytes] at hok
      obtain ⟨o1, ho1, hok⟩ := res_bind_eq_ok hok
      obtain ⟨o1', ho1', hmap2⟩ := eq_ok_of_mapRes_ok ho1
      rw [ho1', bind_ok]
      cases o1' with
      | none => subst hmap2; simp [Option.map] at hok
      | some _ =>
        subst hmap2; simp only [Option.map] at hok ⊢
        obtain ⟨i14, hi14, hok⟩ := res_bind_eq_ok hok; rw [hi14, bind_ok]
        obtain ⟨s3, hs3, hok⟩ := res_bind_eq_ok hok; rw [hs3, bind_ok]
        rw [eq_QM31_from_le_bytes] at hok
        obtain ⟨o2, ho2, hok⟩ := res_bind_eq_ok hok
        obtain ⟨o2', ho2', hmap3⟩ := eq_ok_of_mapRes_ok ho2
        rw [ho2', bind_ok]
        cases o2' with
        | none => subst hmap3; simp [Option.map] at hok
        | some _ => rfl

private theorem x1_scan_opening_ok_implies_pa (q : Slice Std.U8)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_opening q = ok (.Ok ())) :
    ProverAspis.verifier.candidate.scan_opening q = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.scan_opening at hok
  unfold ProverAspis.verifier.candidate.scan_opening
  obtain ⟨r0, h0, hok⟩ := res_bind_eq_ok hok
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [x1_scan_slot_ok_implies_pa q 0#usize h0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨r1, h1, hok⟩ := res_bind_eq_ok hok
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [x1_scan_slot_ok_implies_pa q 1#usize h1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
      obtain ⟨r2, h2, hok⟩ := res_bind_eq_ok hok
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
      | Ok _ =>
        rw [x1_scan_slot_ok_implies_pa q 2#usize h2, bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
        obtain ⟨r3, h3, hok⟩ := res_bind_eq_ok hok
        cases r3 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
        | Ok _ =>
          rw [x1_scan_slot_ok_implies_pa q 3#usize h3, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
          obtain ⟨sl, hsl, hok⟩ := res_bind_eq_ok hok; rw [hsl, bind_ok]
          exact x1_echeck_ok_implies_pa sl false hok

/-- **Stage 2 Reverse (`canonical_scan`, 0 axioms)**:
`AspisX1...canonical_scan proof = ok (.Ok ())` implies `ProverAspis...canonical_scan proof = ok (.Ok ())`. -/
theorem x1_canonical_scan_ok_implies_pa (proof : Slice Std.U8)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof = ok (.Ok ())) :
    ProverAspis.verifier.candidate.canonical_scan proof = ok (.Ok ()) := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan at hok
  unfold ProverAspis.verifier.candidate.canonical_scan
  simp only [← eq_compact_OFF_Y1, ← eq_compact_OFF_INACTIVE, ← eq_compact_OFF_ROUND0,
    ← eq_compact_OFF_FOLDED_ROOT, ← eq_compact_OFF_ROUND1, ← eq_compact_OFF_OPENINGS,
    ← eq_compact_QUERIES] at hok
  obtain ⟨i, hi, hok⟩ := res_bind_eq_ok hok; rw [hi, bind_ok]
  obtain ⟨i1, hi1, hok⟩ := res_bind_eq_ok hok; rw [hi1, bind_ok]
  obtain ⟨s, hs, hok⟩ := res_bind_eq_ok hok; rw [hs, bind_ok]
  obtain ⟨r, hr, hok⟩ := res_bind_eq_ok hok
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, AspisX1.aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError, AspisX1.aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError.from] at hok
  | Ok _ =>
    rw [x1_check_values_ok_implies_pa s hr, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨i2, hi2, hok⟩ := res_bind_eq_ok hok; rw [hi2, bind_ok]
    obtain ⟨s1, hs1, hok⟩ := res_bind_eq_ok hok; rw [hs1, bind_ok]
    obtain ⟨r1, hr1, hok⟩ := res_bind_eq_ok hok
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [x1_echeck_ok_implies_pa s1 false hr1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
      obtain ⟨i3, hi3, hok⟩ := res_bind_eq_ok hok; rw [hi3, bind_ok]
      obtain ⟨i4, hi4, hok⟩ := res_bind_eq_ok hok; rw [hi4, bind_ok]
      obtain ⟨s2, hs2, hok⟩ := res_bind_eq_ok hok; rw [hs2, bind_ok]
      obtain ⟨r2, hr2, hok⟩ := res_bind_eq_ok hok
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
      | Ok _ =>
        rw [x1_echeck_ok_implies_pa s2 false hr2, bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
        obtain ⟨i5, hi5, hok⟩ := res_bind_eq_ok hok; rw [hi5, bind_ok]
        obtain ⟨i6, hi6, hok⟩ := res_bind_eq_ok hok; rw [hi6, bind_ok]
        obtain ⟨s3, hs3, hok⟩ := res_bind_eq_ok hok; rw [hs3, bind_ok]
        obtain ⟨r3, hr3, hok⟩ := res_bind_eq_ok hok
        cases r3 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
        | Ok _ =>
          rw [x1_echeck_ok_implies_pa s3 false hr3, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
          unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan_loop at hok
          unfold ProverAspis.verifier.candidate.canonical_scan_loop
          have hloop : ∀ it b,
              loop (AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan_loop.body proof) it = ok b →
              b = .Ok () →
              loop (ProverAspis.verifier.candidate.canonical_scan_loop.body proof) it = ok (.Ok ()) := by
            apply loop.fixpoint_induct (body := AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan_loop.body proof)
              (motive := fun F => ∀ it b, F it = ok b → b = .Ok () →
                loop (ProverAspis.verifier.candidate.canonical_scan_loop.body proof) it = ok (.Ok ()))
            · exact itree_admissible_ok (fun it b => b = core.result.Result.Ok () →
                loop (ProverAspis.verifier.candidate.canonical_scan_loop.body proof) it = ok (.Ok ()))
            · intro F ih it b h hb
              subst hb
              obtain ⟨cf, hcf, hcont⟩ := res_bind_eq_ok h
              rw [loop.eq_1]
              unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan_loop.body at hcf
              conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.canonical_scan_loop.body
              obtain ⟨⟨o, it1⟩, hn, hcf⟩ := res_bind_eq_ok hcf
              rw [hn, bind_ok]
              cases o with
              | none =>
                change ok (ControlFlow.done (core.result.Result.Ok ())) = ok cf at hcf
                cases Result.ok_injective hcf
                change Aeneas.Std.bind (ok (ControlFlow.done (core.result.Result.Ok ()))) _ = ok (core.result.Result.Ok ())
                rw [bind_ok]
              | some idx =>
                change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.candidate.opening proof idx) _ = ok cf at hcf
                change Aeneas.Std.bind (Aeneas.Std.bind (ProverAspis.verifier.candidate.opening proof idx) _) _ = _
                simp only [← eq_verifier_candidate_opening] at hcf
                obtain ⟨sl, hsl, hcf⟩ := res_bind_eq_ok hcf
                rw [hsl, bind_ok]
                obtain ⟨rso, hrso, hcf⟩ := res_bind_eq_ok hcf
                cases rso with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcf
                  obtain ⟨resE, hresE, hcf⟩ := res_bind_eq_ok hcf
                  cases Result.ok_injective hcf
                  simp only [bind_ok] at hcont
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hresE
                  subst hresE
                  cases Result.ok_injective hcont
                | Ok _ =>
                  rw [x1_scan_opening_ok_implies_pa sl hrso, bind_ok]
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcf ⊢
                  cases Result.ok_injective hcf
                  simp only [bind_ok] at hcont ⊢
                  exact ih it1 (.Ok ()) hcont rfl
          exact hloop _ (.Ok ()) hok rfl

/-! ## 4. Stage 4 Reverse: `QueryGeometry.for_range` (`AspisX1` → `ProverAspis`, 0 axioms) -/

/-- **Stage 4 Reverse (`QueryGeometry.for_range`, 0 axioms)**:
If `AspisX1...QueryGeometry.for_range` returns `ok (.Ok gx)`, then `ProverAspis...QueryGeometry.for_range`
returns `ok (.Ok gp)` with `trQueryGeometry gp = gx`. -/
theorem x1_queryGeometry_for_range_ok_implies_pa (queries : Array Std.U32 22#usize)
    (start end_ : Std.Usize) (gx : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries start end_ = ok (.Ok gx)) :
    ∃ gp : ProverAspis.verifier.QueryGeometry,
      ProverAspis.verifier.QueryGeometry.for_range queries start end_ = ok (.Ok gp) ∧
      trQueryGeometry gp = gx := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range at hok
  unfold ProverAspis.verifier.QueryGeometry.for_range
  split_ifs at hok ⊢
  · cases Result.ok_injective hok
  · obtain ⟨s, hs, hok⟩ := res_bind_eq_ok hok; rw [hs, bind_ok]
    try dsimp only at hok ⊢
    split_ifs at hok ⊢
    · cases Result.ok_injective hok
    · obtain ⟨i1, h1, hok⟩ := res_bind_eq_ok hok; rw [h1] at hok ⊢; simp only [bind_ok] at hok ⊢
      obtain ⟨i3, h3, hok⟩ := res_bind_eq_ok hok; rw [h3, bind_ok]
      obtain ⟨s1, hs1, hok⟩ := res_bind_eq_ok hok; rw [hs1, bind_ok]
      obtain ⟨iter, hit, hok⟩ := res_bind_eq_ok hok; rw [hit, bind_ok]
      unfold AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop at hok
      unfold ProverAspis.verifier.QueryGeometry.for_range_loop
      obtain ⟨b1, hb1, hmap⟩ := loop_map_ok_rev (mapCoreRes trQueryGeometry trError)
        (fun st => ProverAspis.verifier.QueryGeometry.for_range_loop.body start st.1 st.2.1 st.2.2)
        (fun st => AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body start st.1 st.2.1 st.2.2)
        (fun ⟨it, lz, fl⟩ => by
          unfold ProverAspis.verifier.QueryGeometry.for_range_loop.body
            AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body
          simp only [eq_verifier_batch_prefix_products, eq_verifier_batch_suffix_inverses,
            eq_verifier_group_inverses, eq_FibreIndex_new, eq_fibre_point,
            eq_fast_domain_line_node, eq_aspis_core_field_M31_mul,
            eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_sub,
            eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_ZERO,
            eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq,
            eq_aspis_core_field_M31_Insts_CoreCloneClone,
            mapRes_bind, mapRes_bind_left]
          apply CpLink.VerifyBridge.bind_congr; rintro ⟨o, it1⟩
          cases o with
          | none =>
            change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
            simp only [mapRes_bind, mapRes_ite, mapRes_ok, mapCF, mapCoreRes, trQueryGeometry]
            apply CpLink.VerifyBridge.bind_congr; intro b
            split_ifs
            · rfl
            · apply CpLink.VerifyBridge.bind_congr; rintro ⟨pr, prod⟩
              simp only [← eq_verifier_batch_suffix_inverses, ← eq_verifier_group_inverses]
              change (Aeneas.Std.bind (ProverAspis.verifier.batch_suffix_inverses fl.deref pr.deref prod) fun flat_inverse =>
                Aeneas.Std.bind (ProverAspis.verifier.group_inverses flat_inverse.deref lz.len) fun inverses =>
                  ok (ControlFlow.done (core.result.Result.Ok
                    (AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.mk start inverses lz)))) =
                mapRes (mapCF (mapCoreRes trQueryGeometry trError))
                  (Aeneas.Std.bind (ProverAspis.verifier.batch_suffix_inverses fl.deref pr.deref prod) fun flat_inverse =>
                    Aeneas.Std.bind (ProverAspis.verifier.group_inverses flat_inverse.deref lz.len) fun inverses =>
                      ok (ControlFlow.done (core.result.Result.Ok
                        (ProverAspis.verifier.QueryGeometry.mk start inverses lz))))
              simp only [mapRes_bind, mapRes_ok, mapCF, mapCoreRes, trQueryGeometry]
          | some q =>
            change Aeneas.Std.bind _ _ = mapRes _ (Aeneas.Std.bind _ _)
            simp only [mapRes_bind, mapRes_bind_left]
            apply CpLink.VerifyBridge.bind_congr; intro u; apply CpLink.VerifyBridge.bind_congr; intro r
            cases r with
            | Err e =>
              simp only [mapCoreRes, trR0Error, core.result.Result.map_err,
                ProverAspis.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                ProverAspis.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok, mapRes_bind, mapRes_ok, mapCF, trError]
            | Ok val =>
              simp only [mapCoreRes, id, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, mapRes_bind, mapRes_bind_left]
              apply CpLink.VerifyBridge.bind_congr; intro p; apply CpLink.VerifyBridge.bind_congr; intro i; apply CpLink.VerifyBridge.bind_congr; intro i1; apply CpLink.VerifyBridge.bind_congr; intro r2
              cases r2 with
              | Err e =>
                simp only [mapCoreRes, trR0Error, core.result.Result.map_err,
                  ProverAspis.verifier.QueryGeometry.for_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                  AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                  ProverAspis.verifier.QueryGeometry.for_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                  AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok, mapRes_bind, mapRes_ok, mapCF, trError]
              | Ok val1 =>
                simp only [mapCoreRes, id, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, mapRes_bind, mapRes_bind_left]
                apply CpLink.VerifyBridge.bind_congr; intro lx; apply CpLink.VerifyBridge.bind_congr; intro i2; apply CpLink.VerifyBridge.bind_congr; intro i3; apply CpLink.VerifyBridge.bind_congr; intro r4
                cases r4 with
                | Err e =>
                  simp only [mapCoreRes, trR0Error, core.result.Result.map_err,
                    ProverAspis.verifier.QueryGeometry.for_range.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                    AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                    ProverAspis.verifier.QueryGeometry.for_range.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                    AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok, mapRes_bind, mapRes_ok, mapCF, trError]
                | Ok val2 =>
                  simp only [mapCoreRes, id, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                    mapRes_bind, mapRes_ite, mapRes_ok, mapCF, trError, trPoint])
        _ (.Ok gx) hok
      cases b1 with
      | Ok gp => exact ⟨gp, hb1, by injection hmap⟩
      | Err e => cases hmap

/-! ## 5. Stage 10 Reverse: `merged_merkle` (`AspisX1` → `ProverAspis`) -/

/-- **Stage 10 Reverse (`merged_merkle`)**:
`AspisX1...merged_merkle = ok (.Ok ())` implies `ProverAspis...merged_merkle = ok (.Ok ())`. -/
theorem x1_merged_merkle_ok_implies_pa {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (proof : Slice Std.U8) (p : ProverAspis.verifier.Prepared)
    (folded_root : Array Std.U8 32#usize)
    (hok : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle d2 proof (trPrepared p)
      folded_root h2 = ok (.Ok ())) :
    ProverAspis.verifier.candidate.one_tx.merged_merkle d1 proof p folded_root h1 =
      ok (.Ok ()) := by
  have htree : ∀ keys root tree,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree d2 proof keys root tree h2 = ok (.Ok ()) →
      ProverAspis.verifier.candidate.one_tx.merged_tree d1 proof keys root tree h1 = ok (.Ok ()) := by
    intro keys root tree h
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree at h
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree
    obtain ⟨iter, hiter, h⟩ := res_bind_eq_ok h
    rw [hiter, bind_ok]
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop at h
    unfold ProverAspis.verifier.candidate.one_tx.merged_tree_loop
    obtain ⟨b1, hb1, hmap⟩ := loop_map_ok_rev (mapCoreRes id trError)
      (fun st => ProverAspis.verifier.candidate.one_tx.merged_tree_loop.body d1 proof root tree h1 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun st => AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body d2 proof root tree h2 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun ⟨it, ix, va, dd⟩ => eq_merged_tree_loop_body d1 d2 h1 h2 hd hAny proof root tree it ix va dd)
      _ (.Ok ()) h
    cases b1 with
    | Ok u => cases u; exact hb1
    | Err e => cases hmap
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle at hok
  unfold ProverAspis.verifier.candidate.one_tx.merged_merkle
  simp only [trPrepared, ← eq_verifier_candidate_one_tx_merged_keys] at hok
  obtain ⟨keys0, hk0, hok⟩ := res_bind_eq_ok hok; rw [hk0, bind_ok]
  obtain ⟨a0, ha0, hok⟩ := res_bind_eq_ok hok; rw [ha0, bind_ok]
  obtain ⟨res0, hr0, hok⟩ := res_bind_eq_ok hok
  cases res0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
  | Ok _ =>
    rw [htree keys0 a0 0#usize hr0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
    obtain ⟨a1, ha1, hok⟩ := res_bind_eq_ok hok; rw [ha1, bind_ok]
    obtain ⟨res1, hr1, hok⟩ := res_bind_eq_ok hok
    cases res1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hok
    | Ok _ =>
      rw [htree keys0 a1 1#usize hr1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hok ⊢
      obtain ⟨keys1, hk1, hok⟩ := res_bind_eq_ok hok; rw [hk1, bind_ok]
      exact htree keys1 folded_root 2#usize hok

#print axioms x1_canonical_scan_ok_implies_pa
#print axioms x1_queryGeometry_for_range_ok_implies_pa
#print axioms x1_merged_merkle_ok_implies_pa

end CpVerif.Reverse
end
