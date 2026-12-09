import PlatformWord
import CpAlignSlicerPVSim
import AspisHonestIdentifyW6

/-!
# CpAlign Stage 15b-1: Sumcheck Sample-Sum & Lagrange Interpolation (`CpAlignSemInterp`)

Pure model-to-model algebraic lemmas split out from `CpAlignSemRounds` and stated
polymorphically in `{K : Type} [Field K] (e : K ≃+* MF)` so there is NEVER any
`Field QM31Exact` vs `Field FieldInstance54.QM31` instance-unification timeout:
1. `sampleSum_eq_cube`: `RustSumcheckW6.sampleSum` = `EarlyRows.cube`.
2. `interp_eq_interpolate23`: `RustSumcheckW6.interp` = `ComposeArithmetic23P.interpolate23`
   (Lagrange uniqueness on the 28 distinct nodes `0..27`).
3. `round_eq_interpolate23` & `rustSem_round_eq_of_oracle_eq`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Polynomial
open AspisV8R15.ExactTowerBase
open AspisRefine AspisRefine.IdentifyW6
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.EarlyRows PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native ManySpend.Quick

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

theorem pvG_nodes_eq' : pvG.nodes = RustSumcheckW6.node (K := MF) := by
  funext i; unfold RustSumcheckW6.node; rfl

attribute [local irreducible] pvG

private theorem bsum_eq_cube {K : Type} [Field K] :
    ∀ (m : Nat) (f : (Fin m → K) → K) (g : List K → K)
      (hfg : ∀ v : Fin m → K, f v = g (List.ofFn v)),
      R0P.Sumcheck.bsum m f = cube m g
  | 0, f, g, hfg => by
      simp only [R0P.Sumcheck.bsum, cube]
      exact (hfg Fin.elim0).trans (by rw [List.ofFn_zero])
  | m + 1, f, g, hfg => by
      simp only [R0P.Sumcheck.bsum, cube]
      refine congrArg₂ HAdd.hAdd ?_ ?_
      · exact bsum_eq_cube m (fun v => f (Fin.cons 0 v)) (fun s => g (0 :: s))
          (fun v => (hfg (Fin.cons 0 v)).trans (by rw [List.ofFn_succ]; simp))
      · exact bsum_eq_cube m (fun v => f (Fin.cons 1 v)) (fun s => g (1 :: s))
          (fun v => (hfg (Fin.cons 1 v)).trans (by rw [List.ofFn_succ]; simp))

/-- **Stage 15b (Sample Sum = Cube)**: G32's `RustSumcheckW6.sampleSum` equals PVSim's
`EarlyRows.cube` at every round `j : Fin 10` and sample `s`, polymorphic in `[Field K]`. -/
theorem sampleSum_eq_cube {K : Type} [Field K] (e : K ≃+* MF)
    (O_g : (Fin 10 → K) → K) (O_p : List MF → MF)
    (hO : ∀ pt : Fin 10 → K,
      e (O_g pt) = O_p (List.ofFn (fun i => e (pt i))))
    (alpha : Fin 10 → K) (j : Fin 10) (s : K) :
    e (RustSumcheckW6.sampleSum O_g alpha j.val s) =
      cube (9 - j.val) (fun suf =>
        O_p ((List.ofFn (fun i : Fin j.val => e (alpha ⟨i.val, by omega⟩))) ++
          e s :: suf)) := by
  rw [RustSumcheckW6.sampleSum_bsum]
  have hmap : ∀ (m : Nat) (f : (Fin m → K) → K),
      e (R0P.Sumcheck.bsum m f) =
        R0P.Sumcheck.bsum m (fun v => e (f (fun i => e.symm (v i)))) := by
    intro m
    induction m with
    | zero =>
      intro f; simp only [R0P.Sumcheck.bsum]
      exact congrArg e (congrArg f (funext fun i => i.elim0))
    | succ m ih =>
      intro f; simp only [R0P.Sumcheck.bsum, map_add, ih]
      refine congrArg₂ HAdd.hAdd ?_ ?_ <;>
      · refine congrArg (R0P.Sumcheck.bsum m) (funext fun v =>
          congrArg e (congrArg f (funext fun i => ?_)))
        refine Fin.cases ?_ (fun k => ?_) i
        · simp
        · simp
  rw [hmap]
  refine bsum_eq_cube (9 - j.val) _ _ (fun v => ?_)
  rw [hO]
  refine congrArg O_p ?_
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp only [List.getElem_ofFn]
  unfold RustSumcheckW6.glue
  by_cases hlt : i < j.val
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left (by simp [hlt])]
    simp
  · by_cases heq : i = j.val
    · simp only [heq, ↓reduceIte]
      rw [List.getElem_append_right (by simp [heq])]
      simp [heq]
    · simp only [hlt, heq, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega)]
      have hlen : (List.ofFn (fun k : Fin j.val => e (alpha ⟨k.val, by omega⟩))).length = j.val :=
        List.length_ofFn
      have hpos : i - (List.ofFn (fun k : Fin j.val => e (alpha ⟨k.val, by omega⟩))).length =
          (i - j.val - 1) + 1 := by rw [hlen]; omega
      simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn]
      unfold RustSumcheckW6.ext0
      have hlt2 : i - j.val - 1 < 9 - j.val := by
        simp only [List.length_ofFn] at hi1; omega
      simp only [hlt2, ↓reduceDIte, RingEquiv.apply_symm_apply]

private theorem wireValues23_coeffWire {K : Type} [Field K] (p : Polynomial K) (k : Fin 28) :
    wireValues23 (coeffWire p) k = p.coeff k.val := by
  unfold wireValues23 coeffWire
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rcases k with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp only [show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega, ↓reduceIte]
    rfl

/-- Exact equality between G32's `RustSumcheckW6.interp` and PVSim's `interpolate23`
(Lagrange uniqueness on the 28 distinct nodes `0..27`), polymorphic in `[Field K]`. -/
theorem interp_eq_interpolate23 {K : Type} [Field K] (e : K ≃+* MF)
    (v : Fin 28 → K) (k : Fin 28) :
    e ((RustSumcheckW6.interp v).coeff k.val) =
      MRep (interpolate23 pvG MRep (fun s => MRep.symm (e (v s))) k) := by
  have hn : Function.Injective (RustSumcheckW6.node (K := MF)) := by
    intro a b hab
    apply Fin.ext
    have h1 : (a.val : ZMod AspisCircleGroupOrder.P) = (b.val : ZMod AspisCircleGroupOrder.P) := by
      have hre := congrArg (fun z : MF => z.re.re) hab
      simpa [RustSumcheckW6.node] using hre
    have hv := congrArg ZMod.val h1
    simp only [ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a.val < AspisCircleGroupOrder.P by have := a.isLt; unfold AspisCircleGroupOrder.P; omega),
      Nat.mod_eq_of_lt (show b.val < AspisCircleGroupOrder.P by have := b.isLt; unfold AspisCircleGroupOrder.P; omega)] at hv
    exact hv
  have hnodes : pvG.nodes = RustSumcheckW6.node (K := MF) := pvG_nodes_eq'
  let pG : Polynomial MF := (RustSumcheckW6.interp v).map e.toRingHom
  let pP : Polynomial MF := Lagrange.interpolate Finset.univ pvG.nodes (fun s => MRep (MRep.symm (e (v s))))
  have hpG_deg : pG.natDegree ≤ 27 :=
    Polynomial.natDegree_map_le.trans (RustSumcheckW6.interp_natDegree v)
  have hpP_deg : pP.natDegree ≤ 27 := by
    have hlt := Lagrange.degree_interpolate_lt (r := fun s => MRep (MRep.symm (e (v s))))
      (s := Finset.univ) (v := pvG.nodes) (by rw [hnodes]; exact hn.injOn)
    have hnat : pP.natDegree < Fintype.card (Fin 28) := by
      by_cases h0 : pP = 0
      · rw [h0, Polynomial.natDegree_zero]; simp
      · have hd := Polynomial.degree_eq_natDegree h0
        rw [hd] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    rw [Fintype.card_fin] at hnat
    omega
  have hp_eq : pG = pP := by
    have hlhs : ∀ s : Fin 28, pG.eval (RustSumcheckW6.node s) = e (v s) := by
      intro s
      dsimp only [pG]
      rw [← RustSumcheckW6.map_node e.toRingHom s, Polynomial.eval_map,
          Polynomial.eval₂_at_apply, RustSumcheckW6.interp_eval]
      · rfl
      · intro a b hab; exact hn (by
          rw [← RustSumcheckW6.map_node e.toRingHom a,
              ← RustSumcheckW6.map_node e.toRingHom b, hab])
    have hrhs : ∀ s : Fin 28, pP.eval (RustSumcheckW6.node s) = e (v s) := by
      intro s
      dsimp only [pP]
      rw [← hnodes, Lagrange.eval_interpolate_at_node _ (by rw [hnodes]; exact hn.injOn) (Finset.mem_univ s),
          Equiv.apply_symm_apply]
    by_contra hne
    have hsub_ne : pG - pP ≠ 0 := sub_ne_zero.mpr hne
    have hdeg : (pG - pP).natDegree ≤ 27 :=
      (Polynomial.natDegree_sub_le pG pP).trans (max_le hpG_deg hpP_deg)
    have hsub_roots : Finset.univ.image (RustSumcheckW6.node (K := MF)) ⊆ (pG - pP).roots.toFinset := by
      intro y hy
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hlhs s, hrhs s, sub_self]
    have hcard1 : 28 ≤ (pG - pP).roots.toFinset.card := by
      have := Finset.card_le_card hsub_roots
      rwa [Finset.card_image_of_injective _ hn, Finset.card_fin] at this
    have hcard2 : (pG - pP).roots.toFinset.card ≤ (pG - pP).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    omega
  unfold interpolate23
  rw [Equiv.apply_symm_apply, wireValues23_coeffWire]
  have hc : pG.coeff k.val = pP.coeff k.val := congrArg (fun p : Polynomial MF => p.coeff k.val) hp_eq
  rw [Polynomial.coeff_map] at hc
  exact hc

/-- Generic round-polynomial equality, polymorphic in `[Field K]` so it applies directly
to `RustSem.round` without unifying `QM31Exact` vs `FieldInstance54.QM31` field instances! -/
theorem round_eq_interpolate23 {K : Type} [Field K] (e : K ≃+* MF)
    (O_g : (Fin 10 → K) → K) (O_p : List MF → MF)
    (hO : ∀ pt : Fin 10 → K,
      e (O_g pt) = O_p (List.ofFn (fun i => e (pt i))))
    (alpha : Fin 10 → K) (j : Fin 10) (k : Fin 28) :
    e ((RustSumcheckW6.interp (fun s : Fin 28 =>
        RustSumcheckW6.sampleSum O_g alpha j.val (RustSumcheckW6.node s))).coeff k.val) =
      MRep (interpolate23 pvG MRep
        (fun s : Fin 28 => MRep.symm (cube (9 - j.val) (fun suf =>
          O_p ((List.ofFn (fun i : Fin j.val => e (alpha ⟨i.val, by omega⟩))) ++
            pvG.nodes s :: suf)))) k) := by
  rw [interp_eq_interpolate23 e]
  refine congrArg (fun f => MRep (interpolate23 pvG MRep f k))
    (funext fun s => congrArg MRep.symm ?_)
  have hss := sampleSum_eq_cube e O_g O_p hO alpha j (RustSumcheckW6.node s)
  have hnode : e (RustSumcheckW6.node (K := K) s) = pvG.nodes s := by
    rw [pvG_nodes_eq']
    exact RustSumcheckW6.map_node e.toRingHom s
  rw [hnode] at hss
  exact hss

/-- Uniqueness of degree-≤-27 interpolation: for ANY polynomial `p : Polynomial QM31Exact`
with `p.natDegree ≤ 27` matching `v` at `RustSumcheckW6.node 0..27`, its coefficients equal
PVSim's `interpolate23`! Completely independent of which `Field QM31Exact` instance built `p`. -/
theorem poly_eq_interpolate23 (p : Polynomial QM31Exact) (v : Fin 28 → QM31Exact)
    (hdeg : p.natDegree ≤ 27)
    (heval : ∀ s : Fin 28, p.eval (RustSumcheckW6.node s) = v s)
    (k : Fin 28) :
    qm31Equiv.symm (p.coeff k.val) =
      MRep (interpolate23 pvG MRep (fun s => MRep.symm (qm31Equiv.symm (v s))) k) := by
  have hn : Function.Injective (RustSumcheckW6.node (K := MF)) := by
    intro a b hab
    apply Fin.ext
    have h1 : (a.val : ZMod AspisCircleGroupOrder.P) = (b.val : ZMod AspisCircleGroupOrder.P) := by
      have hre := congrArg (fun z : MF => z.re.re) hab
      simpa [RustSumcheckW6.node] using hre
    have hv := congrArg ZMod.val h1
    simp only [ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a.val < AspisCircleGroupOrder.P by have := a.isLt; unfold AspisCircleGroupOrder.P; omega),
      Nat.mod_eq_of_lt (show b.val < AspisCircleGroupOrder.P by have := b.isLt; unfold AspisCircleGroupOrder.P; omega)] at hv
    exact hv
  have hnodes : pvG.nodes = RustSumcheckW6.node (K := MF) := pvG_nodes_eq'
  let pG : Polynomial MF := p.map qm31Equiv.symm.toRingHom
  let pP : Polynomial MF := Lagrange.interpolate Finset.univ pvG.nodes (fun s => MRep (MRep.symm (qm31Equiv.symm (v s))))
  have hpG_deg : pG.natDegree ≤ 27 := Polynomial.natDegree_map_le.trans hdeg
  have hpP_deg : pP.natDegree ≤ 27 := by
    have hlt := Lagrange.degree_interpolate_lt (r := fun s => MRep (MRep.symm (qm31Equiv.symm (v s))))
      (s := Finset.univ) (v := pvG.nodes) (by rw [hnodes]; exact hn.injOn)
    have hnat : pP.natDegree < Fintype.card (Fin 28) := by
      by_cases h0 : pP = 0
      · rw [h0, Polynomial.natDegree_zero]; simp
      · have hd := Polynomial.degree_eq_natDegree h0
        rw [hd] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    rw [Fintype.card_fin] at hnat
    omega
  have hp_eq : pG = pP := by
    have hlhs : ∀ s : Fin 28, pG.eval (RustSumcheckW6.node s) = qm31Equiv.symm (v s) := by
      intro s
      dsimp only [pG]
      rw [← RustSumcheckW6.map_node qm31Equiv.symm.toRingHom s, Polynomial.eval_map,
          Polynomial.eval₂_at_apply, heval s]
      rfl
    have hrhs : ∀ s : Fin 28, pP.eval (RustSumcheckW6.node s) = qm31Equiv.symm (v s) := by
      intro s
      dsimp only [pP]
      rw [← hnodes, Lagrange.eval_interpolate_at_node _ (by rw [hnodes]; exact hn.injOn) (Finset.mem_univ s),
          Equiv.apply_symm_apply]
    by_contra hne
    have hsub_ne : pG - pP ≠ 0 := sub_ne_zero.mpr hne
    have hdeg' : (pG - pP).natDegree ≤ 27 :=
      (Polynomial.natDegree_sub_le pG pP).trans (max_le hpG_deg hpP_deg)
    have hsub_roots : Finset.univ.image (RustSumcheckW6.node (K := MF)) ⊆ (pG - pP).roots.toFinset := by
      intro y hy
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hlhs s, hrhs s, sub_self]
    have hcard1 : 28 ≤ (pG - pP).roots.toFinset.card := by
      have := Finset.card_le_card hsub_roots
      rwa [Finset.card_image_of_injective _ hn, Finset.card_fin] at this
    have hcard2 : (pG - pP).roots.toFinset.card ≤ (pG - pP).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    omega
  unfold interpolate23
  rw [Equiv.apply_symm_apply, wireValues23_coeffWire]
  have hc : pG.coeff k.val = pP.coeff k.val := congrArg (fun p : Polynomial MF => p.coeff k.val) hp_eq
  rw [Polynomial.coeff_map] at hc
  exact hc

/-- Instance-agnostic round-polynomial equality: given ANY `p : Polynomial QM31Exact` of degree ≤ 27
whose evaluations at `RustSumcheckW6.node s` equal `sampleSum O_g alpha j (node s)`, its
coefficients equal PVSim's `interpolate23` over `cube (9 - j)` of `O_p`. -/
theorem round_eq_interpolate23_of_poly
    (p : Polynomial QM31Exact)
    (O_g : (Fin 10 → QM31Exact) → QM31Exact) (O_p : List MF → MF)
    (hO : ∀ pt : Fin 10 → QM31Exact,
      qm31Equiv.symm (O_g pt) = O_p (List.ofFn (fun i => qm31Equiv.symm (pt i))))
    (alpha : Fin 10 → QM31Exact) (j : Fin 10)
    (hdeg : p.natDegree ≤ 27)
    (heval : ∀ s : Fin 28, p.eval (RustSumcheckW6.node s) =
      RustSumcheckW6.sampleSum O_g alpha j.val (RustSumcheckW6.node s))
    (k : Fin 28) :
    qm31Equiv.symm (p.coeff k.val) =
      MRep (interpolate23 pvG MRep
        (fun s : Fin 28 => MRep.symm (cube (9 - j.val) (fun suf =>
          O_p ((List.ofFn (fun i : Fin j.val => qm31Equiv.symm (alpha ⟨i.val, by omega⟩))) ++
            pvG.nodes s :: suf)))) k) := by
  rw [poly_eq_interpolate23 p (fun s => RustSumcheckW6.sampleSum O_g alpha j.val (RustSumcheckW6.node s)) hdeg heval k]
  refine congrArg (fun f => MRep (interpolate23 pvG MRep f k))
    (funext fun s => congrArg MRep.symm ?_)
  have hss := sampleSum_eq_cube qm31Equiv.symm O_g O_p hO alpha j (RustSumcheckW6.node s)
  have hnode : qm31Equiv.symm (RustSumcheckW6.node (K := QM31Exact) s) = pvG.nodes s := by
    rw [pvG_nodes_eq']
    exact RustSumcheckW6.map_node qm31Equiv.symm.toRingHom s
  rw [hnode] at hss
  exact hss

end CpAlign
end
