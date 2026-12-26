import ArithCommitOod
import ArithGates
import ArithModelBalance
import ArithPublish
import WireAssemblyRefine

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete V2.ZK3.Concrete.Dependence
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer drawAt

private theorem lt30 {α : Type} (a : Array α 30#usize) {n : ℕ} (h : n < 30) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt27 {α : Type} (a : Array α 27#usize) {n : ℕ} (h : n < 27) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt1024 {α : Type} (a : Array α 1024#usize) {n : ℕ} (h : n < 1024) : n < a.val.length :=
  a.property.symm ▸ h

/-! ### 1. `Online.needed` helpers for slots `132..244` -/

private theorem outsideDraw_ne_none_imp {X Y : Type} (m : Finset Y) (g : X → Y) :
    ∀ (n : ℕ) (x : Fin n → X),
      RO.outsideDraw m g n x ≠ none → ∃ k : Fin n, g (x k) ∉ m := by
  intro n
  induction n with
  | zero => intro x h; exact absurd rfl h
  | succ n ih =>
    intro x h
    unfold RO.outsideDraw at h
    by_cases h0 : g (x 0) ∈ m
    · rw [dite_eq_left h0] at h
      obtain ⟨k, hk⟩ := ih (Fin.tail x) h
      exact ⟨k.succ, hk⟩
    · exact ⟨0, h0⟩

theorem needed_lt_221 (w : Coins) (l : Log) (i : Fin 8)
    (hlive : Online.live e₀ w l i)
    (hcirc : circles e₀ (challenges (replies l i)).1.1 ≠ none)
    (t : ℕ) (ht : t < 221) :
    Online.needed e₀ w l i t := by
  refine ⟨hlive, ?_, fun _ => hcirc, fun h => by omega, fun h => by omega⟩
  intro j _
  have hj_ne : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 ((challenges (replies l i)).1.1 j) ≠ none := by
    unfold circles RO.triple at hcirc
    split_ifs at hcirc with h
    · obtain ⟨y, hy⟩ := h
      rw [hy j]; exact Option.some_ne_none _
    · exact absurd rfl hcirc
  obtain ⟨k, hk⟩ := outsideDraw_ne_none_imp Record.excluded (RO.reduce e₀) 16 _ hj_ne
  exact ⟨k, hk⟩

theorem needed_lt_224 (w : Coins) (l : Log) (i : Fin 8)
    (hlive : Online.live e₀ w l i)
    (hcirc : circles e₀ (challenges (replies l i)).1.1 ≠ none)
    (hscan : chooseSet (challenges (replies l i)).1.2 ≠ none)
    (t : ℕ) (ht : t < 224) :
    Online.needed e₀ w l i t := by
  have h0 := needed_lt_221 w l i hlive hcirc 220 (by decide)
  exact ⟨hlive, fun j _ => h0.2.1 j (by omega), fun _ => hcirc, fun _ => hscan, fun h => by omega⟩

/-! ### 2. Weight and folding algebraic identities over `F` and `G` -/

theorem combinedWeightF_eq_dualWeight (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, zs q = ((1 - p.t q ^ 2) / (1 + p.t q ^ 2), 2 * p.t q / (1 + p.t q ^ 2)))
    (j : ℕ) (hj : j < 1024) :
    algebraMap F G (combinedWeightF p.x zs p.kappa j) = dualWeight p j := by
  unfold combinedWeightF dualWeight
  apply congrArg (algebraMap F G)
  rw [Fin.sum_univ_eq_sum_range (fun k => rawWeightF p.x zs k j * p.kappa ^ k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [rawWeightF_eq_concrete_W p zs hzs k j (Finset.mem_range.mp hk) hj, mul_comm]

theorem foldGVal_dualWeight_eq_dual (p : Points) (i : ℕ) :
    foldGVal (dualWeight p) p.alpha true i = Concrete.dual p i := by
  unfold foldGVal Concrete.dual
  simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : (4 - 0) % 4 = 0 := by decide
  have h1 : (4 - 1) % 4 = 3 := by decide
  have h2 : (4 - 2) % 4 = 2 := by decide
  have h3 : (4 - 3) % 4 = 1 := by decide
  rw [h0, h1, h2, h3, div_eq_mul_inv, mul_comm _ (4 : G)⁻¹]
  ring

theorem foldGVal_eq_reduced (p : Points) (q : V G 1024) (i : Fin 256) :
    foldGVal (fun j => if h : j < 1024 then q ⟨j, h⟩ else 0) p.alpha false i.val =
      reduced p q i := by
  unfold foldGVal reduced
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  have h0 : 4 * i.val < 1024 := by omega
  have h1 : 4 * i.val + 1 < 1024 := by omega
  have h2 : 4 * i.val + 2 < 1024 := by omega
  have h3 : 4 * i.val + 3 < 1024 := by omega
  rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
  have e0 : finProdFinEquiv (i, (0 : Fin 4)) = ⟨4 * i.val, h0⟩ := Fin.ext (by simp [finProdFinEquiv])
  have e1 : finProdFinEquiv (i, (1 : Fin 4)) = ⟨4 * i.val + 1, h1⟩ := Fin.ext (by simp [finProdFinEquiv]; omega)
  have e2 : finProdFinEquiv (i, (2 : Fin 4)) = ⟨4 * i.val + 2, h2⟩ := Fin.ext (by simp [finProdFinEquiv]; omega)
  have e3 : finProdFinEquiv (i, (3 : Fin 4)) = ⟨4 * i.val + 3, h3⟩ := Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [e0, e1, e2, e3]
  ring

private theorem tap_index_iff (s t : Fin 4) (d : Fin 7) :
    (s.val + (4 - t.val) % 4 = d.val) ↔
      (s.val ≤ d.val ∧ d.val < s.val + 4 ∧ t.val = (s.val + 8 - d.val) % 4) := by
  revert s t d; decide

private theorem sum_fin4_tap (w : ℕ → G) (s : Fin 4) (d : ℕ) (hd : d < 7) :
    (4 : G)⁻¹ * (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then w t.val else 0) =
      tap w s.val d := by
  unfold tap
  by_cases h : s.val ≤ d ∧ d < s.val + 4
  · rw [ite_eq_left h]
    let t0 : Fin 4 := ⟨(s.val + 8 - d) % 4, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single t0]
    · have hcond : s.val + (4 - t0.val) % 4 = d :=
        (tap_index_iff s t0 ⟨d, hd⟩).mpr ⟨h.1, h.2, rfl⟩
      rw [ite_eq_left hcond, div_eq_mul_inv, mul_comm]
    · intro t _ hne
      rw [ite_eq_right]
      intro hc
      have ht := ((tap_index_iff s t ⟨d, hd⟩).mp hc).2.2
      exact hne (Fin.ext ht)
    · intro hm; exact absurd (Finset.mem_univ t0) hm
  · rw [ite_eq_right h]
    have hz : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then w t.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ite_eq_right fun hc => ?_
      have h' := (tap_index_iff s t ⟨d, hd⟩).mp hc
      exact h ⟨h'.1, h'.2.1⟩
    rw [hz, mul_zero]

private theorem mulVecLin_read (p : Points) (q : V G 1024) (r : ℕ) :
    read r ((unrestricted p).mulVecLin q) = ∑ j : Fin 1024, q j * read r (Matrix.col (unrestricted p) j) := by
  have hdec : (unrestricted p).mulVecLin q = ∑ j : Fin 1024, q j • Matrix.col (unrestricted p) j := by
    funext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, mul_comm]
  rw [hdec, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

private def eq256x4 : Fin 256 × Fin 4 ≃ Fin 1024 :=
  (finProdFinEquiv (m := 256) (n := 4)).trans (finCongr (by decide))

private def eq64x4 : Fin 64 × Fin 4 ≃ Fin 256 :=
  (finProdFinEquiv (m := 64) (n := 4)).trans (finCongr (by decide))

private theorem eq256x4_val (m : Fin 256) (s : Fin 4) : (eq256x4 (m, s)).val = 4 * m.val + s.val := by
  simp [eq256x4, finProdFinEquiv]; omega

private theorem eq64x4_val (m : Fin 64) (s : Fin 4) : (eq64x4 (m, s)).val = 4 * m.val + s.val := by
  simp [eq64x4, finProdFinEquiv]; omega

theorem roundPolyG_eq_read_C (p : Points) (q : V G 1024) (d : ℕ) (hd : d < 7) :
    roundPolyG 256 (fun j => if h : j < 1024 then q ⟨j, h⟩ else 0) (dualWeight p) d =
      read (C d) ((unrestricted p).mulVecLin q) := by
  rw [mulVecLin_read]
  unfold roundPolyG
  rw [← Fin.sum_univ_eq_sum_range (n := 256), Finset.mul_sum]
  have hsum : (∑ j : Fin 1024, q j * read (C d) (Matrix.col (unrestricted p) j)) =
      ∑ m : Fin 256, ∑ s : Fin 4,
        q (eq256x4 (m, s)) * read (C d) (Matrix.col (unrestricted p) (eq256x4 (m, s))) := by
    rw [← Equiv.sum_comp eq256x4, Fintype.sum_prod_type]
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let j := eq256x4 (m, s)
  have hjv : j.val = 4 * m.val + s.val := eq256x4_val m s
  have hdiv : j.val / 4 = m.val := by rw [hjv]; omega
  have hmod : j.val % 4 = s.val := by rw [hjv]; omega
  rw [cEntry p j d hd, hmod]
  have hw0 : w₀ p j = fun h => dualWeight p (4 * m.val + h) := by
    funext h; unfold w₀; rw [hdiv]
  rw [hw0, ← sum_fin4_tap (fun h => dualWeight p (4 * m.val + h)) s d hd]
  have hqj : (if h : 4 * m.val + s.val < 1024 then q ⟨4 * m.val + s.val, h⟩ else 0) = q j := by
    rw [dite_eq_left (by omega : 4 * m.val + s.val < 1024)]
    exact congrArg q (Fin.ext hjv.symm)
  have hpull : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then
      (if h : 4 * m.val + s.val < 1024 then q ⟨4 * m.val + s.val, h⟩ else 0) * dualWeight p (4 * m.val + t.val) else 0) =
      q j * ∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then dualWeight p (4 * m.val + t.val) else 0 := by
    rw [hqj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [hpull]
  ring

theorem roundPolyG_eq_read_E (p : Points) (q : V G 1024) (d : ℕ) (hd : d < 7) :
    roundPolyG 64 (fun i => if h : i < 256 then reduced p q ⟨i, h⟩ else 0) (Concrete.dual p) d =
      read (E d) ((unrestricted p).mulVecLin q) := by
  rw [mulVecLin_read]
  unfold roundPolyG
  rw [← Fin.sum_univ_eq_sum_range (n := 64), Finset.mul_sum]
  have hsplit : (∑ j : Fin 1024, q j * read (E d) (Matrix.col (unrestricted p) j)) =
      ∑ m : Fin 64, ∑ s : Fin 4, ∑ r : Fin 4,
        q (eq256x4 (eq64x4 (m, s), r)) *
          read (E d) (Matrix.col (unrestricted p) (eq256x4 (eq64x4 (m, s), r))) := by
    rw [← Equiv.sum_comp eq256x4, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eq64x4, Fintype.sum_prod_type]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let i := eq64x4 (m, s)
  have hiv : i.val = 4 * m.val + s.val := eq64x4_val m s
  have hr_eq : (∑ r : Fin 4, q (eq256x4 (i, r)) *
      read (E d) (Matrix.col (unrestricted p) (eq256x4 (i, r)))) =
      reduced p q i * tap (fun h => Concrete.dual p (4 * m.val + h)) s.val d := by
    unfold reduced
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    let j := eq256x4 (i, r)
    have hjv : j.val = 4 * i.val + r.val := eq256x4_val i r
    have hjeq : finProdFinEquiv (i, r) = j := Fin.ext (by simp [finProdFinEquiv, hjv]; omega)
    have hmod : j.val % 4 = r.val := by rw [hjv]; omega
    have hdiv4 : j.val / 4 = i.val := by rw [hjv]; omega
    have hdiv16 : j.val / 16 = m.val := by rw [hjv, hiv]; omega
    have hdiv4mod : j.val / 4 % 4 = s.val := by rw [hdiv4, hiv]; omega
    rw [hjeq, eEntry p j d hd, hmod, hdiv4mod]
    have hw1 : w₁ p j = fun h => Concrete.dual p (4 * m.val + h) := by
      funext h; unfold w₁; rw [hdiv16]
    rw [hw1]
    ring
  rw [hr_eq, ← sum_fin4_tap (fun h => Concrete.dual p (4 * m.val + h)) s d hd]
  have hri : (if h : 4 * m.val + s.val < 256 then reduced p q ⟨4 * m.val + s.val, h⟩ else 0) = reduced p q i := by
    rw [dite_eq_left (by omega : 4 * m.val + s.val < 256)]
    exact congrArg (reduced p q) (Fin.ext hiv.symm)
  have hpull : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then
      (if h : 4 * m.val + s.val < 256 then reduced p q ⟨4 * m.val + s.val, h⟩ else 0) * Concrete.dual p (4 * m.val + t.val) else 0) =
      reduced p q i * ∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then Concrete.dual p (4 * m.val + t.val) else 0 := by
    rw [hri, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [hpull]
  ring

theorem foldGVal_reduced_eq_foldedMessage (p : Points) (q : V G 1024) (k : Fin 64) :
    foldGVal (fun i => if h : i < 256 then reduced p q ⟨i, h⟩ else 0) p.beta false k.val =
      Wire.foldedMessage ((unrestricted p).mulVecLin q) k.val := by
  unfold Wire.foldedMessage
  rw [mulVecLin_read]
  have hsplit : (∑ j : Fin 1024, q j * read (92 + k.val) (Matrix.col (unrestricted p) j)) =
      ∑ m : Fin 64, ∑ s : Fin 4, ∑ r : Fin 4,
        q (eq256x4 (eq64x4 (m, s), r)) *
          read (92 + k.val) (Matrix.col (unrestricted p) (eq256x4 (eq64x4 (m, s), r))) := by
    rw [← Equiv.sum_comp eq256x4, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eq64x4, Fintype.sum_prod_type]
  rw [hsplit]
  rw [Finset.sum_eq_single k]
  · unfold foldGVal
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : 4 * k.val < 256 := by omega
    have h1 : 4 * k.val + 1 < 256 := by omega
    have h2 : 4 * k.val + 2 < 256 := by omega
    have h3 : 4 * k.val + 3 < 256 := by omega
    rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
    have hterm : ∀ s : Fin 4,
        (∑ r : Fin 4, q (eq256x4 (eq64x4 (k, s), r)) *
          read (92 + k.val) (Matrix.col (unrestricted p) (eq256x4 (eq64x4 (k, s), r)))) =
        p.beta ^ s.val * reduced p q (eq64x4 (k, s)) := by
      intro s
      unfold reduced
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      let i := eq64x4 (k, s)
      let j := eq256x4 (i, r)
      have hiv : i.val = 4 * k.val + s.val := eq64x4_val k s
      have hjv : j.val = 4 * i.val + r.val := eq256x4_val i r
      have hjeq : finProdFinEquiv (i, r) = j := Fin.ext (by simp [finProdFinEquiv, hjv]; omega)
      have hread : read (92 + k.val) (Matrix.col (unrestricted p) j) = p.alpha ^ r.val * p.beta ^ s.val := by
        rw [high p j (92 + k.val) (by omega) (by omega)]
        unfold L
        simp only [show 92 + k.val - 92 = k.val by omega, k.isLt, ↓reduceIte,
          show j.val / 16 = k.val by rw [hjv, hiv]; omega,
          show j.val % 4 = r.val by rw [hjv]; omega,
          show j.val / 4 % 4 = s.val by rw [hjv, hiv]; omega]
      rw [hjeq, hread]; ring
    simp only [hterm, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    have e0 : eq64x4 (k, (0 : Fin 4)) = ⟨4 * k.val, h0⟩ := Fin.ext (by dsimp; rw [eq64x4_val]; omega)
    have e1 : eq64x4 (k, (1 : Fin 4)) = ⟨4 * k.val + 1, h1⟩ := Fin.ext (by dsimp; rw [eq64x4_val]; omega)
    have e2 : eq64x4 (k, (2 : Fin 4)) = ⟨4 * k.val + 2, h2⟩ := Fin.ext (by dsimp; rw [eq64x4_val]; omega)
    have e3 : eq64x4 (k, (3 : Fin 4)) = ⟨4 * k.val + 3, h3⟩ := Fin.ext (by dsimp; rw [eq64x4_val]; omega)
    rw [e0, e1, e2, e3]; ring
  · intro m _ hne
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
    let i := eq64x4 (m, s)
    let j := eq256x4 (i, r)
    have hiv : i.val = 4 * m.val + s.val := eq64x4_val m s
    have hjv : j.val = 4 * i.val + r.val := eq256x4_val i r
    have hread : read (92 + k.val) (Matrix.col (unrestricted p) j) = 0 := by
      rw [high p j (92 + k.val) (by omega) (by omega)]
      unfold L
      simp only [show 92 + k.val - 92 = k.val by omega, k.isLt, ↓reduceIte]
      rw [ite_eq_right]
      intro hdiv
      apply hne
      apply Fin.ext
      have : j.val / 16 = m.val := by rw [hjv, hiv]; omega
      omega
    rw [hread, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ k) hm

/-! ### 3. `combine` and vanishing inactive sum -/

theorem combine_eq_batch
    (p : Points) (w : IOP.Witness M) (v : V F 3072) (g27 : Fin 27 → G)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (gp : Array Decic 30#usize)
    (hbase_m : ∀ (c : Fin 27) (j : Fin 1024),
      absM31 ((base_coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) = coeffs w c j)
    (hj0 : ∀ j : Fin 1024, v (atCol 0 j) = absF (h1_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (hj1 : ∀ j : Fin 1024, v (atCol 1 j) = absF (h2_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (hj2 : ∀ j : Fin 1024, v (atCol 2 j) = absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))
    (hgp : ∀ k : Fin 30,
      absG (gp.val[k.val]'(lt30 _ k.isLt)) =
        if hk : k.val < 27 then g27 ⟨k.val, hk⟩ else p.g ⟨k.val - 27, by omega⟩)
    (j : Fin 1024) :
    (∑ l : Fin 30,
      absG (gp.val[l.val]'(lt30 _ l.isLt)) *
        algebraMap F G (if h27 : l.val < 27 then
          algebraMap M F (absM31 ((base_coeffs.val[l.val]'(lt27 _ h27)).val[j.val]'(lt1024 _ j.isLt)))
        else if l.val = 27 then absF (h1_coeffs.val[j.val]'(lt1024 _ j.isLt))
        else if l.val = 28 then absF (h2_coeffs.val[j.val]'(lt1024 _ j.isLt))
        else absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))) =
    (batchRest p v + batchBase g27 w) j := by
  have hsplit30 : ∀ f : Fin 30 → G,
      (∑ l : Fin 30, f l) = (∑ c : Fin 27, f ⟨c.val, by omega⟩) + f ⟨27, by decide⟩ + f ⟨28, by decide⟩ + f ⟨29, by decide⟩ := by
    intro f
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  rw [hsplit30]
  have hbase_part : (∑ c : Fin 27,
      absG (gp.val[c.val]'(lt30 _ (by omega))) *
        algebraMap F G (if h27 : c.val < 27 then
          algebraMap M F (absM31 ((base_coeffs.val[c.val]'(lt27 _ h27)).val[j.val]'(lt1024 _ j.isLt)))
        else if c.val = 27 then absF (h1_coeffs.val[j.val]'(lt1024 _ j.isLt))
        else if c.val = 28 then absF (h2_coeffs.val[j.val]'(lt1024 _ j.isLt))
        else absF (d_coeffs.val[j.val]'(lt1024 _ j.isLt)))) = batchBase g27 w j := by
    unfold batchBase
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dite_eq_left c.isLt, hbase_m c j]
    have hg := hgp ⟨c.val, by omega⟩
    dsimp only at hg
    rw [dite_eq_left c.isLt] at hg
    rw [hg]
  have hrest_part : batchRest p v j =
      p.g 0 * algebraMap F G (v (atCol 0 j)) +
      p.g 1 * algebraMap F G (v (atCol 1 j)) +
      p.g 2 * algebraMap F G (v (atCol 2 j)) := by
    unfold batchRest
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    let e : Fin 3 × Fin 1024 ≃ Fin 3072 :=
      { toFun := fun ⟨b, r⟩ => atCol b r
        invFun := fun k => (groupOf k, withinCol k)
        left_inv := fun ⟨b, r⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · change (1024 * b.val + r.val) / 1024 = b.val; omega
          · change (1024 * b.val + r.val) % 1024 = r.val; omega
        right_inv := fun k => by
          apply Fin.ext; change 1024 * (k.val / 1024) + k.val % 1024 = k.val; omega }
    have hsplit : (∑ k : Fin 3072, v k • (p.g (groupOf k) * if j = withinCol k then (1 : G) else 0)) =
        ∑ b : Fin 3, ∑ r : Fin 1024,
          v (atCol b r) • (p.g (groupOf (atCol b r)) * if j = withinCol (atCol b r) then (1 : G) else 0) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rfl
    rw [hsplit]
    have hrow : ∀ b : Fin 3, (∑ r : Fin 1024,
        v (atCol b r) • (p.g (groupOf (atCol b r)) * if j = withinCol (atCol b r) then (1 : G) else 0)) =
        p.g b * algebraMap F G (v (atCol b j)) := by
      intro b
      rw [Finset.sum_eq_single j]
      · have hg : groupOf (atCol b j) = b := Fin.ext (by change (1024 * b.val + j.val) / 1024 = b.val; omega)
        have hw : withinCol (atCol b j) = j := Fin.ext (by change (1024 * b.val + j.val) % 1024 = j.val; omega)
        rw [hg, hw, ite_eq_left rfl, mul_one, Algebra.smul_def, mul_comm]
      · intro r _ hne
        have hw : withinCol (atCol b r) = r := Fin.ext (by change (1024 * b.val + r.val) % 1024 = r.val; omega)
        rw [hw, ite_eq_right (Ne.symm hne), mul_zero, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    simp only [hrow, Fin.sum_univ_three]
  have h27g := hgp ⟨27, by decide⟩; dsimp only at h27g; rw [dite_eq_right (by decide)] at h27g
  have h28g := hgp ⟨28, by decide⟩; dsimp only at h28g; rw [dite_eq_right (by decide)] at h28g
  have h29g := hgp ⟨29, by decide⟩; dsimp only at h29g; rw [dite_eq_right (by decide)] at h29g
  rw [hbase_part, Pi.add_apply, hrest_part]
  simp only [h27g, h28g, h29g,
    show ¬ (27 : ℕ) < 27 by decide, show ¬ (28 : ℕ) < 27 by decide, show ¬ (29 : ℕ) < 27 by decide,
    ↓reduceDIte, ↓reduceIte, show (28 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 27 by decide,
    show (29 : ℕ) ≠ 28 by decide, ← hj0 j, ← hj1 j, ← hj2 j]
  change batchBase g27 w j + p.g 0 * algebraMap F G (v (atCol 0 j)) +
      p.g 1 * algebraMap F G (v (atCol 1 j)) + p.g 2 * algebraMap F G (v (atCol 2 j)) = _
  ring

theorem inactive_sum_batch_eq_zero
    (p : Points) (t : IOP.Witness M) (ht : normal t) (d : Observer.Expansion)
    (act : V F 426) (g27 : Fin 27 → G) :
    (∑ j : Fin 1024, if s2InactiveBit j.val then
      (batchRest p (jointVec e₀ d act) + batchBase g27 (freeMap (X d) + t)) j else 0) = 0 := by
  have hs2 : ∀ j : Fin 1024, s2InactiveBit j.val = Concrete.inactive j.val :=
    fun j => s2InactiveBit_eq_inactive j.val j.isLt
  have hadd : (∑ j : Fin 1024, if s2InactiveBit j.val then
      (batchRest p (jointVec e₀ d act) + batchBase g27 (freeMap (X d) + t)) j else 0) =
      (∑ j : Fin 1024, if Concrete.inactive j.val then batchRest p (jointVec e₀ d act) j else 0) +
      (∑ j : Fin 1024, if Concrete.inactive j.val then batchBase g27 (freeMap (X d) + t) j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs2 j, Pi.add_apply]; split_ifs <;> simp
  rw [hadd]
  -- Base part vanishes by `B12P14Masks.maskBalanced`
  have hbase0 : (∑ j : Fin 1024, if Concrete.inactive j.val then batchBase g27 (freeMap (X d) + t) j else 0) = 0 := by
    have heq : (∑ j : Fin 1024, if Concrete.inactive j.val then batchBase g27 (freeMap (X d) + t) j else 0) =
        ∑ c : Fin 27, g27 c * algebraMap F G (Wire.weighted p (freeMap (X d) + t) c 0) := by
      unfold batchBase Wire.weighted
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : Concrete.inactive j.val = true
      · rw [ite_eq_left hi]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [W, Fin.val_zero, ↓reduceIte, hi, map_one, one_mul]
      · rw [ite_eq_right hi]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [W, Fin.val_zero, ↓reduceIte, ite_eq_right hi, map_zero, zero_mul, mul_zero]
    rw [heq]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [maskBalanced t ht (X d) p c, map_zero, mul_zero]
  -- Helper/mask part (`batchRest p (jointVec e₀ d act)`) vanishes because `balCoins` is balanced and `act` is active-only
  have hrest0 : (∑ j : Fin 1024, if Concrete.inactive j.val then batchRest p (jointVec e₀ d act) j else 0) = 0 := by
    let e3 : Fin 3 × Fin 1024 ≃ Fin 3072 :=
      { toFun := fun ⟨b', r⟩ => atCol b' r
        invFun := fun k => (groupOf k, withinCol k)
        left_inv := fun ⟨b', r⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · change (1024 * b'.val + r.val) / 1024 = b'.val; omega
          · change (1024 * b'.val + r.val) % 1024 = r.val; omega
        right_inv := fun k => by
          apply Fin.ext; change 1024 * (k.val / 1024) + k.val % 1024 = k.val; omega }
    have hcol : ∀ b : Fin 3, (∑ j : Fin 1024, if Concrete.inactive j.val then jointVec e₀ d act (atCol b j) else 0) = 0 := by
      intro b
      let u := Concrete.corrected p (PrivateDraws.take (Ydraw e₀ d))
      have hbal : Concrete.balance ((Concrete.blocks p).random u.val) b = 0 := congrFun u.property b
      have hju : jointVec e₀ d act = together p u act := (jointVecEq e₀ p d act).symm
      have hev : (∑ j : Fin 1024, if Concrete.inactive j.val then together p u act (atCol b j) else 0) =
          ((jointMatrix p).mulVecLin (together p u act)) ⟨92 * b.val, by omega⟩ := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hjm : jointMatrix p ⟨92 * b.val, by omega⟩ (atCol b j) = if Concrete.inactive j.val then 1 else 0 := by
            unfold jointMatrix
            rw [ite_eq_left (by omega : 92 * b.val < 276)]
            have hdiv1 : 92 * b.val / 92 = b.val := by omega
            have hmod1 : 92 * b.val % 92 = 0 := by omega
            have hdiv2 : (atCol b j).val / 1024 = b.val := by change (1024 * b.val + j.val) / 1024 = b.val; omega
            have hmod2 : (atCol b j).val % 1024 = j.val := by change (1024 * b.val + j.val) % 1024 = j.val; omega
            have hcond : (92 * b.val / 92 = (⟨(atCol b j).val / 1024, by omega⟩ : Fin 3).val) := by
              dsimp only; rw [hdiv1, hdiv2]
            rw [ite_eq_left hcond, hmod1, hmod2]
            simp [W]
          change jointMatrix p ⟨92 * b.val, by omega⟩ (atCol b j) * _ = _
          rw [hjm]
          by_cases hi : Concrete.inactive j.val = true
          · rw [ite_eq_left hi, ite_eq_left hi, one_mul]; rfl
          · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
        · intro b' _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjm : jointMatrix p ⟨92 * b.val, by omega⟩ (atCol b' j) = 0 := by
            unfold jointMatrix
            rw [ite_eq_left (by omega : 92 * b.val < 276)]
            have hdiv1 : 92 * b.val / 92 = b.val := by omega
            have hdiv2 : (atCol b' j).val / 1024 = b'.val := by change (1024 * b'.val + j.val) / 1024 = b'.val; omega
            have hcond : ¬ (92 * b.val / 92 = (⟨(atCol b' j).val / 1024, by omega⟩ : Fin 3).val) := by
              dsimp only; rw [hdiv1, hdiv2]; exact fun h => hne (Fin.ext h.symm)
            exact ite_eq_right hcond
          change jointMatrix p ⟨92 * b.val, by omega⟩ (atCol b' j) * _ = 0
          rw [hjm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      have hact0 : ((Concrete.blocks p).active act) ⟨92 * b.val, by omega⟩ = 0 := by
        simp only [Concrete.blocks, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, restrictCols]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hcol_inact : Concrete.inactive ((activeCol k).val % 1024) = false := by
          have hlt := (column_spec (fun j => !Concrete.inactive j) (k.val % 213)).1
          have hmod : (activeCol k).val % 1024 = Concrete.column (fun j => !Concrete.inactive j) (k.val % 213) := by
            change (1024 * (k.val / 213) + Concrete.column (fun j => !Concrete.inactive j) (k.val % 213)) % 1024 = _
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          rw [hmod]
          exact V2.Helper3.rustActiveIdx_active ⟨k.val % 213, Nat.mod_lt _ (by decide)⟩
        have hjm : jointMatrix p ⟨92 * b.val, by omega⟩ (activeCol k) = 0 := by
          unfold jointMatrix
          rw [ite_eq_left (by omega : 92 * b.val < 276)]
          dsimp only
          split_ifs
          · simp only [show 92 * b.val % 92 = 0 by omega, W, ↓reduceIte, hcol_inact, Bool.false_eq_true]
          · rfl
        rw [hjm, zero_mul]
      rw [hju, hev, ← Wire.columns p u act, Pi.add_apply, hact0, add_zero]
      unfold Concrete.balance at hbal
      exact hbal
    have heq : (∑ j : Fin 1024, if Concrete.inactive j.val then batchRest p (jointVec e₀ d act) j else 0) =
        ∑ b : Fin 3, p.g b * algebraMap F G (∑ j : Fin 1024, if Concrete.inactive j.val then jointVec e₀ d act (atCol b j) else 0) := by
      have hbr : ∀ j : Fin 1024, batchRest p (jointVec e₀ d act) j =
          ∑ b : Fin 3, p.g b * algebraMap F G (jointVec e₀ d act (atCol b j)) := by
        intro j
        unfold batchRest
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single j]
        · have hg : groupOf (atCol b j) = b := Fin.ext (by change (1024 * b.val + j.val) / 1024 = b.val; omega)
          have hw : withinCol (atCol b j) = j := Fin.ext (by change (1024 * b.val + j.val) % 1024 = j.val; omega)
          change jointVec e₀ d act (atCol b j) • (p.g (groupOf (atCol b j)) * if j = withinCol (atCol b j) then (1 : G) else 0) = _
          rw [hg, hw, ite_eq_left rfl, mul_one, Algebra.smul_def, mul_comm]
        · intro r _ hne
          have hw : withinCol (atCol b r) = r := Fin.ext (by change (1024 * b.val + r.val) % 1024 = r.val; omega)
          change _ • (p.g _ * if j = withinCol (atCol b r) then (1 : G) else 0) = 0
          rw [hw, ite_eq_right (Ne.symm hne), mul_zero, smul_zero]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      simp only [hbr, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : Concrete.inactive j.val = true
      · rw [ite_eq_left hi]; refine Finset.sum_congr rfl fun b _ => by rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; symm; refine Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hi, map_zero, mul_zero]
    rw [heq]
    refine Finset.sum_eq_zero fun b _ => by rw [hcol b, map_zero, mul_zero]
  rw [hrest0, hbase0, add_zero]

/-! ### 4. Permuting query points preserves the 4 `Concrete.blocks` ranks -/

private def changeJointRows (σ : Equiv.Perm (Fin 21)) (i : Fin 600) : Fin 600 :=
  if h276 : i.val < 276 then
    let blk := i.val / 92
    let r := i.val % 92
    if hr : r < 8 then i
    else ⟨92 * blk + 8 + 4 * (σ ⟨(r - 8) / 4, by omega⟩).val + (r - 8) % 4, by omega⟩
  else
    let r := (i.val - 276) / 2
    let p := (i.val - 276) % 2
    if hr : 64 ≤ r ∧ r < 148 then
      ⟨276 + 2 * (64 + 4 * (σ ⟨(r - 64) / 4, by omega⟩).val + (r - 64) % 4) + p, by omega⟩
    else i

private theorem cancelJointRows (σ : Equiv.Perm (Fin 21)) (i : Fin 600) :
    changeJointRows σ.symm (changeJointRows σ i) = i := by
  by_cases h276 : i.val < 276
  · by_cases hr : i.val % 92 < 8
    · simp only [changeJointRows, h276, ↓reduceDIte, hr]
    · let blk := i.val / 92
      let r := i.val % 92
      let k : Fin 21 := ⟨(r - 8) / 4, by omega⟩
      let j := changeJointRows σ i
      have hjv : j.val = 92 * blk + 8 + 4 * (σ k).val + (r - 8) % 4 := by
        simp only [j, changeJointRows, h276, ↓reduceDIte, hr, blk, r, k]
      have hj276 : j.val < 276 := by omega
      have hjblk : j.val / 92 = blk := by omega
      have hjr : j.val % 92 = 8 + 4 * (σ k).val + (r - 8) % 4 := by omega
      have hjn8 : ¬ j.val % 92 < 8 := by omega
      have hjk : (⟨(j.val % 92 - 8) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
      change changeJointRows σ.symm j = i
      rw [changeJointRows, dite_eq_left hj276, dite_eq_right hjn8]
      apply Fin.ext
      dsimp only
      rw [hjblk, hjk, Equiv.symm_apply_apply]
      have hmod : (j.val % 92 - 8) % 4 = (r - 8) % 4 := by omega
      rw [hmod]
      change 92 * blk + 8 + 4 * ((r - 8) / 4) + (r - 8) % 4 = i.val
      omega
  · let r := (i.val - 276) / 2
    let p := (i.val - 276) % 2
    by_cases hr : 64 ≤ r ∧ r < 148
    · let k : Fin 21 := ⟨(r - 64) / 4, by omega⟩
      let j := changeJointRows σ i
      have hjv : j.val = 276 + 2 * (64 + 4 * (σ k).val + (r - 64) % 4) + p := by
        change (changeJointRows σ i).val = _
        rw [changeJointRows, dite_eq_right h276, dite_eq_left hr]
      have hj276 : ¬ j.val < 276 := by omega
      have hjr : (j.val - 276) / 2 = 64 + 4 * (σ k).val + (r - 64) % 4 := by omega
      have hjp : (j.val - 276) % 2 = p := by omega
      have hjhr : 64 ≤ (j.val - 276) / 2 ∧ (j.val - 276) / 2 < 148 := by omega
      have hjk : (⟨((j.val - 276) / 2 - 64) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
      change changeJointRows σ.symm j = i
      rw [changeJointRows, dite_eq_right hj276, dite_eq_left hjhr]
      apply Fin.ext
      dsimp only
      rw [hjp, hjk, Equiv.symm_apply_apply]
      have hmod : ((j.val - 276) / 2 - 64) % 4 = (r - 64) % 4 := by omega
      rw [hmod]
      change 276 + 2 * (64 + 4 * ((r - 64) / 4) + (r - 64) % 4) + p = i.val
      omega
    · have h1 : changeJointRows σ i = i := by rw [changeJointRows, dite_eq_right h276, dite_eq_right hr]
      rw [h1, changeJointRows, dite_eq_right h276, dite_eq_right hr]

private def reorderJoint (σ : Equiv.Perm (Fin 21)) : (Fin 600 → F) ≃ₗ[F] (Fin 600 → F) where
  toFun x := x ∘ changeJointRows σ
  invFun x := x ∘ changeJointRows σ.symm
  left_inv x := by funext j; exact congrArg x (cancelJointRows σ.symm j)
  right_inv x := by funext j; exact congrArg x (cancelJointRows σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jointMatrix_permute (p : Points) (σ : Equiv.Perm (Fin 21))
    (i : Fin 600) (k : Fin 3072) :
    jointMatrix (permutePoints p σ) i k = jointMatrix p (changeJointRows σ i) k := by
  by_cases h276 : i.val < 276
  · by_cases hr : i.val % 92 < 8
    · rw [changeJointRows, dite_eq_left h276, dite_eq_left hr]
      unfold jointMatrix
      rw [if_pos h276, if_pos h276]
      dsimp only
      split_ifs
      · unfold W
        by_cases hz : i.val % 92 = 0
        · simp [hz]
        · rw [if_neg hz, if_neg hz, if_pos hr, if_pos hr]
          rfl
      · rfl
    · let blk := i.val / 92
      let r := i.val % 92
      let q : Fin 21 := ⟨(r - 8) / 4, by omega⟩
      let j := changeJointRows σ i
      have hjv : j.val = 92 * blk + 8 + 4 * (σ q).val + (r - 8) % 4 := by
        simp only [j, changeJointRows, h276, ↓reduceDIte, hr, blk, r, q]
      have hj276 : j.val < 276 := by omega
      have hjblk : j.val / 92 = blk := by omega
      have hjr : j.val % 92 = 8 + 4 * (σ q).val + (r - 8) % 4 := by omega
      change jointMatrix (permutePoints p σ) i k = jointMatrix p j k
      unfold jointMatrix
      rw [if_pos h276, if_pos hj276]
      dsimp only
      rw [hjblk]
      split_ifs
      · unfold W
        rw [if_neg (by omega : i.val % 92 ≠ 0), if_neg (by omega : ¬ i.val % 92 < 8),
            if_neg (by omega : j.val % 92 ≠ 0), if_neg (by omega : ¬ j.val % 92 < 8)]
        apply congrArg (algebraMap M F)
        unfold Concrete.leaf
        have hm : (j.val % 92 - 8) % 4 = (i.val % 92 - 8) % 4 := by omega
        have hq1 : (⟨((i.val % 92 - 8) / 4) % 21, by omega⟩ : Fin 21) = q :=
          Fin.ext (by simp only [q, r]; omega)
        have hq2 : (⟨((j.val % 92 - 8) / 4) % 21, by omega⟩ : Fin 21) = σ q :=
          Fin.ext (by dsimp; omega)
        rw [hm, hq1, hq2]; rfl
      · rfl
  · let r := (i.val - 276) / 2
    let par := (i.val - 276) % 2
    by_cases hr : 64 ≤ r ∧ r < 148
    · let q : Fin 21 := ⟨(r - 64) / 4, by omega⟩
      let j := changeJointRows σ i
      have hjv : j.val = 276 + 2 * (64 + 4 * (σ q).val + (r - 64) % 4) + par := by
        change (changeJointRows σ i).val = _
        rw [changeJointRows, dite_eq_right h276, dite_eq_left hr]
      have hj276 : ¬ j.val < 276 := by omega
      have hjr : (j.val - 276) / 2 = 64 + 4 * (σ q).val + (r - 64) % 4 := by omega
      have hjp : j.val % 2 = i.val % 2 := by omega
      change jointMatrix (permutePoints p σ) i k = jointMatrix p j k
      unfold jointMatrix
      rw [ite_eq_right h276, ite_eq_right hj276]
      rw [hjr, hjp]
      have hL_eq : L (permutePoints p σ) r (k.val % 1024) =
          L p (64 + 4 * (σ q).val + (r - 64) % 4) (k.val % 1024) := by
        unfold L
        have h1 : ¬ r < 64 := by omega
        have h2 : r < 148 := hr.2
        have h3 : ¬ 64 + 4 * (σ q).val + (r - 64) % 4 < 64 := by omega
        have h4 : 64 + 4 * (σ q).val + (r - 64) % 4 < 148 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]
        have hm : (64 + 4 * (σ q).val + (r - 64) % 4 - 64) % 4 = (r - 64) % 4 := by omega
        have hq1 : (⟨((r - 64) / 4) % 21, by omega⟩ : Fin 21) = q :=
          Fin.ext (by simp only [q]; omega)
        have hq2 : (⟨((64 + 4 * (σ q).val + (r - 64) % 4 - 64) / 4) % 21, by omega⟩ : Fin 21) = σ q :=
          Fin.ext (by dsimp; omega)
        rw [hm, hq1, hq2]; rfl
      change Concrete.coord _ ((permutePoints p σ).g _ * L (permutePoints p σ) r (k.val % 1024)) (i.val % 2) =
        Concrete.coord _ (p.g _ * L p (64 + 4 * (σ q).val + (r - 64) % 4) (k.val % 1024)) (i.val % 2)
      rw [hL_eq]; rfl
    · rw [changeJointRows, dite_eq_right h276, dite_eq_right hr]
      unfold jointMatrix
      rw [ite_eq_right h276, ite_eq_right h276]
      have hL_eq : L (permutePoints p σ) r (k.val % 1024) = L p r (k.val % 1024) := by
        unfold L
        by_cases h64 : r < 64
        · rw [ite_eq_left h64, ite_eq_left h64]; rfl
        · have h148 : ¬ r < 148 := by omega
          rw [ite_eq_right h64, ite_eq_right h148, ite_eq_right h64, ite_eq_right h148]
          have hdw : ∀ n, dualWeight (permutePoints p σ) n = dualWeight p n := by
            intro n; unfold dualWeight
            apply congrArg (algebraMap F G)
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm8 : m < 8 := Finset.mem_range.mp hm
            congr 1
            unfold W
            by_cases hm0 : m = 0
            · simp [hm0]
            · rw [ite_eq_right hm0, ite_eq_right hm0, ite_eq_left hm8, ite_eq_left hm8]; rfl
          have hdu : ∀ n, Concrete.dual (permutePoints p σ) n = Concrete.dual p n := by
            intro n; unfold Concrete.dual; simp only [hdw]; rfl
          simp only [hdw, hdu]; rfl
      change Concrete.coord _ ((permutePoints p σ).g _ * L (permutePoints p σ) r (k.val % 1024)) (i.val % 2) =
        Concrete.coord _ (p.g _ * L p r (k.val % 1024)) (i.val % 2)
      rw [hL_eq]; rfl

theorem permutePoints_blocks_ranks (p : Points) (σ : Equiv.Perm (Fin 21)) :
    Module.finrank F (StrictRank.spareD (blocks (permutePoints p σ))) =
      Module.finrank F (StrictRank.spareD (blocks p)) ∧
    Module.finrank F (StrictRank.allD (blocks (permutePoints p σ))) =
      Module.finrank F (StrictRank.allD (blocks p)) ∧
    Module.finrank F (LinearMap.range (blocks (permutePoints p σ)).random) =
      Module.finrank F (LinearMap.range (blocks p).random) ∧
    Module.finrank F (LinearMap.range (blocks (permutePoints p σ)).whole) =
      Module.finrank F (LinearMap.range (blocks p).whole) := by
  let e := reorderJoint σ
  have hcomp_mul : (jointMatrix (permutePoints p σ)).mulVecLin =
      e.toLinearMap.comp (jointMatrix p).mulVecLin := by
    ext v i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, e, reorderJoint, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrix_permute]
  have hspare : (blocks (permutePoints p σ)).spare = e.toLinearMap.comp (blocks p).spare := by
    ext v i
    have h := congrArg (fun f : (Fin 3072 → F) →ₗ[F] (Fin 600 → F) => f (scatter spareCol v) i) hcomp_mul
    -- Direct coordinate check via `jointMatrix_permute`
    unfold Concrete.blocks; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictCols, e, reorderJoint,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrix_permute]
  have hsel : (blocks (permutePoints p σ)).selected = e.toLinearMap.comp (blocks p).selected := by
    ext v i
    unfold Concrete.blocks; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictCols, e, reorderJoint,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrix_permute]
  have hact : (blocks (permutePoints p σ)).active = e.toLinearMap.comp (blocks p).active := by
    ext v i
    unfold Concrete.blocks; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictCols, e, reorderJoint,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrix_permute]
  have hrand : (blocks (permutePoints p σ)).random = e.toLinearMap.comp (blocks p).random := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp only [Blocks.random, LinearMap.coprod_apply, LinearMap.comp_apply, map_add, hspare, hsel]
  have hwhole : (blocks (permutePoints p σ)).whole = e.toLinearMap.comp (blocks p).whole := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp only [Blocks.whole, LinearMap.coprod_apply, LinearMap.comp_apply, map_add, hrand, hact]
  have hspareD : StrictRank.spareD (blocks (permutePoints p σ)) =
      (StrictRank.spareD (blocks p)).map e.toLinearMap := by
    unfold StrictRank.spareD
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.domRestrict_apply, hspare, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  have hallD : StrictRank.allD (blocks (permutePoints p σ)) =
      (StrictRank.allD (blocks p)).map e.toLinearMap := by
    unfold StrictRank.allD
    rw [hspareD, hsel, LinearMap.range_comp, Submodule.map_sup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspareD]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hallD]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hrand, LinearMap.range_comp]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hwhole, LinearMap.range_comp]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm

/-! ### 5. Query scan (`scanList` ↔ `chooseSet` and `Wire.indices`) -/

private theorem finFunc_symm_val {m n : ℕ} [NeZero m] (d : Fin (m ^ n)) (j : Fin n) :
    ((finFunctionFinEquiv (m := m) (n := n)).symm d j).val = (d.val / m ^ j.val) % m := by
  let g := (finFunctionFinEquiv (m := m) (n := n)).symm d
  have hd : d = finFunctionFinEquiv g := (Equiv.apply_symm_apply _ d).symm
  have hdv : d.val = ∑ i : Fin n, (g i).val * m ^ i.val := by
    rw [hd, finFunctionFinEquiv_apply]
  have hsplit : d.val = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (g i).val * m ^ i.val) +
      m ^ j.val * ((g j).val + m * ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val),
        (g i).val * m ^ (i.val - j.val - 1)) := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun i : Fin n => i.val < j.val)) ∪
        ({j} ∪ Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < j.val))
        ({j} ∪ Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro i hi h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton] at hi h2
      rcases h2 with rfl | h2 <;> omega
    have hd2 : Disjoint ({j} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      rw [Finset.disjoint_singleton_left]; simp
    conv_lhs => rw [hdv, hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    congr 1
    rw [mul_add, mul_comm (m ^ j.val) (g j).val, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val < i.val := (Finset.mem_filter.mp hi).2
    have hp : m ^ j.val * m * m ^ (i.val - j.val - 1) = m ^ i.val := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc (g i).val * m ^ i.val = (g i).val * (m ^ j.val * m * m ^ (i.val - j.val - 1)) := by rw [hp]
      _ = m ^ j.val * m * ((g i).val * m ^ (i.val - j.val - 1)) := by ring
  have hlo : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (g i).val * m ^ i.val) < m ^ j.val := by
    have hlt_aux : ∀ k : ℕ, (hk : k ≤ n) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (g i).val * m ^ i.val) < m ^ k := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.pos_of_ne_zero (NeZero.ne m)]
      | succ k ih =>
        intro hk
        let fk : Fin n := ⟨k, by omega⟩
        have hsf : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert fk (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, fk]
          omega
        have hnm : fk ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp [fk]
        rw [hsf, Finset.sum_insert hnm]
        have hprev := ih (by omega)
        have hgk : (g fk).val + 1 ≤ m := (g fk).isLt
        have hmul : ((g fk).val + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ hgk
        calc (g fk).val * m ^ k + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (g i).val * m ^ i.val
            < (g fk).val * m ^ k + m ^ k := Nat.add_lt_add_left hprev _
          _ = ((g fk).val + 1) * m ^ k := by ring
          _ ≤ m * m ^ k := hmul
          _ = m ^ (k + 1) := by rw [pow_succ, mul_comm]
    exact hlt_aux j.val (Nat.le_of_lt j.isLt)
  have hmp : 0 < m ^ j.val := pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _
  rw [hsplit, Nat.add_mul_div_left _ _ hmp, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (g j).isLt]

private theorem scanWords_symm_word (f : Fin 8 → Digest) (c j : Fin 8) :
    word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
          (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j))) =
    (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm ⟨(f c).val, (f c).isLt⟩ j := by
  have heq : finFunctionFinEquiv (m := 2 ^ 32) (n := 8) (fun j' : Fin 8 =>
      word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j')),
            (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j')))) =
      (⟨(f c).val, (f c).isLt⟩ : Fin ((2 ^ 32) ^ 8)) := by
    have h := congrFun (Equiv.apply_symm_apply scanWords f) c
    apply Fin.ext
    have hval := congrArg Fin.val h
    simp only [scanWords, Exchange.pair, Equiv.trans_apply, Equiv.piCongrRight_apply,
      Equiv.curry_apply, Function.curry_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, Equiv.arrowProdEquivProdArrow_symm_apply, Function.comp_apply] at hval
    exact hval
  exact congrFun ((Equiv.eq_symm_apply (finFunctionFinEquiv (m := 2 ^ 32) (n := 8))).mpr heq) j

private theorem queryWord_eq_line (f : Fin 8 → Digest) (c j : Fin 8) :
    (queryWord (block (f c)) (UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)))).val =
      (Exchange.line ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)))).val := by
  let d := f c
  have hbyte : ∀ k : ℕ, k < 32 → (((octets d)[k]?).getD 0).toNat = (d.val / 2 ^ (8 * k)) % 256 := by
    intro k hk
    rw [List.getElem?_eq_getElem (by simp [octets, hk]), Option.getD_some]
    simp only [octets, List.getElem_ofFn]
    have hff := finFunc_symm_val (m := 256) (n := 32) d ⟨k, hk⟩
    dsimp only at hff
    have hlt256 : ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val < 256 :=
      ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).isLt
    have htn : (((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val.toUInt8).toNat =
        ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val := by
      change (UInt8.ofNat _).toNat = _
      simp [UInt8.ofNat, Nat.mod_eq_of_lt hlt256]
    rw [htn, hff, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]]
  have hbytes : ProverRefine2.bytes (block d).val = octets d := by
    rw [← octets_value, roundtrip]
  have hqw : (queryWord (block d) (UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)))).val =
      (d.val / 2 ^ (32 * j.val)) % 2 ^ 21 := by
    rw [queryWord_val (block d) _ (by simp [j.isLt]), hbytes]
    simp only [UScalar.ofNatCore_val_eq]
    have hword_val : Payload.word (octets d) (4 * j.val) = (d.val / 2 ^ (32 * j.val)) % 2 ^ 32 := by
      unfold Payload.word
      have h0 := hbyte (4 * j.val) (by omega)
      have h1 := hbyte (4 * j.val + 1) (by omega)
      have h2 := hbyte (4 * j.val + 2) (by omega)
      have h3 := hbyte (4 * j.val + 3) (by omega)
      rw [h0, h1, h2, h3]
      set q := d.val / 2 ^ (32 * j.val)
      have hq0 : d.val / 2 ^ (8 * (4 * j.val)) = q := by congr 1; ring
      have hq1 : d.val / 2 ^ (8 * (4 * j.val + 1)) = q / 256 := by
        rw [show 8 * (4 * j.val + 1) = 32 * j.val + 8 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      have hq2 : d.val / 2 ^ (8 * (4 * j.val + 2)) = q / 65536 := by
        rw [show 8 * (4 * j.val + 2) = 32 * j.val + 16 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      have hq3 : d.val / 2 ^ (8 * (4 * j.val + 3)) = q / 16777216 := by
        rw [show 8 * (4 * j.val + 3) = 32 * j.val + 24 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      rw [hq0, hq1, hq2, hq3]
      omega
    rw [hword_val]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 21 ≤ 32))
  change (queryWord (block d) _).val = _
  rw [hqw]
  have hsw : (word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
      (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j)))).val =
      (d.val / 2 ^ (32 * j.val)) % 2 ^ 32 := by
    rw [scanWords_symm_word f c j]
    have h2 := finFunc_symm_val (m := 2 ^ 32) (n := 8) ⟨(f c).val, (f c).isLt⟩ j
    exact h2.trans (by dsimp only; rw [← pow_mul])
  have hlow := Exchange.low ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
    (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j)))
  rw [← hlow, hsw]
  exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 21 ≤ 32))).symm

private theorem scanList_length_eq_collect {α : Type} :
    ∀ (n : ℕ) (x : Fin n → α) (acc : List α),
      acc.Nodup → acc.length ≤ 21 →
      (scanList n (List.ofFn x) acc).length = (V2.Sound.RO.collect n x acc.toFinset).card ∧
      (scanList n (List.ofFn x) acc).toFinset = V2.Sound.RO.collect n x acc.toFinset ∧
      (scanList n (List.ofFn x) acc).Nodup := by
  intro n
  induction n with
  | zero =>
    intro x acc hnd _
    simp [scanList, V2.Sound.RO.collect, List.toFinset_card_of_nodup hnd, hnd]
  | succ n ih =>
    intro x acc hnd hle
    rw [List.ofFn_succ, scanList, V2.Sound.RO.collect]
    by_cases h21 : acc.length = 21
    · have hc21 : acc.toFinset.card = 21 := by rw [List.toFinset_card_of_nodup hnd, h21]
      rw [ite_eq_left h21, ite_eq_left hc21]
      exact ⟨by rw [h21, hc21], rfl, hnd⟩
    · have hc21 : acc.toFinset.card ≠ 21 := by rw [List.toFinset_card_of_nodup hnd]; exact h21
      rw [ite_eq_right h21, ite_eq_right hc21]
      have htail : (List.ofFn fun i : Fin n => x i.succ) = List.ofFn (Fin.tail x) := rfl
      rw [htail]
      by_cases hmem : x 0 ∈ acc
      · rw [ite_eq_left hmem]
        have hins : insert (x 0) acc.toFinset = acc.toFinset :=
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)
        rw [hins]
        exact ih (Fin.tail x) acc hnd hle
      · rw [ite_eq_right hmem]
        have hnd' : (acc ++ [x 0]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro he; exact hmem (he ▸ ha)⟩
        have hle' : (acc ++ [x 0]).length ≤ 21 := by simp; omega
        have hfin : (acc ++ [x 0]).toFinset = insert (x 0) acc.toFinset := by
          ext a; simp [or_comm]
        rw [← hfin]
        exact ih (Fin.tail x) (acc ++ [x 0]) hnd' hle'

private theorem scanList_eq_pick_rev {α : Type} [Inhabited α] :
    ∀ (n k : ℕ) (x : Fin n → α) (acc : List α),
      acc.Nodup → acc.length + k = 21 →
      (V2.Sound.RO.collect n x acc.toFinset).card = 21 →
      scanList n (List.ofFn x) acc =
        acc ++ List.ofFn (fun j : Fin k => Trial.Lines.pick n k acc.toFinset x j.rev) := by
  intro n
  induction n with
  | zero =>
    intro k x acc hnd hsum hcard
    have hc : acc.length = 21 := by
      rw [V2.Sound.RO.collect, List.toFinset_card_of_nodup hnd] at hcard; exact hcard
    have hk0 : k = 0 := by omega
    subst hk0
    simp [scanList]
  | succ n ih =>
    intro k x acc hnd hsum hcard
    cases k with
    | zero =>
      have h21 : acc.length = 21 := by omega
      rw [List.ofFn_succ, scanList, ite_eq_left h21]
      simp
    | succ k =>
      have hne21 : acc.length ≠ 21 := by omega
      have hcne21 : acc.toFinset.card ≠ 21 := by rw [List.toFinset_card_of_nodup hnd]; exact hne21
      rw [V2.Sound.RO.collect, ite_eq_right hcne21] at hcard
      rw [List.ofFn_succ, scanList, ite_eq_right hne21, Trial.Lines.pick]
      have htail : (List.ofFn fun i : Fin n => x i.succ) = List.ofFn (Fin.tail x) := rfl
      rw [htail]
      by_cases hmem : x 0 ∈ acc
      · rw [ite_eq_left hmem]
        have hins : insert (x 0) acc.toFinset = acc.toFinset :=
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)
        rw [hins] at hcard
        have hsp := Trial.Lines.space n (Fin.tail x) acc.toFinset
        have hnk : n ≠ k := by
          rw [List.toFinset_card_of_nodup hnd] at hsp; omega
        rw [ite_eq_left ⟨hnk, List.mem_toFinset.mpr hmem⟩]
        exact ih (k + 1) (Fin.tail x) acc hnd hsum hcard
      · rw [ite_eq_right hmem, ite_eq_right (fun h => hmem (List.mem_toFinset.mp h.2))]
        have hnd' : (acc ++ [x 0]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro he; exact hmem (he ▸ ha)⟩
        have hsum' : (acc ++ [x 0]).length + k = 21 := by simp; omega
        have hfin : (acc ++ [x 0]).toFinset = insert (x 0) acc.toFinset := by
          ext a; simp [or_comm]
        rw [← hfin] at hcard
        rw [ih k (Fin.tail x) (acc ++ [x 0]) hnd' hsum' hcard, hfin, List.append_assoc]
        congr 1
        rw [List.ofFn_succ]
        simp only [Fin.rev_zero, Fin.snoc_last, List.cons_append, List.nil_append]
        congr 1
        apply congrArg List.ofFn
        funext j
        have hrev : j.succ.rev = j.rev.castSucc := by
          apply Fin.ext; simp [Fin.rev]
        rw [hrev, Fin.snoc_castSucc]

private theorem scanList_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) :
    ∀ (n : ℕ) (xs acc : List α),
      scanList n (xs.map f) (acc.map f) = (scanList n xs acc).map f := by
  intro n
  induction n with
  | zero => intro xs acc; simp [scanList]
  | succ n ih =>
    intro xs acc
    cases xs with
    | nil => simp [scanList]
    | cons c rest =>
      simp only [List.map_cons, scanList, List.length_map]
      by_cases h21 : acc.length = 21
      · rw [ite_eq_left h21, ite_eq_left h21]
      · rw [ite_eq_right h21, ite_eq_right h21]
        have hmem : f c ∈ acc.map f ↔ c ∈ acc := List.mem_map_of_injective hf
        by_cases hc : c ∈ acc
        · rw [ite_eq_left (hmem.mpr hc), ite_eq_left hc]; exact ih rest acc
        · rw [ite_eq_right (mt hmem.mp hc), ite_eq_right hc, ← List.map_singleton, ← List.map_append]
          exact ih rest (acc ++ [c])

private theorem queryWords_length (b : Block) : ∀ (m : ℕ) (i : Usize), (queryWords b i m).length = m
  | 0, _ => rfl
  | m + 1, i => by unfold queryWords; rw [List.length_cons, queryWords_length b m _]

private theorem queryWords_getElem (b : Block) :
    ∀ (m : ℕ) (i : Usize) (hm : i.val + m ≤ 8) (k : ℕ) (hk : k < m),
      (queryWords b i m)[k]'(by rw [queryWords_length]; exact hk) =
        queryWord b (UScalar.ofNatCore (i.val + k) (usize_lt_pow_big _ (by omega)))
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, i, hm, 0, _ => by
    unfold queryWords
    rw [List.getElem_cons_zero]
    exact congrArg (queryWord b) (UScalar.val_eq_imp _ _ (by simp))
  | m + 1, i, hm, k + 1, hk => by
    unfold queryWords
    rw [List.getElem_cons_succ]
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change i.val + 1 ≤ 2 ^ 30; omega))
    have ih := queryWords_getElem b m (Usize.wrapping_add i 1#usize) (by rw [hinc]; omega) k (by omega)
    exact ih.trans (congrArg (queryWord b) (UScalar.val_eq_imp _ _ (by simp [hinc]; omega)))

theorem queryOutputs_eq_challenges
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none) :
    let rawP := replies L i
    let d_q := block (rawP 204)
    let toU32 : Line₁ → U32 := fun li => UScalar.ofNatCore (Exchange.line li).val (by
      have := (Exchange.line li).isLt; change _ < 2 ^ 32; omega)
    ∀ (b : ℕ) (hb : b ≤ (Online.stops e₀ rawP).scan.val),
      queryAfterBlocks (block ∘ H) b d_q = block (rawP ⟨204 + 2 * b, by
        have := (Online.stops e₀ rawP).scan.isLt; omega⟩) ∧
      (b < 8 →
        queryWords ((block ∘ H) (octets (value (queryAfterBlocks (block ∘ H) b d_q)) ++ [1])) 0#usize 8 =
          List.ofFn (fun j : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (m := 8) (n := 8) (⟨b, by omega⟩, j))))) := by
  intro rawP d_q toU32
  have hslot : ∀ (n : Fin 245) (hn : n.val < 221) (tail : Bytes)
      (hop : operation (Online.stops e₀ rawP) n.val = .readAt tail),
      replies L i n = H (octets (replies L i ⟨parentAt (Online.stops e₀ rawP) n.val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by intro h0; rw [h0] at hop; simp [operation] at hop)).trans n.isLt⟩) ++ tail) := by
    intro n hn tail hop
    subst hL
    have hneed := needed_lt_221 W (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) i hlive hcirc n.val hn
    have hne0 : n.val ≠ 0 := by intro h0; rw [h0] at hop; simp [operation] at hop
    have hnext : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W
        (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) (.inr (i, n)) =
        some (octets (replies (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) i
          ⟨parentAt (Online.stops e₀ (replies (MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W) i)) n.val,
            (Forest.Derivation.Extended.Schedule.backwards _ _ hne0).trans n.isLt⟩) ++ tail) := by
      unfold Online.next; dsimp only
      rw [ite_eq_left hneed]
      unfold Online.transcript
      dsimp only
      rw [dite_eq_right hne0]
      change (match operation (Online.stops e₀ rawP) n.val with | _ => _) = _
      rw [hop]
    exact (replies_logOf_eq H a t actOf hv W i n _ hnext).1
  intro b
  induction b with
  | zero =>
    intro hb
    refine ⟨rfl, fun _ => ?_⟩
    have h205 : replies L i ⟨205, by decide⟩ = H (octets (rawP 204) ++ [1]) := by
      have hop : operation (Online.stops e₀ rawP) 205 = .readAt [1] := by
        unfold operation; simp
      have hp : parentAt (Online.stops e₀ rawP) 205 = 204 := by
        unfold parentAt endAt; simp
      have hs := hslot ⟨205, by decide⟩ (by decide) [1] hop
      simpa [hp] using hs
    have hbl : (block ∘ H) (octets (value (queryAfterBlocks (block ∘ H) 0 d_q)) ++ [1]) = block (rawP ⟨205, by decide⟩) := by
      simp only [queryAfterBlocks, Function.comp_apply, d_q, roundtrip, ← h205]; rfl
    rw [hbl]
    -- Expand `queryWords` on 8 elements and compare each entry via `queryWord_eq_line`
    apply List.ext_getElem
    · rw [queryWords_length, List.length_ofFn]
    · intro k hk1 hk2
      have hk8 : k < 8 := by simpa [List.length_ofFn] using hk2
      rw [List.getElem_ofFn]
      apply UScalar.val_eq_imp
      have hqw_at := queryWords_getElem (block (rawP ⟨205, by decide⟩)) 8 0#usize (by decide) k hk8
      rw [hqw_at]
      have h0k : (0#usize).val + k = k := by simp
      simp only [h0k]
      exact queryWord_eq_line (fun c : Fin 8 => rawP (number (.inr (.inl c)))) ⟨0, by decide⟩ ⟨k, hk8⟩
  | succ b ih =>
    intro hb
    have hscan_lt : (Online.stops e₀ rawP).scan.val < 8 := (Online.stops e₀ rawP).scan.isLt
    have hprev := (ih (by omega)).1
    have hstep2 : replies L i ⟨204 + 2 * (b + 1), by omega⟩ =
        H (octets (rawP ⟨204 + 2 * b, by omega⟩) ++ [2]) := by
      have hop : operation (Online.stops e₀ rawP) (204 + 2 * (b + 1)) = .readAt [2] := by
        unfold operation
        have hlt : 204 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left hlt]
        have hdiv : (204 + 2 * (b + 1) - 205) / 2 = b := by omega
        have hmod : (204 + 2 * (b + 1)) % 2 = 0 := by omega
        rw [hdiv, ite_eq_left (by omega : b ≤ (Online.stops e₀ rawP).scan.val), hmod]; rfl
      have hp : parentAt (Online.stops e₀ rawP) (204 + 2 * (b + 1)) = 204 + 2 * b := by
        unfold parentAt endAt
        have hlt : 204 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt]
        omega
      have hs := hslot ⟨204 + 2 * (b + 1), by omega⟩ (by dsimp only; omega) [2] hop
      simpa [hp] using hs
    have hqb : queryAfterBlocks (block ∘ H) (b + 1) d_q = block (rawP ⟨204 + 2 * (b + 1), by omega⟩) := by
      have hsucc : ∀ (n : ℕ) (x : Block),
          queryAfterBlocks (block ∘ H) (n + 1) x = (block ∘ H) (octets (value (queryAfterBlocks (block ∘ H) n x)) ++ [2]) := by
        intro n; induction n with
        | zero => intro x; rfl
        | succ n ihn => intro x; simp only [queryAfterBlocks]; exact ihn _
      rw [hsucc, hprev, Function.comp_apply, roundtrip, ← hstep2]
    refine ⟨hqb, fun hb8 => ?_⟩
    have hodd : replies L i ⟨205 + 2 * (b + 1), by omega⟩ =
        H (octets (rawP ⟨204 + 2 * (b + 1), by omega⟩) ++ [1]) := by
      have hop : operation (Online.stops e₀ rawP) (205 + 2 * (b + 1)) = .readAt [1] := by
        unfold operation
        have hlt : 205 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left hlt]
        have hdiv : (205 + 2 * (b + 1) - 205) / 2 = b + 1 := by omega
        have hmod : (205 + 2 * (b + 1)) % 2 = 1 := by omega
        rw [hdiv, ite_eq_left hb, hmod]; rfl
      have hp : parentAt (Online.stops e₀ rawP) (205 + 2 * (b + 1)) = 204 + 2 * (b + 1) := by
        unfold parentAt endAt
        have hlt : 205 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt]
        omega
      have hs := hslot ⟨205 + 2 * (b + 1), by omega⟩ (by dsimp only; omega) [1] hop
      simpa [hp] using hs
    have hbl : (block ∘ H) (octets (value (queryAfterBlocks (block ∘ H) (b + 1) d_q)) ++ [1]) =
        block (rawP ⟨205 + 2 * (b + 1), by omega⟩) := by
      rw [hqb, Function.comp_apply, roundtrip, ← hodd]
    rw [hbl]
    apply List.ext_getElem
    · rw [queryWords_length, List.length_ofFn]
    · intro k hk1 hk2
      have hk8 : k < 8 := by simpa [List.length_ofFn] using hk2
      rw [List.getElem_ofFn]
      apply UScalar.val_eq_imp
      have hqw_at := queryWords_getElem (block (rawP ⟨205 + 2 * (b + 1), by omega⟩)) 8 0#usize (by decide) k hk8
      rw [hqw_at]
      have h0k : (0#usize).val + k = k := by simp
      simp only [h0k]
      exact queryWord_eq_line (fun c : Fin 8 => rawP (number (.inr (.inl c)))) ⟨b + 1, hb8⟩ ⟨k, hk8⟩

/-! ### 6. Opening bytes and padded paths match `Wire.opening` and `Wire.pad` -/

theorem folding_bytes_eq_wire (L : Online.Log) (i : Fin 8)
    (ood_b inact_b c0_b r2_b c1_b fm_b : Bytes)
    (h133 : ood_b = Wire.frame L i 133 38)
    (h193 : inact_b = Wire.frame L i 193 38)
    (h196 : c0_b = Wire.frame L i 196 38)
    (h200 : r2_b ++ c1_b = Wire.frame L i 200 38)
    (h204 : fm_b = Wire.frame L i 204 38) :
    ood_b ++ inact_b ++ c0_b ++ r2_b ++ c1_b ++ fm_b = Wire.folding L i := by
  unfold Wire.folding
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← h133, ← h193, ← h196, ← h200, ← h204, List.append_assoc]

#print axioms needed_lt_221
#print axioms combinedWeightF_eq_dualWeight
#print axioms foldGVal_dualWeight_eq_dual
#print axioms foldGVal_eq_reduced
#print axioms roundPolyG_eq_read_C
#print axioms roundPolyG_eq_read_E
#print axioms foldGVal_reduced_eq_foldedMessage
#print axioms combine_eq_batch
#print axioms inactive_sum_batch_eq_zero
#print axioms permutePoints_blocks_ranks
#print axioms queryOutputs_eq_challenges
#print axioms folding_bytes_eq_wire
end V2.Coupling.Fifteen.Arith
