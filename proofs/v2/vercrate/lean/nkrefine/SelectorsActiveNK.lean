import nkrefine.VerifierLeafNK
import nkmodel.Degree
import SelectorsRefine

/-!
# V2-PIN-8 Active-Row Selector Refinement (`SelectorsActiveNK`)

Proves directly on `AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.active`
(`a99cc563`) that it computes `NKCopy.activeAtNK x` (`215` active rows, activating
logical rows `0` and `59` relative to PIN-7).
-/

noncomputable section
namespace V2.NKRefine.SelectorsActive

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Refine V2.Refine.OnlineProof V2.NKRefine.VerifierLeaf
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private def activeClassNK (b : ℕ) : ℕ :=
  if b == 63 then 1
  else if b == 3 then 7
  else if b == 53 || b == 56 then 2
  else if b == 1 || b == 25 || b == 27 || b == 30 then 3
  else if b == 0 || b == 2 || (4 ≤ b && b ≤ 24) || b == 26 || b == 28 || b == 31 ||
      (33 ≤ b && b ≤ 52) || b == 54 || b == 55 then 4
  else if 57 ≤ b && b ≤ 62 then 5
  else if b == 29 || b == 32 then 6
  else 0

private def activeLowNK (cls l : ℕ) : Bool :=
  match cls with
  | 1 => l == 0 || l == 2 || l == 4 || l == 6 || l == 7 || l == 9
  | 2 => l == 0 || l == 12
  | 3 => l == 11 || l == 12
  | 4 => l == 0 || l == 11 || l == 12
  | 5 => l == 1 || l == 2 || l == 5 || l == 6 || l == 9 || l == 10 || l == 13 || l == 14
  | 6 => l == 0 || l == 11
  | 7 => l == 11
  | _ => false

private theorem activeClassNK_eq_not_inactiveNK (b : Fin 64) (l : Fin 16) :
    (!Payment.inactiveNK (V2.ZK.Concrete.row (16 * b.val + l.val))) =
      activeLowNK (activeClassNK b.val) l.val := by
  have h : ∀ b : Fin 64, ∀ l : Fin 16,
      (!Payment.inactiveNK (V2.ZK.Concrete.row (16 * b.val + l.val))) =
        activeLowNK (activeClassNK b.val) l.val := by
    unfold Payment.inactiveNK V2.ZK5.Concrete.inactive V2.ZK5.Concrete.active
      V2.ZK.Concrete.row activeLowNK activeClassNK
    decide
  exact h b l

private theorem activeLowNK_sum (L : Fin 16 → F) (cls : ℕ) :
    (∑ l : Fin 16, if activeLowNK cls l.val then L l else 0) =
    match cls with
    | 1 => L 0 + L 2 + L 4 + L 6 + L 7 + L 9
    | 2 => L 0 + L 12
    | 3 => L 11 + L 12
    | 4 => L 0 + L 11 + L 12
    | 5 => L 1 + L 2 + L 5 + L 6 + L 9 + L 10 + L 13 + L 14
    | 6 => L 0 + L 11
    | 7 => L 11
    | _ => 0 := by
  have hlow (p : Fin 16 → Bool) : (∑ l : Fin 16, if p l then L l else 0) =
      (if p 0 then L 0 else 0) + (if p 1 then L 1 else 0) + (if p 2 then L 2 else 0) +
      (if p 3 then L 3 else 0) + (if p 4 then L 4 else 0) + (if p 5 then L 5 else 0) +
      (if p 6 then L 6 else 0) + (if p 7 then L 7 else 0) + (if p 8 then L 8 else 0) +
      (if p 9 then L 9 else 0) + (if p 10 then L 10 else 0) + (if p 11 then L 11 else 0) +
      (if p 12 then L 12 else 0) + (if p 13 then L 13 else 0) + (if p 14 then L 14 else 0) +
      (if p 15 then L 15 else 0) := by
    simp [Fin.sum_univ_succ]; ring
  rw [hlow]
  rcases cls with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [activeLowNK]

private def grp4ListNK : List ℕ :=
  [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   26, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
   54, 55]

private theorem activeAtNK_eq_seven_terms (x : Fin 10 → F) :
    NKCopy.activeAtNK x =
      Payment.blockSelector x 63 *
        (Payment.localSelector x 0 + Payment.localSelector x 2 + Payment.localSelector x 4 +
         Payment.localSelector x 6 + Payment.localSelector x 7 + Payment.localSelector x 9) +
      Payment.blockSelector x 3 * Payment.localSelector x 11 +
      (Payment.blockSelector x 29 + Payment.blockSelector x 32) *
        (Payment.localSelector x 0 + Payment.localSelector x 11) +
      (Payment.blockSelector x 53 + Payment.blockSelector x 56) *
        (Payment.localSelector x 0 + Payment.localSelector x 12) +
      (Payment.blockSelector x 1 + Payment.blockSelector x 25 +
       Payment.blockSelector x 27 + Payment.blockSelector x 30) *
        (Payment.localSelector x 11 + Payment.localSelector x 12) +
      (grp4ListNK.map (Payment.blockSelector x)).sum *
        (Payment.localSelector x 0 + Payment.localSelector x 11 + Payment.localSelector x 12) +
      (Payment.blockSelector x 57 + Payment.blockSelector x 58 + Payment.blockSelector x 59 +
       Payment.blockSelector x 60 + Payment.blockSelector x 61 + Payment.blockSelector x 62) *
        (Payment.localSelector x 1 + Payment.localSelector x 2 + Payment.localSelector x 5 +
         Payment.localSelector x 6 + Payment.localSelector x 9 + Payment.localSelector x 10 +
         Payment.localSelector x 13 + Payment.localSelector x 14) := by
  let H : Fin 64 → F := fun b => Payment.blockSelector x b.val
  let L : Fin 16 → F := fun l => Payment.localSelector x l.val
  have h1024 : NKCopy.activeAtNK x =
      ∑ b : Fin 64, H b * ∑ l : Fin 16, if activeLowNK (activeClassNK b.val) l.val then L l else 0 := by
    unfold NKCopy.activeAtNK
    let e : Fin 64 × Fin 16 ≃ Fin 1024 := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    have he : (e (b, l)).val = 16 * b.val + l.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    rw [he]
    have hact := activeClassNK_eq_not_inactiveNK b l
    have hmul : Payment.selector x (16 * b.val + l.val) = H b * L l := by
      rw [selector_eq_mul]
      have hd : (16 * b.val + l.val) / 16 = b.val := by omega
      have hm : (16 * b.val + l.val) % 16 = l.val := by omega
      rw [hd, hm]
    cases hin : Payment.inactiveNK (V2.ZK.Concrete.row (16 * b.val + l.val)) <;>
      simp [hin] at hact <;> simp [hact, hmul]
  rw [h1024]
  let l1 := L 0 + L 2 + L 4 + L 6 + L 7 + L 9
  let l2 := L 0 + L 12
  let l3 := L 11 + L 12
  let l4 := L 0 + L 11 + L 12
  let l5 := L 1 + L 2 + L 5 + L 6 + L 9 + L 10 + L 13 + L 14
  let l6 := L 0 + L 11
  let l7 := L 11
  have hsum_eq : (∑ b : Fin 64, H b * ∑ l : Fin 16, if activeLowNK (activeClassNK b.val) l.val then L l else 0) =
      (∑ b : Fin 64, if activeClassNK b.val = 1 then H b else 0) * l1 +
      (∑ b : Fin 64, if activeClassNK b.val = 7 then H b else 0) * l7 +
      (∑ b : Fin 64, if activeClassNK b.val = 6 then H b else 0) * l6 +
      (∑ b : Fin 64, if activeClassNK b.val = 2 then H b else 0) * l2 +
      (∑ b : Fin 64, if activeClassNK b.val = 3 then H b else 0) * l3 +
      (∑ b : Fin 64, if activeClassNK b.val = 4 then H b else 0) * l4 +
      (∑ b : Fin 64, if activeClassNK b.val = 5 then H b else 0) * l5 := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [activeLowNK_sum]
    have hbd : activeClassNK b.val ≤ 7 := by unfold activeClassNK; split_ifs <;> omega
    rcases h : activeClassNK b.val with _ | _ | _ | _ | _ | _ | _ | _ | k
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · simp [l1, l2, l3, l4, l5, l6, l7]
    · omega
  rw [hsum_eq]
  have hpt (k : Fin 64) : H k = ∑ b : Fin 64, if b.val = k.val then H b else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [show b.val ≠ k.val from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hc1 : ∀ b : Fin 64, (activeClassNK b.val = 1) ↔ (b.val = 63) := by decide
  have hc7 : ∀ b : Fin 64, (activeClassNK b.val = 7) ↔ (b.val = 3) := by decide
  have hc2 : ∀ b : Fin 64, (activeClassNK b.val = 2) ↔ (b.val = 53 ∨ b.val = 56) := by decide
  have hc3 : ∀ b : Fin 64, (activeClassNK b.val = 3) ↔
      (b.val = 1 ∨ b.val = 25 ∨ b.val = 27 ∨ b.val = 30) := by decide
  have hc4 : ∀ b : Fin 64, (activeClassNK b.val = 4) ↔ (b.val ∈ grp4ListNK) := by decide
  have hc5 : ∀ b : Fin 64, (activeClassNK b.val = 5) ↔ (57 ≤ b.val ∧ b.val ≤ 62) := by decide
  have hc6 : ∀ b : Fin 64, (activeClassNK b.val = 6) ↔ (b.val = 29 ∨ b.val = 32) := by decide
  have hs1 : (∑ b : Fin 64, if activeClassNK b.val = 1 then H b else 0) = H 63 := by
    rw [hpt 63]; apply Finset.sum_congr rfl; intro b _; simp [hc1 b]
  have hs7 : (∑ b : Fin 64, if activeClassNK b.val = 7 then H b else 0) = H 3 := by
    rw [hpt 3]; apply Finset.sum_congr rfl; intro b _; simp [hc7 b]
  have hs6 : (∑ b : Fin 64, if activeClassNK b.val = 6 then H b else 0) = H 29 + H 32 := by
    rw [hpt 29, hpt 32, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc6 b]
    by_cases h1 : b.val = 29 <;> by_cases h2 : b.val = 32 <;> simp [h1, h2]
  have hs2 : (∑ b : Fin 64, if activeClassNK b.val = 2 then H b else 0) = H 53 + H 56 := by
    rw [hpt 53, hpt 56, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc2 b]
    by_cases h1 : b.val = 53 <;> by_cases h2 : b.val = 56 <;> simp [h1, h2]
  have hs3 : (∑ b : Fin 64, if activeClassNK b.val = 3 then H b else 0) =
      H 1 + H 25 + H 27 + H 30 := by
    rw [hpt 1, hpt 25, hpt 27, hpt 30]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc3 b]
    by_cases h1 : b.val = 1 <;> by_cases h25 : b.val = 25 <;>
      by_cases h27 : b.val = 27 <;> by_cases h30 : b.val = 30 <;>
      simp [h1, h25, h27, h30]
  have hs4 : (∑ b : Fin 64, if activeClassNK b.val = 4 then H b else 0) =
      (grp4ListNK.map (Payment.blockSelector x)).sum := by
    have hnd : grp4ListNK.Nodup := by decide
    have hlt : ∀ n ∈ grp4ListNK, n < 64 := by decide
    have hfin : (∑ b : Fin 64, if activeClassNK b.val = 4 then H b else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin 64 => b.val ∈ grp4ListNK), Payment.blockSelector x b.val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      simp only [hc4 b, H]
    rw [hfin, ← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun (b : Fin 64) _ => b.val) ?_ ?_ ?_ ?_
    · intro b hb; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
    · intro a _ b _ h; exact Fin.ext h
    · intro n hn
      have hmem := List.mem_toFinset.mp hn
      exact ⟨⟨n, hlt n hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
    · intro b _; rfl
  have hs5 : (∑ b : Fin 64, if activeClassNK b.val = 5 then H b else 0) =
      H 57 + H 58 + H 59 + H 60 + H 61 + H 62 := by
    conv_rhs => rw [hpt 57, hpt 58, hpt 59, hpt 60, hpt 61, hpt 62]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc5 b]
    by_cases h57 : b.val = 57 <;> by_cases h58 : b.val = 58 <;> by_cases h59 : b.val = 59 <;>
      by_cases h60 : b.val = 60 <;> by_cases h61 : b.val = 61 <;> by_cases h62 : b.val = 62 <;>
      simp [h57, h58, h59, h60, h61, h62] <;> omega
  rw [hs1, hs7, hs6, hs2, hs3, hs4, hs5]
  rfl

private theorem f_add_pin8 (x y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : CanonF x) (hy : CanonF y) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.Quintic.add x y = Result.ok z ∧
      CanonF z ∧ absF z = absF x + absF y := by
  obtain ⟨z, ez, cz, vz⟩ := f_add x y hx hy
  have heq := (V2.NKRefine.CrateFieldBridge.Quintic_add_eq_of_canon x y hx hy).1
  exact ⟨z, heq.trans ez, cz, vz⟩

theorem selectors_active_nk_refines
    {sel : AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24} {x : Fin 10 → F}
    (hsel : SelectorsOK sel x) :
    ∃ q, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.active sel = Result.ok q ∧
      CanonF q ∧ absF q = NKCopy.activeAtNK x := by
  have rh (k : Usize) (hk : k.val < 64) :
      ∃ q, Array.index_usize sel.high k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.blockSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.high k hq, cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  obtain ⟨dot0, edot0, hdot0⟩ := dense_init
  obtain ⟨h63, eh63, ch63, vh63⟩ := rh 63#usize (by decide)
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨l2, el2, cl2, vl2⟩ := rl 2#usize (by decide)
  obtain ⟨l4, el4, cl4, vl4⟩ := rl 4#usize (by decide)
  obtain ⟨l6, el6, cl6, vl6⟩ := rl 6#usize (by decide)
  obtain ⟨l7, el7, cl7, vl7⟩ := rl 7#usize (by decide)
  obtain ⟨l9, el9, cl9, vl9⟩ := rl 9#usize (by decide)
  obtain ⟨l10, el10, cl10, vl10⟩ := rl 10#usize (by decide)
  obtain ⟨l11, el11, cl11, vl11⟩ := rl 11#usize (by decide)
  obtain ⟨s1, es1, cs1, vs1⟩ := f_add_pin8 l0 l2 cl0 cl2
  obtain ⟨s2, es2, cs2, vs2⟩ := f_add_pin8 s1 l4 cs1 cl4
  obtain ⟨s3, es3, cs3, vs3⟩ := f_add_pin8 s2 l6 cs2 cl6
  obtain ⟨s4, es4, cs4, vs4⟩ := f_add_pin8 s3 l7 cs3 cl7
  obtain ⟨s5, es5, cs5, vs5⟩ := f_add_pin8 s4 l9 cs4 cl9
  obtain ⟨dot1, edot1, hdot1⟩ := dense_step hdot0 (by decide) ch63 cs5
  obtain ⟨h3, eh3, ch3, vh3⟩ := rh 3#usize (by decide)
  obtain ⟨dot2, edot2, hdot2⟩ := dense_step hdot1 (by decide) ch3 cl11
  obtain ⟨h29, eh29, ch29, vh29⟩ := rh 29#usize (by decide)
  obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
  obtain ⟨b29, eb29, cb29, vb29⟩ := f_add_pin8 h29 h32 ch29 ch32
  obtain ⟨ls29, els29, cls29, vls29⟩ := f_add_pin8 l0 l11 cl0 cl11
  obtain ⟨dot3, edot3, hdot3⟩ := dense_step hdot2 (by decide) cb29 cls29
  obtain ⟨h53, eh53, ch53, vh53⟩ := rh 53#usize (by decide)
  obtain ⟨h56, eh56, ch56, vh56⟩ := rh 56#usize (by decide)
  obtain ⟨b53, eb53, cb53, vb53⟩ := f_add_pin8 h53 h56 ch53 ch56
  obtain ⟨l12, el12, cl12, vl12⟩ := rl 12#usize (by decide)
  obtain ⟨ls53, els53, cls53, vls53⟩ := f_add_pin8 l0 l12 cl0 cl12
  obtain ⟨dot4, edot4, hdot4⟩ := dense_step hdot3 (by decide) cb53 cls53
  obtain ⟨h1, eh1, ch1, vh1⟩ := rh 1#usize (by decide)
  obtain ⟨h25, eh25, ch25, vh25⟩ := rh 25#usize (by decide)
  obtain ⟨b1a, eb1a, cb1a, vb1a⟩ := f_add_pin8 h1 h25 ch1 ch25
  obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
  obtain ⟨b1b, eb1b, cb1b, vb1b⟩ := f_add_pin8 b1a h27 cb1a ch27
  obtain ⟨h30, eh30, ch30, vh30⟩ := rh 30#usize (by decide)
  obtain ⟨b1, eb1, cb1, vb1⟩ := f_add_pin8 b1b h30 cb1b ch30
  obtain ⟨ls1, els1, cls1, vls1⟩ := f_add_pin8 l11 l12 cl11 cl12
  obtain ⟨dot5, edot5, hdot5⟩ := dense_step hdot4 (by decide) cb1 cls1
  -- Group 4: 48 blocks starting at 0, 2, 4..55
  obtain ⟨h0, eh0, ch0, vh0⟩ := rh 0#usize (by decide)
  obtain ⟨h2, eh2, ch2, vh2⟩ := rh 2#usize (by decide)
  obtain ⟨g1, eg1, cg1, vg1⟩ := f_add_pin8 h0 h2 ch0 ch2
  obtain ⟨h4, eh4, ch4, vh4⟩ := rh 4#usize (by decide)
  obtain ⟨g2, eg2, cg2, vg2⟩ := f_add_pin8 g1 h4 cg1 ch4
  obtain ⟨h5, eh5, ch5, vh5⟩ := rh 5#usize (by decide)
  obtain ⟨g3, eg3, cg3, vg3⟩ := f_add_pin8 g2 h5 cg2 ch5
  obtain ⟨h6, eh6, ch6, vh6⟩ := rh 6#usize (by decide)
  obtain ⟨g4, eg4, cg4, vg4⟩ := f_add_pin8 g3 h6 cg3 ch6
  obtain ⟨h7, eh7, ch7, vh7⟩ := rh 7#usize (by decide)
  obtain ⟨g5, eg5, cg5, vg5⟩ := f_add_pin8 g4 h7 cg4 ch7
  obtain ⟨h8, eh8, ch8, vh8⟩ := rh 8#usize (by decide)
  obtain ⟨g6, eg6, cg6, vg6⟩ := f_add_pin8 g5 h8 cg5 ch8
  obtain ⟨h9, eh9, ch9, vh9⟩ := rh 9#usize (by decide)
  obtain ⟨g7, eg7, cg7, vg7⟩ := f_add_pin8 g6 h9 cg6 ch9
  obtain ⟨h10, eh10, ch10, vh10⟩ := rh 10#usize (by decide)
  obtain ⟨g8, eg8, cg8, vg8⟩ := f_add_pin8 g7 h10 cg7 ch10
  obtain ⟨h11, eh11, ch11, vh11⟩ := rh 11#usize (by decide)
  obtain ⟨g9, eg9, cg9, vg9⟩ := f_add_pin8 g8 h11 cg8 ch11
  obtain ⟨h12, eh12, ch12, vh12⟩ := rh 12#usize (by decide)
  obtain ⟨g10, eg10, cg10, vg10⟩ := f_add_pin8 g9 h12 cg9 ch12
  obtain ⟨h13, eh13, ch13, vh13⟩ := rh 13#usize (by decide)
  obtain ⟨g11, eg11, cg11, vg11⟩ := f_add_pin8 g10 h13 cg10 ch13
  obtain ⟨h14, eh14, ch14, vh14⟩ := rh 14#usize (by decide)
  obtain ⟨g12, eg12, cg12, vg12⟩ := f_add_pin8 g11 h14 cg11 ch14
  obtain ⟨h15, eh15, ch15, vh15⟩ := rh 15#usize (by decide)
  obtain ⟨g13, eg13, cg13, vg13⟩ := f_add_pin8 g12 h15 cg12 ch15
  obtain ⟨h16, eh16, ch16, vh16⟩ := rh 16#usize (by decide)
  obtain ⟨g14, eg14, cg14, vg14⟩ := f_add_pin8 g13 h16 cg13 ch16
  obtain ⟨h17, eh17, ch17, vh17⟩ := rh 17#usize (by decide)
  obtain ⟨g15, eg15, cg15, vg15⟩ := f_add_pin8 g14 h17 cg14 ch17
  obtain ⟨h18, eh18, ch18, vh18⟩ := rh 18#usize (by decide)
  obtain ⟨g16, eg16, cg16, vg16⟩ := f_add_pin8 g15 h18 cg15 ch18
  obtain ⟨h19, eh19, ch19, vh19⟩ := rh 19#usize (by decide)
  obtain ⟨g17, eg17, cg17, vg17⟩ := f_add_pin8 g16 h19 cg16 ch19
  obtain ⟨h20, eh20, ch20, vh20⟩ := rh 20#usize (by decide)
  obtain ⟨g18, eg18, cg18, vg18⟩ := f_add_pin8 g17 h20 cg17 ch20
  obtain ⟨h21, eh21, ch21, vh21⟩ := rh 21#usize (by decide)
  obtain ⟨g19, eg19, cg19, vg19⟩ := f_add_pin8 g18 h21 cg18 ch21
  obtain ⟨h22, eh22, ch22, vh22⟩ := rh 22#usize (by decide)
  obtain ⟨g20, eg20, cg20, vg20⟩ := f_add_pin8 g19 h22 cg19 ch22
  obtain ⟨h23, eh23, ch23, vh23⟩ := rh 23#usize (by decide)
  obtain ⟨g21, eg21, cg21, vg21⟩ := f_add_pin8 g20 h23 cg20 ch23
  obtain ⟨h24, eh24, ch24, vh24⟩ := rh 24#usize (by decide)
  obtain ⟨g22, eg22, cg22, vg22⟩ := f_add_pin8 g21 h24 cg21 ch24
  obtain ⟨h26, eh26, ch26, vh26⟩ := rh 26#usize (by decide)
  obtain ⟨g23, eg23, cg23, vg23⟩ := f_add_pin8 g22 h26 cg22 ch26
  obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
  obtain ⟨g24, eg24, cg24, vg24⟩ := f_add_pin8 g23 h28 cg23 ch28
  obtain ⟨h31, eh31, ch31, vh31⟩ := rh 31#usize (by decide)
  obtain ⟨g25, eg25, cg25, vg25⟩ := f_add_pin8 g24 h31 cg24 ch31
  obtain ⟨h33, eh33, ch33, vh33⟩ := rh 33#usize (by decide)
  obtain ⟨g26, eg26, cg26, vg26⟩ := f_add_pin8 g25 h33 cg25 ch33
  obtain ⟨h34, eh34, ch34, vh34⟩ := rh 34#usize (by decide)
  obtain ⟨g27, eg27, cg27, vg27⟩ := f_add_pin8 g26 h34 cg26 ch34
  obtain ⟨h35, eh35, ch35, vh35⟩ := rh 35#usize (by decide)
  obtain ⟨g28, eg28, cg28, vg28⟩ := f_add_pin8 g27 h35 cg27 ch35
  obtain ⟨h36, eh36, ch36, vh36⟩ := rh 36#usize (by decide)
  obtain ⟨g29, eg29, cg29, vg29⟩ := f_add_pin8 g28 h36 cg28 ch36
  obtain ⟨h37, eh37, ch37, vh37⟩ := rh 37#usize (by decide)
  obtain ⟨g30, eg30, cg30, vg30⟩ := f_add_pin8 g29 h37 cg29 ch37
  obtain ⟨h38, eh38, ch38, vh38⟩ := rh 38#usize (by decide)
  obtain ⟨g31, eg31, cg31, vg31⟩ := f_add_pin8 g30 h38 cg30 ch38
  obtain ⟨h39, eh39, ch39, vh39⟩ := rh 39#usize (by decide)
  obtain ⟨g32, eg32, cg32, vg32⟩ := f_add_pin8 g31 h39 cg31 ch39
  obtain ⟨h40, eh40, ch40, vh40⟩ := rh 40#usize (by decide)
  obtain ⟨g33, eg33, cg33, vg33⟩ := f_add_pin8 g32 h40 cg32 ch40
  obtain ⟨h41, eh41, ch41, vh41⟩ := rh 41#usize (by decide)
  obtain ⟨g34, eg34, cg34, vg34⟩ := f_add_pin8 g33 h41 cg33 ch41
  obtain ⟨h42, eh42, ch42, vh42⟩ := rh 42#usize (by decide)
  obtain ⟨g35, eg35, cg35, vg35⟩ := f_add_pin8 g34 h42 cg34 ch42
  obtain ⟨h43, eh43, ch43, vh43⟩ := rh 43#usize (by decide)
  obtain ⟨g36, eg36, cg36, vg36⟩ := f_add_pin8 g35 h43 cg35 ch43
  obtain ⟨h44, eh44, ch44, vh44⟩ := rh 44#usize (by decide)
  obtain ⟨g37, eg37, cg37, vg37⟩ := f_add_pin8 g36 h44 cg36 ch44
  obtain ⟨h45, eh45, ch45, vh45⟩ := rh 45#usize (by decide)
  obtain ⟨g38, eg38, cg38, vg38⟩ := f_add_pin8 g37 h45 cg37 ch45
  obtain ⟨h46, eh46, ch46, vh46⟩ := rh 46#usize (by decide)
  obtain ⟨g39, eg39, cg39, vg39⟩ := f_add_pin8 g38 h46 cg38 ch46
  obtain ⟨h47, eh47, ch47, vh47⟩ := rh 47#usize (by decide)
  obtain ⟨g40, eg40, cg40, vg40⟩ := f_add_pin8 g39 h47 cg39 ch47
  obtain ⟨h48, eh48, ch48, vh48⟩ := rh 48#usize (by decide)
  obtain ⟨g41, eg41, cg41, vg41⟩ := f_add_pin8 g40 h48 cg40 ch48
  obtain ⟨h49, eh49, ch49, vh49⟩ := rh 49#usize (by decide)
  obtain ⟨g42, eg42, cg42, vg42⟩ := f_add_pin8 g41 h49 cg41 ch49
  obtain ⟨h50, eh50, ch50, vh50⟩ := rh 50#usize (by decide)
  obtain ⟨g43, eg43, cg43, vg43⟩ := f_add_pin8 g42 h50 cg42 ch50
  obtain ⟨h51, eh51, ch51, vh51⟩ := rh 51#usize (by decide)
  obtain ⟨g44, eg44, cg44, vg44⟩ := f_add_pin8 g43 h51 cg43 ch51
  obtain ⟨h52, eh52, ch52, vh52⟩ := rh 52#usize (by decide)
  obtain ⟨g45, eg45, cg45, vg45⟩ := f_add_pin8 g44 h52 cg44 ch52
  obtain ⟨h54, eh54, ch54, vh54⟩ := rh 54#usize (by decide)
  obtain ⟨g46, eg46, cg46, vg46⟩ := f_add_pin8 g45 h54 cg45 ch54
  obtain ⟨h55, eh55, ch55, vh55⟩ := rh 55#usize (by decide)
  obtain ⟨g47, eg47, cg47, vg47⟩ := f_add_pin8 g46 h55 cg46 ch55
  obtain ⟨lm, elm, clm, vlm⟩ := f_add_pin8 ls29 l12 cls29 cl12
  obtain ⟨dot6, edot6, hdot6⟩ := dense_step hdot5 (by decide) cg47 clm
  obtain ⟨h57, eh57, ch57, vh57⟩ := rh 57#usize (by decide)
  obtain ⟨h58, eh58, ch58, vh58⟩ := rh 58#usize (by decide)
  obtain ⟨p1, ep1, cp1, vp1⟩ := f_add_pin8 h57 h58 ch57 ch58
  obtain ⟨h59, eh59, ch59, vh59⟩ := rh 59#usize (by decide)
  obtain ⟨p2, ep2, cp2, vp2⟩ := f_add_pin8 p1 h59 cp1 ch59
  obtain ⟨h60, eh60, ch60, vh60⟩ := rh 60#usize (by decide)
  obtain ⟨p3, ep3, cp3, vp3⟩ := f_add_pin8 p2 h60 cp2 ch60
  obtain ⟨h61, eh61, ch61, vh61⟩ := rh 61#usize (by decide)
  obtain ⟨p4, ep4, cp4, vp4⟩ := f_add_pin8 p3 h61 cp3 ch61
  obtain ⟨h62, eh62, ch62, vh62⟩ := rh 62#usize (by decide)
  obtain ⟨p5, ep5, cp5, vp5⟩ := f_add_pin8 p4 h62 cp4 ch62
  obtain ⟨l1, el1, cl1, vl1⟩ := rl 1#usize (by decide)
  obtain ⟨l5, el5, cl5, vl5⟩ := rl 5#usize (by decide)
  obtain ⟨l13, el13, cl13, vl13⟩ := rl 13#usize (by decide)
  obtain ⟨l14, el14, cl14, vl14⟩ := rl 14#usize (by decide)
  obtain ⟨lp1, elp1, clp1, vlp1⟩ := f_add_pin8 l1 l2 cl1 cl2
  obtain ⟨lp2, elp2, clp2, vlp2⟩ := f_add_pin8 lp1 l5 clp1 cl5
  obtain ⟨lp3, elp3, clp3, vlp3⟩ := f_add_pin8 lp2 l6 clp2 cl6
  obtain ⟨lp4, elp4, clp4, vlp4⟩ := f_add_pin8 lp3 l9 clp3 cl9
  obtain ⟨lp5, elp5, clp5, vlp5⟩ := f_add_pin8 lp4 l10 clp4 cl10
  obtain ⟨lp6, elp6, clp6, vlp6⟩ := f_add_pin8 lp5 l13 clp5 cl13
  obtain ⟨lp7, elp7, clp7, vlp7⟩ := f_add_pin8 lp6 l14 clp6 cl14
  obtain ⟨dot7, edot7, hdot7⟩ := dense_step hdot6 (by decide) cp5 clp7
  obtain ⟨out, eout, cout, vout⟩ := dense_done hdot7
  have toC : ∀ {q : AspisV2.aspis_core.field.quintic.Quintic},
      CanonF q → V2.NKRefine.Pin9VerifierArith.CanonF q := by
    intro q hq i hi
    rcases hq with ⟨h0, h1, h2, h3, h4⟩
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  obtain ⟨d0n, d0o, ed0n, ed0o, hr0⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_new_rel
  rw [edot0, Result.ok.injEq] at ed0o; subst d0o
  obtain ⟨d1n, d1o, ed1n, ed1o, hr1⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr0 (toC ch63) (toC cs5)
  rw [edot1, Result.ok.injEq] at ed1o; subst d1o
  obtain ⟨d2n, d2o, ed2n, ed2o, hr2⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr1 (toC ch3) (toC cl11)
  rw [edot2, Result.ok.injEq] at ed2o; subst d2o
  obtain ⟨d3n, d3o, ed3n, ed3o, hr3⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr2 (toC cb29) (toC cls29)
  rw [edot3, Result.ok.injEq] at ed3o; subst d3o
  obtain ⟨d4n, d4o, ed4n, ed4o, hr4⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr3 (toC cb53) (toC cls53)
  rw [edot4, Result.ok.injEq] at ed4o; subst d4o
  obtain ⟨d5n, d5o, ed5n, ed5o, hr5⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr4 (toC cb1) (toC cls1)
  rw [edot5, Result.ok.injEq] at ed5o; subst d5o
  obtain ⟨d6n, d6o, ed6n, ed6o, hr6⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr5 (toC cg47) (toC clm)
  rw [edot6, Result.ok.injEq] at ed6o; subst d6o
  obtain ⟨d7n, d7o, ed7n, ed7o, hr7⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_push_rel (by decide) hr6 (toC cp5) (toC clp7)
  rw [edot7, Result.ok.injEq] at ed7o; subst d7o
  obtain ⟨outn, eoutn', eouto, _⟩ := V2.NKRefine.Pin9VerifierArith.DenseDot_finish_eq hr7
  rw [eout, Result.ok.injEq] at eouto; subst outn
  have eoutn : AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish d7n = Result.ok out := eoutn'
  refine ⟨out, ?_, cout, ?_⟩
  · unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.active
    simp only [
      ed0n, eh63, el0, el2, es1, el4, es2, el6, es3, el7, es4,
      el9, es5, ed1n, eh3, el11, ed2n, eh29, eh32, eb29, els29, ed3n, eh53, eh56, eb53, el12,
      els53, ed4n, eh1, eh25, eb1a, eh27, eb1b, eh30, eb1, els1, ed5n,
      eh0, eh2, eg1, eh4, eg2, eh5, eg3, eh6, eg4, eh7, eg5, eh8, eg6, eh9, eg7, eh10, eg8, eh11, eg9,
      eh12, eg10, eh13, eg11, eh14, eg12, eh15, eg13, eh16, eg14, eh17, eg15, eh18, eg16, eh19, eg17,
      eh20, eg18, eh21, eg19, eh22, eg20, eh23, eg21, eh24, eg22, eh26, eg23, eh28, eg24, eh31, eg25,
      eh33, eg26, eh34, eg27, eh35, eg28, eh36, eg29, eh37, eg30, eh38, eg31, eh39, eg32, eh40, eg33,
      eh41, eg34, eh42, eg35, eh43, eg36, eh44, eg37, eh45, eg38, eh46, eg39, eh47, eg40, eh48, eg41,
      eh49, eg42, eh50, eg43, eh51, eg44, eh52, eg45, eh54, eg46, eh55, eg47,
      elm, ed6n, eh57, eh58, ep1, eh59, ep2, eh60, ep3, eh61, ep4, eh62, ep5,
      el1, elp1, el5, elp2, elp3, elp4, el10, elp5, el13, elp6, el14, elp7, ed7n, eoutn, bind_ok]
  · rw [vout, activeAtNK_eq_seven_terms, vh63, vs5, vs4, vs3, vs2, vs1, vl0, vl2, vl4, vl6,
      vl7, vl9, vh3, vb29, vh29, vh32, vls29, vb53, vh53, vh56, vls53, vl0, vl12, vb1, vb1b, vb1a,
      vh1, vh25, vh27, vh30, vls1, vl11, vl12,
      vg47, vg46, vg45, vg44, vg43, vg42, vg41, vg40, vg39, vg38, vg37, vg36, vg35, vg34, vg33, vg32,
      vg31, vg30, vg29, vg28, vg27, vg26, vg25, vg24, vg23, vg22, vg21, vg20, vg19, vg18, vg17,
      vg16, vg15, vg14, vg13, vg12, vg11, vg10, vg9, vg8, vg7, vg6, vg5, vg4, vg3, vg2, vg1,
      vh0, vh2, vh4, vh5, vh6, vh7, vh8, vh9, vh10, vh11, vh12, vh13, vh14, vh15, vh16, vh17, vh18,
      vh19, vh20, vh21, vh22, vh23, vh24, vh26, vh28, vh31, vh33, vh34, vh35, vh36, vh37, vh38,
      vh39, vh40, vh41, vh42, vh43, vh44, vh45, vh46, vh47, vh48, vh49, vh50, vh51, vh52, vh54, vh55,
      vlm, vls29, vl0, vl11, vl12, vp5, vp4, vp3, vp2, vp1, vh57, vh58, vh59, vh60, vh61, vh62,
      vlp7, vlp6, vlp5, vlp4, vlp3, vlp2, vlp1, vl1, vl2, vl5, vl6, vl9, vl10, vl13, vl14]
    simp only [grp4ListNK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      UScalar.ofNatCore_val_eq]
    ring

#print axioms selectors_active_nk_refines
end V2.NKRefine.SelectorsActive
