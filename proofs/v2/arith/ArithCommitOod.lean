import ArithCommitLog

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open aspis_core.field aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-! ### 1. Generic weighted answer lemma for rows 27 (`r = 0..3`) and 30 (`r = 4..6`) -/

private theorem rowOrder_swapDigits (j : Fin 1024) :
    Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
  apply Payment.number.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [Payment.rowNumber]
  exact congrArg Fin.val (Payment.involution j)

private theorem swapDigits_val_eq_row (j : Fin 1024) :
    (Payment.swapDigits j).val = Concrete.row j.val := rfl

/-- For `r < 7` and `c : Fin 30`, `answerAt` on the model's `Concrete.full` and `jointMatrix`
equals the exact weighted inner product `∑ j : Fin 1024, weights pts r j * coeffF c j`. -/
theorem answerAt_eq_weights_sum
    (pts : Points) (w : IOP.Witness M) (v : V F 3072)
    (r : ℕ) (hr : r < 7) (c : IOP.Col) :
    answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) r c =
      ∑ j : Fin 1024, Concrete.weights pts r j.val *
        (if hc : c.val < 27 then algebraMap M F (coeffs w ⟨c.val, hc⟩ j)
         else v (atCol ⟨c.val - 27, by omega⟩ j)) := by
  unfold answerAt
  have hrmod : (Fin.ofNat 92 (r + 1)).val = r + 1 := Nat.mod_eq_of_lt (by omega)
  by_cases hc : c.val < 27
  · rw [dite_eq_left hc]
    unfold baseWeight
    have hne : (Fin.ofNat 92 (r + 1)).val ≠ 0 := by rw [hrmod]; omega
    have hlt8 : (Fin.ofNat 92 (r + 1)).val < 8 := by rw [hrmod]; omega
    rw [ite_eq_right hne, dite_eq_left hlt8]
    have hsum : (∑ k : Fin 5, Concrete.full pts w ⟨c.val, hc⟩
        ⟨(Fin.ofNat 92 (r + 1)).val - 1 + 7 * k.val, by omega⟩ • Concrete.Fibre.Base.basis k) =
        Wire.weighted pts w ⟨c.val, hc⟩ (Fin.ofNat 92 (r + 1)) := by
      simp only [byComponent pts w ⟨c.val, hc⟩ (Fin.ofNat 92 (r + 1)) hne hlt8,
        Concrete.Fibre.Base.component]
      exact Concrete.Fibre.Base.unpack _
    rw [hsum]
    unfold Wire.weighted
    apply Finset.sum_congr rfl
    intro j _
    rw [dite_eq_left hc]
    unfold Concrete.W
    rw [ite_eq_right hne, ite_eq_left hlt8, hrmod, Nat.add_sub_cancel]
  · rw [dite_eq_right hc]
    have hi_val : 92 * (c.val - 27) + r + 1 < 600 := by omega
    have hi_eq : (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)).val = 92 * (c.val - 27) + r + 1 :=
      Nat.mod_eq_of_lt hi_val
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    let col : Fin 3 := ⟨c.val - 27, by omega⟩
    have hlt276 : (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)).val < 276 := by rw [hi_eq]; omega
    have hdiv : (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)).val / 92 = col.val := by
      rw [hi_eq]; dsimp [col]; omega
    have hmod : (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)).val % 92 = r + 1 := by
      rw [hi_eq]; omega
    have hpart :
        (∑ k : Fin 3072, jointMatrix pts (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)) k * v k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3072 => k.val / 1024 = col.val),
            jointMatrix pts (Fin.ofNat 600 (92 * (c.val - 27) + r + 1)) k * v k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      unfold jointMatrix
      dsimp only
      rw [ite_eq_left hlt276, hdiv, ite_eq_right (Ne.symm hk), zero_mul]
    rw [hpart]
    symm
    refine Finset.sum_bij (fun j _ => atCol col j) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, atCol]
      omega
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq
      simp only [atCol] at hv
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.val % 1024, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; simp only [atCol]; omega
    · intro j _
      rw [dite_eq_right hc]
      unfold jointMatrix
      dsimp only
      have hkc : (atCol col j).val / 1024 = col.val := by simp only [atCol]; omega
      have hkj : (atCol col j).val % 1024 = j.val := by simp only [atCol]; omega
      simp only [ite_eq_left hlt276, hdiv, hkc, ↓reduceIte, hmod, hkj]
      unfold Concrete.W
      rw [ite_eq_right (by omega : r + 1 ≠ 0), ite_eq_left (by omega : r + 1 < 8), Nat.add_sub_cancel]

private theorem succCarry_eq_prod (x : Fin 10 → F) :
    ∀ (k : ℕ) (_hk : k ≤ 10),
      succCarry x k = ∏ j : Fin 10, if 10 - k ≤ j.val then x j else 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [succCarry]
    symm
    apply Finset.prod_eq_one
    intro j _
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro hk
    have hlt : k < 10 := by omega
    rw [succCarry, dite_eq_left hlt, ih (by omega)]
    let j0 : Fin 10 := ⟨9 - k, by omega⟩
    have hsplit := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin 10 => if 10 - (k + 1) ≤ j.val then x j else 1) (Finset.mem_univ j0)).symm
    rw [hsplit]
    have h0 : (if 10 - (k + 1) ≤ j0.val then x j0 else 1) = x j0 := by
      rw [ite_eq_left (by dsimp [j0]; omega)]
    rw [h0]
    congr 1
    have her : (∏ j : Fin 10, if 10 - k ≤ j.val then x j else 1) =
        (if 10 - k ≤ j0.val then x j0 else 1) *
          ∏ j ∈ Finset.univ.erase j0, (if 10 - k ≤ j.val then x j else 1) :=
      (Finset.mul_prod_erase Finset.univ
        (fun j : Fin 10 => if 10 - k ≤ j.val then x j else 1) (Finset.mem_univ j0)).symm
    rw [her, ite_eq_right (by dsimp [j0]; omega), one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hnev : j.val ≠ 9 - k := fun h => hne (Fin.ext h)
    by_cases hge : 10 - k ≤ j.val
    · rw [ite_eq_left hge, ite_eq_left (by omega)]
    · rw [ite_eq_right hge, ite_eq_right (by omega)]

private theorem shifted_eq_shift (pts : Points) (r : Fin 3) :
    Concrete.shifted pts r.val =
      (if r.val = 0 then pts.x else if r.val = 1 then succPointF pts.x else xor12PointF pts.x) := by
  funext i
  unfold Concrete.shifted
  fin_cases r
  · simp only [↓reduceIte]
  · simp only [one_ne_zero, ↓reduceIte]
    unfold succPointF
    have hcarry : (∏ j : Fin 10, if i < j then pts.x j else 1) = succCarry pts.x (9 - i.val) := by
      rw [succCarry_eq_prod pts.x (9 - i.val) (by omega)]
      apply Finset.prod_congr rfl
      intro j _
      have hiff : i < j ↔ 10 - (9 - i.val) ≤ j.val := by
        change i.val < j.val ↔ 10 - (9 - i.val) ≤ j.val; omega
      exact if_congr hiff rfl rfl
    rw [hcarry]; ring
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    unfold xor12PointF; rfl

/-- Sumcheck point claims `claims[r][c]` (`r = 0, 1, 2`) match `answerAt b y1 r c`. -/
theorem mleEval_eq_answerAt
    (pts : Points) (w : IOP.Witness M) (v : V F 3072)
    (cols : f5w24_prover.ColumnsRef)
    (hcols : ∀ (c : IOP.Col) (j : Fin 1024),
      colsEval cols c (Payment.swapDigits j) =
        if hc : c.val < 27 then algebraMap M F (coeffs w ⟨c.val, hc⟩ j)
        else v (atCol ⟨c.val - 27, by omega⟩ j))
    (r : Fin 3) (c : IOP.Col) :
    mleEval (colsEval cols c)
        (if r.val = 0 then pts.x else if r.val = 1 then succPointF pts.x else xor12PointF pts.x) =
      answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) r.val c := by
  rw [answerAt_eq_weights_sum pts w v r.val (by omega) c, ← shifted_eq_shift pts r]
  unfold mleEval
  symm
  refine Finset.sum_bij (fun j _ => Payment.swapDigits j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j1 _ j2 _ heq
    have h := congrArg Payment.swapDigits heq
    rw [Payment.involution, Payment.involution] at h
    exact h
  · intro k _
    exact ⟨Payment.swapDigits k, Finset.mem_univ _, Payment.involution k⟩
  · intro j _
    rw [hcols c j]
    unfold Concrete.weights mleWeight
    rw [ite_eq_left r.isLt, swapDigits_val_eq_row j]

/-- Extra claim `extraClaim coeffF pts.x c` matches `answerAt b y1 3 c`. -/
theorem extraClaim_eq_answerAt
    (pts : Points) (w : IOP.Witness M) (v : V F 3072)
    (coeffF : Fin 30 → Fin 1024 → F)
    (hcoeff : ∀ (c : IOP.Col) (j : Fin 1024),
      coeffF c j =
        if hc : c.val < 27 then algebraMap M F (coeffs w ⟨c.val, hc⟩ j)
        else v (atCol ⟨c.val - 27, by omega⟩ j))
    (c : IOP.Col) :
    extraClaim coeffF pts.x c =
      answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) 3 c := by
  rw [answerAt_eq_weights_sum pts w v 3 (by omega) c]
  unfold extraClaim
  simp_rw [← hcoeff c]
  have hw : ∀ j : Fin 1024,
      Concrete.weights pts 3 j.val * coeffF c j =
        ∑ i : Fin 10, ∑ h : Fin 28,
          (if j.val = Concrete.maskIndex i.val h.val then pts.x i ^ h.val else 0) * coeffF c j := by
    intro j
    unfold Concrete.weights
    rw [ite_eq_right (by omega : ¬ (3 : ℕ) < 3), ite_eq_left rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
  simp_rw [hw]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  have hlt : maskSlot i.val h.val < 1024 := maskSlot_lt i.val h.val i.isLt h.isLt
  have hms : maskSlot i.val h.val = Concrete.maskIndex i.val h.val := maskSlot_eq_maskIndex i.val h.val i.isLt
  let j0 : Fin 1024 := ⟨maskSlot i.val h.val, hlt⟩
  rw [Finset.sum_eq_single j0]
  · rw [ite_eq_left hms]; ring
  · intro j _ hne
    have hnev : j.val ≠ Concrete.maskIndex i.val h.val := fun heq => hne (Fin.ext (heq.trans hms.symm))
    rw [ite_eq_right hnev, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ j0) hmem

/-! ### 2. Row 27 frame equality (`claim_payload_eq_frame`) -/

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer sumcheckTrace drawAt encF extraClaim
  answerAt jointMatrix Concrete.weights

private theorem ofFn_congr_len {α : Type} {m n : ℕ} (heq : m = n) (f : Fin m → α) (g : Fin n → α)
    (h : ∀ j : Fin m, f j = g ⟨j.val, heq ▸ j.isLt⟩) :
    List.ofFn f = List.ofFn g := by
  subst heq
  exact congrArg List.ofFn (funext h)

private theorem ofFn_flatten_add {α : Type} {a b : ℕ} (f : Fin a → List α) (g : Fin b → List α)
    (h : Fin (a + b) → List α)
    (hl : ∀ j : Fin a, f j = h ⟨j.val, by omega⟩)
    (hr : ∀ j : Fin b, g j = h ⟨a + j.val, by omega⟩) :
    (List.ofFn f).flatten ++ (List.ofFn g).flatten = (List.ofFn h).flatten := by
  rw [← List.flatten_append]
  apply congrArg List.flatten
  rw [List.ofFn_add]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext hl)) (congrArg List.ofFn (funext hr))

private theorem ofFn_flatten_three {α : Type} {n : ℕ} (g : Fin 3 → Fin n → List α)
    (h : Fin (3 * n) → List α)
    (h0 : ∀ j : Fin n, g 0 j = h ⟨j.val, by omega⟩)
    (h1 : ∀ j : Fin n, g 1 j = h ⟨n + j.val, by omega⟩)
    (h2 : ∀ j : Fin n, g 2 j = h ⟨2 * n + j.val, by omega⟩) :
    (List.ofFn (fun p : Fin 3 => (List.ofFn (fun l : Fin n => g p l)).flatten)).flatten =
      (List.ofFn h).flatten := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl,
      show (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) from rfl]
  have h12 : (List.ofFn (fun l : Fin n => g 1 l)).flatten ++ (List.ofFn (fun l : Fin n => g 2 l)).flatten =
      (List.ofFn (fun k : Fin (n + n) => h ⟨n + k.val, by omega⟩)).flatten :=
    ofFn_flatten_add _ _ _ h1 (fun j => by
      have heq := h2 j
      have hidx : (⟨2 * n + j.val, by omega⟩ : Fin (3 * n)) = ⟨n + (n + j.val), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx]; exact heq)
  rw [h12]
  have h012 : (List.ofFn (fun l : Fin n => g 0 l)).flatten ++
      (List.ofFn (fun k : Fin (n + n) => h ⟨n + k.val, by omega⟩)).flatten =
      (List.ofFn (fun k : Fin (n + (n + n)) => h ⟨k.val, by omega⟩)).flatten :=
    ofFn_flatten_add _ _ _ h0 (fun _ => rfl)
  rw [h012]
  exact congrArg List.flatten (ofFn_congr_len (by omega) _ h (fun _ => rfl))

private theorem realArith_body_row27
    (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (d : Observer.Expansion) (rawP : Prefix) (k : ℕ) (_hk : k < 600) :
    let z := challenges rawP
    let p := Wire.points e z
    let act := actOf (X d) (copyCh e rawP)
    let b := Concrete.full p (freeMap (X d) + t)
    let y1 := (jointMatrix p).mulVecLin (jointVec e d act)
    (realArith e a t actOf).body d rawP 27 k =
      Concrete.Fibre.Base.proj (Fin.ofNat 5 k) (answerAt b y1 ((k / 5) / 30) (Fin.ofNat 30 (k / 5))) := by
  intro z p act b y1
  unfold realArith; dsimp only
  rw [ite_eq_left (by omega : (27 : ℕ) ≤ 30),
      ite_eq_right (by omega : (27 : ℕ) ≠ 16),
      ite_eq_right (by omega : ¬ (27 : ℕ) < 27),
      ite_eq_right (by omega : (27 : ℕ) ≠ 30), zero_add]

theorem claim_payload_eq_frame
    (H : V2.MultiRho3.Hash) (a : Online.Input) (s : Digest) (i : Fin 8)
    (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (W : Coins)
    (hW : W.expansion i = layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)))
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (coeffF : Fin 30 → Fin 1024 → F)
    (hcoeff_eq : ∀ (c : IOP.Col) (j : Fin 1024),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      let act := actOf (X (layout raw)) (copyCh e₀ (replies L i))
      coeffF c j =
        if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X (layout raw)) + t) ⟨c.val, hc⟩ j)
        else jointVec e₀ (layout raw) act (atCol ⟨c.val - 27, by omega⟩ j))
    (cl : Fin 3 → Fin 30 → F)
    (hcl_eq : ∀ (p : Fin 3) (l : Fin 30),
      let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
      let rawP := replies L i
      let pts := Wire.points e₀ (challenges rawP)
      let act := actOf (X (layout raw)) (copyCh e₀ rawP)
      cl p l = answerAt (Concrete.full pts (freeMap (X (layout raw)) + t))
        ((jointMatrix pts).mulVecLin (jointVec e₀ (layout raw) act)) p.val l)
    (pay27 r27_rec : alloc.vec.Vec U8)
    (hpay : ProverRefine2.bytes pay27.val =
      (List.ofFn (fun p : Fin 3 => (List.ofFn (fun l : Fin 30 => encF (cl p l))).flatten)).flatten ++
      (List.ofFn (fun l : Fin 30 => encF (extraClaim coeffF (Wire.points e₀ (challenges (replies L i))).x l))).flatten)
    (hr27 : ProverRefine2.bytes r27_rec.val = [3] ++ le32 2400 ++ ProverRefine2.bytes pay27.val) :
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    ProverRefine2.bytes pay27.val = Online.body req W L i 27 2400 ∧
    ProverRefine2.bytes r27_rec.val = Wire.frame L i 82 34 ∧
    block (H (oodRow27Key (block (replies L i 81)) (alloc.vec.Vec.deref r27_rec))) =
      block (replies L i 82) := by
  intro req
  let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
  let rawP := replies L i
  let pts := Wire.points e₀ (challenges rawP)
  let act := actOf (X (layout raw)) (copyCh e₀ rawP)
  let w := freeMap (X (layout raw)) + t
  let v := jointVec e₀ (layout raw) act
  let b := Concrete.full pts w
  let y1 := (jointMatrix pts).mulVecLin v
  have hpay_eq : ProverRefine2.bytes pay27.val = Online.body req W L i 27 2400 := by
    have hflat120 : ProverRefine2.bytes pay27.val =
        (List.ofFn (fun m : Fin 120 => encF (answerAt b y1 (m.val / 30) (Fin.ofNat 30 m.val)))).flatten := by
      rw [hpay]
      have hclaims_enc :
          (List.ofFn (fun p : Fin 3 => (List.ofFn (fun l : Fin 30 => encF (cl p l))).flatten)).flatten =
          (List.ofFn (fun m : Fin 90 => encF (answerAt b y1 (m.val / 30) (Fin.ofNat 30 m.val)))).flatten := by
        refine ofFn_flatten_three (fun p l => encF (cl p l))
          (fun m : Fin 90 => encF (answerAt b y1 (m.val / 30) (Fin.ofNat 30 m.val))) ?_ ?_ ?_
        · intro l
          have hd : l.val / 30 = 0 := Nat.div_eq_of_lt l.isLt
          have hm : (Fin.ofNat 30 l.val : Fin 30) = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
          rw [hd, hm]; exact congrArg encF (hcl_eq 0 l)
        · intro l
          have hd : (30 + l.val) / 30 = 1 := by omega
          have hm : (Fin.ofNat 30 (30 + l.val) : Fin 30) = l := Fin.ext (by change (30 + l.val) % 30 = l.val; omega)
          rw [hd, hm]; exact congrArg encF (hcl_eq 1 l)
        · intro l
          have hd : (2 * 30 + l.val) / 30 = 2 := by omega
          have hm : (Fin.ofNat 30 (2 * 30 + l.val) : Fin 30) = l := Fin.ext (by change (2 * 30 + l.val) % 30 = l.val; omega)
          rw [hd, hm]; exact congrArg encF (hcl_eq 2 l)
      have hextra_enc :
          (List.ofFn (fun l : Fin 30 => encF (extraClaim coeffF pts.x l))).flatten =
          (List.ofFn (fun l : Fin 30 => encF (answerAt b y1 3 l))).flatten := by
        apply congrArg List.flatten; apply congrArg List.ofFn; funext l
        exact congrArg encF (extraClaim_eq_answerAt pts w v coeffF hcoeff_eq l)
      rw [hclaims_enc, hextra_enc]
      refine ofFn_flatten_add _ _ (fun m : Fin (90 + 30) => encF (answerAt b y1 (m.val / 30) (Fin.ofNat 30 m.val))) ?_ ?_
      · intro j; rfl
      · intro j
        have hd : (90 + j.val) / 30 = 3 := by omega
        have hm : (Fin.ofNat 30 (90 + j.val) : Fin 30) = j := Fin.ext (by change (90 + j.val) % 30 = j.val; omega)
        rw [hd, hm]
    rw [hflat120, flatten_encF_eq_words]
    have hbody : Online.body req W L i 27 2400 = Online.words req W L i 27 600 := by
      unfold Online.body
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hbody, Online.words]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext k
    have hreal : (realArith e₀ a t actOf).body (W.expansion i) (replies L i) 27 k.val =
        Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val)
          (answerAt b y1 ((k.val / 5) / 30) (Fin.ofNat 30 (k.val / 5))) := by
      rw [hW]
      exact realArith_body_row27 e₀ a t actOf (layout raw) (replies L i) k.val k.isLt
    have hm120 : (⟨k.val / 5, by omega⟩ : Fin 120).val = k.val / 5 := rfl
    exact congrArg (fun m : M => le32 m.val) hreal.symm
  -- Match slot 82 in the log
  have hsh27 : Exchange.shape 27 = some ([3], 2400) := by
    unfold Exchange.shape
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
  have hneed82 : Online.needed e₀ W L i 82 := needed_lt_99 e₀ W L i hlive 82 (by omega)
  have hop82 : operation (Online.stops e₀ (replies L i)) 82 = .absorb 27 := by
    unfold operation
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hpar82 : parentAt (Online.stops e₀ (replies L i)) 82 = 81 := by
    unfold parentAt middleAt beginAt
    rw [ite_eq_left (by omega : 82 < 204), ite_eq_left (by omega : 82 ≤ 192),
        ite_eq_right (by omega : ¬ 82 < 82), ite_eq_left rfl]
  have htr82 : Online.transcript e₀ req W L i 82 =
      some (octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400) := by
    unfold Online.transcript
    dsimp only
    rw [dite_eq_right (by decide : (82 : Fin 245).val ≠ 0),
        show operation (Online.stops e₀ (replies L i)) (82 : Fin 245).val = .absorb 27 from hop82]
    dsimp only
    rw [hsh27, Option.map_some]
    have hp : (⟨parentAt (Online.stops e₀ (replies L i)) (82 : Fin 245).val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 81 := by
      apply Fin.ext; exact hpar82
    rw [hp]
    have hb : (160 + 27 : ℕ).toUInt8 = 187 := by decide
    rw [hb]
  have hL82 : L (.inr (i, 82)) =
      some (octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400,
        H (octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400)) := by
    have hfix := logOf_fixpoint e₀ H a t actOf hv W (.inr (i, 82))
    dsimp only at hfix
    rw [← hL] at hfix
    rw [hfix, show Online.next e₀ req W L (.inr (i, 82)) =
        if Online.needed e₀ W L i 82 then Online.transcript e₀ req W L i 82 else none by
          unfold Online.next; rfl,
      ite_eq_left hneed82, htr82, Option.map_some]
  have hkey82 : Wire.keyAt L (.inr (i, 82)) =
      octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400 := by
    unfold Wire.keyAt; rw [hL82]; rfl
  have hrep82 : replies L i 82 =
      H (octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400) := by
    unfold replies answer; rw [hL82]; rfl
  refine ⟨hpay_eq, ?_, ?_⟩
  · unfold Wire.frame
    have h82 : Fin.ofNat 245 82 = (82 : Fin 245) := rfl
    rw [h82, hkey82, hr27, hpay_eq]
    have hlen34 : (octets (replies L i 81) ++ [0, 187]).length = 34 := by
      rw [List.length_append, show (octets (replies L i 81)).length = 32 by unfold octets; simp]; rfl
    have hrew : octets (replies L i 81) ++ [0, 187] ++ [3] ++ le32 2400 ++ Online.body req W L i 27 2400 =
        (octets (replies L i 81) ++ [0, 187]) ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400) := by
      simp only [List.append_assoc]
    rw [hrew, List.drop_append, hlen34, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (le_refl 34), List.nil_append]
  · unfold oodRow27Key
    have hderef : (alloc.vec.Vec.deref r27_rec).val = r27_rec.val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    rw [roundtrip, hderef, hr27, hpay_eq, hrep82]
    simp only [List.append_assoc]

/-! ### 3. OOD circle sampling (`sample_ood_eq_model`) -/

private theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h2
  have hm : (2 : M) = 0 := (algebraMap M F).injective (by rw [map_ofNat, map_zero]; exact h2)
  have hv := congrArg ZMod.val hm
  change ((2 : ℕ) : M).val = (0 : M).val at hv
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (show 2 < V2.Sound.p by unfold V2.Sound.p; omega)] at hv
  omega

private theorem canonF_limb_lt {x : Quintic} (hx : CanonF x) (k : Fin 5) :
    (x.val[k.val]'(by rw [x.property]; exact k.isLt)).val < V2.Sound.p := by
  unfold CanonF ProverRefine2.limb at hx
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  unfold CanonM31 at h0 h1 h2 h3 h4
  have hg (n : ℕ) (hn : n < 5) :
      (x.val[n]?.getD 0#u32).val = (x.val[n]'(by rw [x.property]; exact hn)).val := by
    rw [List.getElem?_eq_getElem (by rw [x.property]; exact hn)]; rfl
  match k with
  | ⟨0, _⟩ => simpa [hg 0 (by decide)] using h0
  | ⟨1, _⟩ => simpa [hg 1 (by decide)] using h1
  | ⟨2, _⟩ => simpa [hg 2 (by decide)] using h2
  | ⟨3, _⟩ => simpa [hg 3 (by decide)] using h3
  | ⟨4, _⟩ => simpa [hg 4 (by decide)] using h4

private theorem canonF_inj {x y : Quintic} (hx : CanonF x) (hy : CanonF y)
    (heq : absF x = absF y) : x.val = y.val := by
  have hlen : x.val.length = 5 := x.property
  have hleny : y.val.length = 5 := y.property
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hk5 : k < 5 := by omega
  have hq := congrArg (fun z => Payload.quinticBasis z ⟨k, hk5⟩) heq
  rw [quinticBasis_absF x ⟨k, hk5⟩, quinticBasis_absF y ⟨k, hk5⟩] at hq
  have hval := congrArg ZMod.val hq
  change (x.val[k]'hk1).val % V2.Sound.p = (y.val[k]'hk2).val % V2.Sound.p at hval
  rw [Nat.mod_eq_of_lt (canonF_limb_lt hx ⟨k, hk5⟩), Nat.mod_eq_of_lt (canonF_limb_lt hy ⟨k, hk5⟩)] at hval
  exact UScalar.eq_of_val_eq hval

private theorem sameCirclePt_iff {a b : F} {u v : QuinticCirclePoint}
    (hu : OnCircleF a u) (hv : OnCircleF b v) :
    sameCirclePt u v ↔ a = b := by
  constructor
  · intro hsame
    have hx : absF u.x = absF v.x := congrArg absF (Aeneas.Std.Array.ext u.x v.x hsame.1)
    have hy : absF u.y = absF v.y := congrArg absF (Aeneas.Std.Array.ext u.y v.y hsame.2)
    rw [hu.2.2.1, hv.2.2.1] at hx
    rw [hu.2.2.2, hv.2.2.2] at hy
    have ha0 : a ^ 2 + 1 ≠ 0 := f_sq_add_one_ne_zero a
    have hb0 : b ^ 2 + 1 ≠ 0 := f_sq_add_one_ne_zero b
    have h1a : 1 + (1 - a ^ 2) / (a ^ 2 + 1) = 2 / (a ^ 2 + 1) := by
      rw [one_add_div ha0]; congr 1; ring
    have h1b : 1 + (1 - b ^ 2) / (b ^ 2 + 1) = 2 / (b ^ 2 + 1) := by
      rw [one_add_div hb0]; congr 1; ring
    have hdiv : (2 : F) / (a ^ 2 + 1) = 2 / (b ^ 2 + 1) := by
      rw [← h1a, ← h1b, hx]
    have hmul : (a + a) / (a ^ 2 + 1) = a * (2 / (a ^ 2 + 1)) := by
      rw [mul_div_assoc']; congr 1; ring
    have hmulb : (b + b) / (b ^ 2 + 1) = b * (2 / (b ^ 2 + 1)) := by
      rw [mul_div_assoc']; congr 1; ring
    rw [hmul, hmulb, hdiv] at hy
    have hne : (2 : F) / (b ^ 2 + 1) ≠ 0 := div_ne_zero two_ne_zero_F hb0
    exact mul_right_cancel₀ hne hy
  · intro hab
    subst hab
    exact ⟨canonF_inj hu.1 hv.1 (hu.2.2.1.trans hv.2.2.1.symm),
           canonF_inj hu.2.1 hv.2.1 (hu.2.2.2.trans hv.2.2.2.symm)⟩

private theorem outsideDraw_eq_none_iff {X Y : Type} (m : Finset Y) (g : X → Y) :
    ∀ (n : ℕ) (x : Fin n → X),
      RO.outsideDraw m g n x = none ↔ ∀ k : Fin n, g (x k) ∈ m := by
  intro n
  induction n with
  | zero =>
    intro x; simp [RO.outsideDraw]
  | succ n ih =>
    intro x
    unfold RO.outsideDraw
    by_cases h0 : g (x 0) ∈ m
    · rw [dite_eq_left h0, ih (Fin.tail x)]
      constructor
      · intro h k
        refine Fin.cases h0 (fun k' => h k') k
      · intro h k'; exact h k'.succ
    · rw [dite_eq_right h0]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h 0) h0

private theorem outsideDraw_eq_some_of_first {X Y : Type} (m : Finset Y) (g : X → Y) :
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n),
      (∀ k : Fin n, k.val < c.val → g (x k) ∈ m) →
      (hnot : g (x c) ∉ m) →
      RO.outsideDraw m g n x = some ⟨g (x c), hnot⟩ := by
  intro n
  induction n with
  | zero => intro x c; exact Fin.elim0 c
  | succ n ih =>
    intro x c hprev hnot
    unfold RO.outsideDraw
    cases c using Fin.cases with
    | zero =>
      rw [dite_eq_right hnot]
    | succ c' =>
      have h0 : g (x 0) ∈ m := hprev 0 (by simp)
      rw [dite_eq_left h0]
      exact ih (Fin.tail x) c' (fun k hk => hprev k.succ (by simpa using hk)) hnot

private theorem earliest_eq_of_first {n : ℕ} (p : Fin (n + 1) → Prop) (c : Fin (n + 1))
    (hprev : ∀ k : Fin (n + 1), k.val < c.val → ¬ p k) (hc : p c) :
    Online.earliest p = c := by
  unfold Online.earliest
  have hne : (Finset.univ.filter p).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
  · apply Finset.le_min'
    intro k hk
    have hpk : p k := (Finset.mem_filter.mp hk).2
    by_contra hlt
    exact hprev k (Nat.lt_of_not_ge hlt) hpk

private theorem earliest_spec {n : ℕ} (p : Fin (n + 1) → Prop) (h : ∃ m, p m) :
    p (Online.earliest p) := by
  obtain ⟨m, hm⟩ := h
  unfold Online.earliest
  dsimp only
  split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · exact absurd ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩ hne

private theorem earliest_eq_last_of_none {n : ℕ} (p : Fin (n + 1) → Prop)
    (hnone : ∀ k : Fin (n + 1), ¬ p k) :
    Online.earliest p = Fin.last n := by
  unfold Online.earliest
  have hemp : ¬ (Finset.univ.filter p).Nonempty := by
    rintro ⟨k, hk⟩
    exact hnone k (Finset.mem_filter.mp hk).2
  rw [dite_eq_right hemp]

/-- `sample_ood_f_simul` on `(block (replies L i 81), r27_rec)` agrees identically with
`circles e₀ (challenges (replies L i)).1.1`, `Wire.points e₀ (challenges (replies L i)).t`,
and `block (replies L i 131)` in the online log `L`. -/
theorem sample_ood_eq_model {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : V2.MultiRho3.Hash) (hO : DigestSpec inst hash (block ∘ H)) (hopt : OptionTrySpec)
    (a : Online.Input) (i : Fin 8) (t : IOP.Witness M) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (W : Coins) (L : Online.Log)
    (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (r27_rec : alloc.vec.Vec U8)
    (hd27 : block (H (oodRow27Key (block (replies L i 81)) (alloc.vec.Vec.deref r27_rec))) =
      block (replies L i 82)) :
    let rawP := replies L i
    let z := challenges rawP
    let pts := Wire.points e₀ z
    let res := f5w24_verify.sample_ood_f_simul inst (block (rawP 81)) (alloc.vec.Vec.deref r27_rec) hash
    (res = Result.ok none ↔ circles e₀ z.1.1 = none) ∧
    (∀ z0 z1 z2 state31,
      res = Result.ok (some (Array.make 3#usize [z0, z1, z2], state31)) →
      circles e₀ z.1.1 ≠ none ∧
      state31 = block (rawP 131) ∧
      OnCircleF (pts.t 0) z0 ∧ OnCircleF (pts.t 1) z1 ∧ OnCircleF (pts.t 2) z2) := by
  intro rawP z pts res
  let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
  let d27 : Block := block (rawP 82)
  let s := Online.stops e₀ rawP
  have hlog : ∀ ev, L ev = (Online.next e₀ req W L ev).map (fun b => (b, H b)) := fun ev => by
    have hfix := logOf_fixpoint e₀ H a t actOf hv W ev
    dsimp only at hfix
    rw [← hL] at hfix; exact hfix
  let u8Of3 (j : Fin 3) : U8 := if j.val = 0 then 0#u8 else if j.val = 1 then 1#u8 else 2#u8
  have hbyte_u8Of3 : ∀ j : Fin 3, ProverRefine2.byte (u8Of3 j) = j.val.toUInt8 := by
    intro j; fin_cases j <;> rfl
  -- Helper: for attempt `(j, k)` with `k ≤ (s.outside j).val` and prior draws succeeded,
  -- `oodParam (block ∘ H) d27 (u8Of3 j) k = RO.reduce e₀ (rawP (number (.inl (j, k))))`.
  have hslot_eq : ∀ (j : Fin 3) (k : Fin 16)
      (hprev_draws : ∀ j' : Fin 3, j'.val < j.val →
        ∃ k' : Fin 16, RO.reduce e₀ (rawP (number (.inl (j', k')))) ∉ Record.excluded)
      (hprev_k : ∀ k' : Fin 16, k'.val < k.val →
        RO.reduce e₀ (rawP (number (.inl (j, k')))) ∈ Record.excluded),
      oodParam (block ∘ H) d27 (u8Of3 j) k.val =
        RO.reduce e₀ (rawP (number (.inl (j, k)))) := by
    intro j k hprev_draws hprev_k
    let slot : Fin 245 := number (.inl (j, k))
    have hslot_val : slot.val = 83 + 16 * j.val + k.val := rfl
    have hneed : Online.needed e₀ W L i slot.val := by
      refine ⟨hlive, ?_, ?_, ?_, ?_⟩
      · intro j' hj'
        have hlt : j'.val < j.val := by omega
        exact hprev_draws j' hlt
      · intro h131; omega
      · intro h221; omega
      · intro h224; omega
    have hle_stop : k.val ≤ (s.outside j).val := by
      by_cases hex : ∃ m : Fin 16, RO.reduce e₀ (rawP (number (.inl (j, m)))) ∉ Record.excluded
      · have hnot : RO.reduce e₀ (rawP (number (.inl (j, s.outside j)))) ∉ Record.excluded :=
          earliest_spec (fun m : Fin 16 => RO.reduce e₀ (rawP (number (.inl (j, m)))) ∉ Record.excluded) hex
        by_contra hlt
        exact hnot (hprev_k (s.outside j) (Nat.lt_of_not_ge hlt))
      · have hall : ∀ m : Fin 16, ¬ (RO.reduce e₀ (rawP (number (.inl (j, m)))) ∉ Record.excluded) :=
          fun m hm => hex ⟨m, hm⟩
        have hlast : s.outside j = Fin.last 15 := earliest_eq_last_of_none _ hall
        have hklt := k.isLt
        rw [hlast, Fin.val_last]; omega
    have hop : operation s slot.val =
        .readAt [1, j.val.toUInt8, k.val.toUInt8] := by
      unfold operation
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_left (by omega : slot.val < 131)]
      have hdiv : (⟨(slot.val - 83) / 16, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp; omega)
      have hdiv_n : (slot.val - 83) / 16 = j.val := by omega
      have hmod : (slot.val - 83) % 16 = k.val := by omega
      dsimp only; rw [hdiv, hmod, ite_eq_left hle_stop, hdiv_n]
    have hpar : parentAt s slot.val = 82 := by
      unfold parentAt middleAt beginAt
      rw [ite_eq_left (by omega : slot.val < 204), ite_eq_left (by omega : slot.val ≤ 192),
          ite_eq_right (by omega : ¬ slot.val < 82), ite_eq_right (by omega : slot.val ≠ 82),
          ite_eq_left (by omega : slot.val ≤ 131)]
    have htr : Online.transcript e₀ req W L i slot =
        some (octets (rawP 82) ++ [1, j.val.toUInt8, k.val.toUInt8]) := by
      unfold Online.transcript; dsimp only
      rw [dite_eq_right (by omega : slot.val ≠ 0), hop]
      have hp : (⟨parentAt s slot.val,
          (backwards s slot.val (by omega)).trans slot.isLt⟩ : Fin 245) = 82 :=
        Fin.ext hpar
      rw [hp]
    have hLslot : L (.inr (i, slot)) =
        some (octets (rawP 82) ++ [1, j.val.toUInt8, k.val.toUInt8],
          H (octets (rawP 82) ++ [1, j.val.toUInt8, k.val.toUInt8])) := by
      rw [hlog (.inr (i, slot)), show Online.next e₀ req W L (.inr (i, slot)) =
          if Online.needed e₀ W L i slot.val then Online.transcript e₀ req W L i slot else none by
            unfold Online.next; rfl,
        ite_eq_left hneed, htr, Option.map_some]
    have hrep : rawP slot = H (octets (rawP 82) ++ [1, j.val.toUInt8, k.val.toUInt8]) := by
      unfold rawP replies answer; rw [hLslot]; rfl
    have hkey : oodAttemptKey d27 (u8Of3 j) k.val =
        octets (rawP 82) ++ [1, j.val.toUInt8, k.val.toUInt8] := by
      unfold oodAttemptKey; rw [roundtrip, hbyte_u8Of3 j]
    unfold oodParam
    rw [Function.comp_apply, roundtrip, reduce_sampleBasis_eq_e0, hkey, hrep]
  -- Helper: link `oodMiss` / `oodFirst` at draw `j` to `outsideDraw` on `z.1.1 j`
  have hdraw_miss : ∀ (j : Fin 3)
      (hprev_draws : ∀ j' : Fin 3, j'.val < j.val →
        ∃ k' : Fin 16, RO.reduce e₀ (rawP (number (.inl (j', k')))) ∉ Record.excluded),
      oodMiss (block ∘ H) d27 (u8Of3 j) 0 16 →
      RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 j) = none := by
    intro j hprev_draws hmiss
    rw [outsideDraw_eq_none_iff]
    intro k
    have hacc : ∀ (n : ℕ) (hn : n < 16),
        RO.reduce e₀ (rawP (number (.inl (j, ⟨n, hn⟩)))) ∈ Record.excluded := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have hparam := hslot_eq j ⟨n, hn⟩ hprev_draws (fun k' hk' => ih k'.val hk' k'.isLt)
        rw [← hparam]
        exact hmiss n (Nat.zero_le n) hn
    exact hacc k.val k.isLt
  have hdraw_first : ∀ (j : Fin 3) (c : U8) (u : QuinticCirclePoint)
      (hprev_draws : ∀ j' : Fin 3, j'.val < j.val →
        ∃ k' : Fin 16, RO.reduce e₀ (rawP (number (.inl (j', k')))) ∉ Record.excluded),
      oodFirst (block ∘ H) d27 (u8Of3 j) 0 c u →
      ∃ (hc : c.val < 16) (hnot : RO.reduce e₀ (rawP (number (.inl (j, ⟨c.val, hc⟩)))) ∉ Record.excluded),
        s.outside j = ⟨c.val, hc⟩ ∧
        RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 j) =
          some ⟨RO.reduce e₀ (rawP (number (.inl (j, ⟨c.val, hc⟩)))), hnot⟩ ∧
        OnCircleF (RO.reduce e₀ (rawP (number (.inl (j, ⟨c.val, hc⟩))))) u := by
    intro j c u hprev_draws ⟨_, hc_lt, hmiss_lt, hnot_c, hon_c⟩
    have hprev_k : ∀ (n : ℕ) (hn : n < c.val),
        RO.reduce e₀ (rawP (number (.inl (j, ⟨n, by omega⟩)))) ∈ Record.excluded := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have hparam := hslot_eq j ⟨n, by omega⟩ hprev_draws (fun k' hk' => by
          have hkn : k'.val < n := hk'
          exact ih k'.val hkn (by omega))
        rw [← hparam]
        exact hmiss_lt n (Nat.zero_le n) hn
    have hparam_c := hslot_eq j ⟨c.val, hc_lt⟩ hprev_draws (fun k' hk' => hprev_k k'.val hk')
    have hnot : RO.reduce e₀ (rawP (number (.inl (j, ⟨c.val, hc_lt⟩)))) ∉ Record.excluded := by
      rw [← hparam_c]; exact hnot_c
    have hstop : s.outside j = ⟨c.val, hc_lt⟩ := by
      unfold s Online.stops; dsimp only
      exact earliest_eq_of_first _ ⟨c.val, hc_lt⟩
        (fun k hk hn => hn (hprev_k k.val hk)) hnot
    have hout : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 j) =
        some ⟨RO.reduce e₀ (rawP (number (.inl (j, ⟨c.val, hc_lt⟩)))), hnot⟩ :=
      outsideDraw_eq_some_of_first Record.excluded (RO.reduce e₀) 16 (z.1.1 j) ⟨c.val, hc_lt⟩
        (fun k hk => hprev_k k.val hk) hnot
    exact ⟨hc_lt, hnot, hstop, hout, by rw [← hparam_c]; exact hon_c⟩
  -- Now apply `sample_ood_f_simul_refines`
  have href := sample_ood_f_simul_refines inst hash (block ∘ H) hO hopt (block (rawP 81))
    (alloc.vec.Vec.deref r27_rec)
  dsimp only at href
  simp only [Function.comp_apply] at href
  rw [hd27] at href
  rcases href with ⟨hmiss0, hres⟩ | ⟨u0, a0, hfirst0, hrest1⟩
  · have hnone0 : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 0) = none :=
      hdraw_miss 0 (fun j' hj' => by omega) hmiss0
    have hcirc_none : circles e₀ z.1.1 = none := by
      unfold circles RO.triple
      rw [dite_eq_right]
      rintro ⟨y, hy⟩
      have h0 := hy 0; rw [hnone0] at h0; cases h0
    refine ⟨⟨fun _ => hcirc_none, fun _ => hres⟩,
      fun z0 z1 z2 st h => by dsimp only [res] at h; rw [hres, Result.ok.injEq] at h; cases h⟩
  · obtain ⟨ha0_lt, hnot0, hstop0, hout0, hon0⟩ :=
      hdraw_first 0 a0 u0 (fun j' hj' => by omega) hfirst0
    have hex0 : ∀ j' : Fin 3, j'.val < (1 : Fin 3).val →
        ∃ k' : Fin 16, RO.reduce e₀ (rawP (number (.inl (j', k')))) ∉ Record.excluded := by
      intro j' hj'
      have hj0 : j' = 0 := Fin.ext (by omega)
      subst hj0; exact ⟨⟨a0.val, ha0_lt⟩, hnot0⟩
    rcases hrest1 with ⟨hmiss1, hres⟩ | ⟨u1, a1, hfirst1, hrest2⟩
    · have hnone1 : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 1) = none :=
        hdraw_miss 1 hex0 hmiss1
      have hcirc_none : circles e₀ z.1.1 = none := by
        unfold circles RO.triple
        rw [dite_eq_right]
        rintro ⟨y, hy⟩
        have h1 := hy 1; rw [hnone1] at h1; cases h1
      refine ⟨⟨fun _ => hcirc_none, fun _ => hres⟩,
        fun z0 z1 z2 st h => by dsimp only [res] at h; rw [hres, Result.ok.injEq] at h; cases h⟩
    · obtain ⟨ha1_lt, hnot1, hstop1, hout1, hon1⟩ := hdraw_first 1 a1 u1 hex0 hfirst1
      have hex01 : ∀ j' : Fin 3, j'.val < (2 : Fin 3).val →
          ∃ k' : Fin 16, RO.reduce e₀ (rawP (number (.inl (j', k')))) ∉ Record.excluded := by
        intro j' hj'
        by_cases hj0 : j'.val = 0
        · have : j' = 0 := Fin.ext hj0; subst this; exact ⟨⟨a0.val, ha0_lt⟩, hnot0⟩
        · have : j' = 1 := Fin.ext (by omega); subst this; exact ⟨⟨a1.val, ha1_lt⟩, hnot1⟩
      rcases hrest2 with ⟨hmiss2, hres⟩ | ⟨u2, a2, hfirst2, hres⟩
      · have hnone2 : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 2) = none :=
          hdraw_miss 2 hex01 hmiss2
        have hcirc_none : circles e₀ z.1.1 = none := by
          unfold circles RO.triple
          rw [dite_eq_right]
          rintro ⟨y, hy⟩
          have h2 := hy 2; rw [hnone2] at h2; cases h2
        refine ⟨⟨fun _ => hcirc_none, fun _ => hres⟩,
          fun z0 z1 z2 st h => by dsimp only [res] at h; rw [hres, Result.ok.injEq] at h; cases h⟩
      · obtain ⟨ha2_lt, hnot2, hstop2, hout2, hon2⟩ := hdraw_first 2 a2 u2 hex01 hfirst2
        let t0 := RO.reduce e₀ (rawP (number (.inl (0, ⟨a0.val, ha0_lt⟩))))
        let t1 := RO.reduce e₀ (rawP (number (.inl (1, ⟨a1.val, ha1_lt⟩))))
        let t2 := RO.reduce e₀ (rawP (number (.inl (2, ⟨a2.val, ha2_lt⟩))))
        have hdist_iff : distinctCirclePts u0 u1 u2 ↔ t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 := by
          unfold distinctCirclePts
          rw [sameCirclePt_iff hon0 hon1, sameCirclePt_iff hon0 hon2, sameCirclePt_iff hon1 hon2]
        by_cases hdist : distinctCirclePts u0 u1 u2
        · rw [ite_eq_left hdist] at hres
          obtain ⟨h01, h02, h12⟩ := hdist_iff.mp hdist
          let f3 : Fin 3 → Outside Record.excluded := fun j =>
            if j.val = 0 then ⟨t0, hnot0⟩ else if j.val = 1 then ⟨t1, hnot1⟩ else ⟨t2, hnot2⟩
          have hf3_inj : Function.Injective f3 := by
            intro j1 j2 hfj
            have hv := congrArg Subtype.val hfj
            fin_cases j1 <;> fin_cases j2 <;> simp only [f3,
              ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hv ⊢
            · exact absurd hv h01
            · exact absurd hv h02
            · exact absurd hv.symm h01
            · exact absurd hv h12
            · exact absurd hv.symm h02
            · exact absurd hv.symm h12
          have hex_emb : ∃ emb : Fin 3 ↪ Outside Record.excluded,
              ∀ j, RO.outsideDraw Record.excluded (RO.reduce e₀) 16 (z.1.1 j) = some (emb j) := by
            refine ⟨⟨f3, hf3_inj⟩, fun j => ?_⟩
            fin_cases j
            · exact hout0
            · exact hout1
            · exact hout2
          have hcirc_some : circles e₀ z.1.1 = some hex_emb.choose := by
            unfold circles RO.triple; exact dite_eq_left hex_emb
          have hcirc_ne : circles e₀ z.1.1 ≠ none := by rw [hcirc_some]; exact Option.some_ne_none _
          have hemb_val : (hex_emb.choose 0).val = t0 ∧ (hex_emb.choose 1).val = t1 ∧
              (hex_emb.choose 2).val = t2 := by
            have h0 := (hex_emb.choose_spec 0).symm.trans hout0
            have h1 := (hex_emb.choose_spec 1).symm.trans hout1
            have h2 := (hex_emb.choose_spec 2).symm.trans hout2
            exact ⟨congrArg Subtype.val (Option.some.inj h0),
                   congrArg Subtype.val (Option.some.inj h1),
                   congrArg Subtype.val (Option.some.inj h2)⟩
          have hpts_t : pts.t 0 = t0 ∧ pts.t 1 = t1 ∧ pts.t 2 = t2 := by
            have ht (j : Fin 3) : pts.t j = (hex_emb.choose j).val := by
              unfold pts Wire.points Trial.pointsOf Trial.remaining
              dsimp only
              rw [hcirc_some]; rfl
            rw [ht 0, ht 1, ht 2]; exact hemb_val
          -- Match slot 131
          have hneed131 : Online.needed e₀ W L i 131 := by
            refine ⟨hlive, ?_, ?_, ?_, ?_⟩
            · intro j' _
              fin_cases j'
              · exact ⟨⟨a0.val, ha0_lt⟩, hnot0⟩
              · exact ⟨⟨a1.val, ha1_lt⟩, hnot1⟩
              · exact ⟨⟨a2.val, ha2_lt⟩, hnot2⟩
            · intro _; exact hcirc_ne
            · intro h221; omega
            · intro h224; omega
          have hop131 : operation s 131 =
              .readAt (2 :: List.ofFn (fun j : Fin 3 => (s.outside j).val.toUInt8)) := by
            unfold operation
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                dite_eq_right (by omega), ite_eq_left rfl]
          have hpar131 : parentAt s 131 = 82 := by
            unfold parentAt middleAt beginAt
            rw [ite_eq_left (by omega : 131 < 204), ite_eq_left (by omega : 131 ≤ 192),
                ite_eq_right (by omega : ¬ 131 < 82), ite_eq_right (by omega : 131 ≠ 82),
                ite_eq_left (by omega : 131 ≤ 131)]
          have htail131 : (2 :: List.ofFn (fun j : Fin 3 => (s.outside j).val.toUInt8)) =
              [2, ProverRefine2.byte a0, ProverRefine2.byte a1, ProverRefine2.byte a2] := by
            rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
                show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl,
                show (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) from rfl]
            have hb (x : U8) (_hx : x.val < 16) : x.val.toUInt8 = ProverRefine2.byte x := by
              unfold ProverRefine2.byte
              change UInt8.ofNat x.val = UInt8.ofNat x.val; rfl
            change [2, (s.outside 0).val.toUInt8, (s.outside 1).val.toUInt8, (s.outside 2).val.toUInt8] = _
            rw [hstop0, hstop1, hstop2, hb a0 ha0_lt, hb a1 ha1_lt, hb a2 ha2_lt]
          have htr131 : Online.transcript e₀ req W L i 131 =
              some (octets (rawP 82) ++ [2, ProverRefine2.byte a0, ProverRefine2.byte a1, ProverRefine2.byte a2]) := by
            unfold Online.transcript; dsimp only
            rw [dite_eq_right (by decide : (131 : Fin 245).val ≠ 0),
                show operation s (131 : Fin 245).val =
                  .readAt (2 :: List.ofFn (fun j : Fin 3 => (s.outside j).val.toUInt8)) from hop131]
            dsimp only
            rw [htail131]
            have hp : (⟨parentAt s (131 : Fin 245).val,
                (Forest.Derivation.Extended.Schedule.backwards s _ (by decide)).trans (by decide)⟩ : Fin 245) = 82 :=
              Fin.ext hpar131
            rw [hp]
          have hL131 : L (.inr (i, 131)) =
              some (octets (rawP 82) ++ [2, ProverRefine2.byte a0, ProverRefine2.byte a1, ProverRefine2.byte a2],
                H (octets (rawP 82) ++ [2, ProverRefine2.byte a0, ProverRefine2.byte a1, ProverRefine2.byte a2])) := by
            rw [hlog (.inr (i, 131)), show Online.next e₀ req W L (.inr (i, 131)) =
                if Online.needed e₀ W L i 131 then Online.transcript e₀ req W L i 131 else none by
                  unfold Online.next; rfl,
              ite_eq_left hneed131, htr131, Option.map_some]
          have hrep131 : rawP 131 =
              H (octets (rawP 82) ++ [2, ProverRefine2.byte a0, ProverRefine2.byte a1, ProverRefine2.byte a2]) := by
            unfold rawP replies answer; rw [hL131]; rfl
          have hst131 : block (H (oodStateKey d27 a0 a1 a2)) = block (rawP 131) := by
            unfold oodStateKey; rw [roundtrip, hrep131]
          refine ⟨⟨(fun h => by dsimp only [res] at h; rw [hres, Result.ok.injEq] at h; exact absurd h (Option.some_ne_none _)),
                   fun h => absurd h hcirc_ne⟩, ?_⟩
          intro z0 z1 z2 st hEq
          dsimp only [res] at hEq
          rw [hres, Result.ok.injEq, Option.some.injEq] at hEq
          have hArr : Array.make 3#usize [u0, u1, u2] = Array.make 3#usize [z0, z1, z2] := congrArg Prod.fst hEq
          have hSt : block (H (oodStateKey d27 a0 a1 a2)) = st := congrArg Prod.snd hEq
          have hList : [u0, u1, u2] = [z0, z1, z2] := congrArg Aeneas.Std.Array.val hArr
          injection hList with hz0 htl1
          injection htl1 with hz1 htl2
          injection htl2 with hz2 _
          subst hz0 hz1 hz2 hSt
          exact ⟨hcirc_ne, hst131, hpts_t.1 ▸ hon0, hpts_t.2.1 ▸ hon1, hpts_t.2.2 ▸ hon2⟩
        · rw [ite_eq_right hdist] at hres
          have hcirc_none : circles e₀ z.1.1 = none := by
            unfold circles RO.triple
            rw [dite_eq_right]
            rintro ⟨emb, hemb⟩
            have h0 := congrArg Subtype.val (Option.some.inj ((hemb 0).symm.trans hout0))
            have h1 := congrArg Subtype.val (Option.some.inj ((hemb 1).symm.trans hout1))
            have h2 := congrArg Subtype.val (Option.some.inj ((hemb 2).symm.trans hout2))
            apply hdist
            rw [hdist_iff]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · exact (by decide : (0 : Fin 3) ≠ 1) (emb.injective (Subtype.ext (h0.trans (h.trans h1.symm))))
            · exact (by decide : (0 : Fin 3) ≠ 2) (emb.injective (Subtype.ext (h0.trans (h.trans h2.symm))))
            · exact (by decide : (1 : Fin 3) ≠ 2) (emb.injective (Subtype.ext (h1.trans (h.trans h2.symm))))
          refine ⟨⟨fun _ => hcirc_none, fun _ => hres⟩,
            fun z0 z1 z2 st h => by dsimp only [res] at h; rw [hres, Result.ok.injEq] at h; cases h⟩

#print axioms answerAt_eq_weights_sum
#print axioms mleEval_eq_answerAt
#print axioms extraClaim_eq_answerAt
#print axioms claim_payload_eq_frame
#print axioms sample_ood_eq_model
end V2.Coupling.Fifteen.Arith
