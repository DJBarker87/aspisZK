import fwd8.StrictFormat
import V2Packing
import LineSumsRefine
import QueryWeightRefine
import FoldedWeightRefine
import SemanticRunningRefine
import StdSemantics
import Allocation

/-!
# Geometry, Packing, and Library Boundary Bridge (`fwd8.DecoderBridge`)

Proves the concrete V2 geometry, decoder, packing, and Rust-stdlib identities needed to eliminate
the unscaled geometry hypotheses (`GeometryLineMatch`, `LayoutOpeningMatch`) and the unused
`120#usize` reservation from `TopForward.lean`:

1. **Exact decoder and packing identity**:
   - `basisF_eq_v2EquivFDec : V2.Refine.OnlineProof.basisF = V2.Sound.GeomDec.v2EquivFDec`
   - `v2Packing_eq_v2PackingDec`: `OnlineProof.v2Packing v2Geometry` cast along
     `basisF_eq_v2EquivFDec` equals `GeomDec.v2PackingDec` on all 15 stages.
2. **Concrete `v2Geometry` and `v2ScaledLayout` identities** (holding at `v2Geometry` WITH
   `v2Codes : Codes v2Geometry`, requiring NO unscaled `GeometryLineMatch` hypothesis):
   - `v2Geometry_b_eq : v2Geometry.b = algebraMap M F`
   - `v2Geometry_e_eq : v2Geometry.e = algebraMap F G`
   - `v2Geometry_inv1_eq : ∀ j V k, v2Geometry.inv₁ j V k = lineInvMap j V k`
   - `v2Geometry_queryBasisMatch : QueryBasisMatch v2Geometry`
   - `v2Geometry_circleBasisMatch : CircleBasisMatch v2Geometry`
   - `rawFoldPhi_eq_circleInvMap : ∀ u B k, rawFoldPhi u B k = circleInvMap u B k`
   - `v2ScaledLayout_U_eq_circleInvMap`: `IOP.U v2Geometry m (scaledFill v2ScaledLayout T leaves) w k u`
     cancels `dFactor u s = (1 + tNode (u, s)^2)^512` and equals `circleInvMap u (fun s => rawBword leaves w (u, s)) k`.
   - `rawWord_eq_openingWord` & `v2ScaledLayout_fold_eq_foldedHalfF`: connects `rawWord` and
     `v2ScaledLayout.fold` directly to the verifier's `openingWord` and `foldedHalfF`.
3. **Explicit named stdlib and exact-size allocation premises**:
   - `ExactReservations : Prop := Reservation 64#usize ∧ Reservation 60#usize`
     (exact sizes used by the verifier, dropping the unused `120#usize` reservation).
   - `StdBoundary : Prop := SliceContents ∧ ArrayMapWiden ∧ ArrayMapFactor ∧ SliceAsChunks`,
     discharged unconditionally by `stdBoundary_library4` from `StdSemantics.lean` under the
     9-definition `library4.py` `FunsExternal.lean`.
-/

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

local notation "m" => Record.excluded

/-! ### Part 1: `basisF = v2EquivFDec` and `v2Packing v2Geometry = v2PackingDec` -/

theorem sampleBasis_eq_baseP5Equiv :
    V2.Refine.sampleBasis = baseP5Equiv.trans Payload.quinticBasis.symm := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  apply Fin.ext
  change (@finFunctionFinEquiv p 5
      (fun i : Fin 5 => (ZMod.finEquiv p).symm (Payload.quinticBasis x i))).val =
    (baseP5Equiv.symm (Payload.quinticBasis x)).val
  rw [finFunctionFinEquiv_apply]
  change (∑ i : Fin 5, ((ZMod.finEquiv p).symm (Payload.quinticBasis x i)).val * p ^ i.val) =
    digits5ToNat (Payload.quinticBasis x)
  unfold digits5ToNat
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  have hval : ∀ z : M, ((ZMod.finEquiv p).symm z).val = z.val := fun _ => rfl
  simp only [hval,
    show Fin.succ (0 : Fin 4) = (1 : Fin 5) from rfl,
    show (Fin.succ (0 : Fin 3)).succ = (2 : Fin 5) from rfl,
    show (Fin.succ (0 : Fin 2)).succ.succ = (3 : Fin 5) from rfl,
    show (Fin.succ (0 : Fin 1)).succ.succ.succ = (4 : Fin 5) from rfl]
  ring

theorem basisF_eq_v2EquivFDec : basisF = v2EquivFDec := by
  unfold basisF v2EquivFDec
  rw [sampleBasis_eq_baseP5Equiv]

theorem decicPair_eq_foldEquiv : decicPair = foldEquiv := by
  apply Equiv.ext
  intro f
  rw [decicPair_apply]
  change _ = decicBasis.symm ![f 0, f 1]
  unfold decicBasis
  rw [basis_value, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (algebraMap F G (f 1))]

private theorem affineEquiv_eq_affineBatchEquiv :
    OnlineProof.affineEquiv = GeomDec.affineBatchEquiv := by
  apply Equiv.ext; intro f; funext j
  rw [affineEquiv_apply]
  change _ = decicBasis.symm ![f ⟨2 * j.val, by omega⟩, f ⟨2 * j.val + 1, by omega⟩]
  unfold decicBasis
  rw [basis_value, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (algebraMap F G _)]

private def v2PackingGen (e : Fin orderF ≃ F) : Packing (v2 e) (Game v2Geometry m)
  | .copy => OnlineProof.copyEquiv
  | .theta => OnlineProof.fin1Equiv F
  | .equality => Equiv.refl (Fin 10 → F)
  | .mu => OnlineProof.fin1Equiv F
  | .eta => OnlineProof.fin1Equiv F
  | .masked => Equiv.refl (Fin 10 → F)
  | .ood => OnlineProof.oodEquiv
  | .affineBatch => OnlineProof.affineEquiv
  | .kappa => OnlineProof.fin1Equiv F
  | .fold₀ => OnlineProof.decicPair
  | .fold₁ => OnlineProof.decicPair
  | .queries => OnlineProof.fin1Equiv Sample
  | .residual => OnlineProof.fin1Equiv F
  | .finalBatch => OnlineProof.fin1Equiv F
  | .finalRounds => Equiv.refl (Fin 6 → F)

private theorem v2PackingGen_transport {e₁ e₂ : Fin orderF ≃ F} (h : e₁ = e₂) :
    h ▸ v2PackingGen e₁ = v2PackingGen e₂ := by
  subst h; rfl

theorem v2Packing_cast_eq_v2PackingDec :
    basisF_eq_v2EquivFDec ▸ OnlineProof.v2Packing v2Geometry = v2PackingDec := by
  have h1 : OnlineProof.v2Packing v2Geometry = v2PackingGen basisF := by
    funext i; cases i <;> rfl
  rw [h1, v2PackingGen_transport basisF_eq_v2EquivFDec]
  funext i
  cases i with
  | copy => exact Equiv.ext fun _ => rfl
  | theta => exact Equiv.ext fun _ => rfl
  | equality => rfl
  | mu => exact Equiv.ext fun _ => rfl
  | eta => exact Equiv.ext fun _ => rfl
  | masked => rfl
  | ood => exact Equiv.ext fun _ => rfl
  | affineBatch => exact affineEquiv_eq_affineBatchEquiv
  | kappa => exact Equiv.ext fun _ => rfl
  | fold₀ => exact decicPair_eq_foldEquiv
  | fold₁ => exact decicPair_eq_foldEquiv
  | queries => exact Equiv.ext fun _ => rfl
  | residual => exact Equiv.ext fun _ => rfl
  | finalBatch => exact Equiv.ext fun _ => rfl
  | finalRounds => rfl

theorem v2PackingDec_query (f : Fin 1 → Sample) :
    (v2PackingDec .queries f : Sample) = f 0 := rfl

/-! ### Part 2: Concrete `v2Geometry` and `v2ScaledLayout` identities -/

theorem v2Geometry_b_eq : v2Geometry.b = algebraMap M F := rfl
theorem v2Geometry_e_eq : v2Geometry.e = algebraMap F G := rfl

private theorem dpoly_eval_toG_iterDouble (k : ℕ) (x : M) :
    (Dpoly G k).eval (toG x) = toG (iterDouble k x) := by
  induction k with
  | zero => simp [Dpoly, iterDouble]
  | succ k ih =>
    rw [Dpoly_eval_succ, ih, iterDouble]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]

private theorem iterDouble_succ_eq_zNode (j : Line₂) (k : ℕ) :
    iterDouble (k + 1) (divisor (j, 0) 4) = iterDouble k (zNode j) := by
  have hdiv : divisor (j, 0) 4 = lineZ j := by
    simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
  rw [hdiv]
  induction k with
  | zero => simp [iterDouble, zNode]
  | succ k ih =>
    change iterDouble (k + 2) (lineZ j) = iterDouble (k + 1) (zNode j)
    rw [iterDouble, ih, iterDouble]

/-- `QueryBasisMatch` holds unconditionally at `v2Geometry`. -/
theorem v2Geometry_queryBasisMatch : QueryBasisMatch v2Geometry := by
  intro j t
  have hq : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z j) t =
      (NpolyK G 6 t.val).eval (toG (zNode j)) := by
    have h := v2Geometry_queryWeight_eq (Payment.Statement.mk false 0 0 0 0 0 0 0 0 0 0 0) j t
    simpa [Payment.completeAir] using h
  rw [hq, NpolyK, eval_prod, bitProdTable]
  rw [← Fin.prod_univ_eq_prod_range
    (fun k => eval (toG (zNode j)) (if t.val.testBit k then Dpoly G k else 1)) 6]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hbit : t.val.testBit k.val = true ↔ (t.val / 2 ^ k.val) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  by_cases h : (t.val / 2 ^ k.val) % 2 = 1
  · have ht : t.val.testBit k.val = true := hbit.mpr h
    simp only [ht, h, ↓reduceIte]
    rw [dpoly_eval_toG_iterDouble, ← iterDouble_succ_eq_zNode]
    rfl
  · have ht : t.val.testBit k.val = false := by
      cases hc : t.val.testBit k.val with
      | false => rfl
      | true => exact (h (hbit.mp hc)).elim
    simp only [ht, h, ↓reduceIte, Bool.false_eq_true, eval_one]

private theorem dpoly_eval_iterate {K : Type} [Field K] (k : ℕ) (x : K) :
    (Dpoly K k).eval x = (fun y : K => 2 * y ^ 2 - 1)^[k] x := by
  induction k with
  | zero => simp [Dpoly]
  | succ k ih => rw [Dpoly_eval_succ, ih, Function.iterate_succ_apply']

/-- `CircleBasisMatch` holds unconditionally at `v2Geometry`. -/
theorem v2Geometry_circleBasisMatch : CircleBasisMatch v2Geometry := by
  intro t i
  rcases i with ⟨m_idx, b⟩
  have hood := v2Geometry_oodWeight_eq t m_idx b
  dsimp only at hood
  rw [hood]
  unfold circleOodWeight
  have hnum : (Payment.number (m_idx, b)).val = 4 * (4 * m_idx.1.val + m_idx.2.val) + b.val := by
    simp [Payment.number, finProdFinEquiv]; omega
  set k := 4 * m_idx.1.val + m_idx.2.val
  set xF : F := (1 - t ^ 2) / (1 + t ^ 2)
  set yF : F := (2 * t) / (1 + t ^ 2)
  have hxG : eHom xF = (1 - eHom t ^ 2) / (1 + eHom t ^ 2) := by
    simp only [xF, map_div₀, map_sub, map_add, map_one, map_pow]
  have hyG : eHom yF = (2 * eHom t) / (1 + eHom t ^ 2) := by
    simp only [yF, map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]
  rw [← hxG, ← hyG]
  change laneFactor (eHom xF) (eHom yF) b *
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) =
    eHom (V2.ZK.Concrete.line xF ((Payment.number (m_idx, b)).val / 2) 9 *
      (if (Payment.number (m_idx, b)).val % 2 = 0 then 1 else yF))
  rw [map_mul, hnum]
  have hdiv2 : (4 * k + b.val) / 2 = 2 * k + b.val / 2 := by omega
  have hmod2 : (4 * k + b.val) % 2 = b.val % 2 := by omega
  rw [hdiv2, hmod2]
  have hline_split : V2.ZK.Concrete.line xF (2 * k + b.val / 2) 9 =
      (if (b.val / 2) % 2 = 1 then xF else 1) *
      V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8 := by
    unfold V2.ZK.Concrete.line
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_zero, id_eq]
    have hbit0 : (2 * k + b.val / 2).testBit 0 = decide ((b.val / 2) % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [show (2 * k + b.val / 2) % 2 = (b.val / 2) % 2 by omega]
    rw [hbit0, mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hbitj : (2 * k + b.val / 2).testBit (j + 1) = k.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', ← Nat.div_div_eq_div_mul]
        have hb2 : b.val / 2 < 2 := by have := b.isLt; omega
        have hq : (2 * k + b.val / 2) / 2 = k := by omega
        rw [hq]
      rw [hbitj, Function.iterate_succ_apply]
  rw [hline_split, map_mul]
  have hlineG : eHom (V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8) =
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) := by
    unfold V2.ZK.Concrete.line NpolyK
    rw [map_prod, eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hb : k.testBit j = true
    · simp only [hb, ↓reduceIte]
      rw [dpoly_eval_iterate]
      have hmap_iter : ∀ n (z : F),
          eHom ((fun y : F => 2 * y ^ 2 - 1)^[n] z) =
            (fun y : G => 2 * y ^ 2 - 1)^[n] (eHom z) := by
        intro n z
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
      rw [hmap_iter]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
    · simp [hb]
  rw [hlineG]
  rcases b with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [laneFactor] <;> ring

/-- `v2Geometry.inv₁` matches `lineInvMap` unconditionally. -/
theorem v2Geometry_inv1_eq (j : Line₂) (V : Lane → G) (k : Lane) :
    v2Geometry.inv₁ j V k = lineInvMap j V k := by
  change inv₁Fun (toG (lineX j)) (toG (lineY j)) (toG (lineZ j)) V k = lineInvMap j V k
  have hlx : lineX j = divisor (j, 0) 2 := by
    simp only [divisor, show (2 : Fin 5).val = 2 from rfl, lineX, yNode_eq_domain_node]
  have hly : lineY j = divisor (j, 0) 3 := by
    simp only [divisor, show (3 : Fin 5).val = 3 from rfl, lineY, yNode_eq_domain_node]
  have hlz : lineZ j = divisor (j, 0) 4 := by
    simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
  have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
    rw [map_inv₀, map_ofNat (algebraMap F G) 4]
  have hx : algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹) = (toG (lineX j))⁻¹ := by
    rw [hlx, map_inv₀, map_inv₀]; rfl
  have hy : algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹) = (toG (lineY j))⁻¹ := by
    rw [hly, map_inv₀, map_inv₀]; rfl
  have hz : algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹) = (toG (lineZ j))⁻¹ := by
    rw [hlz, map_inv₀, map_inv₀]; rfl
  rcases k with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [inv₁Fun, lineInvMap, h4, hx, hy, hz, div_eq_mul_inv, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring

/-- `rawFoldPhi` (the scaled-layout butterfly after `dFactor` cancellation) equals `circleInvMap`. -/
theorem rawFoldPhi_eq_circleInvMap (u : Line₁) (B : Lane → G) (k : Lane) :
    rawFoldPhi u B k = circleInvMap u B k := by
  have hfx : (fibrePt u).1 = divisor u 0 := by
    simp only [divisor, Fin.val_zero, fibrePt_eq_factored]
  have hfy : (fibrePt u).2 = divisor u 1 := by
    simp only [divisor, Fin.val_one, fibrePt_eq_factored]
  have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
    rw [map_inv₀, map_ofNat (algebraMap F G) 4]
  have hix : algebraMap F G (algebraMap M F (divisor u 0)⁻¹) = (toG (fibrePt u).1)⁻¹ := by
    rw [hfx, map_inv₀, map_inv₀]; rfl
  have hiy : algebraMap F G (algebraMap M F (divisor u 1)⁻¹) = (toG (fibrePt u).2)⁻¹ := by
    rw [hfy, map_inv₀, map_inv₀]; rfl
  rcases k with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [rawFoldPhi, circleInvMap, h4, hix, hiy, div_eq_mul_inv, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring

/-- Core scaled-layout circle-fold identity: `IOP.U` on `scaledFill v2ScaledLayout` cancels
`(1 + tNode (u, s)^2)^512` and equals `circleInvMap` on the unscaled `rawBword`. -/
theorem v2ScaledLayout_U_eq_circleInvMap (T : Messages M F G) (leaves : Leaves Bytes)
    (w : Coins v2Geometry m) (k : Lane) (u : Line₁) :
    IOP.U v2Geometry m (scaledFill v2ScaledLayout T leaves) w k u =
      circleInvMap u (fun s => rawBword leaves w (u, s)) k :=
  (v2ScaledLayout_U_eq_raw_phi T leaves w k u).trans (rawFoldPhi_eq_circleInvMap u _ k)

/-! ### Part 3: Unscaled wire leaf bytes match `rawWord` and `v2ScaledLayout.fold` -/

theorem rawWord_eq_openingWord {x : Bytes} {lines : Fin 21 → Line₁} {leaves : Leaves Bytes}
    (hlen : x.length = 65372) (hleaves : LeavesAt x lines leaves)
    (i : Fin 21) (l : Lane) (col : Col) :
    rawWord leaves (lines i, l) col = openingWord (slice x 12952 19488) i l col := by
  have hl := hleaves i
  have hfirst : leaves.first (lines i) =
      [0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++ slice x (12952 + 928 * i.val + 672) 32 := by
    have h := congrArg Prod.fst hl; simpa [openingsAt] using h.symm
  have hsecond : leaves.second (lines i) =
      [0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++ slice x (12952 + 928 * i.val + 704) 32 := by
    have h := congrArg (fun p => p.2.1) hl; simpa [openingsAt] using h.symm
  have hlen512 : (slice x (12952 + 928 * i.val) 512).length = 512 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen160 : (slice x (12952 + 928 * i.val + 512) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hdecF : ∀ (bs : Bytes) (off : ℕ), decodeFAt bs off = readF (bs.drop off) 0 := by
    intro bs off
    unfold decodeFAt readF
    congr 1; funext k
    simp only [Payload.word, List.getElem?_drop, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]
  unfold rawWord openingWord
  by_cases h27 : col.val < 27
  · simp only [h27, ↓reduceIte, hfirst]
    have h2 : Payload.word ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (2 + 128 * l.val + 4 * col.val) =
      Payload.word (slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (128 * l.val + 4 * col.val) := by
      have hdrop : ∀ (bs : Bytes) (k : ℕ), Payload.word ([0x10, 0x71] ++ bs) (2 + k) = Payload.word bs k := by
        intro bs k
        have hg : ∀ n, (([0x10, 0x71] : Bytes) ++ bs)[2 + n]? = bs[n]? := fun n => by
          rw [show 2 + n = n + 2 by omega]; rfl
        simp only [Payload.word, show 2 + k + 1 = 2 + (k + 1) by omega,
          show 2 + k + 2 = 2 + (k + 2) by omega, show 2 + k + 3 = 2 + (k + 3) by omega, hg]
      simpa only [List.append_assoc, Nat.add_assoc] using hdrop _ (128 * l.val + 4 * col.val)
    rw [h2, word_append_left _ _ _ (by rw [hlen512]; omega),
      slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
    rw [show 12952 + (928 * i.val + 128 * l.val + 4 * col.val) =
      12952 + 928 * i.val + (128 * l.val + 4 * col.val) by omega]
  · by_cases h29 : col.val < 29
    · simp only [h27, h29, ↓reduceIte, hsecond, hdecF]
      have hdrop2 : ([0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (2 + 40 * l.val + 20 * (col.val - 27)) =
        (slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (40 * l.val + 20 * (col.val - 27)) := by
        rw [show 2 + 40 * l.val + 20 * (col.val - 27) = 2 + (40 * l.val + 20 * (col.val - 27)) by omega,
          ← List.drop_drop]; rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen160]; omega)]
      by_cases h27eq : col.val = 27
      · simp only [h27eq, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
      · have h28 : col.val = 28 := by omega
        simp only [h27eq, h28, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
    · simp only [h27, h29, ↓reduceIte, hfirst, hdecF]
      have hdrop2 : ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (2 + 128 * l.val + 108) =
        (slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (128 * l.val + 108) := by
        rw [show 2 + 128 * l.val + 108 = 2 + (128 * l.val + 108) by omega, ← List.drop_drop]; rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen512]; omega)]
      unfold readExtAt
      rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
      congr 1 <;> congr 1 <;> congr 1 <;> omega

theorem v2ScaledLayout_fold_eq_foldedHalfF {x : Bytes} {lines : Fin 21 → Line₁}
    {leaves : Leaves Bytes} (hlen : x.length = 65372) (hleaves : LeavesAt x lines leaves)
    (i : Fin 21) (l : Lane) :
    v2ScaledLayout.fold (lines i).1 (leaves.folded (lines i).1) l =
      algebraMap F G (foldedHalfF (slice x 12952 19488) i l 0) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (slice x 12952 19488) i l 1) := by
  have hl := hleaves i
  have hfolded : leaves.folded (lines i).1 =
      [0x10, 0x72] ++ slice x (12952 + 928 * i.val + 736) 160 ++ slice x (12952 + 928 * i.val + 896) 32 := by
    have h := congrArg (fun p => p.2.2) hl; simpa [openingsAt] using h.symm
  have hlen160 : (slice x (12952 + 928 * i.val + 736) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hfold_readG : v2ScaledLayout.fold (lines i).1 (leaves.folded (lines i).1) l =
      readG ((leaves.folded (lines i).1).drop 2) l.val := by
    change Payload.limbs.symm (fun j k => (Payload.word (leaves.folded (lines i).1)
        (2 + 40 * l.val + 20 * j.val + 4 * k.val) : M)) =
      Payload.limbs.symm (fun j k => (Payload.word ((leaves.folded (lines i).1).drop 2)
        (40 * l.val + 20 * j.val + 4 * k.val) : M))
    congr 1; funext j k
    simp only [Payload.word, List.getElem?_drop, Nat.add_assoc]
  rw [hfold_readG, hfolded, slice_drop_two_openings, readG_append_left _ _ _ (by rw [hlen160]; omega)]
  unfold readG foldedHalfF
  have hlimbs : ∀ c : Fin 2 → Fin 5 → M,
      Payload.limbs.symm c =
        algebraMap F G (Payload.quinticBasis.symm (c 0)) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (Payload.quinticBasis.symm (c 1)) := by
    intro c
    have h0 := decicPair_apply (fun j => Payload.quinticBasis.symm (c j))
    rw [← h0]
    apply Payload.limbs.injective
    rw [Equiv.apply_symm_apply]
    funext j k
    change c j k = Payload.quinticBasis (decicBasis (decicPair (fun j => Payload.quinticBasis.symm (c j))) j) k
    have hd : decicBasis (decicPair (fun j => Payload.quinticBasis.symm (c j))) =
        fun j => Payload.quinticBasis.symm (c j) := Equiv.apply_symm_apply decicBasis _
    rw [hd]
    exact (congrFun (Equiv.apply_symm_apply Payload.quinticBasis (c j)) k).symm
  rw [hlimbs]
  have hslice_eq : slice (slice x 12952 19488) (928 * i.val + 736) 160 =
      slice x (12952 + 928 * i.val + 736) 160 := by
    simp only [slice, List.drop_take, List.take_take, List.drop_drop,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), Nat.add_assoc]
  rw [hslice_eq]
  have hhalf : ∀ j : Fin 2,
      Payload.quinticBasis.symm (fun k : Fin 5 =>
        (Payload.word (slice x (12952 + 928 * i.val + 736) 160) (40 * l.val + 20 * j.val + 4 * k.val) : M)) =
      readF (slice x (12952 + 928 * i.val + 736) 160) (2 * l.val + j.val) := by
    intro j
    unfold readF
    congr 1; funext k
    congr 1; congr 1; omega
  rw [hhalf 0, hhalf 1]
  rfl

/-! ### Part 4: Exact named stdlib and allocation boundaries (owner rule) -/

/-- Exact `Vec::try_reserve_exact` premise at the two sizes actually executed by the V2 verifier
(`64#usize` for equality tables and `60#usize` for point weights; `120#usize` is unused and
dropped). -/
def ExactReservations : Prop :=
  Reservation 64#usize ∧ Reservation 60#usize

/-- Named Rust standard-library boundary for the four stdlib calls (`Vec::as_slice`,
`Array::map` for U32→U64 widening, `Array::map` for weight factors, and `Slice::as_chunks 30`). -/
structure StdBoundary : Prop where
  sliceContents : SliceContents
  arrayMapWiden : ArrayMapWiden
  arrayMapFactor : ArrayMapFactor
  sliceAsChunks : SliceAsChunks

/-- Under the 9-definition `library4.py` `FunsExternal.lean`, all four fields of `StdBoundary`
are proved unconditionally from `StdSemantics.lean`. -/
theorem stdBoundary_library4 : StdBoundary where
  sliceContents := V2.Refine.slice_contents
  arrayMapWiden := V2.Refine.three_maps
  arrayMapFactor := V2.Refine.factors_map
  sliceAsChunks := V2.Refine.chunk_rows

#print axioms basisF_eq_v2EquivFDec
#print axioms v2Packing_cast_eq_v2PackingDec
#print axioms v2Geometry_queryBasisMatch
#print axioms v2Geometry_circleBasisMatch
#print axioms v2Geometry_inv1_eq
#print axioms rawFoldPhi_eq_circleInvMap
#print axioms v2ScaledLayout_U_eq_circleInvMap
#print axioms rawWord_eq_openingWord
#print axioms v2ScaledLayout_fold_eq_foldedHalfF
#print axioms stdBoundary_library4

end V2.Refine.Fwd8
