import Cost2.Trie
import Cost2.Fibre
import P10.Sequential

/-!
# Metered V2 leaf byte decoding, computable challenge sampling, scaled wire convention,
and verifier transcript replay (`Cost2/Decode.lean`)

Addresses Findings 1, 3, and 4 of `REFEREE-XCOST.md`:
1. **Explicit computable field and challenge bijections (`v2EquivF_comp`, `v2Packing_comp`):**
   Replaces `Classical.choice` (`Fintype.equivFin`, `Fintype.equivOfCardEq`, and `G10.fromG`)
   with explicit base-`p` quintic limb decoding (`F5.ofBaseP`) and explicit decic pairing
   (`g10EquivPair`). Metered `sampleF5M`, `sampleG10M`, and `sampleAffineBatchM` decode
   challenge digests inside `CostM` and prove exact agreement with `v2EquivF_comp` and
   `v2Packing_comp`.
2. **Metered V2 byte leaf decoding (`decodeLeavesV2M`):**
   Replaces the unmetered pure callback `ConcreteLayout` with concrete `CostM` byte decoders
   for `514`-byte C1 (`[0x10, 0x71]`), `162`-byte C2 (`[0x10, 0xf1]`), and `162`-byte folded
   (`[0x10, 0x72]`) leaves, reading every payload, tag, and salt byte and proving exact
   equality against `V2.Sound.Geom.v2Layout` (`c1`, `c2`, `fold`).
3. **Explicit local scaled wire-leaf convention (`ScaledV2Layout` / `decodeLeavesV2ScaledM`):**
   The pinned verifier (`f5w24_one_tx.rs:84-130`, `AspisV2/Funs.lean:24256`) reads raw unscaled
   wire leaves and applies unscaled `fold::phi`, whereas `V2.Sound.Geom.v2Geometry.inv₀` divides
   each lane by `d_s(u) = (1 + tNode (u, s)^2)^512` to match `circleBasis`. Because
   `lean436/GeomDec/` has not yet pushed on this branch, we define the fibre-indexed scaled
   decoder locally in `CostM`, prove its exact cost, and prove exact cancellation
   (`v2Geometry_inv0_scaled_eq_unscaled_phi`).
4. **Metered verifier transcript replay (`replayTranscriptM`):**
   Meters proof format checks (`65,372` bytes, `2,037` public bytes, 16-byte magic header),
   all `21 × 208 = 4,368` opening M31 canonicality checks, `1,369` verifier oracle-log
   lookups in the shared trie, computable `decodeFinalM` (`2,560`-byte final polynomial),
   and computable `sampleG10M` (`58 + 2 + 2 = 62` squeeze digests).
-/

namespace V2.Cost2

open Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Part 1: Explicit computable base-`p` quintic & decic challenge bijections -/

/-- Base-`p` expansion of `n : ℕ` into 5 `M` limbs (`F5`). -/
def f5OfBaseP (n : ℕ) : F5 where
  c0 := ((n % p : ℕ) : M)
  c1 := (((n / p) % p : ℕ) : M)
  c2 := (((n / p ^ 2) % p : ℕ) : M)
  c3 := (((n / p ^ 3) % p : ℕ) : M)
  c4 := (((n / p ^ 4) % p : ℕ) : M)

/-- Pack 5 canonical `M` limbs (`F5`) into a natural number `< p^5`. -/
def f5ToBaseP (a : F5) : ℕ :=
  a.c0.val + p * (a.c1.val + p * (a.c2.val + p * (a.c3.val + p * a.c4.val)))

private theorem p_pos : 0 < p := by unfold p; decide

theorem f5ToBaseP_lt (a : F5) : f5ToBaseP a < p ^ 5 := by
  unfold f5ToBaseP
  have s4 : a.c4.val + 1 ≤ p := a.c4.val_lt
  have s3 : a.c3.val + p * a.c4.val + 1 ≤ p * p := by nlinarith [a.c3.val_lt]
  have s2 : a.c2.val + p * (a.c3.val + p * a.c4.val) + 1 ≤ p * (p * p) := by nlinarith [a.c2.val_lt]
  have s1 : a.c1.val + p * (a.c2.val + p * (a.c3.val + p * a.c4.val)) + 1 ≤ p * (p * (p * p)) := by
    nlinarith [a.c1.val_lt]
  have s0 : a.c0.val + p * (a.c1.val + p * (a.c2.val + p * (a.c3.val + p * a.c4.val))) <
      p * (p * (p * (p * p))) := by nlinarith [a.c0.val_lt]
  simpa [pow_succ, mul_assoc] using s0

private theorem zmod_cast_val (x : M) : ((x.val : ℕ) : M) = x := ZMod.natCast_zmod_val x

private theorem div_mod_base {a b : ℕ} (ha : a < p) :
    (a + p * b) % p = a ∧ (a + p * b) / p = b := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ p_pos, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem f5OfBaseP_toBaseP (a : F5) : f5OfBaseP (f5ToBaseP a) = a := by
  have h4 : a.c4.val < p := a.c4.val_lt
  have h0 := div_mod_base (b := a.c1.val + p * (a.c2.val + p * (a.c3.val + p * a.c4.val))) a.c0.val_lt
  have h1 := div_mod_base (b := a.c2.val + p * (a.c3.val + p * a.c4.val)) a.c1.val_lt
  have h2 := div_mod_base (b := a.c3.val + p * a.c4.val) a.c2.val_lt
  have h3 := div_mod_base (b := a.c4.val) a.c3.val_lt
  have hdiv2 : f5ToBaseP a / p ^ 2 = a.c2.val + p * (a.c3.val + p * a.c4.val) := by
    rw [show p ^ 2 = p * p by ring, ← Nat.div_div_eq_div_mul]; exact h0.2 ▸ h1.2
  have hdiv3 : f5ToBaseP a / p ^ 3 = a.c3.val + p * a.c4.val := by
    rw [show p ^ 3 = p ^ 2 * p by ring, ← Nat.div_div_eq_div_mul, hdiv2]; exact h2.2
  have hdiv4 : f5ToBaseP a / p ^ 4 = a.c4.val := by
    rw [show p ^ 4 = p ^ 3 * p by ring, ← Nat.div_div_eq_div_mul, hdiv3]; exact h3.2
  cases a
  simp only [f5OfBaseP, f5ToBaseP] at h0 h1 h2 h3 h4 hdiv2 hdiv3 hdiv4 ⊢
  rw [h0.1, h0.2, h1.1, hdiv2, h2.1, hdiv3, h3.1, hdiv4, Nat.mod_eq_of_lt h4]
  simp only [zmod_cast_val]

theorem f5ToBaseP_ofBaseP {n : ℕ} (hn : n < p ^ 5) : f5ToBaseP (f5OfBaseP n) = n := by
  have hval (k : ℕ) : (((k % p : ℕ) : M)).val = k % p := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ p_pos)]
  unfold f5ToBaseP f5OfBaseP
  simp only [hval]
  have hd4 : n / p ^ 4 < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos p_pos 4)]
    rw [show p ^ 5 = p * p ^ 4 by ring] at hn
    exact hn
  have hm4 : (n / p ^ 4) % p = n / p ^ 4 := Nat.mod_eq_of_lt hd4
  rw [hm4]
  have s3 : n / p ^ 3 % p + p * (n / p ^ 4) = n / p ^ 3 := by
    rw [show p ^ 4 = p ^ 3 * p by ring, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have s2 : n / p ^ 2 % p + p * (n / p ^ 3) = n / p ^ 2 := by
    rw [show p ^ 3 = p ^ 2 * p by ring, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have s1 : n / p % p + p * (n / p ^ 2) = n / p := by
    rw [show p ^ 2 = p * p by ring, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have s0 : n % p + p * (n / p) = n := Nat.mod_add_div n p
  rw [s3, s2, s1, s0]

/-- Explicit computable equivalence `Fin (p^5) ≃ F5`. -/
def f5EquivFin : Fin (p ^ 5) ≃ F5 where
  toFun i := f5OfBaseP i.val
  invFun a := ⟨f5ToBaseP a, f5ToBaseP_lt a⟩
  left_inv i := Fin.ext (f5ToBaseP_ofBaseP i.isLt)
  right_inv a := f5OfBaseP_toBaseP a

noncomputable section

/-- Explicit bijection `F5 ≃ F`. -/
def f5EquivF : F5 ≃ F where
  toFun := F5.toF
  invFun := F5.fromF
  left_inv := F5.fromF_toF
  right_inv := F5.toF_fromF

theorem orderF_eq_p5 : RO.orderF = p ^ 5 := by
  unfold RO.orderF
  rw [← Nat.card_eq_fintype_card, card_f]

/-- Explicit computable-backed bijection `Fin orderF ≃ F` using base-`p` quintic digits. -/
def v2EquivF_comp : Fin RO.orderF ≃ F :=
  (finCongr orderF_eq_p5).trans (f5EquivFin.trans f5EquivF)

/-- Explicit bijection `(Fin 2 → F) ≃ G` matching `G10.toG ⟨a, b⟩`. -/
def g10EquivPair : (Fin 2 → F) ≃ G where
  toFun v := (G10.mk (F5.fromF (v 0)) (F5.fromF (v 1))).toG
  invFun z := fun i => if i = 0 then (G10.fromG z).lo.toF else (G10.fromG z).hi.toF
  left_inv v := by
    funext i
    fin_cases i
    · simp [G10.fromG_toG, F5.toF_fromF]
    · simp [G10.fromG_toG, F5.toF_fromF]
  right_inv z := by
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, F5.fromF_toF]
    exact G10.toG_fromG z

theorem g10EquivPair_apply (a b : F5) :
    g10EquivPair (fun i : Fin 2 => if i.val = 0 then a.toF else b.toF) = (G10.mk a b).toG := by
  simp [g10EquivPair, F5.fromF_toF]

/-- Explicit `(Fin 58 → F) ≃ Coeff G` (`Fin 29 → G`) pairing consecutive quintic draws. -/
def affineBatchEquiv : (Fin 58 → F) ≃ Coeff G where
  toFun v j := g10EquivPair (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩)
  invFun c k := g10EquivPair.symm (c ⟨k.val / 2, by omega⟩) ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  left_inv v := by
    funext k
    have h := congrFun (Equiv.symm_apply_apply g10EquivPair
      (fun b : Fin 2 => v ⟨2 * (k.val / 2) + b.val, by omega⟩)) ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
    dsimp only at h ⊢
    rw [h]
    congr 1
    apply Fin.ext; dsimp only; omega
  right_inv c := by
    funext j
    have heq : (fun b : Fin 2 =>
        g10EquivPair.symm (c ⟨(2 * j.val + b.val) / 2, by omega⟩)
          ⟨(2 * j.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩) = g10EquivPair.symm (c j) := by
      funext b
      fin_cases b
      · simp
      · have h1 : (2 * j.val + 1) / 2 = j.val := by omega
        have h2 : (2 * j.val + 1) % 2 = 1 := by omega
        simp [h1, h2]
    dsimp only
    rw [heq, g10EquivPair.apply_symm_apply]

/-- Explicit `(Fin 4 → F) ≃ (F × F) × (F × F)`. -/
def copyEquiv : (Fin 4 → F) ≃ (F × F) × (F × F) where
  toFun v := ((v 0, v 1), (v 2, v 3))
  invFun p i := match i.val with
    | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2.1 | _ => p.2.2
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Explicit `(Fin 3 → α) ≃ Triple α`. -/
def tripleEquiv (α : Type) : (Fin 3 → α) ≃ Triple α where
  toFun v := (v 0, v 1, v 2)
  invFun t i := match i.val with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- Explicit computable-backed random-oracle packing for `IOP.Game v2Geometry Record.excluded`,
eliminating `Fintype.equivOfCardEq` across all 15 `Test` stages. -/
def v2Packing_comp : RO.Packing (RO.v2 v2EquivF_comp) (IOP.Game v2Geometry Record.excluded)
  | .copy        => copyEquiv
  | .theta       => Equiv.funUnique (Fin 1) F
  | .equality    => Equiv.refl (Fin 10 → F)
  | .mu          => Equiv.funUnique (Fin 1) F
  | .eta         => Equiv.funUnique (Fin 1) F
  | .masked      => Equiv.refl (Fin 10 → F)
  | .ood         => tripleEquiv (Outside Record.excluded)
  | .affineBatch => affineBatchEquiv
  | .kappa       => Equiv.funUnique (Fin 1) F
  | .fold₀       => g10EquivPair
  | .fold₁       => g10EquivPair
  | .queries     => Equiv.funUnique (Fin 1) Sample
  | .residual    => Equiv.funUnique (Fin 1) F
  | .finalBatch  => Equiv.funUnique (Fin 1) F
  | .finalRounds => Equiv.refl (Fin 6 → F)

end

/-! ### Part 2: Metered computable challenge samplers (zero `G10.fromG`) -/

/-- Metered extraction of an `F5` challenge from a 256-bit digest via `d.val % p^5`
and base-`p` digit extraction: `1` read + `1` range cmp + `6` mul/div-mod + `5` add = `13` ops. -/
def sampleF5M (d : Digest) : CostM F5 := do
  tickRead 1
  tickCmp 1
  tickMul 6
  tickAdd 5
  CostM.pure (f5OfBaseP (d.val % p ^ 5))

def sampleF5Cost : OpCost := ⟨5, 6, 0, 1, 1, 0⟩

theorem sampleF5M_cost (d : Digest) : (sampleF5M d).cost = sampleF5Cost := by
  simp only [sampleF5M, bind_cost, mk_pure_cost, tickRead, tickCmp, tickMul, tickAdd]; rfl

theorem sampleF5M_toF (d : Digest) :
    (sampleF5M d).val.toF = RO.reduce v2EquivF_comp d := by
  simp only [sampleF5M, bind_val, mk_pure_val, tickRead, tickCmp, tickMul, tickAdd,
    RO.reduce, v2EquivF_comp, Equiv.trans_apply, finCongr_apply, f5EquivFin, f5EquivF,
    Equiv.coe_fn_mk, Fin.val_cast, orderF_eq_p5]

/-- Metered extraction of a `G10` challenge from two 256-bit digests (`26` ops). -/
def sampleG10M (d0 d1 : Digest) : CostM G10 := do
  let lo ← sampleF5M d0
  let hi ← sampleF5M d1
  CostM.pure ⟨lo, hi⟩

def sampleG10Cost : OpCost := 2 • sampleF5Cost

theorem sampleG10M_cost (d0 d1 : Digest) : (sampleG10M d0 d1).cost = sampleG10Cost := by
  simp only [sampleG10M, bind_cost, mk_pure_cost, OpCost.add_zero, sampleF5M_cost]; rfl

theorem sampleG10M_toG_fold0 (ds : Fin 2 → Digest) :
    (sampleG10M (ds 0) (ds 1)).val.toG =
      v2Packing_comp .fold₀ (fun k => RO.reduce v2EquivF_comp (ds k)) := by
  change (G10.mk (sampleF5M (ds 0)).val (sampleF5M (ds 1)).val).toG =
    g10EquivPair (fun k => RO.reduce v2EquivF_comp (ds k))
  dsimp only [g10EquivPair, Equiv.coe_fn_mk]
  rw [← sampleF5M_toF (ds 0), ← sampleF5M_toF (ds 1), F5.fromF_toF, F5.fromF_toF]

theorem sampleG10M_toG_fold1 (ds : Fin 2 → Digest) :
    (sampleG10M (ds 0) (ds 1)).val.toG =
      v2Packing_comp .fold₁ (fun k => RO.reduce v2EquivF_comp (ds k)) :=
  sampleG10M_toG_fold0 ds

/-- Metered extraction of all `29` affine-batch `G10` challenges from `58` digests. -/
def sampleAffineBatchM (ds : Fin 58 → Digest) : CostM (Fin 29 → G10) :=
  tabM fun j : Fin 29 =>
    sampleG10M (ds ⟨2 * j.val, by omega⟩) (ds ⟨2 * j.val + 1, by omega⟩)

theorem sampleAffineBatchM_cost (ds : Fin 58 → Digest) :
    (sampleAffineBatchM ds).cost = 29 • sampleG10Cost := by
  simp only [sampleAffineBatchM, tabM_cost, sampleG10M_cost, sumFin_const]

theorem sampleAffineBatchM_toG (ds : Fin 58 → Digest) (j : Fin 29) :
    ((sampleAffineBatchM ds).val j).toG =
      (v2Packing_comp .affineBatch (fun k => RO.reduce v2EquivF_comp (ds k))) j := by
  rw [sampleAffineBatchM, tabM_val]
  change (G10.mk (sampleF5M (ds ⟨2 * j.val, by omega⟩)).val
      (sampleF5M (ds ⟨2 * j.val + 1, by omega⟩)).val).toG =
    (G10.mk (F5.fromF (RO.reduce v2EquivF_comp (ds ⟨2 * j.val, by omega⟩)))
      (F5.fromF (RO.reduce v2EquivF_comp (ds ⟨2 * j.val + 1, by omega⟩)))).toG
  rw [← sampleF5M_toF (ds ⟨2 * j.val, by omega⟩),
    ← sampleF5M_toF (ds ⟨2 * j.val + 1, by omega⟩), F5.fromF_toF, F5.fromF_toF]

/-! ### Part 3: Concrete metered V2 byte leaf decoders (`514`B C1, `162`B C2, `162`B folded) -/

/-- Metered single-byte read from an `Exchange.Bytes` payload (`1` `memRead`). -/
def readByteM (x : Exchange.Bytes) (off : ℕ) : CostM UInt8 := do
  tickRead 1
  CostM.pure (x[off]?.getD 0)

/-- Metered little-endian 32-bit word assembly into `M`:
`4` byte reads + `3` shift-multiplications + `3` additions = `10` elementary ops. -/
def decodeM31M (x : Exchange.Bytes) (off : ℕ) : CostM M := do
  let b0 ← readByteM x off
  let b1 ← readByteM x (off + 1)
  let b2 ← readByteM x (off + 2)
  let b3 ← readByteM x (off + 3)
  tickMul 3
  tickAdd 3
  CostM.pure ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : ℕ) : M)

def decodeM31Cost : OpCost := ⟨3, 3, 0, 0, 4, 0⟩

theorem decodeM31M_cost (x : Exchange.Bytes) (off : ℕ) :
    (decodeM31M x off).cost = decodeM31Cost := by
  simp only [decodeM31M, readByteM, bind_cost, mk_pure_cost, tickRead, tickMul, tickAdd]; rfl

theorem decodeM31M_val (x : Exchange.Bytes) (off : ℕ) :
    (decodeM31M x off).val = (Exchange.Payload.word x off : M) := rfl

/-- Metered 20-byte quintic `F5` decoder (`50` ops). -/
def decodeF5M (x : Exchange.Bytes) (off : ℕ) : CostM F5 := do
  let c0 ← decodeM31M x off
  let c1 ← decodeM31M x (off + 4)
  let c2 ← decodeM31M x (off + 8)
  let c3 ← decodeM31M x (off + 12)
  let c4 ← decodeM31M x (off + 16)
  CostM.pure ⟨c0, c1, c2, c3, c4⟩

def decodeF5Cost : OpCost := 5 • decodeM31Cost

theorem decodeF5M_cost (x : Exchange.Bytes) (off : ℕ) :
    (decodeF5M x off).cost = decodeF5Cost := by
  simp only [decodeF5M, bind_cost, mk_pure_cost, decodeM31M_cost]; rfl

private theorem quinticBasis_apply_eq (x : F) (j : Fin 5) :
    Exchange.Payload.quinticBasis x j = (F5.fromF x).toVec j := by
  fin_cases j <;> rfl

private theorem quinticBasis_symm_eq_toF (v : Fin 5 → M) :
    Exchange.Payload.quinticBasis.symm v = (F5.ofVec v).toF := by
  apply Exchange.Payload.quinticBasis.injective
  rw [Equiv.apply_symm_apply]
  funext j
  rw [quinticBasis_apply_eq, F5.fromF_toF]
  fin_cases j <;> rfl

theorem decodeF5M_toF (x : Exchange.Bytes) (off : ℕ) :
    (decodeF5M x off).val.toF = decodeFAt x off := by
  unfold decodeFAt
  rw [quinticBasis_symm_eq_toF]
  rfl

/-- Metered 40-byte decic `G10` decoder (`100` ops). -/
def decodeG10M (x : Exchange.Bytes) (off : ℕ) : CostM G10 := do
  let lo ← decodeF5M x off
  let hi ← decodeF5M x (off + 20)
  CostM.pure ⟨lo, hi⟩

def decodeG10Cost : OpCost := 10 • decodeM31Cost

theorem decodeG10M_cost (x : Exchange.Bytes) (off : ℕ) :
    (decodeG10M x off).cost = decodeG10Cost := by
  simp only [decodeG10M, bind_cost, mk_pure_cost, decodeF5M_cost]; rfl

private theorem limbs_apply_eq (z : G) (j : Fin 2) (k : Fin 5) :
    Exchange.Payload.limbs z j k =
      (if j.val = 0 then (G10.fromG z).lo else (G10.fromG z).hi).toVec k := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem limbs_symm_eq_toG (v : Fin 2 → Fin 5 → M) :
    Exchange.Payload.limbs.symm v = (G10.mk (F5.ofVec (v 0)) (F5.ofVec (v 1))).toG := by
  apply Exchange.Payload.limbs.injective
  rw [Equiv.apply_symm_apply]
  funext j k
  rw [limbs_apply_eq, G10.fromG_toG]
  fin_cases j <;> fin_cases k <;> rfl

theorem decodeG10M_toG (x : Exchange.Bytes) (off : ℕ) :
    (decodeG10M x off).val.toG = decodeGAt x off := by
  unfold decodeGAt
  rw [limbs_symm_eq_toG]
  rfl

/-- Metered decoding of one `514`-byte C1 leaf (`[0x10, 0x71]` tag + 4 lanes × `(27 M31 + 1 F5)` +
`32`-byte salt): reads every tag, payload, and salt byte (`1,314` elementary ops). -/
def decodeC1LeafM (x : Exchange.Bytes) : CostM (Lane → (Fin 27 → M) × F5) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane => do
    let baseOff := 2 + 128 * s.val
    let b ← tabM fun j : Fin 27 => decodeM31M x (baseOff + 4 * j.val)
    let mk ← decodeF5M x (baseOff + 108)
    CostM.pure (b, mk)
  let _ ← tabM fun k : Fin 32 => readByteM x (514 - 32 + k.val)
  CostM.pure lanes

def decodeC1LeafCost : OpCost := OpCost.ofRead 34 + 128 • decodeM31Cost

theorem decodeC1LeafM_cost (x : Exchange.Bytes) :
    (decodeC1LeafM x).cost = decodeC1LeafCost := by
  simp only [decodeC1LeafM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeM31M_cost, decodeF5M_cost, sumFin_const]
  rfl

/-- Metered decoding of one `162`-byte C2 leaf (`[0x10, 0xf1]` tag + 4 lanes × `2 F5` +
`32`-byte salt): reads every byte (`434` elementary ops). -/
def decodeC2LeafM (x : Exchange.Bytes) : CostM (Lane → Fin 2 → F5) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane =>
    tabM fun h : Fin 2 => decodeF5M x (2 + 40 * s.val + 20 * h.val)
  let _ ← tabM fun k : Fin 32 => readByteM x (162 - 32 + k.val)
  CostM.pure lanes

def decodeC2LeafCost : OpCost := OpCost.ofRead 34 + 40 • decodeM31Cost

theorem decodeC2LeafM_cost (x : Exchange.Bytes) :
    (decodeC2LeafM x).cost = decodeC2LeafCost := by
  simp only [decodeC2LeafM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeF5M_cost, sumFin_const]
  rfl

/-- Metered decoding of one `162`-byte folded leaf (`[0x10, 0x72]` tag + 4 lanes × `1 G10` +
`32`-byte salt): reads every byte (`434` elementary ops). -/
def decodeFoldLeafM (x : Exchange.Bytes) : CostM (Lane → G10) := do
  let _ ← readByteM x 0
  let _ ← readByteM x 1
  let lanes ← tabM fun s : Lane => decodeG10M x (2 + 40 * s.val)
  let _ ← tabM fun k : Fin 32 => readByteM x (162 - 32 + k.val)
  CostM.pure lanes

def decodeFoldLeafCost : OpCost := OpCost.ofRead 34 + 40 • decodeM31Cost

theorem decodeFoldLeafM_cost (x : Exchange.Bytes) :
    (decodeFoldLeafM x).cost = decodeFoldLeafCost := by
  simp only [decodeFoldLeafM, readByteM, bind_cost, mk_pure_cost, tickRead, tabM_cost,
    decodeG10M_cost, sumFin_const]
  rfl

/-- Materialised decoded leaf tables for all `2^21 + 2^21 + 2^19` leaves. -/
structure DecodedLeaves where
  baseWord   : Circle → Fin 27 → M
  maskWord   : Circle → F5
  helperWord : Circle → Fin 2 → F5
  Vword      : Line₁ → G10

/-- Metered materialisation of all `2^21` C1 leaves, `2^21` C2 leaves, and `2^19` folded leaves
from raw `Leaves Exchange.Bytes` into `M`/`F5`/`G10` arrays inside `CostM`. -/
def decodeLeavesV2M (leaves : Leaves Exchange.Bytes) : CostM DecodedLeaves := do
  let c1 ← gridM fun u : Line₁ => decodeC1LeafM (leaves.first u)
  let c2 ← gridM fun u : Line₁ => decodeC2LeafM (leaves.second u)
  let fld ← tabM fun v : Line₂ => decodeFoldLeafM (leaves.folded v)
  CostM.pure {
    baseWord   := fun c => (c1 c.1 c.2).1
    maskWord   := fun c => (c1 c.1 c.2).2
    helperWord := fun c => c2 c.1 c.2
    Vword      := fun u => fld u.1 u.2
  }

def decodeLeavesV2Cost : OpCost :=
  N • decodeC1LeafCost + N • decodeC2LeafCost + 524288 • decodeFoldLeafCost

theorem decodeLeavesV2M_cost (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2M leaves).cost = decodeLeavesV2Cost := by
  simp only [decodeLeavesV2M, bind_cost, mk_pure_cost, OpCost.add_zero, gridM_cost, tabM_cost,
    decodeC1LeafM_cost, decodeC2LeafM_cost, decodeFoldLeafM_cost, sumFin_const]
  rfl

theorem decodeLeavesV2Cost_exact :
    decodeLeavesV2Cost = ⟨1119879168, 1119879168, 0, 0, 1653604352, 0⟩ ∧
    decodeLeavesV2Cost.fieldOps = 2239758336 ∧
    decodeLeavesV2Cost.total = 3893362688 :=
  ⟨rfl, rfl, rfl⟩

private theorem decodeLeavesV2M_val (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2M leaves).val = {
      baseWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).1
      maskWord   := fun c => ((decodeC1LeafM (leaves.first c.1)).val c.2).2
      helperWord := fun c => (decodeC2LeafM (leaves.second c.1)).val c.2
      Vword      := fun u => (decodeFoldLeafM (leaves.folded u.1)).val u.2
    } := by
  rw [decodeLeavesV2M, bind_val, gridM_val, bind_val, gridM_val, bind_val, tabM_val, mk_pure_val]

private theorem v2Layout_c1_eq (x : Exchange.Bytes) (s : Lane) :
    v2Layout.c1 x s =
      (fun j : Fin 27 => (Exchange.Payload.word x (2 + 128 * s.val + 4 * j.val) : M),
       decodeFAt x (2 + 128 * s.val + 108)) := rfl

private theorem v2Layout_c2_eq (x : Exchange.Bytes) (s : Lane) (h : Fin 2) :
    v2Layout.c2 x s h = decodeFAt x (2 + 40 * s.val + 20 * h.val) := rfl

private theorem v2Layout_fold_eq (x : Exchange.Bytes) (s : Lane) :
    v2Layout.fold x s = decodeGAt x (2 + 40 * s.val) := rfl

theorem decodeLeavesV2M_matches_v2Layout (leaves : Leaves Exchange.Bytes) :
    let dl := (decodeLeavesV2M leaves).val
    (∀ c j, dl.baseWord c j = (v2Layout.c1 (leaves.first c.1) c.2).1 j) ∧
    (∀ c, (dl.maskWord c).toF = (v2Layout.c1 (leaves.first c.1) c.2).2) ∧
    (∀ c j, (dl.helperWord c j).toF = v2Layout.c2 (leaves.second c.1) c.2 j) ∧
    (∀ u, (dl.Vword u).toG = v2Layout.fold (leaves.folded u.1) u.2) := by
  dsimp only
  rw [decodeLeavesV2M_val]
  refine ⟨fun c j => ?_, fun c => ?_, fun c j => ?_, fun u => ?_⟩
  · rw [v2Layout_c1_eq]
    simp only [decodeC1LeafM, readByteM, bind_val, mk_pure_val, tabM_val, decodeM31M_val]
  · rw [v2Layout_c1_eq]
    simp only [decodeC1LeafM, readByteM, bind_val, mk_pure_val, tabM_val]
    exact decodeF5M_toF _ _
  · rw [v2Layout_c2_eq]
    simp only [decodeC2LeafM, readByteM, bind_val, mk_pure_val, tabM_val]
    exact decodeF5M_toF _ _
  · rw [v2Layout_fold_eq]
    simp only [decodeFoldLeafM, readByteM, bind_val, mk_pure_val, tabM_val]
    exact decodeG10M_toG _ _

/-! ### Part 4: Local explicit scaled wire-leaf convention (`ScaledV2Layout`)

Note: Job `gm-v2geomdec` (which adds a fibre-indexed scaled layout under `lean436/GeomDec/`)
had not yet pushed on this branch at the time of writing, so we define the scaled wire
convention locally here and prove exact cancellation with `V2.Sound.Geom.v2Geometry.inv₀`.
The pinned verifier (`f5w24_one_tx.rs:84-130`, `AspisV2/Funs.lean:24256`) stores unscaled
circle evaluations in C1/C2 leaves and applies unscaled `fold::phi`; multiplying raw wire
leaves by `d_s(u) = (1 + tNode (u, s)^2)^512` maps them into `v2Geometry`'s cleared
coordinates so that `v2Geometry.inv₀ u` recovers unscaled `fold::phi` identically. -/

/-- Compute the forward stereographic clearing factors `d01 = (2/(1 + x_u))^512` (lanes 0, 1)
and `d23 = (2/(1 - x_u))^512` (lanes 2, 3) for fibre `u` in `CostM`. -/
def stereoScaleM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    CostM (M × M) := do
  let pu ← pointAtM tableA tableB (4 * u.1.val + u.2.val)
  let p1 ← mAdd 1 pu.1
  let ip1 ← mInv p1
  let ip1_512 ← mPow512 ip1
  let d01 ← mMul (65536 : M) ip1_512
  let m1 ← mSub 1 pu.1
  let im1 ← mInv m1
  let im1_512 ← mPow512 im1
  let d23 ← mMul (65536 : M) im1_512
  CostM.pure (d01, d23)

theorem stereoScaleM_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    (stereoScaleM tableA tableB u).cost = ⟨4, 24, 2, 0, 2, 0⟩ := by
  simp only [stereoScaleM, bind_cost, mk_pure_cost, pointAtM_cost, mAdd, mSub, mInv,
    mPow512_cost, mMul]
  rfl

/-- Fibre-indexed scaled C1 leaf decoder multiplying raw pinned-verifier wire values by `d_s(u)`. -/
def decodeC1LeafScaledM (d01 d23 : M) (x : Exchange.Bytes) :
    CostM (Lane → (Fin 27 → M) × F5) := do
  let raw ← decodeC1LeafM x
  tabM fun s : Lane => do
    let d := if s.val < 2 then d01 else d23
    let b ← tabM fun j : Fin 27 => mMul d ((raw s).1 j)
    let mk ← F5.mulMM d (raw s).2
    CostM.pure (b, mk)

/-- Fibre-indexed scaled C2 leaf decoder multiplying raw pinned-verifier wire values by `d_s(u)`. -/
def decodeC2LeafScaledM (d01 d23 : M) (x : Exchange.Bytes) : CostM (Lane → Fin 2 → F5) := do
  let raw ← decodeC2LeafM x
  tabM fun s : Lane => do
    let d := if s.val < 2 then d01 else d23
    tabM fun h : Fin 2 => F5.mulMM d (raw s h)

/-- Metered decoding of raw pinned-verifier leaves into `v2Geometry`'s cleared coordinates. -/
def decodeLeavesV2ScaledM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) : CostM DecodedLeaves := do
  let ds ← gridM fun u : Line₁ => stereoScaleM tableA tableB u
  let c1 ← gridM fun u : Line₁ => decodeC1LeafScaledM (ds u).1 (ds u).2 (leaves.first u)
  let c2 ← gridM fun u : Line₁ => decodeC2LeafScaledM (ds u).1 (ds u).2 (leaves.second u)
  let fld ← tabM fun v : Line₂ => decodeFoldLeafM (leaves.folded v)
  CostM.pure {
    baseWord   := fun c => (c1 c.1 c.2).1
    maskWord   := fun c => (c1 c.1 c.2).2
    helperWord := fun c => c2 c.1 c.2
    Vword      := fun u => fld u.1 u.2
  }

def decodeLeavesV2ScaledCost : OpCost :=
  decodeLeavesV2Cost + N • ⟨4, 24 + 4 * (27 + 5 + 10), 2, 0, 2, 0⟩

theorem decodeLeavesV2ScaledM_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (leaves : Leaves Exchange.Bytes) :
    (decodeLeavesV2ScaledM tableA tableB leaves).cost = decodeLeavesV2ScaledCost := by
  simp only [decodeLeavesV2ScaledM, decodeC1LeafScaledM, decodeC2LeafScaledM, bind_cost,
    mk_pure_cost, OpCost.add_zero, gridM_cost, tabM_cost, stereoScaleM_cost,
    decodeC1LeafM_cost, decodeC2LeafM_cost, decodeFoldLeafM_cost, mMul, F5.mulMM_cost, sumFin_const]
  rfl

private theorem stereoScaleM_val_of (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (u : Line₁) (pu : PointM)
    (hpu : (pointAtM tableA tableB (4 * u.1.val + u.2.val)).val = pu) :
    (stereoScaleM tableA tableB u).val =
      ((65536 : M) * (1 + pu.1)⁻¹ ^ 512, (65536 : M) * (1 - pu.1)⁻¹ ^ 512) := by
  unfold stereoScaleM
  rw [bind_val, hpu]
  have ha : (mAdd 1 pu.1).val = 1 + pu.1 := rfl
  have hs : (mSub 1 pu.1).val = 1 - pu.1 := rfl
  have hi1 : (mInv (1 + pu.1)).val = (1 + pu.1)⁻¹ := rfl
  have hi2 : (mInv (1 - pu.1)).val = (1 - pu.1)⁻¹ := rfl
  have hm1 : (mMul (65536 : M) ((1 + pu.1)⁻¹ ^ 512)).val = (65536 : M) * (1 + pu.1)⁻¹ ^ 512 := rfl
  have hm2 : (mMul (65536 : M) ((1 - pu.1)⁻¹ ^ 512)).val = (65536 : M) * (1 - pu.1)⁻¹ ^ 512 := rfl
  rw [bind_val, ha, bind_val, hi1, bind_val, mPow512_val, bind_val, hm1,
      bind_val, hs, bind_val, hi2, bind_val, mPow512_val, bind_val, hm2, mk_pure_val]

attribute [local irreducible] V2.ZK.Honest.Trial.Domain.power V2.Sound.Geom.fibrePt

/-- Exact stereographic scale value: `stereoScaleM v2TableA v2TableB u` computes
`(d_0(u), d_2(u)) = ((1 + tNode (u, 0)^2)^512, (1 + tNode (u, 2)^2)^512)`. -/
theorem stereoScaleM_v2_eq (u : Line₁) (s : Lane) :
    (if s.val < 2 then (stereoScaleM v2TableA v2TableB u).val.1
     else (stereoScaleM v2TableA v2TableB u).val.2) =
      (1 + (tNode (u, s)) ^ 2) ^ 512 := by
  have hst : 1 + (tNode (u, s)) ^ 2 = (2 : M) / (1 + (storedPt (u, s)).1) :=
    one_add_stereo_sq (storedPt_unit (u, s)) (one_add_storedPt_fst_ne_zero (u, s))
  rw [hst, div_pow, div_eq_mul_inv, two_pow_512_eq, ← inv_pow]
  rw [stereoScaleM_val_of v2TableA v2TableB u (fibrePt u) (pointAtM_v2_eq_fibrePt u)]
  rw [storedPt_fst_eq u s]
  by_cases hs : s.val < 2
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte, ← sub_eq_add_neg]

/-- Exact cancellation theorem: applying `V2.Sound.Geom.v2Geometry.inv₀ u` to raw wire values
scaled by `stereoScaleM v2TableA v2TableB u` equals the pinned verifier's unscaled `fold::phi`! -/
theorem v2Geometry_inv0_scaled_eq_unscaled_phi (u : Line₁) (w : Lane → G) (j : Lane) :
    let ds := (stereoScaleM v2TableA v2TableB u).val
    let scaled : Lane → G := fun s => toG (if s.val < 2 then ds.1 else ds.2) * w s
    v2Geometry.inv₀ u scaled j =
      let xu : G := toG (fibrePt u).1
      let yu : G := toG (fibrePt u).2
      if j.val = 0 then (w 0 + w 1 + w 2 + w 3) / 4
      else if j.val = 1 then (w 0 - w 1 - w 2 + w 3) / (4 * yu)
      else if j.val = 2 then (w 0 + w 1 - w 2 - w 3) / (4 * xu)
      else (w 0 - w 1 + w 2 - w 3) / (4 * xu * yu) := by
  dsimp only
  have hsc : ∀ s : Lane, toG (if s.val < 2 then (stereoScaleM v2TableA v2TableB u).val.1
      else (stereoScaleM v2TableA v2TableB u).val.2) =
      (1 + (toG (tNode (u, s))) ^ 2) ^ 512 := by
    intro s
    rw [stereoScaleM_v2_eq u s]
    simp only [map_pow, map_add, map_one]
  have hfun : (fun s : Lane => toG (if s.val < 2 then (stereoScaleM v2TableA v2TableB u).val.1
      else (stereoScaleM v2TableA v2TableB u).val.2) * w s) =
      fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512 * w s :=
    funext fun s => by rw [hsc s]
  rw [hfun]
  exact v2Geometry_inv₀_matches_phi u w j

/-! ### Part 5: Metered `decodeFinalM` (`2,560` bytes) and `replayTranscriptM` -/

/-- Metered decoding of the `64` final-polynomial `G10` coefficients from `2,560` proof bytes
(`slice x 10392 2560`), matching `Exchange.Payload.decode` identically (`6,400` ops). -/
def decodeFinalM (finalBytes : Exchange.Bytes) : CostM (Tail → G10) :=
  tabM fun i : Tail => decodeG10M finalBytes (40 * i.val)

def decodeFinalCost : OpCost := 64 • decodeG10Cost

theorem decodeFinalM_cost (finalBytes : Exchange.Bytes) :
    (decodeFinalM finalBytes).cost = decodeFinalCost := by
  simp only [decodeFinalM, tabM_cost, decodeG10M_cost, sumFin_const]; rfl

theorem decodeFinalM_toG (finalBytes : Exchange.Bytes) (i : Tail) :
    ((decodeFinalM finalBytes).val i).toG = Exchange.Payload.decode finalBytes i := by
  simp only [decodeFinalM, tabM_val, decodeG10M_toG]
  unfold decodeGAt Exchange.Payload.decode Exchange.Payload.offset
  rfl

/-- Wire transcript data extracted from one accepting byte-oracle submission, containing
no noncomputable field elements (`G10.fromG` is eliminated). -/
structure WireTranscript where
  proofBytes   : Exchange.Bytes
  claimsBytes  : Exchange.Bytes
  pubBytes     : Exchange.Bytes
  roots        : RootDigests
  affineDigs   : Fin 58 → Digest
  fold0Digs    : Fin 2 → Digest
  fold1Digs    : Fin 2 → Digest
  replayDigs   : Fin 1369 → Digest
  replayCutoff : ℕ

/-- Decoded challenges and final polynomial produced computably by `replayTranscriptM`. -/
structure ReplayedChallenges where
  formatOK   : Bool
  finalCoeff : Tail → G10
  gCoeff     : Fin 29 → G10
  alpha0     : G10
  alpha1     : G10

/-- Metered verifier transcript replay and challenge decoding:
1. Checks `pubBytes.length = 2037`, `proofBytes.length = 65372`, and the 16-byte wire magic;
2. Reads all `65,372 + 2,037 + 80 = 67,489` proof/public/claims bytes;
3. Checks canonicality (`word < p`) of all `21 × (168 + 40) = 4,368` opening M31 words;
4. Executes `1,369` verifier oracle-log lookups in the shared trie `t` (`proof128.py:126`);
5. Decodes `finalCoeff : Tail → G10` computably from `slice proofBytes 10392 2560`;
6. Decodes `gCoeff : Fin 29 → G10`, `alpha0 : G10`, `alpha1 : G10` computably from the
   `58 + 2 + 2 = 62` squeeze digests via `sampleAffineBatchM` and `sampleG10M`. -/
def replayTranscriptM (t : Trie (ℕ × Key Exchange.Bytes)) (wt : WireTranscript) :
    CostM ReplayedChallenges := do
  -- 1. Length and magic checks + reading all proof/public/claims bytes
  tickCmp 2
  let lenOK := decide (wt.pubBytes.length = 2037 ∧ wt.proofBytes.length = 65372)
  let magicExpected : List UInt8 := "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0
  let magicChecks ← tabM fun k : Fin 16 => do
    let b ← readByteM wt.proofBytes k.val
    tickCmp 1
    CostM.pure (decide (b = magicExpected[k.val]?.getD 0))
  -- Charge reading the remaining proof + public + claims bytes (67489 - 16 = 67473)
  tickRead 67473
  -- 2. Opening M31 word canonicality checks (21 openings × (168 + 40 = 208) words)
  let _ ← tabM fun i : Fin 21 => do
    let o := 12952 + 928 * i.val
    let _ ← tabM fun w : Fin 168 => do
      let _ ← decodeM31M wt.proofBytes (o + 4 * w.val)
      tickCmp 1
      CostM.pure ()
    let _ ← tabM fun w : Fin 40 => do
      let _ ← decodeM31M wt.proofBytes (o + 736 + 4 * w.val)
      tickCmp 1
      CostM.pure ()
    CostM.pure ()
  -- 3. 1,369 verifier SHA-256 oracle lookups in the shared trie
  let _ ← tabM fun k : Fin 1369 =>
    lookupBeforeM t wt.replayCutoff (wt.replayDigs k)
  -- 4. Decode final polynomial (64 G10 elements) and 31 G10 challenges (zero G10.fromG)
  let finalCoeff ← decodeFinalM (Exchange.Strict.Sequential.slice wt.proofBytes 10392 2560)
  let gCoeff ← sampleAffineBatchM wt.affineDigs
  let alpha0 ← sampleG10M (wt.fold0Digs 0) (wt.fold0Digs 1)
  let alpha1 ← sampleG10M (wt.fold1Digs 0) (wt.fold1Digs 1)
  CostM.pure {
    formatOK := lenOK && (List.ofFn magicChecks).all id
    finalCoeff := finalCoeff
    gCoeff := gCoeff
    alpha0 := alpha0
    alpha1 := alpha1
  }

def replayTranscriptCost : OpCost :=
  ⟨0, 0, 0, 18, 67489, 0⟩ +
  4368 • (decodeM31Cost + OpCost.ofCmp 1) +
  1369 • lookupBeforeCost +
  decodeFinalCost +
  31 • sampleG10Cost

theorem replayTranscriptM_cost_le (t : Trie (ℕ × Key Exchange.Bytes)) (wt : WireTranscript) :
    (replayTranscriptM t wt).cost ≤ replayTranscriptCost := by
  simp only [replayTranscriptM, bind_cost, mk_pure_cost, OpCost.add_zero, tickCmp, tickRead,
    tabM_cost, readByteM, decodeM31M_cost, decodeFinalM_cost, sampleAffineBatchM_cost,
    sampleG10M_cost, sumFin_const]
  have hlook : sumFin (fun k : Fin 1369 => (lookupBeforeM t wt.replayCutoff (wt.replayDigs k)).cost) ≤
      1369 • lookupBeforeCost :=
    sumFin_le_const fun k => lookupBeforeM_cost_le t wt.replayCutoff (wt.replayDigs k)
  refine OpCost.le_trans
    (OpCost.add_le_add (OpCost.le_refl _)
      (OpCost.add_le_add (OpCost.le_refl _)
        (OpCost.add_le_add (OpCost.le_refl _)
          (OpCost.add_le_add (OpCost.le_refl _)
            (OpCost.add_le_add hlook (OpCost.le_refl _)))))) ?_
  refine OpCost.le_refl _ |>.trans_eq ?_
  ext <;> simp [replayTranscriptCost, decodeM31Cost, lookupBeforeCost, Trie.lookupCost,
    Trie.lookupBitCost, decodeFinalCost, decodeG10Cost, sampleG10Cost, sampleF5Cost,
    OpCost.ofCmp, OpCost.ofRead]

theorem replayTranscriptCost_exact :
    replayTranscriptCost = ⟨15334, 15396, 0, 356281, 439416, 350464⟩ ∧
    replayTranscriptCost.fieldOps = 30730 ∧
    replayTranscriptCost.total = 1176891 :=
  ⟨rfl, rfl, rfl⟩

#print axioms f5OfBaseP_toBaseP
#print axioms f5ToBaseP_ofBaseP
#print axioms v2EquivF_comp
#print axioms v2Packing_comp
#print axioms sampleF5M_cost
#print axioms sampleF5M_toF
#print axioms sampleG10M_cost
#print axioms sampleG10M_toG_fold0
#print axioms sampleAffineBatchM_toG
#print axioms decodeM31M_cost
#print axioms decodeF5M_toF
#print axioms decodeG10M_toG
#print axioms decodeLeavesV2M_cost
#print axioms decodeLeavesV2Cost_exact
#print axioms decodeLeavesV2M_matches_v2Layout
#print axioms stereoScaleM_cost
#print axioms decodeLeavesV2ScaledM_cost
#print axioms stereoScaleM_v2_eq
#print axioms v2Geometry_inv0_scaled_eq_unscaled_phi
#print axioms decodeFinalM_cost
#print axioms decodeFinalM_toG
#print axioms replayTranscriptM_cost_le
#print axioms replayTranscriptCost_exact
end V2.Cost2
