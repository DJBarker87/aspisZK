import complete9.HonestLeavesNK9

/-!
# V2-PIN-8 Honest Verifier-Model Acceptance Helpers (`HonestAcceptANK9`)

Ports `docs/v2-128/complete/HonestAcceptA.lean` onto V2-PIN-8 (`Payment.NKCopy`,
`V2Model.NK.Privacy`, `RealArithInstanceNK`, `ArithOpeningLogNK`, `CausalNK`).
-/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Concrete.Dependence
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.RankUpper
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.NKWallet.Join.ArithOpeningLogNK
open V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "mEx" => Record.excluded
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### 1. Generic byte-to-field readback helpers -/

theorem batchBase_apply_eq (g : Fin 27 → G) (t : IOP.Witness M) (j : Fin 1024) :
    batchBase g t j = ∑ c : Fin 27, g c * algebraMap M G (coeffs t c j) := by
  unfold batchBase
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← IsScalarTower.algebraMap_apply M F G]

theorem batchRest_apply_eq (pts : Concrete.Points) (v : V F 3072) (j : Fin 1024) :
    batchRest pts v j =
      pts.g 0 * algebraMap F G (v (atCol 0 j)) +
      pts.g 1 * algebraMap F G (v (atCol 1 j)) +
      pts.g 2 * algebraMap F G (v (atCol 2 j)) := by
  unfold batchRest
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  let e3 : Fin 3 × Fin 1024 ≃ Fin 3072 :=
    { toFun := fun q => atCol q.1 q.2
      invFun := fun k => (groupOf k, withinCol k)
      left_inv := fun ⟨c3, jj⟩ => Prod.ext (Fin.ext (by simp [groupOf, atCol] <;> omega)) (Fin.ext (by simp [withinCol, atCol] <;> omega))
      right_inv := fun k => Fin.ext (by simp [atCol, groupOf, withinCol] <;> omega) }
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hg : ∀ c3 jj, groupOf (e3 (c3, jj)) = c3 := fun c3 jj => Fin.ext (by simp [e3, groupOf, atCol] <;> omega)
  have hw : ∀ c3 jj, withinCol (e3 (c3, jj)) = jj := fun c3 jj => Fin.ext (by simp [e3, withinCol, atCol] <;> omega)
  have h3 : ∀ c3 : Fin 3, (∑ y : Fin 1024, (((algebraMap F (Fin 1024 → G)) (v (e3 (c3, y))) *
      ((algebraMap G (Fin 1024 → G)) (pts.g (groupOf (e3 (c3, y)))) * Pi.single (withinCol (e3 (c3, y))) 1) : Fin 1024 → G) j)) =
      pts.g c3 * algebraMap F G (v (atCol c3 j)) := fun c3 => by
    rw [Finset.sum_eq_single j]
    · rw [hg, hw]
      simp only [Pi.mul_apply, Pi.algebraMap_apply, Pi.single_eq_same, mul_one]
      change algebraMap F G (v (atCol c3 j)) * pts.g c3 = _
      rw [mul_comm]
    · intro jj _ hne
      rw [hw]
      simp only [Pi.mul_apply, Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp only [h3, Fin.sum_univ_three]

theorem valueAt_eval5_eq_local (u : Fin V2.Sound.N) (a0 a1 a2 a3 a4 : Online.Column) (l : Lane) :
    let colF : Fin 1024 → F := fun j => V2.Refine.eval5 (a0 j) (a1 j) (a2 j) (a3 j) (a4 j)
    let pt := Trial.Domain.factored u.val
    let x : F := algebraMap M F pt.1
    let y : F := algebraMap M F pt.2
    let h (k : Fin 4) : F := ∑ j : Fin 256, colF ⟨4 * j.val + k.val, by omega⟩ *
      algebraMap M F (Concrete.line (2 * pt.1 ^ 2 - 1) j.val 8)
    V2.Refine.eval5 (Online.valueAt u a0 l.val) (Online.valueAt u a1 l.val) (Online.valueAt u a2 l.val)
      (Online.valueAt u a3 l.val) (Online.valueAt u a4 l.val) =
      match l.val with
      | 0 => h 0 + y * h 1 + x * h 2 + (x * y) * h 3
      | 1 => h 0 - y * h 1 + x * h 2 - (x * y) * h 3
      | 2 => h 0 - y * h 1 - x * h 2 + (x * y) * h 3
      | _ => h 0 + y * h 1 - x * h 2 - (x * y) * h 3 := by
  intro colF pt x y h
  have hch : ∀ k : Fin 4,
      V2.Refine.eval5 (Online.channel u a0 k) (Online.channel u a1 k) (Online.channel u a2 k)
        (Online.channel u a3 k) (Online.channel u a4 k) = h k := fun k => by
    unfold V2.Refine.eval5 Online.channel h colF
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = V2.Refine.eval5 _ _ _ _ _ * _
    unfold V2.Refine.eval5; ring
  have hlin : ∀ (s0 s1 s2 s3 : M),
      V2.Refine.eval5
        (s0 * Online.channel u a0 0 + s1 * Online.channel u a0 1 + s2 * Online.channel u a0 2 + s3 * Online.channel u a0 3)
        (s0 * Online.channel u a1 0 + s1 * Online.channel u a1 1 + s2 * Online.channel u a1 2 + s3 * Online.channel u a1 3)
        (s0 * Online.channel u a2 0 + s1 * Online.channel u a2 1 + s2 * Online.channel u a2 2 + s3 * Online.channel u a2 3)
        (s0 * Online.channel u a3 0 + s1 * Online.channel u a3 1 + s2 * Online.channel u a3 2 + s3 * Online.channel u a3 3)
        (s0 * Online.channel u a4 0 + s1 * Online.channel u a4 1 + s2 * Online.channel u a4 2 + s3 * Online.channel u a4 3) =
      algebraMap M F s0 * h 0 + algebraMap M F s1 * h 1 + algebraMap M F s2 * h 2 + algebraMap M F s3 * h 3 := by
    intro s0 s1 s2 s3
    rw [← hch 0, ← hch 1, ← hch 2, ← hch 3]
    unfold V2.Refine.eval5
    simp only [map_add, map_mul]
    ring
  have hval : ∀ (a : Online.Column) (n : ℕ),
      Online.valueAt u a n =
        (if n = 0 then 1 * Online.channel u a 0 + pt.2 * Online.channel u a 1 + pt.1 * Online.channel u a 2 + (pt.1 * pt.2) * Online.channel u a 3
        else if n = 1 then 1 * Online.channel u a 0 + (-pt.2) * Online.channel u a 1 + pt.1 * Online.channel u a 2 + (-(pt.1 * pt.2)) * Online.channel u a 3
        else if n = 2 then 1 * Online.channel u a 0 + (-pt.2) * Online.channel u a 1 + (-pt.1) * Online.channel u a 2 + (pt.1 * pt.2) * Online.channel u a 3
        else 1 * Online.channel u a 0 + pt.2 * Online.channel u a 1 + (-pt.1) * Online.channel u a 2 + (-(pt.1 * pt.2)) * Online.channel u a 3) := by
    intro a n; unfold Online.valueAt; dsimp only [pt]; split_ifs <;> ring
  rw [hval a0, hval a1, hval a2, hval a3, hval a4]
  fin_cases l
  · simp only [Fin.val_zero, ↓reduceIte]; rw [hlin]; simp only [map_one, map_mul, x, y]; ring
  · simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring
  · simp only [Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring
  · simp only [show (3 : Lane).val = 3 from rfl, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring

theorem limbs_eq (x : G) (b : Fin 2) (l : Fin 5) :
    Payload.limbs x b l = Concrete.Fibre.Base.proj l (Concrete.Fibre.Four.component b.val x) := by
  have lt : b.val < (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim := by
    rw [AdjoinRoot.powerBasis_dim, Sound.quadratic, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X_pow]
    exact b.isLt
  rw [Concrete.Fibre.Four.componentValue, Concrete.coord, dite_eq_left lt,
    Concrete.Fibre.Base.component]
  fin_cases b <;> rfl

theorem word_le32_flatten {N : ℕ} (w : Fin N → M) (k : Fin N) :
    Payload.word (List.ofFn fun m : Fin N => le32 (w m).val).flatten (4 * k.val) = (w k).val := by
  have h4 : ∀ j < 4, ((List.ofFn fun m : Fin N => le32 (w m).val).flatten)[4 * k.val + j]? =
      (le32 (w k).val)[j]? := fun j hj => by
    have hflat : ∀ (L : List Bytes), (∀ xs ∈ L, xs.length = 4) → ∀ a b, a < L.length → b < 4 →
        L.flatten[4 * a + b]? = (L[a]?.getD [])[b]? := by
      intro L hL a
      induction L generalizing a with
      | nil => intro b ha; simp at ha
      | cons x xs ih =>
        intro b ha hb
        have hx : x.length = 4 := hL x List.mem_cons_self
        cases a with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero, Option.getD_some]
          rw [List.getElem?_append_left (by omega)]
        | succ a' =>
          simp only [List.flatten_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), show 4 * (a' + 1) + b - x.length = 4 * a' + b by omega]
          exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) a' b (by simp at ha; omega) hb
    have hres := hflat (List.ofFn fun m : Fin N => le32 (w m).val)
      (fun xs hxs => by obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hxs; rfl) k.val j (by simp) hj
    rw [hres, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]
  unfold Payload.word
  have h40 := h4 0 (by decide); simp only [Nat.add_zero] at h40
  rw [h40, h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
  have hv : (w k).val < 2147483647 := (w k).val_lt
  unfold le32
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem readF_of_words {n : ℕ} (f : Fin n → F) (k : Fin n) :
    readF (List.ofFn fun j : Fin (5 * n) =>
      le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (f ⟨j.val / 5, by omega⟩)).val).flatten k.val = f k :=
  readF_of_encF_words_q f k

theorem readG_of_words {n : ℕ} (f : Fin n → G) (k : Fin n) :
    readG (List.ofFn fun j : Fin (10 * n) =>
      le32 (Wire.limb j.val (f ⟨j.val / 10, by omega⟩)).val).flatten k.val = f k := by
  unfold readG
  apply Payload.limbs.injective
  rw [Equiv.apply_symm_apply]
  funext b l
  have hmul : 40 * k.val + 20 * b.val + 4 * l.val = 4 * (10 * k.val + 5 * b.val + l.val) := by omega
  rw [hmul, word_le32_flatten (fun m : Fin (10 * n) => Wire.limb m.val (f ⟨m.val / 10, by omega⟩))
    ⟨10 * k.val + 5 * b.val + l.val, by omega⟩, ZMod.natCast_zmod_val]
  have hfk : (⟨(10 * k.val + 5 * b.val + l.val) / 10, by omega⟩ : Fin n) = k :=
    Fin.ext (by show (10 * k.val + 5 * b.val + l.val) / 10 = k.val; omega)
  have hm5 : (10 * k.val + 5 * b.val + l.val) % 5 = l.val := by omega
  have hm2 : (10 * k.val + 5 * b.val + l.val) / 5 % 2 = b.val := by omega
  simp only [hfk]
  unfold Wire.limb
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hm5, hm2]
  rw [limbs_eq]

/-- `quad` restored at `dot u v` equals `Cube.round u v`! -/
theorem quad_restore_eq_cube_round {n : ℕ} (u v : Cube.Vector G (n + 1)) (bs : Bytes)
    (hb0 : readG bs 0 = ∑ j : Fin (2 ^ n), u (finProdFinEquiv (j, (0 : Fin 2))) * v (finProdFinEquiv (j, (0 : Fin 2))))
    (hb1 : readG bs 1 = ∑ j : Fin (2 ^ n),
      (u (finProdFinEquiv (j, (1 : Fin 2))) - u (finProdFinEquiv (j, (0 : Fin 2)))) *
      (v (finProdFinEquiv (j, (1 : Fin 2))) - v (finProdFinEquiv (j, (0 : Fin 2))))) :
    (IOP.Sequential.restore (quad bs) (IOP.dot u v)).val = (Cube.round u v).val := by
  have hraw : (quad bs).val = C (readG bs 0) + C (readG bs 1) * X ^ 2 := by
    unfold quad IOP.Sequential.skip
    ext k
    by_cases hlt : k < 3
    · rw [ofFn_coeff_eq_val_of_lt _ hlt]
      interval_cases k
      · simp [coeff_X_pow]
      · simp [coeff_X_pow]
      · simp [coeff_X_pow]
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_add, coeff_C, if_neg (by omega), zero_add,
          coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hdeg : (Cube.round u v).val.natDegree ≤ 2 := (Cube.round u v).property
  have hc0 : (Cube.round u v).val.coeff 0 = readG bs 0 := by
    rw [hb0]; unfold Cube.round Cube.sectionAt; simp [Polynomial.finsetSum_coeff]
  have hc2 : (Cube.round u v).val.coeff 2 = readG bs 1 := by
    rw [hb1]; unfold Cube.round Cube.sectionAt
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : ∀ (a b c d : G), ((C a + C b * X) * (C c + C d * X)).coeff 2 = b * d := by
      intro a b c d
      have e : (C a + C b * X) * (C c + C d * X) =
          C (a * c) + C (a * d + b * c) * X + C (b * d) * X ^ 2 := by
        simp only [map_mul, map_add]; ring
      rw [e]; simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
    exact hmul _ _ _ _
  have hsplit : (Cube.round u v).val = (quad bs).val + C ((Cube.round u v).val.coeff 1) * X := by
    ext k
    rw [coeff_add, coeff_C_mul_X, hraw, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    by_cases hlt : k < 3
    · interval_cases k <;> simp [hc0, hc2]
    · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
  have hc1 : (Cube.round u v).val.coeff 1 = IOP.dot u v - IOP.boundary (quad bs).val := by
    rw [← IOP.Sequential.uniqueLinear (quad bs) (IOP.dot u v) ((Cube.round u v).val.coeff 1), ← hsplit]
    exact Cube.start u v
  rw [hsplit, hc1]; rfl

/-! ### 2. `Wire.dualVector` agrees with `lastWeightOrd` and `Wire.relationWeight` with `folded` -/

theorem nk_inactive_eq (j : Fin 1024) :
    Payment.inactiveNK j.val = inactiveBoolNK j.val := by
  revert j
  set_option maxRecDepth 100000 in decide

theorem foldGVal_dualWeightNK_twice_eq_relationWeightNK (p : V2.ZK5.Concrete.Points) (j : ℕ) :
    ProverRefine4.foldGVal (ProverRefine4.foldGVal (dualWeight_NK p) p.alpha true) p.beta true j =
      relationWeightNK p j := by
  unfold ProverRefine4.foldGVal relationWeightNK
  simp only [↓reduceIte, div_eq_mul_inv]
  have h16 : (4 : G)⁻¹ * (4 : G)⁻¹ = (16 : G)⁻¹ := by
    rw [← mul_inv]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [show 4 * (4 * j) = 16 * j by omega,
    show 4 * (4 * j) + 1 = 16 * j + 1 by omega,
    show 4 * (4 * j) + 2 = 16 * j + 2 by omega,
    show 4 * (4 * j) + 3 = 16 * j + 3 by omega,
    show 4 * (4 * j + 1) = 16 * j + 4 by omega,
    show 4 * (4 * j + 1) + 1 = 16 * j + 5 by omega,
    show 4 * (4 * j + 1) + 2 = 16 * j + 6 by omega,
    show 4 * (4 * j + 1) + 3 = 16 * j + 7 by omega,
    show 4 * (4 * j + 2) = 16 * j + 8 by omega,
    show 4 * (4 * j + 2) + 1 = 16 * j + 9 by omega,
    show 4 * (4 * j + 2) + 2 = 16 * j + 10 by omega,
    show 4 * (4 * j + 2) + 3 = 16 * j + 11 by omega,
    show 4 * (4 * j + 3) = 16 * j + 12 by omega,
    show 4 * (4 * j + 3) + 1 = 16 * j + 13 by omega,
    show 4 * (4 * j + 3) + 2 = 16 * j + 14 by omega,
    show 4 * (4 * j + 3) + 3 = 16 * j + 15 by omega]
  rw [← h16]
  norm_num
  ring

theorem pointWeights_eq (pts : Concrete.Points) (j : Fin 7) (row : IOP.Row) :
    Payment.pointWeights D₀ pts.x (pts.t 0, pts.t 1, pts.t 2) j row =
      algebraMap F G (Concrete.weights pts j.val (Payment.number row).val) := by
  have hcb := V2.Refine.Rev.v2Geometry_circleBasisMatch
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold Payment.pointWeights
    simp only [show ¬ (4 : ℕ) < 4 from by omega, ↓reduceIte]
    rw [hcb]; rfl
  · unfold Payment.pointWeights
    simp only [show ¬ (5 : ℕ) < 4 from by omega, show (5 : ℕ) ≠ 4 from by omega, ↓reduceIte]
    rw [hcb]; rfl
  · unfold Payment.pointWeights
    simp only [show ¬ (6 : ℕ) < 4 from by omega, show (6 : ℕ) ≠ 4 from by omega,
      show (6 : ℕ) ≠ 5 from by omega, ↓reduceIte]
    rw [hcb]; rfl

theorem completeAir_weights_eq_dualWeight (s : Payment.Statement)
    (pts : Concrete.Points) (w : Coins D₀ mEx)
    (hx : w .masked = pts.x)
    (hood : IOP.points D₀ mEx w = (pts.t 0, pts.t 1, pts.t 2))
    (hkap : w .kappa = pts.kappa)
    (row : IOP.Row) :
    IOP.weights D₀ (Payment.NKCopy.completeAirNK s D₀) mEx w row =
      dualWeight_NK (pts5of3 pts) (Payment.number row).val := by
  unfold IOP.weights IOP.combined dualWeight_NK
  rw [hkap, ofFn_eq_sum_monomial, eval_finsetSum, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, eval_monomial, mul_one]
    change (if Payment.inactiveNK (Payment.number row).val then (1 : G) else 0) = _
    rw [nk_inactive_eq]
    simp only [W_NK, ↓reduceIte]
    split_ifs <;> simp
  · simp only [Fin.cons_succ, eval_monomial, Fin.val_succ]
    have hW : W_NK (pts5of3 pts) (j.val + 1) (Payment.number row).val =
        Concrete.weights pts j.val (Payment.number row).val := by
      rw [W_NK_eq_W3_of_ne_zero (pts5of3 pts) (by omega)]
      unfold V2.ZK3.Concrete.W
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl
    rw [hW, map_mul, map_pow]
    change Payment.pointWeights D₀ (w .masked) (IOP.points D₀ mEx w) j row * _ = _
    rw [hx, hood, pointWeights_eq]
    change _ * (algebraMap F G pts.kappa) ^ (j.val + 1) = _
    rw [mul_comm]
    rfl

/-- `IOP.folded` equals `relationWeightNK` on every `j : Tail`. -/
theorem completeAir_folded_eq_relationWeight (s : Payment.Statement)
    (pts : Concrete.Points) (w : Coins D₀ mEx)
    (hx : w .masked = pts.x)
    (hood : IOP.points D₀ mEx w = (pts.t 0, pts.t 1, pts.t 2))
    (hkap : w .kappa = pts.kappa)
    (hf0 : w .fold₀ = pts.alpha)
    (hf1 : w .fold₁ = pts.beta)
    (j : Tail) :
    IOP.folded D₀ (Payment.NKCopy.completeAirNK s D₀) mEx w j = relationWeightNK (pts5of3 pts) j.val := by
  rw [← foldGVal_dualWeightNK_twice_eq_relationWeightNK (pts5of3 pts) j.val]
  have e : ∀ b c : Fin 4, IOP.weights D₀ (Payment.NKCopy.completeAirNK s D₀) mEx w ((j, b), c) =
      dualWeight_NK (pts5of3 pts) (4 * (4 * j.val + b.val) + c.val) := fun b c => by
    have h := completeAir_weights_eq_dualWeight s pts w hx hood hkap ((j, b), c)
    have hnum : (Payment.number ((j, b), c)).val = 4 * (4 * j.val + b.val) + c.val := by
      change c.val + 4 * (b.val + 4 * j.val) = _; omega
    rw [hnum] at h; exact h
  unfold IOP.folded IOP.dual ProverRefine4.foldGVal
  rw [hf0, hf1]
  simp only [↓reduceIte, e, pts5of3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  ring_nf

/-- `queryOrd` equals `Wire.queryWeight` on every `j : Tail`. -/
theorem dpoly_eval_toG_iter (m : ℕ) (x : M) :
    (Dpoly G m).eval (toG x) = toG ((fun y : M => 2 * y ^ 2 - 1)^[m] x) := by
  induction m generalizing x with
  | zero => simp [Dpoly]
  | succ m ih =>
    rw [Dpoly_eval_succ, ih, Function.iterate_succ_apply']
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]

theorem completeAir_queryOrd_eq_queryWeight (s : Payment.Statement)
    (z : Trial.Pool) (rawP : Online.Prefix)
    (w : Coins D₀ mEx) (ord : Fin 21 ≃ ↥(w .queries : Sample).val)
    (hord : ∀ k : Fin 21, indexOrd D₀ mEx w ord k = Trial.Lines.sequence z k.rev)
    (hrho : w .residual = scalar e₀ rawP 222)
    (j : Tail) :
    queryOrd D₀ (Payment.NKCopy.completeAirNK s D₀) mEx w ord j = Wire.queryWeight z e₀ rawP j.val := by
  unfold queryOrd residualOrd Wire.queryWeight IOP.rho
  rw [hrho, ofFn_eq_sum_monomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial, hord k]
  have hqw : (Payment.NKCopy.completeAirNK s D₀).queryWeight (Trial.Lines.sequence z k.rev).1 j =
      eval (toG (zNode (Trial.Lines.sequence z k.rev).1)) (NpolyK G 6 j.val) := by
    have h := v2Geometry_queryWeight_eq s (Trial.Lines.sequence z k.rev).1 j
    simpa [Payment.completeAir, Payment.NKCopy.completeAirNK] using h
  dsimp only
  rw [hqw]
  have hline : eval (toG (zNode (Trial.Lines.sequence z k.rev).1)) (NpolyK G 6 j.val) =
      algebraMap M G (Concrete.line (Trial.Domain.node (Trial.Lines.sequence z k.rev)) (4 * j.val) 8) := by
    rw [Arith.line_node_4m_eq_replayNode, Arith.replayNode_eq_zNode]
    unfold NpolyK Concrete.line
    rw [eval_prod, map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs
    · exact dpoly_eval_toG_iter b _
    · simp
  rw [hline, mul_comm, map_pow]
  rfl

theorem hf_eq_gen (s : Payment.Statement) (pts5 : V2.ZK5.Concrete.Points)
    (fix : FixedNK) (ht29 : ∀ r, fix.t 29 r = 0)
    (u : BalancedNK pts5) (η : F) :
    (fun pt => Payment.NKCopy.terminalAtNK s fix.z fix.theta fix.y fix.mu η pt (varyNK pts5 fix u pt)) =
      Payment.NKCopy.summandNK s (fullTraceNK pts5 fix u) fix.z fix.theta fix.y fix.mu η :=
  funext (terminalAtNK_varyNK_eq s pts5 fix ht29 u η)

theorem hlast_end_gen (a : Online.Input) (e : Fin orderF ≃ F) (t : IOP.Witness M) (ht : normalNK t)
    (x : V M 8246) (raw : Prefix) (act : V F 430) (z : Trial.Pool)
    (hz : challenges raw = z) (d : Observer.Expansion) :
    endValueNK a e raw (pointsNK e z) (V2.ZK5.Concrete.full (pointsNK e z) (V2.NKWallet.Mask.RealArithNK.freeMapNK x + t))
      ((jointMatrixNK (pointsNK e z)).mulVecLin (jointVecNK e d act)) =
    Payment.NKCopy.terminalAtNK a.statement (realFixedNK e t x raw act).z (realFixedNK e t x raw act).theta
      (realFixedNK e t x raw act).y (realFixedNK e t x raw act).mu
      (Honest.value e 21 z.2) (pointsNK e z).x
      (varyNK (pointsNK e z) (realFixedNK e t x raw act)
        (correctedNK (pointsNK e z) (takeNK (Wire.Joint.Ydraw e d))) (pointsNK e z).x) := by
  have h := endValueNKEq e a t ht (fun _ _ => act) d raw x z hz
  dsimp only at h
  rw [← jointVecNK_eq e (pointsNK e z) d act]
  exact h

theorem hlast_end_gen' (a : Online.Input) (e : Fin orderF ≃ F) (t : IOP.Witness M) (ht : normalNK t)
    (x : V M 8246) (raw : Prefix) (act : V F 430) (z : Trial.Pool)
    (hz : challenges raw = z) (d : Observer.Expansion)
    (pts5 : V2.ZK5.Concrete.Points) (hpts : pts5 = pointsNK e z)
    (w : IOP.Witness M) (hw : w = V2.NKWallet.Mask.RealArithNK.freeMapNK x + t)
    (b : V2.ZK5.Base M) (hb : b = V2.ZK5.Concrete.full pts5 w)
    (v : V F 3072) (hv : v = jointVecNK e d act)
    (y1 : V F 600) (hy1 : y1 = (jointMatrixNK pts5).mulVecLin v)
    (fix : FixedNK) (hfix : fix = realFixedNK e t x raw act)
    (u : BalancedNK pts5)
    (hu : u = correctedNK pts5 (takeNK (Wire.Joint.Ydraw e d)))
    (η : F) (hη : η = Honest.value e 21 z.2) :
    endValueNK a e raw pts5 b y1 =
    Payment.NKCopy.terminalAtNK a.statement fix.z fix.theta fix.y fix.mu η pts5.x (varyNK pts5 fix u pts5.x) := by
  subst hpts hw hb hv hy1 hfix hu hη
  exact hlast_end_gen a e t ht x raw act z hz d

theorem terminal_eq_endValue (a : Online.Input) (s : Payment.Statement) (hs : s = a.statement) (e : Fin orderF ≃ F) (raw : Prefix)
    (p5 : V2.ZK5.Concrete.Points) (b : V2.ZK5.Base M) (y : V F 600) (w : Coins D₀ mEx)
    (hcopy : w .copy = ((scalar e raw 2, scalar e raw 5), (scalar e raw 8, scalar e raw 11)))
    (htheta : w .theta = scalar e raw 14)
    (heq : ∀ m : Fin 10, (w .equality : Fin 10 → F) m = scalar e raw (17 + 3 * m.val))
    (hmu : w .mu = scalar e raw 47) (heta : w .eta = scalar e raw 50)
    (hmask : ∀ m : Fin 10, (w .masked : Fin 10 → F) m = p5.x m)
    (ans : Answers F) (hans : ∀ (q : Fin 4) (col : Col), ans (Fin.castLE (by decide) q) col = answerAt b y q.val col) :
    IOP.terminal D₀ (Payment.NKCopy.completeAirNK s D₀) mEx w ans = endValueNK a e raw p5 b y := by
  subst hs
  unfold IOP.terminal endValueNK
  show Payment.NKCopy.terminalAtNK a.statement (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) (w .masked)
      (fun i => ans (Fin.castLE (by decide) i)) = _
  rw [hcopy, htheta, hmu, heta]
  have h2 : (w .equality : Fin 10 → F) = fun i => scalar e raw (2 + 3 * (5 + i.val)) := by
    funext m; rw [heq m]; congr 1; omega
  have h3 : (w .masked : Fin 10 → F) = p5.x := funext hmask
  have h4 : (fun i : Fin 4 => ans (Fin.castLE (by decide) i)) = fun i col => answerAt b y i.val col := by
    funext q col; exact hans q col
  rw [h2, h3, h4]

theorem limbs_symm_zero : Payload.limbs.symm (fun _ _ => (0 : M)) = (0 : G) := by
  rw [basis2, basis5]; simp [V2.Refine.eval5]

theorem readG_replicate_zero (n : ℕ) : readG (List.replicate n (0 : UInt8)) 0 = 0 := by
  have hw : ∀ i, (((List.replicate n (0 : UInt8))[i]?).getD (0 : UInt8)).toNat = 0 := fun i => by
    rw [List.getElem?_replicate]; split_ifs <;> simp
  unfold readG
  have : (fun (j : Fin 2) (k : Fin 5) => ((Payload.word (List.replicate n (0 : UInt8)) (40 * 0 + 20 * j.val + 4 * k.val) : ℕ) : M)) =
      fun _ _ => (0 : M) := by
    funext j k
    unfold Payload.word
    simp only [hw]; simp
  rw [this, limbs_symm_zero]

theorem batch_col_gen (w : IOP.Witness M) (v : V F 3072) (mix : Fin 27 → G) (hmix0 : mix 0 = 1)
    (gg : Fin 3 → G) (g : Coeff G)
    (hg_lt : ∀ j : Fin 29, (hj : j.val < 26) → g j = mix ⟨j.val + 1, by omega⟩)
    (hg_ge : ∀ b : Fin 3, g ⟨26 + b.val, by omega⟩ = gg b) (j : Fin 1024)
    (cv : Col → F) (hcv : ∀ c : Col, cv c =
      if hc : c.val < 27 then algebraMap M F (coeffs w ⟨c.val, hc⟩ j) else v (atCol ⟨c.val - 27, by omega⟩ j)) :
    algebraMap F G (cv 0) + ∑ c : Fin 29, g c • algebraMap F G (cv c.succ) =
      (∑ c : Fin 27, mix c * algebraMap M G (coeffs w c j)) +
        ∑ b : Fin 3, gg b * algebraMap F G (v (atCol b j)) := by
  have h29 : (∑ c : Fin 29, g c • algebraMap F G (cv c.succ)) =
      (∑ c : Fin 26, mix ⟨c.val + 1, by omega⟩ * algebraMap M G (coeffs w ⟨c.val + 1, by omega⟩ j)) +
        ∑ b : Fin 3, gg b * algebraMap F G (v (atCol b j)) := by
    rw [Fin.sum_univ_add (a := 26) (b := 3)]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hc : (Fin.castAdd 3 c).val < 26 := by simp
      rw [hg_lt _ hc, hcv, dif_pos (by simp; omega), smul_eq_mul, ← IsScalarTower.algebraMap_apply M F G]
      simp
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hb : g (Fin.natAdd 26 b) = gg b := hg_ge b
      rw [hb, hcv, dif_neg (by simp), smul_eq_mul]
      simp
  have h27 : (∑ c : Fin 27, mix c * algebraMap M G (coeffs w c j)) =
      algebraMap F G (cv 0) +
      ∑ c : Fin 26, mix ⟨c.val + 1, by omega⟩ * algebraMap M G (coeffs w ⟨c.val + 1, by omega⟩ j) := by
    rw [Fin.sum_univ_succ (n := 26)]
    rw [hcv, dif_pos (by simp), ← IsScalarTower.algebraMap_apply M F G]
    simp [hmix0]
    rfl
  rw [h29, h27]; ring

theorem batch_answers_gen (pts : Concrete.Points) (w : IOP.Witness M) (v : V F 3072) (p : ℕ) (hp : p < 7)
    (mix : Fin 27 → G) (hmix0 : mix 0 = 1) (g : Coeff G)
    (hg_lt : ∀ j : Fin 29, (hj : j.val < 26) → g j = mix ⟨j.val + 1, by omega⟩)
    (hg_ge : ∀ b : Fin 3, g ⟨26 + b.val, by omega⟩ = pts.g b) :
    IOP.batch g (fun col => algebraMap F G (answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) p col)) =
      ∑ j : Fin 1024, (batchBase mix w j + batchRest pts v j) * algebraMap F G (Concrete.weights pts p j.val) := by
  have hans := V2.Coupling.Fifteen.Arith.answerAt_eq_weights_sum pts w v p hp
  unfold IOP.batch
  simp only [hans, map_sum, map_mul]
  have hqb : ∀ j : Fin 1024, batchBase mix w j + batchRest pts v j =
      (∑ c : Fin 27, mix c * algebraMap M G (coeffs w c j)) +
        ∑ b : Fin 3, pts.g b * algebraMap F G (v (atCol b j)) := fun j => by
    rw [batchBase_apply_eq, batchRest_apply_eq, Fin.sum_univ_three]
  have hcol : ∀ j : Fin 1024,
      algebraMap F G (if hc : (0 : Col).val < 27 then algebraMap M F (coeffs w ⟨(0 : Col).val, hc⟩ j)
        else v (atCol ⟨(0 : Col).val - 27, by omega⟩ j)) +
      ∑ c : Fin 29, g c • algebraMap F G (if hc : (c.succ : Col).val < 27 then algebraMap M F (coeffs w ⟨(c.succ : Col).val, hc⟩ j)
        else v (atCol ⟨(c.succ : Col).val - 27, by omega⟩ j)) =
      batchBase mix w j + batchRest pts v j := fun j => by
    rw [hqb j]
    exact batch_col_gen w v mix hmix0 pts.g g hg_lt hg_ge j
      (fun c : Col => if hc : c.val < 27 then algebraMap M F (coeffs w ⟨c.val, hc⟩ j)
        else v (atCol ⟨c.val - 27, by omega⟩ j)) (fun c => rfl)
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 29))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hcol j, add_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    ring

theorem answerAt_nk_eq_answerAt3 (pts : Concrete.Points) (w : IOP.Witness M) (v : V F 3072)
    (p : ℕ) (hp : p < 7) (col : Col) :
    answerAt (V2.ZK5.Concrete.full (pts5of3 pts) w) ((jointMatrixNK (pts5of3 pts)).mulVecLin v) p col =
      answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) p col := by
  unfold answerAt
  by_cases hc : col.val < 27
  · rw [dite_eq_left hc, dite_eq_left hc]
    have hfull := full5_eq_full3 (pts5of3 pts) w
    have hp : pts3of5 (pts5of3 pts) = pts := by cases pts; rfl
    rw [hp] at hfull
    rw [hfull]
  · rw [dif_neg hc, dif_neg hc]
    have hcol : col.val < 30 := col.isLt
    have hrow_lt : 92 * (col.val - 27) + p + 1 < 276 := by omega
    have hrow_mod : (92 * (col.val - 27) + p + 1) % 92 = p + 1 := by omega
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (· * v k) ?_
    have hidx : (Fin.ofNat 600 (92 * (col.val - 27) + p + 1)).val = 92 * (col.val - 27) + p + 1 := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold jointMatrixNK jointMatrix
    simp only [hidx, hrow_lt, ↓reduceIte]
    split_ifs with hdiv
    · rw [hrow_mod]
      exact W_NK_eq_W3_of_ne_zero (pts5of3 pts) (by omega) _
    · rfl

theorem batch_answers_gen_nk (pts : Concrete.Points) (w : IOP.Witness M) (v : V F 3072) (p : ℕ) (hp : p < 7)
    (mix : Fin 27 → G) (hmix0 : mix 0 = 1) (g : Coeff G)
    (hg_lt : ∀ j : Fin 29, (hj : j.val < 26) → g j = mix ⟨j.val + 1, by omega⟩)
    (hg_ge : ∀ b : Fin 3, g ⟨26 + b.val, by omega⟩ = pts.g b) :
    IOP.batch g (fun col => algebraMap F G (answerAt (V2.ZK5.Concrete.full (pts5of3 pts) w) ((jointMatrixNK (pts5of3 pts)).mulVecLin v) p col)) =
      ∑ j : Fin 1024, (batchBase mix w j + batchRest pts v j) * algebraMap F G (Concrete.weights pts p j.val) := by
  have hfn : (fun col => algebraMap F G (answerAt (V2.ZK5.Concrete.full (pts5of3 pts) w) ((jointMatrixNK (pts5of3 pts)).mulVecLin v) p col)) =
      (fun col => algebraMap F G (answerAt (Concrete.full pts w) ((jointMatrix pts).mulVecLin v) p col)) := by
    funext col; rw [answerAt_nk_eq_answerAt3 pts w v p hp col]
  rw [hfn]
  exact batch_answers_gen pts w v p hp mix hmix0 g hg_lt hg_ge

theorem dualWeight_split (pts : Concrete.Points) (j : ℕ) :
    dualWeight_NK (pts5of3 pts) j = algebraMap F G (W_NK (pts5of3 pts) 0 j) +
      ∑ p : Fin 7, algebraMap F G (Concrete.weights pts p.val j) * algebraMap F G pts.kappa ^ (p.val + 1) := by
  unfold dualWeight_NK
  rw [Finset.sum_range_succ', map_add, add_comm]
  congr 1
  · rw [pow_zero, one_mul]
  · rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun k => algebraMap F G ((pts5of3 pts).kappa ^ (k + 1) * W_NK (pts5of3 pts) (k + 1) j)) 7]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hW : W_NK (pts5of3 pts) (p.val + 1) j = Concrete.weights pts p.val j := by
      rw [W_NK_eq_W3_of_ne_zero (pts5of3 pts) (by omega)]
      unfold Concrete.W
      rw [if_neg (by omega), if_pos (by omega)]
      rfl
    rw [hW, map_mul, map_pow, mul_comm]; rfl

theorem dual_sum_gen (pts : Concrete.Points) (qB : Fin 1024 → G)
    (hin : ∑ j : Fin 1024, qB j * algebraMap F G (W_NK (pts5of3 pts) 0 j.val) = 0) :
    ∑ j : Fin 1024, qB j * dualWeight_NK (pts5of3 pts) j.val =
      ∑ p : Fin 7, (∑ j : Fin 1024, qB j * algebraMap F G (Concrete.weights pts p.val j.val)) *
        algebraMap F G pts.kappa ^ (p.val + 1) := by
  simp_rw [dualWeight_split, mul_add, Finset.sum_add_distrib, hin, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem octet_word (a : M) (j : ℕ) (hj : j % 4 = 0) :
    (octet a j).toNat + 256 * (octet a (j + 1)).toNat + 65536 * (octet a (j + 2)).toNat +
      16777216 * (octet a (j + 3)).toNat = a.val := by
  have h1 : (j + 1) % 4 = 1 := by omega
  have h2 : (j + 2) % 4 = 2 := by omega
  have h3 : (j + 3) % 4 = 3 := by omega
  have hval := ZMod.val_lt a
  have hp : V2.Sound.p = 2147483647 := rfl
  unfold octet
  simp only [hj, h1, h2, h3, Nat.toUInt8, UInt8.toNat_ofNat', pow_zero, pow_one]
  norm_num
  omega

theorem getElem?_leaf (tg : UInt8) {n : ℕ} (lb : Fin n → UInt8) (sal : List UInt8) (k : ℕ) (hk : k < n) :
    ([0x10, tg] ++ List.ofFn lb ++ sal)[2 + k]? = some (lb ⟨k, hk⟩) := by
  rw [List.append_assoc]
  rw [show (2 + k) = ([0x10, tg] : List UInt8).length + k from rfl, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hk), List.getElem?_ofFn]
  simp [hk]

theorem word_leaf (tg : UInt8) {n : ℕ} (lb : Fin n → UInt8) (sal : List UInt8) (j : ℕ) (hj : j + 3 < n) :
    Exchange.Payload.word ([0x10, tg] ++ List.ofFn lb ++ sal) (2 + j) =
      (lb ⟨j, by omega⟩).toNat + 256 * (lb ⟨j + 1, by omega⟩).toNat +
        65536 * (lb ⟨j + 2, by omega⟩).toNat + 16777216 * (lb ⟨j + 3, by omega⟩).toNat := by
  unfold Exchange.Payload.word
  rw [getElem?_leaf tg lb sal j (by omega), show 2 + j + 1 = 2 + (j + 1) by omega,
    getElem?_leaf tg lb sal (j + 1) (by omega), show 2 + j + 2 = 2 + (j + 2) by omega,
    getElem?_leaf tg lb sal (j + 2) (by omega), show 2 + j + 3 = 2 + (j + 3) by omega,
    getElem?_leaf tg lb sal (j + 3) (by omega)]
  rfl

theorem word_leaf_cast (tg : UInt8) {n : ℕ} (lb : Fin n → UInt8) (sal : List UInt8) (j : ℕ)
    (hj : j + 3 < n) (hj4 : j % 4 = 0) (a : M)
    (hlb : ∀ (m : ℕ) (hm : m < n), j ≤ m → m < j + 4 → lb ⟨m, hm⟩ = octet a m) :
    (Exchange.Payload.word ([0x10, tg] ++ List.ofFn lb ++ sal) (2 + j) : M) = a := by
  rw [word_leaf tg lb sal j hj, hlb j (by omega) le_rfl (by omega), hlb (j + 1) (by omega) (by omega) (by omega),
    hlb (j + 2) (by omega) (by omega) (by omega), hlb (j + 3) (by omega) (by omega) (by omega),
    octet_word a j hj4]
  exact ZMod.natCast_zmod_val a

theorem decodeFAt_leaf (tg : UInt8) {n : ℕ} (lb : Fin n → UInt8) (sal : List UInt8) (j : ℕ)
    (hj : j + 20 ≤ n) (hj4 : j % 4 = 0) (g : Fin 5 → M)
    (hlb : ∀ (m : ℕ) (hm : m < n) (k : Fin 5), j + 4 * k.val ≤ m → m < j + 4 * k.val + 4 →
      lb ⟨m, hm⟩ = octet (g k) m) :
    Geom.decodeFAt ([0x10, tg] ++ List.ofFn lb ++ sal) (2 + j) = Exchange.Payload.quinticBasis.symm g := by
  unfold Geom.decodeFAt
  congr 1
  funext k
  rw [show 2 + j + 4 * k.val = 2 + (j + 4 * k.val) by omega]
  exact word_leaf_cast tg lb sal (j + 4 * k.val) (by have := k.isLt; omega) (by omega) (g k)
    (fun m hm h1 h2 => hlb m hm k h1 h2)

theorem decodeGAt_leaf (tg : UInt8) {n : ℕ} (lb : Fin n → UInt8) (sal : List UInt8) (j : ℕ)
    (hj : j + 40 ≤ n) (hj4 : j % 4 = 0) (g : Fin 2 → Fin 5 → M)
    (hlb : ∀ (m : ℕ) (hm : m < n) (a : Fin 2) (k : Fin 5), j + 20 * a.val + 4 * k.val ≤ m →
      m < j + 20 * a.val + 4 * k.val + 4 → lb ⟨m, hm⟩ = octet (g a k) m) :
    Geom.decodeGAt ([0x10, tg] ++ List.ofFn lb ++ sal) (2 + j) = Exchange.Payload.limbs.symm g := by
  unfold Geom.decodeGAt
  congr 1
  funext a k
  rw [show 2 + j + 20 * a.val + 4 * k.val = 2 + (j + 20 * a.val + 4 * k.val) by omega]
  exact word_leaf_cast tg lb sal (j + 20 * a.val + 4 * k.val) (by have := k.isLt; have := a.isLt; omega) (by omega)
    (g a k) (fun m hm h1 h2 => hlb m hm a k h1 h2)

theorem ofNat_vertex_leaf (x : Forest.Leaf) :
    Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + x.val - 1) =
      Forest.Derivation.Extended.vertex (.inl x) := by
  apply Fin.ext
  have hx := x.isLt
  have hN : 0 < V2.Sound.N := by unfold V2.Sound.N; decide
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [Forest.Derivation.Extended.vertex, finSumFinEquiv]
  show V2.Sound.N + x.val - 1 = V2.Sound.N - 1 + x.val
  omega

theorem treeKey_leaf (c : Online.Request) (w : Online.Coins) (l : Online.Log) (t : Forest.Tree) (u : Forest.Leaf) :
    Online.treeKey c w l t (Forest.Derivation.Extended.vertex (.inl u)) =
      [0x10, Forest.tag t] ++ List.ofFn (Online.leafBytes c.arithmetic (w.expansion t.1) (replies l t.1) t u) ++
        octets (w.salt t u) := by
  unfold Online.treeKey
  rw [Equiv.symm_apply_apply]

section
variable (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
  (d : Observer.Expansion) (raw : Prefix) (i : Fin 8) (u : Forest.Leaf)

theorem leafBytes0_coeff (c : Fin 27) (m : ℕ) (hm : m < Forest.width (i, 0)) (l : ℕ)
    (hl : m / 128 = l) (hc : m / 4 % 32 = c.val) :
    Online.leafBytes (RealArithInstanceNK.realArithNK e a t actOf) d raw (i, 0) u ⟨m, hm⟩ =
      octet (Online.valueAt u (coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (Wire.Joint.X d) + t) c) l) m := by
  unfold Online.leafBytes
  simp only [↓reduceIte, Fin.val_ofNat, hc, hl, RealArithInstanceNK.realArithNK, c.isLt, ↓reduceDIte]

theorem leafBytes0_mask (k : Fin 5) (m : ℕ) (hm : m < Forest.width (i, 0)) (l : ℕ)
    (hl : m / 128 = l) (hc : m / 4 % 32 = 27 + k.val) :
    Online.leafBytes (RealArithInstanceNK.realArithNK e a t actOf) d raw (i, 0) u ⟨m, hm⟩ =
      octet (Online.valueAt u (fun j => Concrete.Fibre.Base.proj k
        (jointVecNK e d (actOf (Wire.Joint.X d) (Wire.Joint.copyCh e raw)) (atCol 2 j))) l) m := by
  unfold Online.leafBytes
  simp only [↓reduceIte, Fin.val_ofNat, hc, hl, RealArithInstanceNK.realArithNK]
  simp only [show ¬(27 + k.val < 27) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [← faceBlock2IndepNK e d (actOf (Wire.Joint.X d) (Wire.Joint.copyCh e raw)) k]
  refine congrArg (fun f => octet (Online.valueAt u f l) m) ?_
  funext j
  simp [Online.Wire.coeffs, Online.Wire.face]

theorem leafBytes1_val (c : Fin 10) (m : ℕ) (hm : m < Forest.width (i, 1)) (l : ℕ)
    (hl : m / 40 = l) (hc : m / 4 % 10 = c.val) :
    Online.leafBytes (RealArithInstanceNK.realArithNK e a t actOf) d raw (i, 1) u ⟨m, hm⟩ =
      octet (Online.valueAt u (Online.Wire.coeffs (Online.Wire.face
        (jointVecNK e d (actOf (Wire.Joint.X d) (Wire.Joint.copyCh e raw))) ⟨c.val / 5, by omega⟩
        ⟨c.val % 5, by omega⟩) 0) l) m := by
  unfold Online.leafBytes
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Fin.val_ofNat, hc, hl, RealArithInstanceNK.realArithNK]

theorem leafBytes2_val (c : Fin 10) (m : ℕ) (hm : m < Forest.width (i, 2)) (l : ℕ)
    (hl : m / 40 = l) (hc : m / 4 % 10 = c.val) :
    Online.leafBytes (RealArithInstanceNK.realArithNK e a t actOf) d raw (i, 2) u ⟨m, hm⟩ =
      octet (Online.foldedAt u ((RealArithInstanceNK.realArithNK e a t actOf).folded d raw c) l) m := by
  unfold Online.leafBytes
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hl]
  congr 3
  ext
  simp [hc]

theorem leafBytes1_val' (h : Fin 2) (k : Fin 5) (m : ℕ) (hm : m < Forest.width (i, 1)) (l : ℕ)
    (hl : m / 40 = l) (hc : m / 4 % 10 = 5 * h.val + k.val) :
    Online.leafBytes (RealArithInstanceNK.realArithNK e a t actOf) d raw (i, 1) u ⟨m, hm⟩ =
      octet (Online.valueAt u (fun j => Concrete.Fibre.Base.proj k
        (jointVecNK e d (actOf (Wire.Joint.X d) (Wire.Joint.copyCh e raw)) (atCol ⟨h.val, by omega⟩ j))) l) m := by
  have hlt : 5 * h.val + k.val < 10 := by have := h.isLt; have := k.isLt; omega
  rw [leafBytes1_val e a t actOf d raw i u ⟨5 * h.val + k.val, hlt⟩ m hm l hl hc]
  refine congrArg (fun f => octet (Online.valueAt u f l) m) ?_
  funext j
  have e1 : (5 * h.val + k.val) / 5 = h.val := by omega
  have e2 : (5 * h.val + k.val) % 5 = k.val := by omega
  have f1 : (⟨(5 * h.val + k.val) / 5, by omega⟩ : Fin 3) = ⟨h.val, by omega⟩ := Fin.ext e1
  have f2 : (⟨(5 * h.val + k.val) % 5, by omega⟩ : Fin 5) = k := Fin.ext e2
  simp only [Online.Wire.coeffs, Online.Wire.face, f1, f2, Equiv.apply_symm_apply]
end

theorem basis_value_pub {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Exchange.Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

theorem quinticBasis_symm_eq_eval5 (g : Fin 5 → M) :
    Exchange.Payload.quinticBasis.symm g = V2.Refine.eval5 (g 0) (g 1) (g 2) (g 3) (g 4) := by
  rw [Exchange.Payload.quinticBasis, basis_value_pub]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
    pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold V2.Refine.eval5
  simp only [← add_assoc]
  rfl

theorem limbs_foldedEval_eq (q : Fin 256 → G) (u : Line₁) (x : Forest.Leaf) (hx : x.val = u.1.val)
    (hq : x.val < V2.Sound.N / 4) (b : Fin 2) (m : Fin 5) :
    Exchange.Payload.limbs (Arith.foldedEvalAt q u) b m =
      Online.foldedAt x (fun j => Wire.limb (5 * b.val + m.val) (q j)) u.2.val := by
  have hwl : Exchange.Payload.limbs (Arith.foldedEvalAt q u) b m =
      Wire.limb (5 * b.val + m.val) (Arith.foldedEvalAt q u) := by
    rw [limbs_eq]
    unfold Wire.limb
    simp only [show (5 * b.val + m.val) % 5 = m.val by omega, show (5 * b.val + m.val) / 5 % 2 = b.val by omega]
    rfl
  rw [hwl]
  unfold Arith.foldedEvalAt Online.foldedAt
  rw [ite_eq_left hq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsc : q j * algebraMap M G (Concrete.line (Trial.Domain.node u) j.val 8) =
      (Concrete.line (Trial.Domain.node u) j.val 8) • q j := by
    rw [Algebra.smul_def, mul_comm]
  rw [hsc, LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hn : (Exchange.line u).val = 4 * x.val + u.2.val := by
    rw [hx]
    simp only [Exchange.line, finProdFinEquiv, Equiv.coe_fn_mk]
    omega
  unfold Trial.Domain.node
  rw [hn]

theorem folded_eq_gen (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (raw : Prefix) (pts : Concrete.Points)
    (hpts : pts = Wire.points e (challenges raw)) (v : V F 3072)
    (hv : v = jointVecNK e d (actOf (Wire.Joint.X d) (Wire.Joint.copyCh e raw)))
    (w : IOP.Witness M) (hw : w = V2.NKWallet.Mask.RealArithNK.freeMapNK (Wire.Joint.X d) + t) (c : Fin 10) :
    (RealArithInstanceNK.realArithNK e a t actOf).folded d raw c =
      fun j => Wire.limb c.val (reduced pts (batchRest pts v + batchBase (Wire.mixers e raw) w) j) := by
  subst hpts hv hw
  unfold RealArithInstanceNK.realArithNK
  rfl

theorem foldGVal_reduced_gen (pts : Concrete.Points) (q : V G 1024) (k : ℕ) (hk : k < 256) :
    ProverRefine4.foldGVal (fun j => if h : j < 1024 then q ⟨j, h⟩ else 0) pts.alpha false k =
      reduced pts q ⟨k, hk⟩ := by
  unfold ProverRefine4.foldGVal reduced
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_four,
    dite_eq_left (show 4 * k < 1024 by omega), dite_eq_left (show 4 * k + 1 < 1024 by omega),
    dite_eq_left (show 4 * k + 2 < 1024 by omega), dite_eq_left (show 4 * k + 3 < 1024 by omega)]
  have hf : ∀ r : Fin 4, finProdFinEquiv ((⟨k, hk⟩ : Fin 256), r) = ⟨4 * k + r.val, by omega⟩ := fun r =>
    Fin.ext (by simp [finProdFinEquiv]; omega)
  simp only [hf, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, add_zero, pow_zero, pow_one]
  ring

theorem startLast_eq_lastClaimOrd (a : Packet D₀) (M0 : Messages M F G) (layout : RO.Layout M F G Exchange.Bytes)
    (leaves : Leaves Exchange.Bytes) (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) (claims : Bytes)
    (hb : a.body .finalBatch 0 = claims) (h0 : readG claims 0 = secondOut D₀ mEx M0 a.w)
    (h1 : readG claims 1 = queryClaimOrd D₀ mEx (fillScaled layout M0 leaves) a.w ord) :
    startLast D₀ a = lastClaimOrd D₀ mEx (fillScaled layout M0 leaves) a.w ord := by
  unfold startLast lastClaimOrd
  rw [hb, h0, h1]
  rfl

theorem startLast_eq_lastClaimOrd' (a : Packet D₀) (T : Messages M F G)
    (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) (claims : Bytes)
    (hb : a.body .finalBatch 0 = claims) (h0 : readG claims 0 = secondOut D₀ mEx T a.w)
    (h1 : readG claims 1 = queryClaimOrd D₀ mEx T a.w ord) :
    startLast D₀ a = lastClaimOrd D₀ mEx T a.w ord := by
  unfold startLast lastClaimOrd
  rw [hb, h0, h1]

theorem startLast_eq_lastClaimOrd'' (b : Body) (lv : Leaves Exchange.Bytes) (w : Coins D₀ Record.excluded)
    (T : Messages M F G) (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (claims : Bytes)
    (hb : b .finalBatch 0 = claims) (h0 : readG claims 0 = secondOut D₀ mEx T w)
    (h1 : readG claims 1 = queryClaimOrd D₀ mEx T w ord) :
    startLast D₀ (⟨b, lv, w⟩ : Packet D₀) = lastClaimOrd D₀ mEx T w ord :=
  startLast_eq_lastClaimOrd' ⟨b, lv, w⟩ T ord claims hb h0 h1

theorem fillScaled_second (layout : RO.Layout M F G Exchange.Bytes) (M0 : Messages M F G)
    (leaves : Leaves Exchange.Bytes) : (fillScaled layout M0 leaves).second = M0.second := rfl

theorem startLast_eq_lastClaimOrd''' (b : Body) (lv : Leaves Exchange.Bytes) (w : Coins D₀ Record.excluded)
    (M0 T : Messages M F G) (hsec : T.second = M0.second)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (claims : Bytes)
    (hb : b .finalBatch 0 = claims) (h0 : readG claims 0 = secondOut D₀ mEx M0 w)
    (h1 : readG claims 1 = queryClaimOrd D₀ mEx T w ord) :
    startLast D₀ (⟨b, lv, w⟩ : Packet D₀) = lastClaimOrd D₀ mEx T w ord := by
  have h0' : readG claims 0 = secondOut D₀ mEx T w := by
    unfold secondOut at h0 ⊢; rw [hsec]; exact h0
  exact startLast_eq_lastClaimOrd'' b lv w T ord claims hb h0' h1

theorem folds_fillScaled (layout : RO.Layout M F G Exchange.Bytes) (a : Packet D₀) (C₀ : Codes D₀)
    (lv : Leaves Exchange.Bytes) :
    foldIn (fillScaled layout (messages D₀ layout a) lv).first.val =
        IOP.claim D₀ mEx (fillScaled layout (messages D₀ layout a) lv) a.w ∧
      foldIn (fillScaled layout (messages D₀ layout a) lv).second.val =
        firstOut D₀ mEx (fillScaled layout (messages D₀ layout a) lv) a.w := by
  have h := Sequential.folds D₀ layout a C₀
  exact h

end V2.Complete9.HonestNK
