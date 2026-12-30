import ArithReplayAlg
import nkwallet.join.ArithCertTraceNK
import nkwallet.join.ArithReplayQueriesNK
import nkwallet.join.ArithReplaySemNK
import nkwallet.join.ArithOpeningNK
import nkwallet.arith.CertProverNK

/-!
# V2-PIN-8 Stage-4 Certificate and Geometry-Hints Exact Refinement (`ArithReplayNK`)

Ports `docs/v2-128/arith/ArithReplay.lean` to V2-PIN-8 (`AspisV2ProverPin8`, `pin8Oracle H`,
`logOfNK`, `realArithNK`, `dualWeight_NK`, `relationWeightNK`, `claimsNK`, `dualVectorNK`,
`verdict12`, `live12`, `neededNK`):
- `materials15_exact_nk`: for any canonical payment input (`Withdrawal` or `PrivateTransfer`),
  any oracle `H`, and any live attempt `i : Fin 8` with valid circle triple, 21 distinct queries,
  and passing `verdict12`, `AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5`
  succeeds on the 64,472-byte wire prefix and returns the exact 65,372-byte wire encoding
  `Wire.encode (release L i q_samp) i`.
- Reuses `ReplayProverNK.from_proof_nk_refines`, `CertProverNK.build_certificate_and_hints_f5_nk_refines`,
  `ArithCertTraceNK.certSumcheckTrace_eq_modelNK`, and all shared geometry/algebra lemmas from
  `ArithReplayAlg`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithReplayNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder V2.MultiRho3
open V2.Coupling.Fifteen.Arith.Replay
open Forest.Derivation.Extended.Schedule
open V2Model.NK.Rank
open V2.NKWallet.Arith
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Mask.RankUpper
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithLogNK
open V2.NKWallet.Join.ArithCertTraceNK
open V2.NKWallet.Join.ArithCommitLogNK V2.NKWallet.Join.ArithCommitOodNK
open V2.NKWallet.Join.ArithOpeningLogNK V2.NKWallet.Join.ArithOpeningRowsNK
open V2.NKWallet.Join.ArithOpeningNK
open V2.NKWallet.Join.ArithReplayQueriesNK V2.NKWallet.Join.ArithReplaySemNK
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_types
open f5w24_prover f5w24_format f5w24_verify f5w24_one_tx
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

/-! ### 0. Transparent projection lemmas before marking `realArithNK` irreducible -/

private theorem pointsNK_eq_toPoints5' (z : Trial.Pool) :
    pointsNK e₀ z = toPoints5 (Wire.points e₀ z) := by
  unfold pointsNK pts5of3 toPoints5; rfl

private theorem pts3of5_pointsNK' (z : Trial.Pool) :
    pts3of5 (pointsNK e₀ z) = Wire.points e₀ z := by
  unfold pointsNK pts3of5 pts5of3; rfl

private theorem realArithNK_body_r49 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (k : ℕ) :
    let z := challenges rawP
    let pts3 := Wire.points e₀ z
    let pts5 := pointsNK e₀ z
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest pts3 v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (realArithNK e₀ a t actOf).body d rawP 49 k =
      Wire.limb k (claimsNK pts5 z e₀ rawP vRest (k / 10)) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_right (by decide : ¬ 49 ≤ 30)]
  unfold wideNK
  rw [ite_eq_right (by decide : 49 ≠ 32), ite_eq_right (by decide : 49 ≠ 33),
      ite_eq_right (by decide : 49 ≠ 34), ite_eq_left rfl]

private theorem realArithNK_body_r50 (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix)
    (r : ℕ) (hr50 : 50 ≤ r) (k : ℕ) :
    let z := challenges rawP
    let pts3 := Wire.points e₀ z
    let pts5 := pointsNK e₀ z
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest pts3 v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    (realArithNK e₀ a t actOf).body d rawP r k =
      Wire.limb k (certificateAtNK pts5 z e₀ rawP vRest (r - 50) (k / 10)) := by
  unfold realArithNK pointsNK; dsimp only
  rw [ite_eq_right (by omega : ¬ r ≤ 30)]
  unfold wideNK
  rw [ite_eq_right (by omega : r ≠ 32), ite_eq_right (by omega : r ≠ 33),
      ite_eq_right (by omega : r ≠ 34), ite_eq_right (by omega : r ≠ 49)]

private theorem realArithNK_first_eq (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (c : Fin 32) (j : Fin 1024) :
    (realArithNK e₀ a t actOf).first d c j =
      if h : c.val < 27 then coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) ⟨c.val, h⟩ j
      else coeffs (face (jointVecNK e₀ d 0) 2 ⟨c.val - 27, by omega⟩) 0 j := by
  unfold realArithNK; dsimp only; split_ifs <;> rfl

private theorem realArithNK_second_eq (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (d : Observer.Expansion) (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (c : Fin 10) (j : Fin 1024) :
    (realArithNK e₀ a t actOf).second d rawP c j =
      coeffs (face (jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))) ⟨c.val / 5, by omega⟩ ⟨c.val % 5, by omega⟩) 0 j := by
  unfold realArithNK; rfl

/-! ### 1. NK relation-weight identities (`foldGVal` twice & `dualRawWeightGNK`) -/

private theorem foldGVal_dualWeightNK_twice_eq_relationWeightNK (p : V2.ZK5.Concrete.Points) (j : ℕ) :
    foldGVal (foldGVal (dualWeight_NK p) p.alpha true) p.beta true j =
      relationWeightNK p j := by
  unfold foldGVal relationWeightNK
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

private theorem rel0_eq_relationWeightNK (p : V2.ZK5.Concrete.Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, zs q = ((1 - p.t q ^ 2) / (1 + p.t q ^ 2), 2 * p.t q / (1 + p.t q ^ 2)))
    (j : ℕ) (hj : j < 64) :
    (∑ k : Fin 8, dualRawWeightGNK p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) =
      relationWeightNK p j := by
  unfold dualRawWeightGNK relationWeightNK
  simp only [Finset.sum_mul, Finset.mul_sum, one_div]
  rw [Finset.sum_comm, div_eq_mul_inv, mul_comm _ (16 : G)⁻¹, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (n := 16)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs16 : 16 * j + s.val < 1024 := by omega
  have hperm : ∀ r : ℕ, r < 4 → permVal r = (4 - r) % 4 := fun r hr => by
    unfold permVal; interval_cases r <;> decide
  have hp1 : permVal (s.val % 4) = (4 - s.val % 4) % 4 := hperm (s.val % 4) (Nat.mod_lt _ (by decide))
  have hp2 : permVal (s.val / 4) = (4 - s.val / 4) % 4 := hperm (s.val / 4) (by omega)
  have hdw : dualWeight_NK p (16 * j + s.val) =
      ∑ k : Fin 8, algebraMap F G (rawWeightFNK p.x zs k.val (16 * j + s.val)) * algebraMap F G (p.kappa ^ k.val) := by
    rw [← combinedWeightFNK_eq_dualWeightNK p zs hzs (16 * j + s.val) hs16]
    unfold combinedWeightFNK
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul]
  rw [hp1, hp2, hdw, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer challenges
  octets dualWeight_NK combinedWeightFNK W_NK scanList queryOutputs
  c1Col32 c2Col10 foldedCol10 c1LeafDigest c2LeafDigest foldedLeafDigest certSumcheckTrace
  roundPolyG openingBytes
  realArithNK logOfNK nextNK pointsNK jointVecNK jointMatrixNK
  V2.ZK5.Concrete.full V2.NKWallet.Mask.RealArithNK.freeMapNK unrestrictedNK

/-! ### 2. Canonical model packers (`packM_nk`, `packF_nk`, `packG_nk`) and `certSumcheckTrace_congr_nk` -/

private def packM_nk (x : M) : M31 :=
  UScalar.ofNatCore x.val (by have := ZMod.val_lt x; have hp : V2.Sound.p = 2147483647 := rfl; change x.val < 2 ^ 32; omega)

private theorem packM_nk_canon (x : M) : CanonM31 (packM_nk x) := ZMod.val_lt x

private theorem packM_nk_absM31 (x : M) : absM31 (packM_nk x) = x := by
  unfold absM31 packM_nk; exact ZMod.natCast_zmod_val x

private def packF_nk (x : F) : Quintic :=
  Array.from (List.ofFn fun k : Fin 5 => packM_nk (Concrete.Fibre.Base.proj k x)) (by rw [List.length_ofFn]; rfl)

private theorem packF_nk_limb (x : F) (k : Fin 5) :
    ProverRefine2.limb (packF_nk x) k.val = packM_nk (Concrete.Fibre.Base.proj k x) := by
  unfold ProverRefine2.limb packF_nk
  rw [Array.from_val, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn, Option.getD_some]

private theorem packF_nk_canon (x : F) : CanonF (packF_nk x) := by
  unfold CanonF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : ℕ) = (0 : Fin 5).val from rfl, packF_nk_limb]; exact packM_nk_canon _
  · rw [show (1 : ℕ) = (1 : Fin 5).val from rfl, packF_nk_limb]; exact packM_nk_canon _
  · rw [show (2 : ℕ) = (2 : Fin 5).val from rfl, packF_nk_limb]; exact packM_nk_canon _
  · rw [show (3 : ℕ) = (3 : Fin 5).val from rfl, packF_nk_limb]; exact packM_nk_canon _
  · rw [show (4 : ℕ) = (4 : Fin 5).val from rfl, packF_nk_limb]; exact packM_nk_canon _

private theorem packF_nk_absF (x : F) : absF (packF_nk x) = x := by
  apply Payload.quinticBasis.injective
  funext k
  rw [quinticBasis_absF (packF_nk x) k]
  have hget : (packF_nk x).val[k.val]'(by rw [(packF_nk x).property]; exact k.isLt) = packM_nk (Concrete.Fibre.Base.proj k x) := by
    simp only [packF_nk, Array.from_val, List.getElem_ofFn]
  rw [hget, packM_nk_absM31]; rfl

private def packG_nk (x : G) : Decic :=
  { lo := packF_nk (decicBasis x).1, hi := packF_nk (decicBasis x).2 }

private theorem packG_nk_canon (x : G) : CanonG (packG_nk x) :=
  ⟨packF_nk_canon _, packF_nk_canon _⟩

private theorem packG_nk_absG (x : G) : absG (packG_nk x) = x := by
  have hdb : ∀ d : Decic, decicBasis (absG d) = (absF d.lo, absF d.hi) := fun d => by
    apply decicBasis.symm.injective
    rw [Equiv.symm_apply_apply, decicBasis, Equiv.symm_trans_apply]
    have hq0 : Sound.quadratic F ≠ 0 := field_tower.1.ne_zero
    have hqd : (Sound.quadratic F).natDegree = 2 := by
      rw [Sound.quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    rw [basis_value hq0 hqd]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, absG]
    dsimp only [Equiv.coe_fn_symm_mk]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  apply decicBasis.injective
  rw [hdb (packG_nk x)]; unfold packG_nk; dsimp only; rw [packF_nk_absF, packF_nk_absF]

private theorem certSumcheckTrace_congr_nk (O : Bytes → Block)
    (f₁ f₂ u₁ u₂ : ℕ → G) (st : Block)
    (hf : ∀ j < 64, f₁ j = f₂ j) (hu : ∀ j < 64, u₁ j = u₂ j)
    (k : ℕ) (hk : k ≤ 6) :
    (certSumcheckTrace O f₁ u₁ st k hk).1 = (certSumcheckTrace O f₂ u₂ st k hk).1 ∧
    (certSumcheckTrace O f₁ u₁ st k hk).2.1 = (certSumcheckTrace O f₂ u₂ st k hk).2.1 ∧
    (∀ j < 64 / 2 ^ k, (certSumcheckTrace O f₁ u₁ st k hk).2.2.1 j = (certSumcheckTrace O f₂ u₂ st k hk).2.2.1 j) ∧
    (∀ j < 64 / 2 ^ k, (certSumcheckTrace O f₁ u₁ st k hk).2.2.2 j = (certSumcheckTrace O f₂ u₂ st k hk).2.2.2 j) := by
  induction k with
  | zero =>
    rw [certSumcheckTrace_zero, certSumcheckTrace_zero, pow_zero, Nat.div_one]
    exact ⟨rfl, rfl, hf, hu⟩
  | succ k ih =>
    obtain ⟨hst, hbytes, hfk, huk⟩ := ih (by omega)
    rw [certSumcheckTrace_succ O f₁ u₁ st k hk, certSumcheckTrace_succ O f₂ u₂ st k hk]
    dsimp only
    have hpow : 2 * (32 / 2 ^ k) = 64 / 2 ^ k := by
      have hk5 : k ≤ 5 := by omega
      interval_cases k <;> decide
    have hs0 : (∑ m ∈ Finset.range (32 / 2 ^ k),
        (certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.1 (2 * m) *
          (certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.2 (2 * m)) =
      (∑ m ∈ Finset.range (32 / 2 ^ k),
        (certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.1 (2 * m) *
          (certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.2 (2 * m)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [hfk (2 * m) (by omega), huk (2 * m) (by omega)]
    have hs2 : (∑ m ∈ Finset.range (32 / 2 ^ k),
        ((certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.1 (2 * m + 1) -
         (certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.1 (2 * m)) *
        ((certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.2 (2 * m + 1) -
         (certSumcheckTrace O f₁ u₁ st k (by omega)).2.2.2 (2 * m))) =
      (∑ m ∈ Finset.range (32 / 2 ^ k),
        ((certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.1 (2 * m + 1) -
         (certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.1 (2 * m)) *
        ((certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.2 (2 * m + 1) -
         (certSumcheckTrace O f₂ u₂ st k (by omega)).2.2.2 (2 * m))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [hfk (2 * m) (by omega), hfk (2 * m + 1) (by omega),
          huk (2 * m) (by omega), huk (2 * m + 1) (by omega)]
    rw [hst, hbytes, hs0, hs2]
    refine ⟨rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · have hdiv : 64 / 2 ^ (k + 1) = 32 / 2 ^ k := by rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv] at hj
      rw [hfk (2 * j) (by omega), hfk (2 * j + 1) (by omega)]
    · have hdiv : 64 / 2 ^ (k + 1) = 32 / 2 ^ k := by rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv] at hj
      rw [huk (2 * j) (by omega), huk (2 * j + 1) (by omega)]

/-! ### 3. Row 49 (`claimsNK`) and Rows 50..55 (`certificate`) log correspondence -/

private theorem row49_and_cert_eq_log_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (q_samp : Sound.Sample) (hq : chooseSet (challenges (replies L i)).1.2 = some q_samp)
    (hverd : verdict12 e₀ L i = .inr (some (challenges (replies L i))))
    (rel_claim query_claim : Decic) (crel : CanonG rel_claim) (cqry : CanonG query_claim)
    (hrel :
      let rawP := replies L i
      let pts3 := Wire.points e₀ (challenges rawP)
      let pts5 := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let vRest := (unrestrictedNK pts5).mulVecLin
        (batchRest pts3 v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
      absG rel_claim = claimsNK pts5 (challenges rawP) e₀ rawP vRest 0)
    (hqry :
      let rawP := replies L i
      let pts3 := Wire.points e₀ (challenges rawP)
      let pts5 := pointsNK e₀ (challenges rawP)
      let d := W.expansion i
      let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
      let vRest := (unrestrictedNK pts5).mulVecLin
        (batchRest pts3 v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
      absG query_claim = claimsNK pts5 (challenges rawP) e₀ rawP vRest 1) :
    let rawP := replies L i
    let z := challenges rawP
    let pts3 := Wire.points e₀ z
    let pts5 := pointsNK e₀ z
    let d := W.expansion i
    let v := jointVecNK e₀ d (actOf (X d) (copyCh e₀ rawP))
    let vRest := (unrestrictedNK pts5).mulVecLin
      (batchRest pts3 v + batchBase (mixers e₀ rawP) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t))
    let O := V2.Coupling.block ∘ H
    let claims_key : Bytes := octets (value (V2.Coupling.block (rawP 223))) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
      (decicBytes rel_claim ++ decicBytes query_claim)
    let d_cl := O claims_key
    let lambda : F := RO.reduce sampleBasis (value (O (octets (value d_cl) ++ [1])))
    let st_cl := O (octets (value d_cl) ++ [2])
    d_cl = V2.Coupling.block (rawP 224) ∧
    lambda = scalar e₀ rawP 225 ∧
    st_cl = V2.Coupling.block (rawP 226) ∧
    (certSumcheckTrace O (Wire.foldedMessage vRest) (dualVectorNK pts5 z e₀ rawP) st_cl 6 le_rfl).2.1 =
      Wire.certificate L i := by
  intro rawP z pts3 pts5 d v vRest O claims_key d_cl lambda st_cl
  let req : Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
  have hneed_all : ∀ m : ℕ, m < 245 → neededNK e₀ W L i m := fun m _ => by
    have h224 := neededNK_lt_224 W L i hlive hcirc (by rw [hq]; exact Option.some_ne_none _) 223 (by decide)
    exact ⟨hlive, fun j _ => h224.2.1 j (by omega), fun _ => hcirc, fun _ => by rw [hq]; exact Option.some_ne_none _, fun _ => hverd⟩
  have hclaims_body : decicBytes rel_claim ++ decicBytes query_claim = Online.body req W L i 49 80 := by
    rw [decicBytes_eq_limb_words rel_claim crel, decicBytes_eq_limb_words query_claim cqry, hrel, hqry,
        ← List.flatten_append]
    unfold Online.body Online.words
    rw [ite_eq_right (by decide : 49 ≠ 4), ite_eq_right (by decide : 49 ≠ 31),
        ite_eq_right (by decide : 49 ≠ 33)]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      rw [List.length_append, List.length_ofFn, List.length_ofFn] at hn1
      by_cases h10 : n < 10
      · rw [List.getElem_append_left (by simp; exact h10), List.getElem_ofFn, List.getElem_ofFn]
        dsimp only [req]
        rw [realArithNK_body_r49 a t actOf d rawP n, show n / 10 = 0 by omega]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
        dsimp only [req]
        rw [realArithNK_body_r49 a t actOf d rawP n, List.length_ofFn, show n / 10 = 1 by omega]
        have hlimb : Wire.limb (n - 10) = Wire.limb n := by
          ext g; simp only [Wire.limb, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
            show (n - 10) % 5 = n % 5 by omega, show (n - 10) / 5 % 2 = n / 5 % 2 by omega]
        rw [hlimb]
  have hslot_cert : ∀ (slot : Fin 245) (bs : Bytes),
      bs.length ≠ 2143 →
      nextNK e₀ req W L (.inr (i, slot)) = some bs →
      V2.Coupling.block (H bs) = V2.Coupling.block (rawP slot) ∧ Wire.keyAt L (.inr (i, slot)) = bs := fun slot bs hlen hnext => by
    subst hL
    have h := replies_logOfNK_eq H a t actOf hv W i slot bs hnext
    have hp8 : pin8Oracle H bs = H bs := by
      unfold pin8Oracle; rw [swapHeader8_of_len_ne hlen]
    rw [hp8] at h
    exact ⟨congrArg V2.Coupling.block h.1.symm, h.2⟩
  -- Slot 224 (row 49)
  have hck_len : claims_key.length = 118 := by
    unfold claims_key decicBytes quinticBytes le32
    simp [octets]
  have hnext224 : nextNK e₀ req W L (.inr (i, 224)) = some claims_key := by
    rw [nextNK, ite_eq_left (hneed_all (224 : Fin 245).val (by decide))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by decide : (224 : Fin 245).val ≠ 0)]
    have hop : operation (Online.stops e₀ rawP) (224 : Fin 245).val = .absorb 49 := by unfold operation tripleAt; rfl
    have hpar : parentAt (Online.stops e₀ rawP) (224 : Fin 245).val = 223 := by unfold parentAt beginAt; rfl
    have hsh : Exchange.shape 49 = some ([], 80) := by unfold Exchange.shape; simp
    change (match operation (Online.stops e₀ rawP) (224 : Fin 245).val with | _ => _) = _
    rw [hop]; dsimp only; rw [hsh, Option.map_some]
    have hp : (⟨parentAt (Online.stops e₀ rawP) (224 : Fin 245).val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 223 :=
      Fin.ext hpar
    rw [hp]; unfold claims_key; rw [V2.Coupling.roundtrip, hclaims_body]; simp [List.append_assoc]; rfl
  have hd_cl : d_cl = V2.Coupling.block (rawP 224) :=
    (hslot_cert 224 claims_key (by omega) hnext224).1
  -- Slot 225 (`lambda`)
  have hnext225 : nextNK e₀ req W L (.inr (i, 225)) = some (octets (value d_cl) ++ [1]) := by
    rw [nextNK, ite_eq_left (hneed_all (225 : Fin 245).val (by decide))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by decide : (225 : Fin 245).val ≠ 0)]
    have hop : operation (Online.stops e₀ rawP) (225 : Fin 245).val = .readAt [1] := by unfold operation tripleAt; rfl
    have hpar : parentAt (Online.stops e₀ rawP) (225 : Fin 245).val = 224 := by unfold parentAt beginAt; rfl
    change (match operation (Online.stops e₀ rawP) (225 : Fin 245).val with | _ => _) = _
    rw [hop]; dsimp only
    have hp : (⟨parentAt (Online.stops e₀ rawP) (225 : Fin 245).val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 224 :=
      Fin.ext hpar
    rw [hp, hd_cl, V2.Coupling.roundtrip]
  have h225 : O (octets (value d_cl) ++ [1]) = V2.Coupling.block (rawP 225) :=
    (hslot_cert 225 _ (by simp [octets]) hnext225).1
  have hlambda : lambda = scalar e₀ rawP 225 := by
    unfold lambda scalar; rw [h225, V2.Coupling.roundtrip, reduce_sampleBasis_eq_e0]; rfl
  -- Slot 226 (`st_cl`)
  have hnext226 : nextNK e₀ req W L (.inr (i, 226)) = some (octets (value d_cl) ++ [2]) := by
    rw [nextNK, ite_eq_left (hneed_all (226 : Fin 245).val (by decide))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by decide : (226 : Fin 245).val ≠ 0)]
    have hop : operation (Online.stops e₀ rawP) (226 : Fin 245).val = .readAt [2] := by unfold operation tripleAt; rfl
    have hpar : parentAt (Online.stops e₀ rawP) (226 : Fin 245).val = 224 := by unfold parentAt beginAt; rfl
    change (match operation (Online.stops e₀ rawP) (226 : Fin 245).val with | _ => _) = _
    rw [hop]; dsimp only
    have hp : (⟨parentAt (Online.stops e₀ rawP) (226 : Fin 245).val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 224 :=
      Fin.ext hpar
    rw [hp, hd_cl, V2.Coupling.roundtrip]
  have hst_cl : st_cl = V2.Coupling.block (rawP 226) :=
    (hslot_cert 226 _ (by simp [octets]) hnext226).1
  -- Slots `227 + 3 * k` (`k : Fin 6`)
  have hcert_step : ∀ k : Fin 6,
      let msg := modelCertRoundBytesNK pts5 z e₀ rawP vRest k.val
      let d_k := O (octets (value (V2.Coupling.block (rawP ⟨226 + 3 * k.val, by omega⟩))) ++
        [0, (160 + (50 + k.val)).toUInt8] ++ le32 80 ++ msg)
      RO.reduce sampleBasis (value (O (octets (value d_k) ++ [1]))) = scalar e₀ rawP (228 + 3 * k.val) ∧
      O (octets (value d_k) ++ [2]) = V2.Coupling.block (rawP ⟨226 + 3 * (k.val + 1), by omega⟩) ∧
      Wire.frame L i (227 + 3 * k.val) 38 = msg := fun k => by
    intro msg d_k
    have hmsg_len : msg.length = 80 := by
      unfold msg modelCertRoundBytesNK
      exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
    have hmsg_body : msg = Online.body req W L i (50 + k.val) 80 := by
      unfold msg modelCertRoundBytesNK Online.body Online.words
      rw [ite_eq_right (by omega : 50 + k.val ≠ 4), ite_eq_right (by omega : 50 + k.val ≠ 31),
          ite_eq_right (by omega : 50 + k.val ≠ 33)]
      apply congrArg List.flatten; apply congrArg List.ofFn; funext j
      dsimp only [req]
      rw [realArithNK_body_r50 a t actOf d rawP (50 + k.val) (by omega) j.val,
          show 50 + k.val - 50 = k.val by omega]
    have hnext_a : nextNK e₀ req W L (.inr (i, ⟨227 + 3 * k.val, by omega⟩)) =
        some (octets (value (V2.Coupling.block (rawP ⟨226 + 3 * k.val, by omega⟩))) ++
          [0, (160 + (50 + k.val)).toUInt8] ++ le32 80 ++ msg) := by
      rw [nextNK, ite_eq_left (hneed_all (227 + 3 * k.val) (by omega))]
      unfold Online.transcript; dsimp only
      rw [dite_eq_right (by omega)]
      have hop : operation (Online.stops e₀ rawP) (227 + 3 * k.val) = .absorb (50 + k.val) := by
        unfold operation tripleAt; fin_cases k <;> rfl
      have hpar : parentAt (Online.stops e₀ rawP) (227 + 3 * k.val) = 226 + 3 * k.val := by
        unfold parentAt beginAt; fin_cases k <;> rfl
      have hsh : Exchange.shape (50 + k.val) = some ([], 80) := by
        unfold Exchange.shape; fin_cases k <;> simp
      change (match operation (Online.stops e₀ rawP) (227 + 3 * k.val) with | _ => _) = _
      rw [hop]; dsimp only; rw [hsh, Option.map_some]
      have hp : (⟨parentAt (Online.stops e₀ rawP) (227 + 3 * k.val),
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
          ⟨226 + 3 * k.val, by omega⟩ := Fin.ext hpar
      rw [hp, V2.Coupling.roundtrip, hmsg_body]; simp only [List.append_assoc]; rfl
    have ha_len : (octets (value (V2.Coupling.block (rawP ⟨226 + 3 * k.val, by omega⟩))) ++
        [0, (160 + (50 + k.val)).toUInt8] ++ le32 80 ++ msg).length ≠ 2143 := by
      rw [List.length_append, List.length_append, List.length_append, hmsg_len]
      simp [octets, le32]
    have ha_res := hslot_cert ⟨227 + 3 * k.val, by omega⟩ _ ha_len hnext_a
    have hdk_eq : d_k = V2.Coupling.block (rawP ⟨227 + 3 * k.val, by omega⟩) := ha_res.1
    have hframe_k : Wire.frame L i (227 + 3 * k.val) 38 = msg := by
      unfold Wire.frame
      have hfin : Fin.ofNat 245 (227 + 3 * k.val) = ⟨227 + 3 * k.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hfin, ha_res.2]
      have h38 : (octets (value (V2.Coupling.block (rawP ⟨226 + 3 * k.val, by omega⟩))) ++
          [0, (160 + (50 + k.val)).toUInt8] ++ le32 80).length = 38 := by
        simp [octets, le32]
      exact List.drop_left' h38
    have hnext_b : nextNK e₀ req W L (.inr (i, ⟨228 + 3 * k.val, by omega⟩)) =
        some (octets (value d_k) ++ [1]) := by
      rw [nextNK, ite_eq_left (hneed_all (228 + 3 * k.val) (by omega))]
      unfold Online.transcript; dsimp only
      rw [dite_eq_right (by omega)]
      have hop : operation (Online.stops e₀ rawP) (228 + 3 * k.val) = .readAt [1] := by
        unfold operation tripleAt; fin_cases k <;> rfl
      have hpar : parentAt (Online.stops e₀ rawP) (228 + 3 * k.val) = 227 + 3 * k.val := by
        unfold parentAt beginAt; fin_cases k <;> rfl
      change (match operation (Online.stops e₀ rawP) (228 + 3 * k.val) with | _ => _) = _
      rw [hop]; dsimp only
      have hp : (⟨parentAt (Online.stops e₀ rawP) (228 + 3 * k.val),
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
          ⟨227 + 3 * k.val, by omega⟩ := Fin.ext hpar
      rw [hp, hdk_eq, V2.Coupling.roundtrip]
    have hnext_c : nextNK e₀ req W L (.inr (i, ⟨229 + 3 * k.val, by omega⟩)) =
        some (octets (value d_k) ++ [2]) := by
      rw [nextNK, ite_eq_left (hneed_all (229 + 3 * k.val) (by omega))]
      unfold Online.transcript; dsimp only
      rw [dite_eq_right (by omega)]
      have hop : operation (Online.stops e₀ rawP) (229 + 3 * k.val) = .readAt [2] := by
        unfold operation tripleAt; fin_cases k <;> rfl
      have hpar : parentAt (Online.stops e₀ rawP) (229 + 3 * k.val) = 227 + 3 * k.val := by
        unfold parentAt beginAt; fin_cases k <;> rfl
      change (match operation (Online.stops e₀ rawP) (229 + 3 * k.val) with | _ => _) = _
      rw [hop]; dsimp only
      have hp : (⟨parentAt (Online.stops e₀ rawP) (229 + 3 * k.val),
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
          ⟨227 + 3 * k.val, by omega⟩ := Fin.ext hpar
      rw [hp, hdk_eq, V2.Coupling.roundtrip]
    have hb_res : O (octets (value d_k) ++ [1]) = V2.Coupling.block (rawP ⟨228 + 3 * k.val, by omega⟩) :=
      (hslot_cert ⟨228 + 3 * k.val, by omega⟩ _ (by simp [octets]) hnext_b).1
    have hc_res : O (octets (value d_k) ++ [2]) = V2.Coupling.block (rawP ⟨229 + 3 * k.val, by omega⟩) :=
      (hslot_cert ⟨229 + 3 * k.val, by omega⟩ _ (by simp [octets]) hnext_c).1
    refine ⟨?_, ?_, hframe_k⟩
    · rw [hb_res, V2.Coupling.roundtrip, reduce_sampleBasis_eq_e0]; unfold scalar
      apply congrArg (RO.reduce e₀); apply congrArg rawP; apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [hc_res]; congr 2; apply Fin.ext; dsimp only; omega
  refine ⟨hd_cl, hlambda, hst_cl, ?_⟩
  let stArr : ℕ → Block := fun n => if h : n ≤ 6 then V2.Coupling.block (rawP ⟨226 + 3 * n, by omega⟩) else V2.Coupling.block (rawP 226)
  have hst0 : st_cl = stArr 0 := by rw [hst_cl]; simp [stArr]
  rw [hst0]
  have htrace := certSumcheckTrace_eq_modelNK O e₀ pts5 z rawP vRest
    (Wire.foldedMessage vRest) (dualVectorNK pts5 z e₀ rawP) rfl rfl stArr
    (fun k => by
      have hk := hcert_step k
      dsimp only [stArr]
      rw [dite_eq_left (by omega : k.val ≤ 6), dite_eq_left (by omega : k.val + 1 ≤ 6)]
      exact ⟨hk.1, hk.2.1⟩)
    6 le_rfl
  rw [htrace]; dsimp only
  unfold Wire.certificate
  apply List.flatMap_congr
  intro k hk
  have hk6 : k < 6 := List.mem_range.mp hk
  exact (hcert_step ⟨k, hk6⟩).2.2.symm

/-! ### 4. Slice helpers, model arrays, `wire_semantic_len_and_r27_nk`, `rel_claim_eq_model_nk`, `query_claim_and_check_eq_model_nk` -/

private theorem slice_range_ok_nk' (s : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ out : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := b } =
        Result.ok out ∧
      out.val = (s.val.drop a.val).take (b.val - a.val) ∧
      out.val.length = b.val - a.val := by
  refine ⟨Slice.from (List.slice a.val b.val s.val)
    (by rw [List.slice, List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) s.property)),
    by simp [core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, hab, hb], ?_, ?_⟩
  · simp [List.slice]
  · simp [List.slice]; omega

private theorem vec_slice_range_ok_nk' (v : alloc.vec.Vec U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ out : Slice U8,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } =
        Result.ok out ∧
      out.val = (v.val.drop a.val).take (b.val - a.val) ∧
      out.val.length = b.val - a.val := by
  have hvs : v.slice.val = v.val := rfl
  refine ⟨Slice.from (List.slice a.val b.val v.val)
    (by rw [List.slice, List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) v.property)),
    by simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, hvs, hab, hb], ?_, ?_⟩
  · simp [List.slice]
  · simp [List.slice]; omega

private theorem bytes_take_l_nk' (xs : List U8) (n : ℕ) :
    ProverRefine2.bytes (xs.take n) = (ProverRefine2.bytes xs).take n := by
  unfold ProverRefine2.bytes; exact List.map_take

private theorem bytes_drop_l_nk' (xs : List U8) (n : ℕ) :
    ProverRefine2.bytes (xs.drop n) = (ProverRefine2.bytes xs).drop n := by
  unfold ProverRefine2.bytes; exact List.map_drop

private theorem slice_bytes_segment_nk' (s : List U8) (a b : ℕ) (pre seg suf : Bytes)
    (hs : ProverRefine2.bytes s = pre ++ seg ++ suf)
    (hpre : pre.length = a) (hseg : seg.length = b - a) :
    ProverRefine2.bytes ((s.drop a).take (b - a)) = seg := by
  rw [bytes_take_l_nk', bytes_drop_l_nk', hs, List.append_assoc, List.drop_left' hpre, List.take_left' hseg]

private theorem usize_max_ge_nk' (n : ℕ) (hn : n ≤ 65536) : n ≤ Usize.max :=
  Nat.le_trans hn (usize_max_ge_big 65536 (by decide))

private theorem mk_model_arrays_nk
    (w_base : IOP.Witness M) (v_joint : Fin 3072 → F)
    (q1f : Fin 256 → G) (vRest : Fin 254 → G) :
    ∃ (base_coeffs : Array (Array M31 1024#usize) 27#usize)
      (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
      (q1_sl : Slice Decic)
      (c0_6 c1_6 : Array Decic 6#usize)
      (fm_vec : alloc.vec.Vec Decic)
      (hq1_len : q1_sl.val.length = 256)
      (hfm_len : fm_vec.val.length = 64),
      (∀ (c : Fin 27) (j : Fin 1024),
        absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
          rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)) =
        coeffs w_base c j) ∧
      (∀ j : Fin 1024, absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)) = v_joint (atCol 0 j)) ∧
      (∀ j : Fin 1024, absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)) = v_joint (atCol 1 j)) ∧
      (∀ j : Fin 1024, absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) = v_joint (atCol 2 j)) ∧
      (∀ j : Fin 256, absG (q1_sl.val[j.val]'(by rw [hq1_len]; exact j.isLt)) = q1f j) ∧
      (∀ k : Fin 6, CanonG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt))) ∧
      (∀ k : Fin 6, absG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k.val)) vRest) ∧
      (∀ k : Fin 6, CanonG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt))) ∧
      (∀ k : Fin 6, absG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)) =
        V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val)) vRest) ∧
      (∀ j : Fin 64, CanonG (fm_vec.val[j.val]'(by rw [hfm_len]; exact j.isLt))) ∧
      (∀ j : Fin 64, absG (fm_vec.val[j.val]'(by rw [hfm_len]; exact j.isLt)) = Wire.foldedMessage vRest j.val) := by
  let base_coeffs : Array (Array M31 1024#usize) 27#usize :=
    Array.from (List.ofFn fun c : Fin 27 =>
      Array.from (List.ofFn fun j : Fin 1024 => packM_nk (coeffs w_base c j)) (by rw [List.length_ofFn]; rfl))
      (by rw [List.length_ofFn]; rfl)
  let h1_coeffs : Array Quintic 1024#usize :=
    Array.from (List.ofFn fun j : Fin 1024 => packF_nk (v_joint (atCol 0 j))) (by rw [List.length_ofFn]; rfl)
  let h2_coeffs : Array Quintic 1024#usize :=
    Array.from (List.ofFn fun j : Fin 1024 => packF_nk (v_joint (atCol 1 j))) (by rw [List.length_ofFn]; rfl)
  let d_coeffs : Array Quintic 1024#usize :=
    Array.from (List.ofFn fun j : Fin 1024 => packF_nk (v_joint (atCol 2 j))) (by rw [List.length_ofFn]; rfl)
  let q1_sl : Slice Decic :=
    Slice.from (List.ofFn fun j : Fin 256 => packG_nk (q1f j)) (by rw [List.length_ofFn]; exact usize_max_ge_nk' 256 (by decide))
  let c0_6 : Array Decic 6#usize :=
    Array.from (List.ofFn fun k : Fin 6 => packG_nk (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k.val)) vRest))
      (by rw [List.length_ofFn]; rfl)
  let c1_6 : Array Decic 6#usize :=
    Array.from (List.ofFn fun k : Fin 6 => packG_nk (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val)) vRest))
      (by rw [List.length_ofFn]; rfl)
  let fm_vec : alloc.vec.Vec Decic :=
    alloc.vec.Vec.from (List.ofFn fun j : Fin 64 => packG_nk (Wire.foldedMessage vRest j.val))
      (by rw [List.length_ofFn]; exact usize_max_ge_nk' 64 (by decide))
  have hq1_len : q1_sl.val.length = 256 := by dsimp only [q1_sl]; rw [Slice.from_val, List.length_ofFn]
  have hfm_len : fm_vec.val.length = 64 := by dsimp only [fm_vec]; rw [alloc.vec.Vec.from_val, List.length_ofFn]
  refine ⟨base_coeffs, h1_coeffs, h2_coeffs, d_coeffs, q1_sl, c0_6, c1_6, fm_vec, hq1_len, hfm_len,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c j
    have hc : base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt) =
        Array.from (List.ofFn fun j : Fin 1024 => packM_nk (coeffs w_base c j)) (by rw [List.length_ofFn]; rfl) := by
      simp only [base_coeffs, Array.from_val, List.getElem_ofFn]
    simp only [hc, Array.from_val, List.getElem_ofFn, packM_nk_absM31]
  · intro j; simp only [h1_coeffs, Array.from_val, List.getElem_ofFn, packF_nk_absF]
  · intro j; simp only [h2_coeffs, Array.from_val, List.getElem_ofFn, packF_nk_absF]
  · intro j; simp only [d_coeffs, Array.from_val, List.getElem_ofFn, packF_nk_absF]
  · intro j; simp only [q1_sl, Slice.from_val, List.getElem_ofFn, packG_nk_absG]
  · intro k; simp only [c0_6, Array.from_val, List.getElem_ofFn]; exact packG_nk_canon _
  · intro k; simp only [c0_6, Array.from_val, List.getElem_ofFn, packG_nk_absG]
  · intro k; simp only [c1_6, Array.from_val, List.getElem_ofFn]; exact packG_nk_canon _
  · intro k; simp only [c1_6, Array.from_val, List.getElem_ofFn, packG_nk_absG]
  · intro j; simp only [fm_vec, alloc.vec.Vec.from_val, List.getElem_ofFn]; exact packG_nk_canon _
  · intro j; simp only [fm_vec, alloc.vec.Vec.from_val, List.getElem_ofFn, packG_nk_absG]

private theorem wire_semantic_len_and_r27_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i) :
    (Wire.semantic L i).length = 7992 ∧
    (∀ (sem_sl0 : Slice U8), sem_sl0.val.length = 8024 →
      ProverRefine2.bytes sem_sl0.val = octets (root L i 0) ++ Wire.semantic L i →
      let r27_sl : Slice U8 := sem_sl0.drop 5619#usize
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_sl0 { start := 5619#usize } = Result.ok r27_sl ∧
      ProverRefine2.bytes r27_sl.val = Wire.frame L i 82 34 ∧
      V2.Coupling.block (H (oodRow27Key (V2.Coupling.block (replies L i 81)) r27_sl)) = V2.Coupling.block (replies L i 82)) := by
  let req : Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
  let rawP := replies L i
  have hlen_f : ∀ r : ℕ, r ≤ 27 →
      (Wire.frame L i (1 + 3 * r) 34).length =
        5 + (if r ≤ 3 then 0 else if r = 4 then 32 else if r ≤ 15 then 0 else if r = 16 then 20 else if r ≤ 26 then 540 else 2400) := by
    intro r hr
    let ru : U8 := UScalar.ofNatCore r (by change r < 2 ^ 8; omega)
    have hru : ru.val = r := rfl
    have hsh : Exchange.shape r = some ([ProverRefine2.byte (tagged ru).1], (tagged ru).2.val) := by
      unfold Exchange.shape tagged; simp only [hru]; split_ifs <;> first | rfl | omega
    have hnext : nextNK e₀ req W L (.inr (i, ⟨1 + 3 * r, by omega⟩)) =
        some (octets (rawP ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8] ++
          tagHeader ru ++ Online.body req W L i r (tagged ru).2.val) := by
      rw [nextNK, ite_eq_left (neededNK_lt_99 e₀ W L i hlive (1 + 3 * r) (by omega))]
      unfold Online.transcript; dsimp only; rw [dite_eq_right (by omega)]
      have hop : operation (Online.stops e₀ rawP) (1 + 3 * r) = .absorb r := by
        unfold operation
        by_cases h27 : r = 27
        · subst h27; simp
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [show (1 + 3 * r - 1) % 3 = 0 by omega, show (1 + 3 * r - 1) / 3 = r by omega]; rfl
      have hpar : parentAt (Online.stops e₀ rawP) (1 + 3 * r) = 3 * r := by
        unfold parentAt beginAt
        by_cases h27 : r = 27
        · subst h27; simp
        · rw [ite_eq_left (by omega), ite_eq_left (by omega),
              show (1 + 3 * r - 1) % 3 = 0 by omega, ite_eq_right (by decide : ¬ 0 = 2)]; omega
      change (match operation (Online.stops e₀ rawP) (1 + 3 * r) with | _ => _) = _
      rw [hop]; dsimp only; rw [hsh, Option.map_some]
      have hp : (⟨parentAt (Online.stops e₀ rawP) (1 + 3 * r),
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
          ⟨3 * r, by omega⟩ := Fin.ext hpar
      rw [hp]; unfold tagHeader; simp only [List.append_assoc]; rfl
    have hkey : Wire.keyAt L (.inr (i, Fin.ofNat 245 (1 + 3 * r))) =
        octets (rawP ⟨3 * r, by omega⟩) ++ [0, (160 + r).toUInt8] ++
          tagHeader ru ++ Online.body req W L i r (tagged ru).2.val := by
      subst hL
      rw [show Fin.ofNat 245 (1 + 3 * r) = ⟨1 + 3 * r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
      exact (replies_logOfNK_eq H a t actOf hv W i ⟨1 + 3 * r, by omega⟩ _ hnext).2
    unfold Wire.frame; rw [hkey, List.append_assoc, List.drop_left' (by simp [octets]), List.length_append]
    have hth : (tagHeader ru).length = 5 := by unfold tagHeader le32; simp
    have htv : (tagged ru).2.val =
        (if r ≤ 3 then 0 else if r = 4 then 32 else if r ≤ 15 then 0 else if r = 16 then 20 else if r ≤ 26 then 540 else 2400) := by
      unfold tagged; simp only [hru]
      by_cases h1 : r ≤ 3
      · simp [h1]
      · by_cases h2 : r = 4
        · subst h2; rfl
        · by_cases h3 : r ≤ 15
          · have h5 : 5 ≤ r := by omega
            simp [h1, h2, h3, h5]
          · by_cases h4 : r = 16
            · subst h4; rfl
            · by_cases h5 : r ≤ 26
              · simp [h1, h2, h3, h4, h5]
              · have h6 : r = 27 := by omega
                subst h6; rfl
    have hbl : (Online.body req W L i r (tagged ru).2.val).length = (tagged ru).2.val := by
      rw [htv]; unfold Online.body Online.words
      by_cases h1 : r ≤ 3
      · have hne4 : r ≠ 4 := by omega
        simp only [h1, hne4, show r ≠ 31 by omega, show r ≠ 33 by omega, ↓reduceIte]
        exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
      · by_cases h2 : r = 4
        · subst h2; simp [octets]
        · by_cases h3 : r ≤ 15
          · simp only [h1, h2, h3, show r ≠ 31 by omega, show r ≠ 33 by omega, ↓reduceIte]
            exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
          · by_cases h4 : r = 16
            · subst h4
              simp only [show ¬ 16 ≤ 3 by decide, show (16 : ℕ) ≠ 4 by decide, show ¬ 16 ≤ 15 by decide,
                show (16 : ℕ) ≠ 31 by decide, show (16 : ℕ) ≠ 33 by decide, ↓reduceIte]
              exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
            · by_cases h5 : r ≤ 26
              · simp only [h1, h2, h3, h4, h5, show r ≠ 31 by omega, show r ≠ 33 by omega, ↓reduceIte]
                exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
              · simp only [h1, h2, h3, h4, h5, show r ≠ 31 by omega, show r ≠ 33 by omega, ↓reduceIte]
                exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
    rw [hth, hbl, htv]
  have hsem_len : (Wire.semantic L i).length = 7992 := by
    unfold Online.Wire.semantic
    have hsum : ∀ n ≤ 28, ((List.range n).flatMap fun r => Wire.frame L i (1 + 3 * r) 34).length =
        ((List.range n).map fun r => 5 + (if r ≤ 3 then 0 else if r = 4 then 32 else if r ≤ 15 then 0 else if r = 16 then 20 else if r ≤ 26 then 540 else 2400)).sum := by
      intro n hn; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih (by omega), hlen_f n (by omega)]
    rw [hsum 28 le_rfl]; decide
  refine ⟨hsem_len, fun sem_sl0 hsem_l hsem_b => ?_⟩
  let r27_sl : Slice U8 := sem_sl0.drop 5619#usize
  have hr27_ok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_sl0 { start := 5619#usize } =
      Result.ok r27_sl := by
    simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, hsem_l, r27_sl]
  have hr27_b : ProverRefine2.bytes r27_sl.val = Wire.frame L i 82 34 := by
    have hdv : r27_sl.val = sem_sl0.val.drop 5619 := by simp [r27_sl, Slice.drop]
    rw [hdv, bytes_drop_l_nk', hsem_b]
    have hsplit27 : Wire.semantic L i =
        ((List.range 27).flatMap fun r => Wire.frame L i (1 + 3 * r) 34) ++ Wire.frame L i 82 34 := by
      unfold Online.Wire.semantic
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen27 : (Wire.frame L i 82 34).length = 2405 := hlen_f 27 le_rfl
    have hpre27 : (octets (root L i 0) ++ (List.range 27).flatMap fun r => Wire.frame L i (1 + 3 * r) 34).length = 5619 := by
      rw [hsplit27, List.length_append, hlen27] at hsem_len
      rw [List.length_append]; simp only [octets, List.length_ofFn]; omega
    rw [hsplit27, ← List.append_assoc, List.drop_left' hpre27]
  have hd27_eq : V2.Coupling.block (H (oodRow27Key (V2.Coupling.block (rawP 81)) r27_sl)) = V2.Coupling.block (rawP 82) := by
    have hnext82 : nextNK e₀ req W L (.inr (i, 82)) =
        some (octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400)) := by
      rw [nextNK, ite_eq_left (neededNK_lt_99 e₀ W L i hlive (82 : Fin 245).val (by decide))]
      unfold Online.transcript; dsimp only; rw [dite_eq_right (by decide : (82 : Fin 245).val ≠ 0)]
      have hop : operation (Online.stops e₀ rawP) (82 : Fin 245).val = .absorb 27 := by unfold operation tripleAt; rfl
      have hpar : parentAt (Online.stops e₀ rawP) (82 : Fin 245).val = 81 := by unfold parentAt beginAt; rfl
      have hsh : Exchange.shape 27 = some ([3], 2400) := by unfold Exchange.shape; simp
      change (match operation (Online.stops e₀ rawP) (82 : Fin 245).val with | _ => _) = _
      rw [hop]; dsimp only; rw [hsh, Option.map_some]
      have hp : (⟨parentAt (Online.stops e₀ rawP) (82 : Fin 245).val,
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 81 :=
        Fin.ext hpar
      rw [hp]; simp only [List.append_assoc]; rfl
    have hlen82 : (octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400)).length ≠ 2143 := by
      have hb2400 : (Online.body req W L i 27 2400).length = 2400 := by
        unfold Online.body Online.words
        rw [ite_eq_right (by decide : 27 ≠ 4), ite_eq_right (by decide : 27 ≠ 31),
            ite_eq_right (by decide : 27 ≠ 33)]
        exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
      simp only [List.length_append, hb2400, octets, List.length_ofFn, le32, List.length_cons, List.length_nil]
      decide
    have hres82 : H (octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400)) = rawP 82 ∧
        Wire.keyAt L (.inr (i, 82)) = octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400) := by
      have hp8 : pin8Oracle H (octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400)) =
          H (octets (rawP 81) ++ [0, 187] ++ ([3] ++ le32 2400 ++ Online.body req W L i 27 2400)) := by
        unfold pin8Oracle; rw [swapHeader8_of_len_ne hlen82]
      subst hL
      have h := replies_logOfNK_eq H a t actOf hv W i 82 _ hnext82
      rw [hp8] at h
      exact ⟨h.1.symm, h.2⟩
    have hfr82 : Wire.frame L i 82 34 = [3] ++ le32 2400 ++ Online.body req W L i 27 2400 := by
      unfold Wire.frame
      rw [show Fin.ofNat 245 82 = (82 : Fin 245) from rfl, hres82.2, List.drop_left' (by simp [octets])]
    unfold oodRow27Key; rw [V2.Coupling.roundtrip, hr27_b, hfr82, hres82.1]
  exact ⟨hr27_ok, hr27_b, hd27_eq⟩

private theorem decic_map_slice6_nk (sl : Slice U8) (arr : Array Decic 6#usize)
    (hfl : ProverRefine2.bytes sl.val = (arr.val.map decicBytes).flatten) (k : Fin 6) :
    ProverRefine2.bytes ((sl.val.drop (40 * k.val)).take 40) =
      decicBytes (arr.val[k.val]'(by rw [arr.property]; exact k.isLt)) := by
  rw [bytes_take_l_nk', bytes_drop_l_nk', hfl]
  have hmap : arr.val.map decicBytes = List.ofFn (fun j : Fin 6 => decicBytes (arr.val[j.val]'(by rw [arr.property]; exact j.isLt))) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_ofFn]; exact arr.property
    · intro n hn1 _; rw [List.getElem_map, List.getElem_ofFn]
  rw [hmap]
  exact cut (fun j : Fin 6 => decicBytes (arr.val[j.val]'(by rw [arr.property]; exact j.isLt))) 40
    (fun _ => by unfold decicBytes quinticBytes le32; simp) k

private theorem rel_claim_eq_model_nk
    (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (batch : Fin 1024 → G)
    (r0_sl0 r1_sl0 : Slice U8) (hr0_l : r0_sl0.val.length = 240) (hr1_l : r1_sl0.val.length = 240)
    (c0_6 c1_6 : Array Decic 6#usize)
    (hr0_b : ProverRefine2.bytes r0_sl0.val = (c0_6.val.map decicBytes).flatten)
    (hr1_b : ProverRefine2.bytes r1_sl0.val = (c1_6.val.map decicBytes).flatten)
    (hc0_c : ∀ k : Fin 6, CanonG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)))
    (hc0_v : ∀ k : Fin 6, absG (c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)) =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree k.val))
        ((unrestrictedNK (pointsNK e₀ (challenges rawP))).mulVecLin batch))
    (hc1_c : ∀ k : Fin 6, CanonG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)))
    (hc1_v : ∀ k : Fin 6, absG (c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)) =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val))
        ((unrestrictedNK (pointsNK e₀ (challenges rawP))).mulVecLin batch))
    (alpha0 alpha1 claim0 : Decic)
    (ha0_c : CanonG alpha0) (ha1_c : CanonG alpha1) (hcl0_c : CanonG claim0)
    (ha0_v : absG alpha0 = (pointsNK e₀ (challenges rawP)).alpha)
    (ha1_v : absG alpha1 = (pointsNK e₀ (challenges rawP)).beta)
    (hcl0_v : absG claim0 = ∑ j : Fin 1024, batch j * dualWeight_NK (pointsNK e₀ (challenges rawP)) j) :
    let z := challenges rawP
    let pts5 := pointsNK e₀ z
    let vRest := (unrestrictedNK pts5).mulVecLin batch
    ∃ c_mid rel_claim : Decic,
      f5w24_one_tx.finish_relation_round_g r0_sl0 alpha0 claim0 = Result.ok (.Ok c_mid) ∧
      f5w24_one_tx.finish_relation_round_g r1_sl0 alpha1 c_mid = Result.ok (.Ok rel_claim) ∧
      CanonG rel_claim ∧
      absG rel_claim = claimsNK pts5 z e₀ rawP vRest 0 := by
  intro z pts5 vRest
  let pts3 := Wire.points e₀ z
  have hpts3_eq : pts3of5 pts5 = pts3 := pts3of5_pointsNK' z
  have hα_eq : pts5.alpha = pts3.alpha := by dsimp only [pts5]; rw [pointsNK_eq_toPoints5']; rfl
  have hβ_eq : pts5.beta = pts3.beta := by dsimp only [pts5]; rw [pointsNK_eq_toPoints5']; rfl
  let q1f : Fin 256 → G := reduced pts3 batch
  let c0_fn : Fin 6 → Decic := fun k => c0_6.val[k.val]'(by rw [c0_6.property]; exact k.isLt)
  let c1_fn : Fin 6 → Decic := fun k => c1_6.val[k.val]'(by rw [c1_6.property]; exact k.isLt)
  obtain ⟨c_mid, hfr0_ok, hcmid_c, hcmid_v⟩ :=
    finish_relation_round_g_refines r0_sl0 hr0_l c0_fn hc0_c (decic_map_slice6_nk r0_sl0 c0_6 hr0_b) alpha0 claim0 ha0_c hcl0_c
  obtain ⟨rel_claim, hfr1_ok, hrel_c, hrel_v0⟩ :=
    finish_relation_round_g_refines r1_sl0 hr1_l c1_fn hc1_c (decic_map_slice6_nk r1_sl0 c1_6 hr1_b) alpha1 c_mid ha1_c hcmid_c
  have hdeg_lt7 : ∀ k : Fin 6, Wire.degree k.val < 7 := fun k => by
    unfold Wire.degree; split_ifs <;> omega
  have hq0_poly : ∀ k : Fin 6, absG (c0_fn k) =
      roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) (Wire.degree k.val) := fun k =>
    (hc0_v k).trans (roundPolyG_eq_read_C_nk pts5 batch (Wire.degree k.val) (hdeg_lt7 k)).symm
  have hdual_eq : foldGVal (dualWeight_NK pts5) pts5.alpha true = dual_NK pts5 :=
    funext (foldGVal_dualWeightNK_eq_dualNK pts5)
  have hq1_poly : ∀ k : Fin 6, absG (c1_fn k) =
      roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0)
        (foldGVal (dualWeight_NK pts5) pts5.alpha true) (Wire.degree k.val) := fun k => by
    rw [hdual_eq]
    have h1 := roundPolyG_eq_read_E_nk pts5 batch (Wire.degree k.val) (hdeg_lt7 k)
    rw [hpts3_eq] at h1
    exact (hc1_v k).trans h1.symm
  have hquarter_g : algebraMap F G (algebraMap M F (absM31 weights.QUARTER)) = (4 : G)⁻¹ := by
    rw [quarter_f, map_inv₀, map_ofNat]
  have hcmid_eq : absG c_mid = ∑ j ∈ Finset.range 256,
      (if h : j < 256 then q1f ⟨j, h⟩ else 0) * foldGVal (dualWeight_NK pts5) pts5.alpha true j := by
    dsimp only at hcmid_v
    rw [hcmid_v, ha0_v, hcl0_v, hquarter_g]
    have hsum1024 : (∑ j : Fin 1024, batch j * dualWeight_NK pts5 j) =
        ∑ j ∈ Finset.range (4 * 256), (if h : j < 1024 then batch ⟨j, h⟩ else 0) * dualWeight_NK pts5 j := by
      rw [← Fin.sum_univ_eq_sum_range (n := 1024)]
      refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
    rw [hsum1024, ← roundPolyG_c0_add_c4 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5)]
    have d0 : absG (c0_fn 0) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 0 := hq0_poly 0
    have d1 : absG (c0_fn 1) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 1 := hq0_poly 1
    have d2 : absG (c0_fn 2) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 2 := hq0_poly 2
    have d3 : absG (c0_fn 3) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 3 := hq0_poly 3
    have d4 : absG (c0_fn 4) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 5 := hq0_poly 4
    have d5 : absG (c0_fn 5) = roundPolyG 256 (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) (dualWeight_NK pts5) 6 := hq0_poly 5
    rw [d0, d1, d2, d3, d4, d5, add_sub_cancel_left, roundPolyG_horner_eval]
    refine Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [dite_eq_left hj', hα_eq, foldGVal_eq_reduced pts3 batch ⟨j, hj'⟩]
  refine ⟨c_mid, rel_claim, hfr0_ok, hfr1_ok, hrel_c, ?_⟩
  dsimp only at hrel_v0
  rw [hrel_v0, ha1_v, hcmid_eq, hquarter_g]
  have h256 := roundPolyG_c0_add_c4 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true)
  change _ = (∑ j ∈ Finset.range 256, (if h : j < 256 then q1f ⟨j, h⟩ else 0) * foldGVal (dualWeight_NK pts5) pts5.alpha true j) * (4 : G)⁻¹ at h256
  rw [← h256]
  have d0 : absG (c1_fn 0) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 0 := hq1_poly 0
  have d1 : absG (c1_fn 1) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 1 := hq1_poly 1
  have d2 : absG (c1_fn 2) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 2 := hq1_poly 2
  have d3 : absG (c1_fn 3) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 3 := hq1_poly 3
  have d4 : absG (c1_fn 4) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 5 := hq1_poly 4
  have d5 : absG (c1_fn 5) = roundPolyG 64 (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) (foldGVal (dualWeight_NK pts5) pts5.alpha true) 6 := hq1_poly 5
  rw [d0, d1, d2, d3, d4, d5, add_sub_cancel_left, roundPolyG_horner_eval]
  unfold claimsNK Wire.dot64; rw [ite_eq_left rfl]
  refine Finset.sum_congr rfl fun j hj => by
    have hfm := foldGVal_reduced_eq_foldedMessage_nk pts5 batch ⟨j, Finset.mem_range.mp hj⟩
    rw [hpts3_eq] at hfm
    rw [foldGVal_dualWeightNK_twice_eq_relationWeightNK pts5 j, hfm]

private theorem foldedLeavesCanon_of_wordsOK
    (op_sl0 : Slice U8) (hop_l : op_sl0.val.length = 19488)
    (hop_w_fl : ∀ j : Fin 21, wordsOK (slice (ProverRefine2.bytes op_sl0.val) (928 * j.val + 736) 160) 160) :
    Pin9ProverScan.FoldedLeavesCanon op_sl0 := by
  intro i hi s1 hs1 k v hv l hl
  have hnb : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) hnb)
  have hmul928 : (Usize.wrapping_mul i 928#usize).val = i.val * 928 := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    have h928 : (928#usize).val = 928 := rfl
    rw [h928]; exact Nat.mod_eq_of_lt (by omega)
  have hst : (Usize.wrapping_add (Usize.wrapping_mul i 928#usize) 736#usize).val = 928 * i.val + 736 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hmul928]
    have h736 : (736#usize).val = 736 := rfl
    rw [h736]; rw [Nat.mod_eq_of_lt (by omega)]; ring
  have hed : (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul i 928#usize) 736#usize) 160#usize).val =
      928 * i.val + 736 + 160 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hst]
    have h160 : (160#usize).val = 160 := rfl
    rw [h160]; exact Nat.mod_eq_of_lt (by omega)
  have hs1_val : s1.val = (op_sl0.val.drop (928 * i.val + 736)).take 160 := by
    obtain ⟨s1', hs1', hs1'_v, _⟩ := slice_range_ok_nk' op_sl0
      (Usize.wrapping_add (Usize.wrapping_mul i 928#usize) 736#usize)
      (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul i 928#usize) 736#usize) 160#usize)
      (by omega) (by rw [hop_l]; omega)
    rw [hs1', Result.ok.injEq] at hs1; subst hs1
    rw [hs1'_v, hst, hed]; simp
  have hs1_len : s1.val.length = 160 := by
    rw [hs1_val, List.length_take, List.length_drop, hop_l]; omega
  have hs1_bytes : ProverRefine2.bytes s1.val = slice (ProverRefine2.bytes op_sl0.val) (928 * i.val + 736) 160 := by
    rw [hs1_val]; unfold ProverRefine2.bytes slice; simp [List.map_take, List.map_drop]
  unfold AspisV2Prover.f5w24_weights.field_f at hv
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
  obtain ⟨b, hb_ok, hv'⟩ := Pin9ProverHelpers.bind_ok_iff hv
  set off := Usize.wrapping_mul 20#usize k
  set off20 := Usize.wrapping_add off 20#usize
  have hoff_div4 : off.val % 4 = 0 := by
    rw [show off = Usize.wrapping_mul 20#usize k from rfl, Usize.wrapping_mul_val_eq, UScalar.size_def]
    have h20 : (20#usize).val = 20 := rfl
    have h4pow : 4 ∣ 2 ^ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> decide
    obtain ⟨q, hq⟩ := h4pow
    rw [h20, hq, show 20 * k.val = 4 * (5 * k.val) by omega, Nat.mul_mod_mul_left]
    omega
  have hb_bounds : off.val ≤ off20.val ∧ off20.val ≤ 160 ∧ b.val = (s1.val.drop off.val).take (off20.val - off.val) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hb_ok
    split_ifs at hb_ok with h1
    · rw [Result.ok.injEq] at hb_ok; subst hb_ok
      refine ⟨h1.1, by rw [← hs1_len]; exact h1.2, ?_⟩
      simp [List.slice]
    · exact absurd hb_ok (Ne.symm Aeneas.Std.ok_not_vis)
  have hoff20_eq : off20.val = off.val + 20 := by
    have h20 : (20#usize).val = 20 := rfl
    rw [show off20 = Usize.wrapping_add off 20#usize from rfl, Usize.wrapping_add_val_eq, UScalar.size_def, h20]
    exact Nat.mod_eq_of_lt (by omega)
  have hb_len : b.val.length = 20 := by
    rw [hb_bounds.2.2, hoff20_eq, List.length_take, List.length_drop, hs1_len]; omega
  have hsi : ∀ (m : Usize) (hm : m.val < 20), Slice.index_usize b m = Result.ok (V2.Refine.atByte b m.val) :=
    fun m hm => V2.Refine.slice_at b m (by rw [hb_len]; exact hm)
  rw [hsi 0#usize (by decide), bind_ok, hsi 1#usize (by decide), bind_ok,
      hsi 2#usize (by decide), bind_ok, hsi 3#usize (by decide), bind_ok,
      hsi 4#usize (by decide), bind_ok, hsi 5#usize (by decide), bind_ok,
      hsi 6#usize (by decide), bind_ok, hsi 7#usize (by decide), bind_ok,
      hsi 8#usize (by decide), bind_ok, hsi 9#usize (by decide), bind_ok,
      hsi 10#usize (by decide), bind_ok, hsi 11#usize (by decide), bind_ok,
      hsi 12#usize (by decide), bind_ok, hsi 13#usize (by decide), bind_ok,
      hsi 14#usize (by decide), bind_ok, hsi 15#usize (by decide), bind_ok,
      hsi 16#usize (by decide), bind_ok, hsi 17#usize (by decide), bind_ok,
      hsi 18#usize (by decide), bind_ok, hsi 19#usize (by decide), bind_ok,
      Result.ok.injEq] at hv'
  subst hv'
  have hb_bytes : V2.Refine.bytes b.val = slice (ProverRefine2.bytes s1.val) off.val 20 := by
    rw [hb_bounds.2.2, hoff20_eq, show off.val + 20 - off.val = 20 by omega]
    unfold V2.Refine.bytes ProverRefine2.bytes slice; simp [List.map_take, List.map_drop]
    rfl
  have hword : ∀ (m : ℕ), m < 5 → (V2.Refine.chunk b (4 * m)).val < 2147483647 := by
    intro m hm
    rw [V2.Refine.chunk_val, hb_bytes, V2.Refine.slice_word _ _ _ _ (by omega), hs1_bytes]
    have hidx : off.val + 4 * m = 4 * (off.val / 4 + m) := by omega
    rw [hidx]
    exact (hop_w_fl ⟨i.val, hi⟩).2 (off.val / 4 + m) (by omega)
  match l, hl with
  | 0, _ => exact hword 0 (by decide)
  | 1, _ => exact hword 1 (by decide)
  | 2, _ => exact hword 2 (by decide)
  | 3, _ => exact hword 3 (by decide)
  | 4, _ => exact hword 4 (by decide)

private theorem query_claim_and_check_eq_model_nk
    (hie : ResultIsErrSpec) (O : Bytes → Block)
    (salt1 salt2 salt3 : Block)
    (rawP : V2.ZK3.Campaign.Seeded.Online.Prefix) (lines : Fin 21 → Line₁) (hlines : ∀ j : Fin 21, lines j = Trial.Lines.sequence (challenges rawP) j.rev)
    (w_base : IOP.Witness M) (v_joint : Fin 3072 → F)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase_v : ∀ (c : Fin 27) (j : Fin 1024),
      absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)) =
      coeffs w_base c j)
    (hh1_v : ∀ j : Fin 1024, absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)) = v_joint (atCol 0 j))
    (hh2_v : ∀ j : Fin 1024, absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)) = v_joint (atCol 1 j))
    (hd_v : ∀ j : Fin 1024, absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) = v_joint (atCol 2 j))
    (op_sl0 : Slice U8) (hop_l : op_sl0.val.length = 19488)
    (hop_b : ProverRefine2.bytes op_sl0.val =
      (List.ofFn fun j : Fin 21 =>
        openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
          (reduced (Wire.points e₀ (challenges rawP)) (batchRest (Wire.points e₀ (challenges rawP)) v_joint + batchBase (mixers e₀ rawP) w_base))
          salt1 salt2 salt3 (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (g1 : Array Decic 30#usize)
    (hg1_c : ∀ k (hk : k < 30), CanonG (g1.val[k]'(by rw [g1.property]; exact hk)))
    (hg1_0 : absG (g1.val[0]'(by rw [g1.property]; decide)) = 1)
    (hg1_27 : ∀ c : Fin 27, absG (g1.val[c.val]'(by rw [g1.property]; change c.val < 30; omega)) = mixers e₀ rawP c)
    (hg1_3 : ∀ k : Fin 3, absG (g1.val[27 + k.val]'(by rw [g1.property]; change 27 + k.val < 30; omega)) =
      (Wire.points e₀ (challenges rawP)).g k)
    (queries : Array U32 21#usize)
    (hq_ids : ∀ k : Fin 21, (Exchange.line (lines k)).val = (queries.val[k.val]'(by rw [queries.property]; exact k.isLt)).val)
    (rho : Quintic) (hrho_c : CanonF rho) (hrho_v : absF rho = scalar e₀ rawP 222)
    (alpha0 alpha1 : Decic) (ha0_c : CanonG alpha0) (ha1_c : CanonG alpha1)
    (ha0_v : absG alpha0 = (Wire.points e₀ (challenges rawP)).alpha)
    (ha1_v : absG alpha1 = (Wire.points e₀ (challenges rawP)).beta) :
    let z := challenges rawP
    let pts3 := Wire.points e₀ z
    let pts5 := pointsNK e₀ z
    let batch : Fin 1024 → G := batchRest pts3 v_joint + batchBase (mixers e₀ rawP) w_base
    let vRest := (unrestrictedNK pts5).mulVecLin batch
    let alpha_g : Array Decic 2#usize := Array.make 2#usize [alpha0, alpha1]
    ∃ (hints0 : alloc.vec.Vec U8) (geo0 : f5w24_one_tx.QueryGeometryF5)
      (w21 : Array Quintic 21#usize) (proj0 : f5w24_one_tx.ProjectedF5)
      (merged0 : Array Decic 4#usize) (lhs1 rhs1 query_claim : Decic),
      f5w24_one_tx.compute_geometry_hints_f5 queries = Result.ok (.Ok hints0) ∧
      f5w24_one_tx.checked_geometry_f5 queries (alloc.vec.Vec.deref hints0) = Result.ok (.Ok geo0) ∧
      GeoValid lines geo0 ∧
      f5w24_weights.powers_f 21#usize rho = Result.ok w21 ∧
      f5w24_one_tx.projected_f5 w21 geo0 = Result.ok (.Ok proj0) ∧
      Pin9ProverScan.FoldedLeavesCanon op_sl0 ∧
      f5w24_one_tx.joint_base_g op_sl0 g1 proj0.circle = Result.ok (.Ok merged0) ∧
      f5w24_one_tx.line_sums_and_cubic_g op_sl0 queries geo0 w21 (alloc.vec.Vec.deref proj0.line) alpha_g merged0 =
        Result.ok (lhs1, rhs1, query_claim) ∧
      core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1 = Result.ok false ∧
      CanonG query_claim ∧
      absG query_claim = claimsNK pts5 z e₀ rawP vRest 1 := by
  intro z pts3 pts5 batch vRest alpha_g
  have hpts3_eq : pts3of5 pts5 = pts3 := pts3of5_pointsNK' z
  have hβ_eq : pts5.beta = pts3.beta := by dsimp only [pts5]; rw [pointsNK_eq_toPoints5']; rfl
  let q1f : Fin 256 → G := reduced pts3 batch
  obtain ⟨hints0, hhints0_ok, hhints0_l, hhints0_b⟩ := compute_geometry_hints_f5_refines hie queries lines hq_ids
  have hhints0_rowAt : ProverRefine2.bytes hints0.val = (List.ofFn fun j : Fin 21 => rowAt (lines j)).flatten := by
    rw [hhints0_b]; rfl
  obtain ⟨geo0, hgeo0_ok, hgeo0_v⟩ := checked_geometry_universal lines queries hq_ids hints0 hhints0_l hhints0_rowAt
  obtain ⟨w21, hw21_ok, hw21_c, hw21_v⟩ := powers_f_refines 21#usize (by decide) (by decide) rho hrho_c
  obtain ⟨proj0, hproj0_ok, hproj0_circ, hproj0_line⟩ :=
    projected_f5_refines lines w21
      (fun k hk => ⟨w21.val[k]'(by rw [w21.property]; exact hk), List.getElem?_eq_getElem (by rw [w21.property]; exact hk), hw21_c ⟨k, hk⟩⟩)
      geo0 hgeo0_v
  have hop_w_c1c2 : ∀ j : Fin 21, wordsOK (slice (ProverRefine2.bytes op_sl0.val) (928 * j.val) 672) 672 := fun j =>
    openingBytes_wordsOK_c1c2 O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f salt1 salt2 salt3 lines _ hop_b j
  have hop_w_fl : ∀ j : Fin 21, wordsOK (slice (ProverRefine2.bytes op_sl0.val) (928 * j.val + 736) 160) 160 := fun j =>
    openingBytes_wordsOK_folded O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f salt1 salt2 salt3 lines _ hop_b j
  have hcirc_ok : ∀ k < 4, ∃ ck, proj0.circle.val[k]? = some ck ∧ ∀ j < 21, ∃ q, ck.val[j]? = some q ∧ CanonF q := fun k hk => by
    have hk' : k < proj0.circle.val.length := by rw [proj0.circle.property]; exact hk
    refine ⟨proj0.circle.val[k]'hk', List.getElem?_eq_getElem hk', fun j hj => ?_⟩
    obtain ⟨_, c0, c1, c2, c3, row0, row1, row2, row3, _, hr0, hc0, hr1, hc1, hr2, hc2, hr3, hc3, cc0, cc1, cc2, cc3, _⟩ :=
      hproj0_circ ⟨j, hj⟩ hj
    have hcur : proj0.circle.val[k]? = some (proj0.circle.val[k]'hk') := List.getElem?_eq_getElem hk'
    interval_cases k
    · rw [Option.some.inj (hcur.symm.trans hr0)]; exact ⟨c0, hc0, cc0⟩
    · rw [Option.some.inj (hcur.symm.trans hr1)]; exact ⟨c1, hc1, cc1⟩
    · rw [Option.some.inj (hcur.symm.trans hr2)]; exact ⟨c2, hc2, cc2⟩
    · rw [Option.some.inj (hcur.symm.trans hr3)]; exact ⟨c3, hc3, cc3⟩
  obtain ⟨m0, m1, m2, m3, hjb_ok, cm0, cm1, cm2, cm3, hjb_v⟩ :=
    joint_base_g_refines op_sl0 g1 proj0.circle hop_l hop_w_c1c2
      (fun k hk => ⟨g1.val[k]'(by rw [g1.property]; exact hk), List.getElem?_eq_getElem (by rw [g1.property]; exact hk), hg1_c k hk⟩)
      hcirc_ok
  let merged0 : Array Decic 4#usize := Array.make 4#usize [m0, m1, m2, m3]
  have hq_at21 : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val := fun j => by
    unfold at21; rw [List.getElem?_eq_getElem (by rw [queries.property]; exact j.isLt), Option.getD_some]
    exact (hq_ids j).symm
  obtain ⟨lhs1, rhs1, query_claim, hls_ok, clhs1, crhs1, cqry, hlhs1_v, hrhs1_v, hqry_v⟩ :=
    line_sums_and_cubic_g_refines op_sl0 queries geo0 w21 proj0.line alpha_g merged0 lines
      hop_l hop_w_fl hq_at21 hgeo0_v
      (fun k hk => ⟨w21.val[k]'(by rw [w21.property]; exact hk), List.getElem?_eq_getElem (by rw [w21.property]; exact hk), hw21_c ⟨k, hk⟩⟩)
      hproj0_line alpha0 alpha1 rfl rfl ha0_c ha1_c m0 m1 m2 m3 rfl rfl rfl rfl cm0 cm1 cm2 cm3
  have hbatch_g : ∀ j : Fin 1024,
      batch j =
        (∑ c : Fin 27, absG (g1.val[c.val]'(by rw [g1.property]; change c.val < 30; omega)) *
          algebraMap M G (absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
            rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))) +
        absG (g1.val[27]'(by rw [g1.property]; decide)) * algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt))) +
        absG (g1.val[28]'(by rw [g1.property]; decide)) * algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt))) +
        absG (g1.val[29]'(by rw [g1.property]; decide)) * algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) := fun j => by
    have hbr_j : batchRest pts3 v_joint j =
        pts3.g 0 * algebraMap F G (v_joint (atCol 0 j)) +
        pts3.g 1 * algebraMap F G (v_joint (atCol 1 j)) +
        pts3.g 2 * algebraMap F G (v_joint (atCol 2 j)) := by
      have hbr : ∀ k : Fin 3,
          (∑ r : Fin 1024,
            v_joint (finProdFinEquiv (m := 3) (n := 1024) (k, r)) •
              (pts3.g (groupOf (finProdFinEquiv (m := 3) (n := 1024) (k, r))) *
                Pi.single (M := fun _ => G) (withinCol (finProdFinEquiv (m := 3) (n := 1024) (k, r))) (1 : G) j)) =
            pts3.g k * algebraMap F G (v_joint (atCol k j)) := fun k => by
        rw [Finset.sum_eq_single j]
        · have hat : finProdFinEquiv (m := 3) (n := 1024) (k, j) = atCol k j := by apply Fin.ext; simp [finProdFinEquiv, atCol]; omega
          have hgr : groupOf (atCol k j) = k := by apply Fin.ext; simp [groupOf, atCol]; omega
          have hwc : withinCol (atCol k j) = j := by apply Fin.ext; simp [withinCol, atCol]
          rw [hat, hgr, hwc, Pi.single_eq_same, mul_one, Algebra.smul_def, mul_comm]
        · intro r _ hne
          have hwc : withinCol (finProdFinEquiv (m := 3) (n := 1024) (k, r)) = r := by apply Fin.ext; simp [withinCol, finProdFinEquiv]
          rw [hwc, Pi.single_eq_of_ne (Ne.symm hne), mul_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      unfold batchRest; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 1024)), Fintype.sum_prod_type,
          Fin.sum_univ_three, hbr 0, hbr 1, hbr 2]
    change batchRest pts3 v_joint j + batchBase (mixers e₀ rawP) w_base j = _
    rw [hbr_j, add_comm]
    have hg3_0 := hg1_3 0; have hg3_1 := hg1_3 1; have hg3_2 := hg1_3 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hg3_0 hg3_1 hg3_2
    rw [hg3_0, hg3_1, hg3_2, hh1_v j, hh2_v j, hd_v j]
    have hbb : batchBase (mixers e₀ rawP) w_base j =
        ∑ c : Fin 27, absG (g1.val[c.val]'(by rw [g1.property]; change c.val < 30; omega)) *
          algebraMap M G (absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
            rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt))) := by
      unfold batchBase; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hg1_27 c, hbase_v c j]; simp [IsScalarTower.algebraMap_apply M F G]
    rw [hbb]; ring
  have hm_eq : ∀ k : Fin 4,
      absG (([m0, m1, m2, m3] : List Decic)[k.val]?.getD Decic.ZERO) =
        ∑ j : Fin 21, algebraMap F G (absF (w21.val[j.val]'(by rw [w21.property]; exact j.isLt))) *
          circleChannel (lines j) batch k := fun k => by
    obtain ⟨ck, hck, hval⟩ := hjb_v k
    rw [hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨wi, c0, c1, c2, c3, row0, row1, row2, row3, hwi_e,
      hr0, hc0, hr1, hc1, hr2, hc2, hr3, hc3, _, _, _, _, ha0, ha1, ha2, ha3⟩ :=
      hproj0_circ j j.isLt
    have hlane (l : Lane) := opening_batch_eq_circleLaneEval O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
      salt1 salt2 salt3 lines _ hop_b g1 hg1_0 batch hbatch_g j l
    rw [hlane 0, hlane 1, hlane 2, hlane 3]
    have hwi_eq : wi = w21.val[j.val]'(by rw [w21.property]; exact j.isLt) :=
      Option.some.inj (hwi_e.symm.trans (List.getElem?_eq_getElem (by rw [w21.property]; exact j.isLt)))
    subst hwi_eq
    have hcc := circle_inv_cancel (lines j) batch k
    fin_cases k
    · rw [Option.some.inj (hck.symm.trans hr0), hc0]
      dsimp only; rw [ha0]
      simp only [hadamardG, Fin.val_zero, map_mul, map_inv₀, map_ofNat] at hcc ⊢
      rw [← hcc]; ring
    · rw [Option.some.inj (hck.symm.trans hr1), hc1]
      dsimp only; rw [ha1]
      simp only [hadamardG, Fin.val_one, map_mul, map_inv₀, map_ofNat,
        IsScalarTower.algebraMap_apply M F G] at hcc ⊢
      rw [← hcc]; ring
    · rw [Option.some.inj (hck.symm.trans hr2), hc2]
      dsimp only; rw [ha2]
      simp only [hadamardG, Fin.val_two, map_mul, map_inv₀, map_ofNat,
        IsScalarTower.algebraMap_apply M F G] at hcc ⊢
      rw [← hcc]; ring
    · rw [Option.some.inj (hck.symm.trans hr3), hc3]
      dsimp only; rw [ha3]
      simp only [hadamardG, show (3 : Fin 4).val = 3 from rfl, map_mul, map_inv₀, map_ofNat,
        IsScalarTower.algebraMap_apply M F G] at hcc ⊢
      rw [← hcc]; ring
  have hfolded_V (j : Fin 21) (l : Lane) :
      algebraMap F G (foldedHalfF (ProverRefine2.bytes op_sl0.val) j l 0) +
      algebraMap F G (foldedHalfF (ProverRefine2.bytes op_sl0.val) j l 1) * AdjoinRoot.root (quadratic F) =
      foldedEvalAt q1f ((lines j).1, l) :=
    openingBytes_foldedHalfF_eq O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f salt1 salt2 salt3 lines _ hop_b j l
  have hlhs_eq_rhs : absG lhs1 = absG rhs1 := by
    rw [hlhs1_v, hrhs1_v, ha0_v]
    have h0 := hm_eq 0; have h1 := hm_eq 1; have h2 := hm_eq 2; have h3 := hm_eq 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfolded_V j (lines j).2, List.getElem?_eq_getElem (by rw [w21.property]; exact j.isLt), Option.getD_some]
    have hcub := circle_cubic_eq_folded (lines j) batch pts3.alpha
    have hfe : foldedEvalAt q1f (lines j) =
        ∑ m : Fin 256, foldGVal (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) pts3.alpha false m.val *
          algebraMap M G (Concrete.line (Trial.Domain.node (lines j)) m.val 8) := by
      unfold foldedEvalAt; refine Finset.sum_congr rfl fun m _ => ?_
      rw [foldGVal_eq_reduced pts3 batch m]
    have hpair : ((lines j).1, (lines j).2) = lines j := Prod.mk.eta
    rw [hpair, hfe, ← hcub]; ring
  have hne_false : core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1 = Result.ok false :=
    decic_ne_false_of_absG_eq clhs1 crhs1 hlhs_eq_rhs
  have hqry_eq : absG query_claim = claimsNK pts5 z e₀ rawP vRest 1 := by
    dsimp only at hqry_v
    rw [hqry_v, ha1_v]
    unfold claimsNK Wire.dot64
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← Fin.sum_univ_eq_sum_range (n := 64)]
    have hsum_swap :
        (∑ j : Fin 64, Wire.foldedMessage vRest j.val * Wire.queryWeight z e₀ rawP j.val) =
        ∑ k : Fin 21, algebraMap F G (scalar e₀ rawP 222 ^ k.val) *
          ∑ j : Fin 64, Wire.foldedMessage vRest j.val *
            algebraMap M G (Concrete.line (V2.Sound.Geom.zNode (lines k).1) j.val 6) := by
      have h1 : (∑ j : Fin 64, Wire.foldedMessage vRest j.val * Wire.queryWeight z e₀ rawP j.val) =
          ∑ j : Fin 64, ∑ k : Fin 21, Wire.foldedMessage vRest j.val *
            (algebraMap F G (scalar e₀ rawP 222 ^ k.val) *
              algebraMap M G (Concrete.line (replayNode (Exchange.line (lines k)).val) j.val 6)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← qry0_eq_queryWeight z e₀ rawP lines hlines j.val, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [replayNode_eq_zNode (lines k)]; ring
    rw [hsum_swap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.getElem?_eq_getElem (by rw [w21.property]; exact k.isLt), Option.getD_some, hw21_v k, hrho_v]
    have hv0 := hfolded_V k 0; have hv1 := hfolded_V k 1; have hv2 := hfolded_V k 2; have hv3 := hfolded_V k 3
    rw [hv0, hv1, hv2, hv3]
    have hli := line_inv_cancel (lines k) q1f
    dsimp only at hli
    have hlc := line_cubic_eq_final_msg (lines k).1 q1f pts3.beta
    have hfm_k : ∀ m : Fin 64,
        foldGVal (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) pts3.beta false m.val = Wire.foldedMessage vRest m.val := fun m => by
      have h := foldGVal_reduced_eq_foldedMessage_nk pts5 batch m
      rw [hpts3_eq, hβ_eq] at h
      exact h
    simp_rw [hfm_k] at hlc
    rw [← hlc, ← hli.1, ← hli.2.1, ← hli.2.2.1, ← hli.2.2.2]
  exact ⟨hints0, geo0, w21, proj0, merged0, lhs1, rhs1, query_claim,
    hhints0_ok, hgeo0_ok, hgeo0_v, hw21_ok, hproj0_ok,
    foldedLeavesCanon_of_wordsOK op_sl0 hop_l hop_w_fl,
    hjb_ok, hls_ok, hne_false, cqry, hqry_eq⟩

/-! ### 5. Headline Stage-4 exact refinement (`materials15_exact_nk`) -/

theorem materials15_exact_nk {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : DigestSpec inst hash (V2.Coupling.block ∘ H))
    (htr : TryReserveExactSpec) (hie : ResultIsErrSpec) (hopt : OptionTrySpec)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn a.bytes.bytes)
    (hterm : TerminalF5W24SpecNK pub (ArithCommitLogNK.terminalNK a.statement))
    (t : IOP.Witness M) (ht : normalNK t) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (W : Coins) (hW : W = permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (q_samp : Sound.Sample) (hq : chooseSet (challenges (replies L i)).1.2 = some q_samp)
    (hverd : verdict12 e₀ L i = .inr (some (challenges (replies L i))))
    (prefix_with_nodes : Slice U8) (hp_len : prefix_with_nodes.val.length = 64472)
    (hp_bytes : ProverRefine2.bytes prefix_with_nodes.val =
      Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ Wire.folding L i ++
      (List.ofFn (Wire.opening L i)).flatten ++
      Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307) :
    ∃ out : alloc.vec.Vec U8,
      AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5 inst pub prefix_with_nodes hash =
        Result.ok (core.result.Result.Ok out) ∧
      ProverRefine2.bytes out.val = Wire.encode (release L i q_samp) i := by
  let req : Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
  let rawP := replies L i
  let z := challenges rawP
  let pts := Wire.points e₀ z
  let pts5 := pointsNK e₀ z
  have hpts5_to : pts5 = toPoints5 pts := pointsNK_eq_toPoints5' z
  have hpts3_eq : pts3of5 pts5 = pts := pts3of5_pointsNK' z
  have hpts5_x : pts5.x = pts.x := by rw [hpts5_to]; rfl
  have hpts5_t : pts5.t = pts.t := by rw [hpts5_to]; rfl
  have hpts5_kap : pts5.kappa = pts.kappa := by rw [hpts5_to]; rfl
  have hpts5_a : pts5.alpha = pts.alpha := by rw [hpts5_to]; rfl
  have hpts5_b : pts5.beta = pts.beta := by rw [hpts5_to]; rfl
  let d := W.expansion i
  let act := actOf (X d) (copyCh e₀ rawP)
  let v_joint := jointVecNK e₀ d act
  let w_base := V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t
  let b_full := V2.ZK5.Concrete.full pts5 w_base
  let y1 := (jointMatrixNK pts5).mulVecLin v_joint
  let batch : Fin 1024 → G := batchRest pts v_joint + batchBase (mixers e₀ rawP) w_base
  let vRest := (unrestrictedNK pts5).mulVecLin batch
  let q1f : Fin 256 → G := reduced pts batch
  let lines : Fin 21 → Line₁ := Wire.indices L i
  let O := V2.Coupling.block ∘ H
  obtain ⟨base_coeffs, h1_coeffs, h2_coeffs, d_coeffs, q1_sl, c0_6, c1_6, fm_vec, hq1_len, hfm_len,
    hbase_v, hh1_v, hh2_v, hd_v, hq1_v, hc0_c, hc0_v, hc1_c, hc1_v, hfm_c, hfm_v⟩ :=
    mk_model_arrays_nk w_base v_joint q1f vRest
  have hc1_cols : ∀ c j, c1Col32 base_coeffs d_coeffs c j = (realArithNK e₀ a t actOf).first d c j := by
    intro c j; rw [realArithNK_first_eq]; unfold c1Col32
    by_cases hc : c.val < 27
    · rw [dite_eq_left hc, dite_eq_left hc]; exact hbase_v ⟨c.val, hc⟩ j
    · rw [dite_eq_right hc, dite_eq_right hc]
      have hface : coeffs (face (jointVecNK e₀ d 0) 2 ⟨c.val - 27, by omega⟩) 0 j =
          coeffs (face v_joint 2 ⟨c.val - 27, by omega⟩) 0 j := by
        rw [faceBlock2IndepNK e₀ d act]
      rw [hface]; unfold coeffs face; simp only [Equiv.apply_symm_apply]
      rw [← hd_v j]
      change absM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[c.val - 27]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; change c.val - 27 < 5; omega)) =
        Payload.quinticBasis (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) ⟨c.val - 27, by omega⟩
      exact (quinticBasis_absF _ ⟨c.val - 27, by omega⟩).symm
  have hc2_cols : ∀ c j, c2Col10 h1_coeffs h2_coeffs c j = (realArithNK e₀ a t actOf).second d rawP c j := by
    intro c j; rw [realArithNK_second_eq]; unfold c2Col10 coeffs face; simp only [Equiv.apply_symm_apply]
    by_cases hc5 : c.val < 5
    · rw [dite_eq_left hc5]
      have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
      have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val, hc5⟩ := Fin.ext (by dsimp; omega)
      have h1v := hh1_v j; dsimp only [v_joint, act] at h1v
      rw [hdiv, hmod, ← h1v]
      change absM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[c.val]'(by
        rw [(h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).property]; exact hc5)) =
        Payload.quinticBasis (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt))) ⟨c.val, hc5⟩
      exact (quinticBasis_absF _ ⟨c.val, hc5⟩).symm
    · rw [dite_eq_right hc5]
      have hdiv : (⟨c.val / 5, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
      have hmod : (⟨c.val % 5, by omega⟩ : Fin 5) = ⟨c.val - 5, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2v := hh2_v j; dsimp only [v_joint, act] at h2v
      rw [hdiv, hmod, ← h2v]
      change absM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[c.val - 5]'(by
        rw [(h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).property]; change c.val - 5 < 5; omega)) =
        Payload.quinticBasis (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt))) ⟨c.val - 5, by omega⟩
      exact (quinticBasis_absF _ ⟨c.val - 5, by omega⟩).symm
  -- Model folding bytes & row30..34 frame equalities
  let ob30_bytes : Bytes := Online.body req W L i 30 1800
  have hob30_len_b : ob30_bytes.length = 1800 := by
    unfold ob30_bytes Online.body Online.words
    rw [ite_eq_right (by decide : 30 ≠ 4), ite_eq_right (by decide : 30 ≠ 31), ite_eq_right (by decide : 30 ≠ 33)]
    exact (Online.Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
  let sl30 : Slice U8 := Slice.from (ob30_bytes.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)))
    (by rw [List.length_map, hob30_len_b]; exact usize_max_ge_nk' 1800 (by decide))
  have hsl30_l : sl30.val.length = 1800 := by dsimp only [sl30]; rw [Slice.from_val, List.length_map, hob30_len_b]
  have hsl30_b : ProverRefine2.bytes sl30.val = ob30_bytes := by
    dsimp only [sl30]; rw [Slice.from_val, ProverRefine2.bytes, List.map_map]
    exact List.map_id'' (fun b => by simp [ProverRefine2.byte]) _
  let sl31 : Slice U8 := Slice.from (List.replicate 40 0#u8) (by rw [List.length_replicate]; exact usize_max_ge_nk' 40 (by decide))
  have hsl31_l : sl31.val.length = 40 := by dsimp only [sl31]; rw [Slice.from_val, List.length_replicate]
  have hsl31_b : ProverRefine2.bytes sl31.val = List.replicate 40 0 := by
    dsimp only [sl31]; rw [Slice.from_val, ProverRefine2.bytes, List.map_replicate]; rfl
  let c0_b_list : Bytes := (c0_6.val.map decicBytes).flatten
  have hc0_flat_len : c0_b_list.length = 240 := by
    unfold c0_b_list; rw [List.length_flatten]
    have h40 : (c0_6.val.map decicBytes).map List.length = List.replicate 6 40 := by
      apply List.ext_getElem (by simp [c0_6.property])
      intro k hk1 _; simp only [List.getElem_map, List.getElem_replicate]; unfold decicBytes quinticBytes le32; simp
    rw [h40, List.sum_replicate]; decide
  let sl32 : Slice U8 := Slice.from (c0_b_list.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)))
    (by rw [List.length_map, hc0_flat_len]; exact usize_max_ge_nk' 240 (by decide))
  have hsl32_l : sl32.val.length = 240 := by dsimp only [sl32]; rw [Slice.from_val, List.length_map, hc0_flat_len]
  have hsl32_b : ProverRefine2.bytes sl32.val = c0_b_list := by
    dsimp only [sl32]; rw [Slice.from_val, ProverRefine2.bytes, List.map_map]
    exact List.map_id'' (fun b => by simp [ProverRefine2.byte]) _
  let folded_root : Block :=
    fullMerkleLayer O (foldedLeafDigest O (rowBlk H a.bytes s i 9) (foldedCol10 q1_sl hq1_len)) 21 0
  let p33_list : Bytes := octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten
  have hc1_flat_len : (c1_6.val.map decicBytes).flatten.length = 240 := by
    rw [List.length_flatten]
    have h40 : (c1_6.val.map decicBytes).map List.length = List.replicate 6 40 := by
      apply List.ext_getElem (by simp [c1_6.property])
      intro k hk1 _; simp only [List.getElem_map, List.getElem_replicate]; unfold decicBytes quinticBytes le32; simp
    rw [h40, List.sum_replicate]; decide
  have hp33_flat_len : p33_list.length = 272 := by
    unfold p33_list; rw [List.length_append, hc1_flat_len]; simp [octets]
  let sl33 : Slice U8 := Slice.from (p33_list.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)))
    (by rw [List.length_map, hp33_flat_len]; exact usize_max_ge_nk' 272 (by decide))
  have hsl33_l : sl33.val.length = 272 := by dsimp only [sl33]; rw [Slice.from_val, List.length_map, hp33_flat_len]
  have hsl33_b : ProverRefine2.bytes sl33.val = p33_list := by
    dsimp only [sl33]; rw [Slice.from_val, ProverRefine2.bytes, List.map_map]
    exact List.map_id'' (fun b => by simp [ProverRefine2.byte]) _
  let fm_list : Bytes := (fm_vec.val.map decicBytes).flatten
  have hfm_flat_len : fm_list.length = 2560 := by
    unfold fm_list; rw [List.length_flatten]
    have h40 : (fm_vec.val.map decicBytes).map List.length = List.replicate 64 40 := by
      apply List.ext_getElem (by simp [hfm_len])
      intro k hk1 _; simp only [List.getElem_map, List.getElem_replicate]; unfold decicBytes quinticBytes le32; simp
    rw [h40, List.sum_replicate]; decide
  let sl34 : Slice U8 := Slice.from (fm_list.map (fun b => UScalar.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)))
    (by rw [List.length_map, hfm_flat_len]; exact usize_max_ge_nk' 2560 (by decide))
  have hsl34_l : sl34.val.length = 2560 := by dsimp only [sl34]; rw [Slice.from_val, List.length_map, hfm_flat_len]
  have hsl34_b : ProverRefine2.bytes sl34.val = fm_list := by
    dsimp only [sl34]; rw [Slice.from_val, ProverRefine2.bytes, List.map_map]
    exact List.map_id'' (fun b => by simp [ProverRefine2.byte]) _
  have hrow30 := row30_eq_log_nk H a t actOf hv W i L hL hlive hcirc sl30 hsl30_l hsl30_b (Array.repeat 30#usize Decic.ZERO)
  have hrow31 := row31_eq_log_nk H a t actOf hv W i L hL hlive hcirc sl31 hsl31_l hsl31_b
  have hrow32 := row32_eq_log_nk H a t actOf hv W i L hL hlive hcirc c0_6 hc0_c
    (fun k => by rw [hc0_v k, hpts3_eq]) sl32 hsl32_l hsl32_b
  have hrow33 := folded_tree_and_row33_eq_log_nk H a t actOf hv s i W hW L hL hlive hcirc q1_sl hq1_len
    (fun j => by rw [hq1_v j, hpts3_eq]) c1_6 hc1_c
    (fun k => by rw [hc1_v k, hpts3_eq]) sl33 hsl33_l hsl33_b
  have hrow34 := row34_and_scan_eq_log_nk H a t actOf hv W i L hL hlive hcirc fm_vec hfm_len hfm_c
    (fun j => by rw [hfm_v j, hpts3_eq]) sl34 hsl34_l hsl34_b
  have hfold_exp : Wire.folding L i =
      ob30_bytes ++ List.replicate 40 0 ++ (c0_6.val.map decicBytes).flatten ++
      (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) ++ (fm_vec.val.map decicBytes).flatten := by
    have hf := folding_bytes_eq_wire L i ob30_bytes (List.replicate 40 0) (c0_6.val.map decicBytes).flatten
      (octets (value folded_root)) (c1_6.val.map decicBytes).flatten (fm_vec.val.map decicBytes).flatten
      (hsl30_b.symm.trans hrow30.2.2.1) (hsl31_b.symm.trans hrow31.2.1) (hsl32_b.symm.trans hrow32.2.1)
      (hsl33_b.symm.trans hrow33.2.2.2.2.1) (hsl34_b.symm.trans hrow34.2.1)
    rw [← hf]
    simp only [List.append_assoc]
  have hop_all := openingBytes_and_missing_eq_wire_nk H a s i t actOf hv W hW L hL hlive hcirc
    base_coeffs h1_coeffs h2_coeffs d_coeffs q1_sl hq1_len hc1_cols hc2_cols
    (fun j => by rw [hq1_v j, hpts3_eq])
  have hop_flat : (List.ofFn (Wire.opening L i)).flatten =
      (List.ofFn fun j : Fin 21 =>
        openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
          (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
          (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten := by
    apply congrArg List.flatten; apply congrArg List.ofFn; funext j
    have hq_fn : (fun k : Fin 256 => absG (q1_sl.val[k.val]'(by rw [hq1_len]; exact k.isLt))) = q1f := funext hq1_v
    rw [← hq_fn]; exact (hop_all.1 j).symm
  -- Extract canonical slices directly from `prefix_with_nodes`
  obtain ⟨hsem_len_m, hr27_helper⟩ := wire_semantic_len_and_r27_nk H a t actOf hv W i L hL hlive
  obtain ⟨sem_sl0, _, hsem_sl0_v, hsem_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 16#usize 8040#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨ood_sl0, _, hood_sl0_v, hood_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 8040#usize 9840#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨inact_sl0, _, hinact_sl0_v, hinact_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 9840#usize 9880#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨r0_sl0, _, hr0_sl0_v, hr0_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 9880#usize 10120#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨r1f_sl0, _, hr1f_sl0_v, hr1f_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 10120#usize 10392#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨r1_sl0, _, hr1_sl0_v, hr1_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 10152#usize 10392#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨fm_sl0, _, hfm_sl0_v, hfm_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 10392#usize 12952#usize (by decide) (by rw [hp_len]; decide)
  obtain ⟨op_sl0, _, hop_sl0_v, hop_sl0_l⟩ := slice_range_ok_nk' prefix_with_nodes 12952#usize 32440#usize (by decide) (by rw [hp_len]; decide)
  have hhdr16 : Wire.headerBytes.length = 16 := by unfold Wire.headerBytes; decide
  have hsem8024 : (octets (root L i 0) ++ Wire.semantic L i).length = 8024 := by
    rw [List.length_append, hsem_len_m]; simp [octets]
  have hpre8040 : (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i).length = 8040 := by
    rw [List.append_assoc, List.length_append, hhdr16, hsem8024]
  let tail_op : Bytes := (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307
  have hsem_sl0_b : ProverRefine2.bytes sem_sl0.val = octets (root L i 0) ++ Wire.semantic L i := by
    rw [hsem_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 16 8040 Wire.headerBytes
      (octets (root L i 0) ++ Wire.semantic L i) (Wire.folding L i ++ tail_op)
      (by rw [hp_bytes]; simp only [tail_op, List.append_assoc]) hhdr16 hsem8024
  have hood_sl0_b : ProverRefine2.bytes ood_sl0.val = ob30_bytes := by
    rw [hood_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 8040 9840
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i) ob30_bytes
      (List.replicate 40 0 ++ (c0_6.val.map decicBytes).flatten ++
        (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) ++ (fm_vec.val.map decicBytes).flatten ++ tail_op)
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc]) hpre8040 hob30_len_b
  have hinact_sl0_b : ProverRefine2.bytes inact_sl0.val = List.replicate 40 0 := by
    rw [hinact_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 9840 9880
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes) (List.replicate 40 0)
      ((c0_6.val.map decicBytes).flatten ++
        (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) ++ (fm_vec.val.map decicBytes).flatten ++ tail_op)
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc])
      (by rw [List.length_append, hpre8040, hob30_len_b]) (by simp)
  have hr0_sl0_b : ProverRefine2.bytes r0_sl0.val = (c0_6.val.map decicBytes).flatten := by
    rw [hr0_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 9880 10120
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes ++ List.replicate 40 0)
      (c0_6.val.map decicBytes).flatten
      ((octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) ++ (fm_vec.val.map decicBytes).flatten ++ tail_op)
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc])
      (by rw [List.length_append, List.length_append, hpre8040, hob30_len_b, List.length_replicate]) hc0_flat_len
  have hr1f_sl0_b : ProverRefine2.bytes r1f_sl0.val = octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten := by
    rw [hr1f_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 10120 10392
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes ++ List.replicate 40 0 ++
        (c0_6.val.map decicBytes).flatten)
      (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten)
      ((fm_vec.val.map decicBytes).flatten ++ tail_op)
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc])
      (by rw [List.length_append, List.length_append, List.length_append, hpre8040, hob30_len_b, List.length_replicate, hc0_flat_len])
      hp33_flat_len
  have hr1_sl0_b : ProverRefine2.bytes r1_sl0.val = (c1_6.val.map decicBytes).flatten := by
    rw [hr1_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 10152 10392
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes ++ List.replicate 40 0 ++
        (c0_6.val.map decicBytes).flatten ++ octets (value folded_root))
      (c1_6.val.map decicBytes).flatten
      ((fm_vec.val.map decicBytes).flatten ++ tail_op)
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc])
      (by rw [List.length_append, List.length_append, List.length_append, List.length_append,
              hpre8040, hob30_len_b, List.length_replicate, hc0_flat_len]; simp [octets])
      hc1_flat_len
  have hfm_sl0_b : ProverRefine2.bytes fm_sl0.val = (fm_vec.val.map decicBytes).flatten := by
    rw [hfm_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 10392 12952
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes ++ List.replicate 40 0 ++
        (c0_6.val.map decicBytes).flatten ++ (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten))
      (fm_vec.val.map decicBytes).flatten tail_op
      (by rw [hp_bytes, hfold_exp]; simp only [tail_op, List.append_assoc])
      (by rw [List.length_append, List.length_append, List.length_append, List.length_append,
              hpre8040, hob30_len_b, List.length_replicate, hc0_flat_len, hp33_flat_len])
      hfm_flat_len
  have hop_len_m : ((List.ofFn (Wire.opening L i)).flatten).length = 19488 := by
    rw [hop_flat]
    refine Online.Wire.lengthOf _ 928 (fun j => ?_)
    unfold openingBytes
    rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append]
    have h1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).length = 512 := by
      unfold c1LeafBytes; exact List.length_ofFn
    have h2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).length = 160 := by
      unfold c2LeafBytes; exact List.length_ofFn
    have hfl : ((List.ofFn fun s : Fin 4 =>
        let evalG : G := ∑ k : Fin 256, q1f k *
          algebraMap F G (algebraMap M F (Concrete.line (2 * (Trial.Domain.factored (4 * ((Exchange.line (lines j)).val / 4) + s.val)).1 ^ 2 - 1) k.val 8))
        (List.ofFn fun m : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 m).val).flatten ++
        (List.ofFn fun m : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 m).val).flatten).flatten).length = 160 :=
      Online.Wire.lengthOf _ 40 (fun _ => by simp [le32])
    rw [h1, h2, hfl]; simp [octets]
  have hop_sl0_b : ProverRefine2.bytes op_sl0.val = (List.ofFn (Wire.opening L i)).flatten := by
    rw [hop_sl0_v]
    exact slice_bytes_segment_nk' prefix_with_nodes.val 12952 32440
      (Wire.headerBytes ++ octets (root L i 0) ++ Wire.semantic L i ++ ob30_bytes ++ List.replicate 40 0 ++
        (c0_6.val.map decicBytes).flatten ++ (octets (value folded_root) ++ (c1_6.val.map decicBytes).flatten) ++
        (fm_vec.val.map decicBytes).flatten)
      (List.ofFn (Wire.opening L i)).flatten
      (Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307)
      (by rw [hp_bytes, hfold_exp]; simp only [List.append_assoc])
      (by rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append,
              hpre8040, hob30_len_b, List.length_replicate, hc0_flat_len, hp33_flat_len, hfm_flat_len])
      hop_len_m
  -- Semantic prefix + OOD + TranscriptF5 rows 30..35 + batch claim
  have hW_exp : W.expansion i = layoutNK (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)) := by
    rw [hW]; unfold permSeed; rfl
  obtain ⟨alpha_pt, vals120, data27, hrs_ok, hα_c, hα_v, hdata27_b, hdec120⟩ :=
    read_state_f5_with_slices_exact_nk inst hash H hO htr pub pub_bytes a s i hpub hpub_bytes hterm t ht actOf hv
      W hW_exp L hL hlive sem_sl0 hsem_sl0_l hsem_sl0_b
  obtain ⟨hr27_ok, hr27_b, hd27_eq⟩ := hr27_helper sem_sl0 hsem_sl0_l hsem_sl0_b
  let r27_sl : Slice U8 := sem_sl0.drop 5619#usize
  let r27_vec : alloc.vec.Vec U8 := alloc.vec.Vec.from r27_sl.val r27_sl.property
  have hr27_deref : alloc.vec.Vec.deref r27_vec = r27_sl :=
    Aeneas.Std.Slice.ext _ _ (by rw [V2.ProverRefine4.vec_deref_val_w]; exact alloc.vec.Vec.from_val _ _)
  have hood_model := sample_ood_eq_modelNK inst hash H hO hopt a i t actOf hv W L hL hlive r27_vec (by rw [hr27_deref]; exact hd27_eq)
  obtain ⟨o_ood, hood_ok⟩ : ∃ o_ood, f5w24_verify.sample_ood_f_simul inst (V2.Coupling.block (rawP 81)) r27_sl hash = Result.ok o_ood := by
    rcases sample_ood_f_simul_refines inst hash O hO hopt (V2.Coupling.block (rawP 81)) r27_sl with
      ⟨_, h⟩ | ⟨_, _, _, ⟨_, h⟩ | ⟨_, _, _, ⟨_, h⟩ | ⟨_, _, _, h⟩⟩⟩
    · exact ⟨none, h⟩
    · exact ⟨none, h⟩
    · exact ⟨none, h⟩
    · exact ⟨_, h⟩
  rcases o_ood with _ | ⟨z_pts, st131⟩
  · exact absurd (hood_model.1.mp (by rw [hr27_deref]; exact hood_ok)) hcirc
  have hz_len3 : z_pts.val.length = 3 := z_pts.property
  let z0 := z_pts.val[0]'(by omega); let z1 := z_pts.val[1]'(by omega); let z2 := z_pts.val[2]'(by omega)
  have hz_mk : z_pts = Array.make 3#usize [z0, z1, z2] := by
    apply Aeneas.Std.Array.ext
    match hl : z_pts.val with
    | [a0, a1, a2] => simp [z0, z1, z2, hl, Array.make]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hl] at hz_len3
  rw [hz_mk] at hood_ok
  obtain ⟨_, hst131, hon0, hon1, hon2⟩ := hood_model.2 z0 z1 z2 st131 (by rw [hr27_deref]; exact hood_ok)
  subst hst131
  have hst_new : TranscriptF5.new inst hash (V2.Coupling.block (rawP 131)) transport.Variant.S2 =
      Result.ok { state := V2.Coupling.block (rawP 132), hash } := by
    have h1 := transcript_new_refines inst hash (V2.Coupling.block ∘ H) hO (V2.Coupling.block (replies L i 131))
    rw [h1, hrow30.1]
  have hkey_eq : ∀ (st : Block) (tag : U8) (s₁ s₂ : Slice U8),
      ProverRefine2.bytes s₁.val = ProverRefine2.bytes s₂.val →
      transcriptAbsorbKey st tag s₁ = transcriptAbsorbKey st tag s₂ := fun st tag s₁ s₂ hb => by
    unfold transcriptAbsorbKey transcriptFrame
    have hlen : s₁.val.length = s₂.val.length := by
      have h1 := congrArg List.length hb; simpa [ProverRefine2.bytes] using h1
    rw [hlen, hb]
  obtain ⟨g1, hg1_ok, hg1_inv⟩ := transcript_sample_affine_g_refines inst O ⟨V2.Coupling.block (rawP 132), hash⟩ hO 30#u8 ood_sl0 (by rw [hood_sl0_l]; decide)
  have hd30_eq : O (transcriptAbsorbKey (V2.Coupling.block (rawP 132)) 30#u8 ood_sl0) = V2.Coupling.block (rawP 133) := by
    rw [hkey_eq _ _ ood_sl0 sl30 (hood_sl0_b.trans hsl30_b.symm), ← hrow30.1]; exact hrow30.2.1
  have hst192 : O (octets (value (O (transcriptAbsorbKey (V2.Coupling.block (rawP 132)) 30#u8 ood_sl0))) ++ [2]) = V2.Coupling.block (rawP 192) := by
    rw [hd30_eq, ← hrow30.2.1]; exact hrow30.2.2.2.1
  rw [hst192] at hg1_ok; rw [hd30_eq] at hg1_inv
  have hg1_vals := (row30_eq_log_nk H a t actOf hv W i L hL hlive hcirc sl30 hsl30_l hsl30_b g1).2.2.2.2 (by rw [hrow30.2.1]; exact hg1_inv)
  have hg1_c : ∀ k (hk : k < 30), CanonG (g1.val[k]'(by rw [g1.property]; exact hk)) := fun k hk => by
    obtain ⟨gv, hgv, hgc, _⟩ := hg1_inv k hk
    have hge : g1.val[k]'(by rw [g1.property]; exact hk) = gv :=
      Option.some.inj ((List.getElem?_eq_getElem (by rw [g1.property]; exact hk)).symm.trans hgv)
    rw [hge]; exact hgc
  have hg1_0 : absG (g1.val[0]'(by rw [g1.property]; decide)) = 1 := by
    obtain ⟨gv, hgv, _, hga⟩ := hg1_inv 0 (by decide)
    have hge : g1.val[0]'(by rw [g1.property]; decide) = gv :=
      Option.some.inj ((List.getElem?_eq_getElem (by rw [g1.property]; decide)).symm.trans hgv)
    rw [hge]; unfold affineWeight at hga; simpa using hga
  obtain ⟨kappa, hkap_ok, hkap_c, hkap_a0⟩ := transcript_scalar_f_refines inst O ⟨V2.Coupling.block (rawP 192), hash⟩ hO 31#u8 inact_sl0 (by rw [hinact_sl0_l]; decide)
  have hd31_eq : O (transcriptAbsorbKey (V2.Coupling.block (rawP 192)) 31#u8 inact_sl0) = V2.Coupling.block (rawP 193) := by
    rw [hkey_eq _ _ inact_sl0 sl31 (hinact_sl0_b.trans hsl31_b.symm)]; exact hrow31.1
  have hkap_v : absF kappa = pts.kappa := by rw [hkap_a0, hd31_eq, ← hrow31.1]; exact hrow31.2.2.1
  have hkap_v5 : absF kappa = pts5.kappa := hkap_v.trans hpts5_kap.symm
  rw [show O (octets (value (O (transcriptAbsorbKey (V2.Coupling.block (rawP 192)) 31#u8 inact_sl0))) ++ [2]) = V2.Coupling.block (rawP 195) by
    rw [hd31_eq, ← hrow31.1]; exact hrow31.2.2.2] at hkap_ok
  obtain ⟨alpha0, ha0_ok, ha0_c, ha0_a0⟩ := transcript_scalar_g_refines inst O ⟨V2.Coupling.block (rawP 195), hash⟩ hO 32#u8 r0_sl0 (by rw [hr0_sl0_l]; decide)
  have hd32_eq : O (transcriptAbsorbKey (V2.Coupling.block (rawP 195)) 32#u8 r0_sl0) = V2.Coupling.block (rawP 196) := by
    rw [hkey_eq _ _ r0_sl0 sl32 (hr0_sl0_b.trans hsl32_b.symm)]; exact hrow32.1
  have ha0_v : absG alpha0 = pts.alpha := by
    rw [ha0_a0, hd32_eq, ← hrow32.1]
    simpa only [pairedCoin, mul_comm, AdjoinRoot.algebraMap_eq] using hrow32.2.2.1
  have ha0_v5 : absG alpha0 = pts5.alpha := ha0_v.trans hpts5_a.symm
  rw [show O (octets (value (O (transcriptAbsorbKey (V2.Coupling.block (rawP 195)) 32#u8 r0_sl0))) ++ [2]) = V2.Coupling.block (rawP 199) by
    rw [hd32_eq, ← hrow32.1]; exact hrow32.2.2.2] at ha0_ok
  obtain ⟨alpha1, ha1_ok, ha1_c, ha1_a0⟩ := transcript_scalar_g_refines inst O ⟨V2.Coupling.block (rawP 199), hash⟩ hO 33#u8 r1f_sl0 (by rw [hr1f_sl0_l]; decide)
  have hd33_eq : O (transcriptAbsorbKey (V2.Coupling.block (rawP 199)) 33#u8 r1f_sl0) = V2.Coupling.block (rawP 200) := by
    rw [hkey_eq _ _ r1f_sl0 sl33 (hr1f_sl0_b.trans hsl33_b.symm)]; exact hrow33.2.2.2.1
  have ha1_v : absG alpha1 = pts.beta := by
    rw [ha1_a0, hd33_eq, ← hrow33.2.2.2.1]
    simpa only [pairedCoin, mul_comm, AdjoinRoot.algebraMap_eq] using hrow33.2.2.2.2.2.1
  have ha1_v5 : absG alpha1 = pts5.beta := ha1_v.trans hpts5_b.symm
  rw [show O (octets (value (O (transcriptAbsorbKey (V2.Coupling.block (rawP 199)) 33#u8 r1f_sl0))) ++ [2]) = V2.Coupling.block (rawP 203) by
    rw [hd33_eq, ← hrow33.2.2.2.1]; exact hrow33.2.2.2.2.2.2] at ha1_ok
  have hd34_eq : O (transcriptAbsorbKey (V2.Coupling.block (rawP 203)) 34#u8 fm_sl0) = V2.Coupling.block (rawP 204) := by
    rw [hkey_eq _ _ fm_sl0 sl34 (hfm_sl0_b.trans hsl34_b.symm)]; exact hrow34.1
  have hscan34 : ∃ hlen : (scanList 64 (queryOutputs (V2.Coupling.block ∘ H) 8 (V2.Coupling.block (replies L i 204))) []).length = 21,
      ∀ j : Fin 21, ((scanList 64 (queryOutputs (V2.Coupling.block ∘ H) 8 (V2.Coupling.block (replies L i 204))) [])[j.val]'(by rw [hlen]; exact j.isLt)).val =
        (Exchange.line (Wire.indices L i j)).val := by
    have h := hrow34.2.2.2 q_samp hq
    rw [hrow34.1] at h
    exact h
  obtain ⟨queries, t5, t6, rho, hq_ok, _, _, hq_ids_rev, hrho_ok, hrho_c, hrho_v, ht6_st⟩ :=
    queries_stop_and_row35_eq_log_nk inst hash H hO a t actOf hv W i L hL hlive hcirc q_samp hq fm_sl0 hfm_sl0_l hd34_eq hscan34
  have hq_ids : ∀ k : Fin 21, (Exchange.line (lines k)).val = (queries.val[k.val]'(by rw [queries.property]; exact k.isLt)).val :=
    fun k => (hq_ids_rev k).symm
  have hinact_zero_v : inact_sl0.val = List.replicate 40 0#u8 := by
    apply List.ext_getElem; · simp [hinact_sl0_l]
    intro k hk1 _
    have hk40 : k < 40 := by rw [hinact_sl0_l] at hk1; exact hk1
    have hb := congrArg (fun l => l[k]?) hinact_sl0_b
    rw [ProverRefine2.bytes, List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some,
        List.getElem?_replicate, ite_eq_left hk40] at hb
    have hv0 : (inact_sl0.val[k]'hk1).val = 0 := by
      have h2 : (inact_sl0.val[k]'hk1).val % 256 = 0 := by simpa [ProverRefine2.byte] using congrArg UInt8.toNat (Option.some.inj hb)
      have hlt := (inact_sl0.val[k]'hk1).hBounds; change (inact_sl0.val[k]'hk1).val < 256 at hlt; omega
    rw [List.getElem_replicate]; exact UScalar.val_eq_imp _ _ hv0
  obtain ⟨v_inact, hvin_ok, hvin_c, hvin_0⟩ := decic_from_le_bytes_zero inact_sl0 hinact_zero_v
  obtain ⟨claim0, hcl0_ok, hcl0_c, hcl0_v⟩ :=
    batch_claim_eq_dot_dualWeightNK a t ht actOf W L i data27 ood_sl0 vals120 hdec120 hdata27_b hood_sl0_b
      g1 v_inact kappa
      (fun gv hgv => by obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgv; exact hg1_c k (by rw [g1.property] at hk; exact hk))
      hvin_c hkap_c hvin_0 hkap_v hg1_0 hg1_vals.1 hg1_vals.2.1
  -- Relation claim & Query claim via NK modular helpers
  have hcl0_v' : absG claim0 = ∑ j : Fin 1024, batch j * dualWeight_NK (pointsNK e₀ (challenges rawP)) j := by
    have hp3 : pts3of5 (pointsNK e₀ (challenges rawP)) = pts := hpts3_eq
    rw [hp3] at hcl0_v
    exact hcl0_v
  obtain ⟨c_mid, rel_claim, hfr0_ok, hfr1_ok, hrel_c, hrel_eq⟩ :=
    rel_claim_eq_model_nk rawP batch r0_sl0 r1_sl0 hr0_sl0_l hr1_sl0_l c0_6 c1_6 hr0_sl0_b hr1_sl0_b
      hc0_c hc0_v hc1_c hc1_v alpha0 alpha1 claim0 ha0_c ha1_c hcl0_c ha0_v5 ha1_v5 hcl0_v'
  obtain ⟨hints0, geo0, w21, proj0, merged0, lhs1, rhs1, query_claim,
    hhints0_ok, hgeo0_ok, hgeo0_v, hw21_ok, hproj0_ok, hop_fc, hjb_ok, hls_ok, hne_false, cqry, hqry_eq⟩ :=
    query_claim_and_check_eq_model_nk hie O (rowBlk H a.bytes s i 7) (rowBlk H a.bytes s i 8) (rowBlk H a.bytes s i 9)
      rawP lines (fun _ => rfl) w_base v_joint base_coeffs h1_coeffs h2_coeffs d_coeffs
      hbase_v hh1_v hh2_v hd_v op_sl0 hop_sl0_l (hop_sl0_b.trans hop_flat)
      g1 hg1_c hg1_0 hg1_vals.1 hg1_vals.2.1 queries hq_ids rho hrho_c hrho_v alpha0 alpha1 ha0_c ha1_c ha0_v ha1_v
  -- Assemble `VerifierReplaySpecNK` using `ReplayProverNK.from_proof_nk_refines`
  let alpha_g : Array Decic 2#usize := Array.make 2#usize [alpha0, alpha1]
  have hrep : VerifierReplaySpecNK inst pub hash prefix_with_nodes alpha_pt
      (Array.make 3#usize [z0, z1, z2]) kappa rho alpha_g queries (V2.Coupling.block (rawP 223)) rel_claim query_claim := by
    refine ⟨fun buf2 hb2_eq => ?_⟩
    have hb2_len : buf2.val.length = 65372 := by rw [hb2_eq, List.length_append, List.length_replicate, hp_len]
    have hbuf_deref : (alloc.vec.Vec.deref buf2).val = buf2.val := V2.ProverRefine4.vec_deref_val_w buf2
    have htake_pref : ∀ (a b : Usize), a.val ≤ b.val → b.val ≤ 64472 →
        (buf2.val.drop a.val).take (b.val - a.val) = (prefix_with_nodes.val.drop a.val).take (b.val - a.val) := by
      intro a b hab hb
      rw [hb2_eq, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop, hp_len]; omega)]
    obtain ⟨sem_b, hsem_b_ok, hsem_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 16#usize 8040#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hsem_eq : sem_b = sem_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hsem_b_v, hbuf_deref, htake_pref 16#usize 8040#usize (by decide) (by decide), ← hsem_sl0_v])
    rw [hsem_eq] at hsem_b_ok
    obtain ⟨ood_b, hood_b_ok, hood_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 8040#usize 9840#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hood_eq : ood_b = ood_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hood_b_v, hbuf_deref, htake_pref 8040#usize 9840#usize (by decide) (by decide), ← hood_sl0_v])
    rw [hood_eq] at hood_b_ok
    obtain ⟨inact_b, hinact_b_ok, hinact_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 9840#usize 9880#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hinact_eq : inact_b = inact_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hinact_b_v, hbuf_deref, htake_pref 9840#usize 9880#usize (by decide) (by decide), ← hinact_sl0_v])
    rw [hinact_eq] at hinact_b_ok
    obtain ⟨r0_b, hr0_b_ok, hr0_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 9880#usize 10120#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hr0_eq : r0_b = r0_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hr0_b_v, hbuf_deref, htake_pref 9880#usize 10120#usize (by decide) (by decide), ← hr0_sl0_v])
    rw [hr0_eq] at hr0_b_ok
    obtain ⟨r1f_b, hr1f_b_ok, hr1f_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 10120#usize 10392#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hr1f_eq : r1f_b = r1f_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hr1f_b_v, hbuf_deref, htake_pref 10120#usize 10392#usize (by decide) (by decide), ← hr1f_sl0_v])
    rw [hr1f_eq] at hr1f_b_ok
    obtain ⟨fm_b, hfm_b_ok, hfm_b_v, _⟩ := slice_range_ok_nk' (alloc.vec.Vec.deref buf2) 10392#usize 12952#usize (by decide) (by rw [hbuf_deref, hb2_len]; decide)
    have hfm_eq : fm_b = fm_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hfm_b_v, hbuf_deref, htake_pref 10392#usize 12952#usize (by decide) (by decide), ← hfm_sl0_v])
    rw [hfm_eq] at hfm_b_ok
    obtain ⟨op_v, hop_v_ok, hop_v_v, _⟩ := vec_slice_range_ok_nk' buf2 12952#usize 32440#usize (by decide) (by rw [hb2_len]; decide)
    have hop_eq : op_v = op_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hop_v_v, htake_pref 12952#usize 32440#usize (by decide) (by decide), ← hop_sl0_v])
    rw [hop_eq] at hop_v_ok
    obtain ⟨r0_v, hr0_v_ok, hr0_v_v, _⟩ := vec_slice_range_ok_nk' buf2 9880#usize 10120#usize (by decide) (by rw [hb2_len]; decide)
    have hr0_veq : r0_v = r0_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hr0_v_v, htake_pref 9880#usize 10120#usize (by decide) (by decide), ← hr0_sl0_v])
    rw [hr0_veq] at hr0_v_ok
    obtain ⟨r1_v, hr1_v_ok, hr1_v_v, _⟩ := vec_slice_range_ok_nk' buf2 10152#usize 10392#usize (by decide) (by rw [hb2_len]; decide)
    have hr1_veq : r1_v = r1_sl0 := Aeneas.Std.Slice.ext _ _ (by rw [hr1_v_v, htake_pref 10152#usize 10392#usize (by decide) (by decide), ← hr1_sl0_v])
    rw [hr1_veq] at hr1_v_ok
    obtain ⟨arr_r0, arr_r1, hfp_ok⟩ := from_proof_nk_refines inst hash pub buf2 hb2_len
      sem_sl0 ood_sl0 inact_sl0 r0_sl0 r1f_sl0 fm_sl0 r27_sl
      hsem_b_ok hsem_sl0_l hood_b_ok hinact_b_ok hr0_b_ok hr1f_b_ok hfm_b_ok hr27_ok
      alpha_pt vals120 (V2.Coupling.block (rawP 81)) (V2.Coupling.block (rawP 131)) (V2.Coupling.block (rawP 132))
      (V2.Coupling.block (rawP 192)) (V2.Coupling.block (rawP 195)) (V2.Coupling.block (rawP 199))
      (V2.Coupling.block (rawP 203)) (V2.Coupling.block (rawP 223))
      z0 z1 z2 v_inact g1 kappa alpha0 alpha1 queries t5 t6 rho claim0
      hrs_ok hood_ok hvin_ok hst_new hg1_ok hkap_ok ha0_ok ha1_ok hq_ok hrho_ok ht6_st hcl0_ok
    refine ⟨_, g1, hfp_ok, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl0_c, fun hints hhints_ok => ?_⟩
    have hhints_eq : hints = hints0 := by
      have h1 : Result.ok (core.result.Result.Ok hints) = Result.ok (core.result.Result.Ok hints0) :=
        hhints_ok.symm.trans hhints0_ok
      simpa using h1
    subst hhints_eq
    refine ⟨geo0, proj0, merged0, lhs1, rhs1, w21, op_sl0, r0_sl0, r1_sl0, c_mid,
      hgeo0_ok, ?_, hw21_ok, hop_v_ok, hop_fc, hproj0_ok, hjb_ok, hls_ok, hne_false, hr0_v_ok, hfr0_ok, hr1_v_ok, hfr1_ok⟩
    have hgv := hgeo0_v
    unfold GeoValid at hgv
    refine ⟨hgv.2.1, fun k => ?_, fun k => ?_⟩
    · obtain ⟨_, x, _, hx, _, hcx, _⟩ := hgv.2.2 k k.isLt
      have hge : geo0.line_z.val[k.val]'(by rw [hgv.2.1]; exact k.isLt) = x :=
        Option.some.inj ((List.getElem?_eq_getElem (by rw [hgv.2.1]; exact k.isLt)).symm.trans hx)
      rw [hge]; exact hcx
    · obtain ⟨_, x, _, hx, _, _, hax⟩ := hgv.2.2 k k.isLt
      have hge : geo0.line_z.val[k.val]'(by rw [hgv.2.1]; exact k.isLt) = x :=
        Option.some.inj ((List.getElem?_eq_getElem (by rw [hgv.2.1]; exact k.isLt)).symm.trans hx)
      rw [hge, hax, hq_ids k]
  -- Invoke `build_certificate_and_hints_f5_nk_refines` + `row49_and_cert_eq_log_nk` + `publish_encode`
  let zs : Fin 3 → F × F := fun q => ((1 - pts.t q ^ 2) / (pts.t q ^ 2 + 1), 2 * pts.t q / (pts.t q ^ 2 + 1))
  have hzs_eq : ∀ q : Fin 3, zs q = ((1 - pts.t q ^ 2) / (1 + pts.t q ^ 2), 2 * pts.t q / (1 + pts.t q ^ 2)) := fun q => by
    dsimp only [zs]; rw [add_comm (pts.t q ^ 2) 1]
  have hzs_eq5 : ∀ q : Fin 3, zs q = ((1 - pts5.t q ^ 2) / (1 + pts5.t q ^ 2), 2 * pts5.t q / (1 + pts5.t q ^ 2)) := fun q => by
    rw [hpts5_t]; exact hzs_eq q
  have hz_c : ∀ q : Fin 3, CanonF ((Array.make 3#usize [z0, z1, z2]).val[q.val]'(by rw [(Array.make 3#usize [z0, z1, z2]).property]; exact q.isLt)).x ∧
      CanonF ((Array.make 3#usize [z0, z1, z2]).val[q.val]'(by rw [(Array.make 3#usize [z0, z1, z2]).property]; exact q.isLt)).y := fun q => by
    fin_cases q; exact ⟨hon0.1, hon0.2.1⟩; exact ⟨hon1.1, hon1.2.1⟩; exact ⟨hon2.1, hon2.2.1⟩
  have hz_v : ∀ q : Fin 3, (absF ((Array.make 3#usize [z0, z1, z2]).val[q.val]'(by rw [(Array.make 3#usize [z0, z1, z2]).property]; exact q.isLt)).x,
      absF ((Array.make 3#usize [z0, z1, z2]).val[q.val]'(by rw [(Array.make 3#usize [z0, z1, z2]).property]; exact q.isLt)).y) = zs q := fun q => by
    fin_cases q
    · exact Prod.ext (by dsimp [zs]; rw [← hpts5_t]; exact hon0.2.2.1) (by dsimp [zs]; rw [two_mul, ← hpts5_t]; exact hon0.2.2.2)
    · exact Prod.ext (by dsimp [zs]; rw [← hpts5_t]; exact hon1.2.2.1) (by dsimp [zs]; rw [two_mul, ← hpts5_t]; exact hon1.2.2.2)
    · exact Prod.ext (by dsimp [zs]; rw [← hpts5_t]; exact hon2.2.2.1) (by dsimp [zs]; rw [two_mul, ← hpts5_t]; exact hon2.2.2.2)
  let fm_fn : Fin 64 → Decic := fun j => fm_vec.val[j.val]'(by rw [hfm_len]; exact j.isLt)
  have hfm_sl0_v' : fm_sl0.val = (prefix_with_nodes.val.drop 10392).take 2560 := by
    simpa only [UScalar.ofNatCore_val_eq] using hfm_sl0_v
  have hfm_b_64 : ∀ j : Fin 64,
      ProverRefine2.bytes (((prefix_with_nodes.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
        decicBytes (fm_fn j) := fun j => by
    rw [← hfm_sl0_v', bytes_take_l_nk', bytes_drop_l_nk', hfm_sl0_b]
    have hmap : fm_vec.val.map decicBytes = List.ofFn (fun k : Fin 64 => decicBytes (fm_fn k)) := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_ofFn]; exact hfm_len
      · intro n hn1 _; rw [List.getElem_map, List.getElem_ofFn]
    rw [hmap]
    exact cut (fun k : Fin 64 => decicBytes (fm_fn k)) 40 (fun _ => by unfold decicBytes quinticBytes le32; simp) j
  obtain ⟨out, hout_ok, _, hout_bytes⟩ :=
    build_certificate_and_hints_f5_nk_refines inst hash O hO htr hie pub prefix_with_nodes hp_len
      pts zs hzs_eq alpha_pt hα_c hα_v (Array.make 3#usize [z0, z1, z2]) hz_c hz_v
      kappa rho hkap_c hrho_c hkap_v alpha_g (fun k => by fin_cases k; exact ha0_c; exact ha1_c)
      ha0_v ha1_v queries lines hq_ids (V2.Coupling.block (rawP 223)) rel_claim query_claim fm_fn hfm_c hfm_b_64 hrep
  refine ⟨out, hout_ok, ?_⟩
  have hrc := row49_and_cert_eq_log_nk H a t actOf hv W i L hL hlive hcirc q_samp hq hverd rel_claim query_claim hrel_c cqry hrel_eq hqry_eq
  dsimp only at hrc hout_bytes
  have hf0_congr : ∀ j < 64, (if hj : j < 64 then absG (fm_fn ⟨j, hj⟩) else 0) = Wire.foldedMessage vRest j := fun j hj => by
    rw [dite_eq_left hj]; exact hfm_v ⟨j, hj⟩
  have hu0_congr : ∀ j < 64,
      (∑ k : Fin 8, dualRawWeightGNK pts.x zs k.val j pts.alpha pts.beta * algebraMap F G (pts.kappa ^ k.val)) +
      algebraMap F G (RO.reduce sampleBasis (value (O (octets (value (O (octets (value (V2.Coupling.block (rawP 223))) ++
        [0, (160 + 49).toUInt8] ++ le32 80 ++ (decicBytes rel_claim ++ decicBytes query_claim)))) ++ [1])))) *
      (∑ k : Fin 21, algebraMap F G (absF rho ^ k.val) *
        algebraMap M G (Concrete.line (replayNode (Exchange.line (lines k)).val) j 6)) =
      dualVectorNK pts5 z e₀ rawP j := fun j hj => by
    rw [← hpts5_x, ← hpts5_a, ← hpts5_b, ← hpts5_kap,
        rel0_eq_relationWeightNK pts5 zs hzs_eq5 j hj, hrc.2.1, hrho_v,
        qry0_eq_queryWeight z e₀ rawP lines (fun _ => rfl) j]
    rfl
  have htrace_eq := (certSumcheckTrace_congr_nk O _ _ _ _ (V2.Coupling.block (rawP 226)) hf0_congr hu0_congr 6 le_rfl).2.1
  have hrc_cert := hrc.2.2.2
  rw [hrc.2.2.1] at hrc_cert
  dsimp only [O, rawP] at hout_bytes htrace_eq ⊢
  rw [hout_bytes, hrc.2.2.1, htrace_eq]
  dsimp only [vRest, batch, pts5, pts, z, v_joint, w_base, d, act, rawP]
  rw [hrc_cert, hp_bytes, publish_encode i L q_samp hq]
  unfold Wire.encode Wire.hintsAt
  simp only [List.append_assoc]
  rfl

#print axioms materials15_exact_nk
end V2.NKWallet.Join.ArithReplayNK
