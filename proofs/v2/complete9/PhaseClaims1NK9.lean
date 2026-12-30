import complete9.HonestMerkleNK9
import complete9.HonestCoinsNK9
import complete9.HonestAcceptANK9
import complete9.HonestBodiesNK9
import complete9.PhaseClaims0NK9

/-! Phase lemma of the honest acceptance proof. -/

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
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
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
  V2.ZK5.Concrete.full jointMatrixNK unrestrictedNK V2.NKWallet.Mask.RealArithNK.freeMapNK jointVecNK

theorem phase_claims1
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let succ := honest_success pay valid H s i hlive hverd hinj
    let t := honestTrace H L i
    let rawP := replies L i
    let z := challenges rawP
    let pts := Wire.points e₀ z
    let st := Online.stops e₀ rawP
    let x := Wire.encode L i
    let claims := Online.body req W L i 49 80
    let leaves := honestLeaves L i
    let r := Online.attempt bF D₀ pack₀ t log succ leaves
    let c := Sequential.claim D₀ v2Layout t r
    let T := fillScaled v2Layout c.messages leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    let A := Payment.NKCopy.completeAirNK pay.data.toStatement D₀
    let a_in := Wire.statement pay
    let t_w := honestCoeffWitness valid
    let actOf := Helper3NK.rustActOfNK a_in.statement t_w
    let hv_pay := honestValidPaymentRows pay valid
    let ht_norm := honestCoeffWitness_normal valid
    let d_exp := W.expansion i
    let w_base := V2.NKWallet.Mask.RealArithNK.freeMapNK (Wire.Joint.X d_exp) + t_w
    let v_joint := jointVecNK e₀ d_exp (actOf (Wire.Joint.X d_exp) (copyCh e₀ rawP))
    let qBatch : V G 1024 := batchRest pts v_joint + batchBase (Wire.mixers e₀ rawP) w_base
    let vRest := (unrestrictedNK (pointsNK e₀ z)).mulVecLin qBatch
    let b_full := V2.ZK5.Concrete.full (pointsNK e₀ z) w_base
    let y1 := (jointMatrixNK (pointsNK e₀ z)).mulVecLin v_joint
    (residualOrd D₀ mEx r.w ord (IOP.left D₀ mEx T r.w)).eval (IOP.rho D₀ mEx r.w) = 0 ∧
      readG claims 1 = queryClaimOrd D₀ mEx T r.w ord := by
  intro req W L log succ t rawP z pts st x claims leaves r c T ord A a_in t_w actOf hv_pay ht_norm d_exp w_base v_joint qBatch vRest b_full y1
  obtain ⟨hcirc, q, hq⟩ := verdict_inr_some_parts L i hverd
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  have hNodes := honest_nodesOrd pay valid H s i hlive hverd hinj
  have hwq := honest_w_queries pay valid H s i hlive hverd hinj q hq
  have hcoins := honest_coins_eq pay valid H s i hlive hverd hinj
  have hord_k : ∀ k : Fin 21, indexOrd D₀ mEx r.w ord k = Wire.indices L i k := fun k => by
    unfold indexOrd ord
    have h1 := honest_ordOf_eq pay valid H s i hlive hverd hinj q hq k
    dsimp only at h1; cases hwq; exact h1
  -- Set up the prover's honest arithmetic vector `vRest`, `batch`, `q1f`!
  -- Helper: match `bodies t (script log)` for every stage!
  have hbody_eq : ∀ (r_row : ℕ) (sl : Fin 245) (hsl_m : sl ∈ producerSlotList st.scan)
      (hop : operation st sl.val = .absorb r_row) (tag : Bytes) (n : ℕ)
      (hsh : Exchange.shape r_row = some (tag, n)) (har : (stageOf r_row).2 < arity (stageOf r_row).1),
      bodies t (script log) (stageOf r_row).1 (stageOf r_row).2 = Online.body req W L i r_row n :=
    fun r_row sl hsl_m hop tag n hsh har =>
      honest_bodies_eq pay valid H s i hlive hverd hinj r_row sl hsl_m hop tag n hsh har
  -- Match `r.w .affineBatch` at `26, 27, 28` with `pts.g 0, 1, 2`!
  have haff_g : ∀ b : Fin 3, (r.w .affineBatch : Coeff G) ⟨26 + b.val, by omega⟩ = pts.g b := fun b => by
    rw [hcoins.2.2.2.2.2.2.2.1 ⟨26 + b.val, by omega⟩, dif_neg (by simp), pts_g_eq]
    show Concrete.unpack (scalar e₀ rawP (134 + 2 * (26 + b.val)), scalar e₀ rawP (135 + 2 * (26 + b.val))) = _
    rw [show 134 + 2 * (26 + b.val) = 186 + 2 * b.val by omega, show 135 + 2 * (26 + b.val) = 187 + 2 * b.val by omega]
  obtain ⟨hclaims_read, hclaims0⟩ := phase_claims0 pay valid H s i hlive hverd hinj
  have hw0 : Forest.width ((i : Fin 8), (0 : Fin 3)) = 512 := rfl
  have hw1 : Forest.width ((i : Fin 8), (1 : Fin 3)) = 160 := rfl
  have hw2 : Forest.width ((i : Fin 8), (2 : Fin 3)) = 160 := rfl
  have hreqA : req.arithmetic = RealArithInstanceNK.realArithNK e₀ a_in t_w actOf := by unfold req honestReq; rfl
  have hkey : ∀ (tr : Fin 3) (x : Forest.Leaf),
      Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + x.val - 1))) =
        [0x10, Forest.tag (i, tr)] ++ List.ofFn (Online.leafBytes req.arithmetic d_exp rawP (i, tr) x) ++
          octets (W.salt (i, tr) x) := fun tr x => by
    rw [(merkle_node_key_and_reply pay valid H s i hlive hverd tr _).2.1, ofNat_vertex_leaf]
    exact treeKey_leaf req W L (i, tr) x
  -- Compute `Bword` of unscaled `fill v2Layout c.messages leaves` and `T.V` on every `u : Line₁`!
  have hleaf_Bword : ∀ (u : Line₁) (l : Lane),
      Bword D₀ mEx (fill v2Layout c.messages leaves) r.w (u, l) =
        Arith.circleLaneEval u qBatch l := by
    intro u l
    have hc1_leaf : ∀ (c_col : Fin 27),
        (v2Layout.c1 (leaves.first u) l).1 c_col =
          Online.valueAt (Exchange.line u) (coeffs w_base c_col) l.val := fun c_col => by
      have hl := l.isLt; have hc := c_col.isLt
      change (v2Layout.c1 (Wire.keyAt L (.inl ((i, 0), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + (Exchange.line u).val - 1)))) l).1 c_col = _
      rw [hkey 0 (Exchange.line u)]
      show (Payload.word _ (2 + 128 * l.val + 4 * c_col.val) : M) = _
      rw [Nat.add_assoc]
      exact word_leaf_cast _ _ _ _ (by rw [hw0]; omega) (by omega) _ (fun m hm h1 h2 => by
        rw [hreqA]
        exact leafBytes0_coeff e₀ a_in t_w actOf d_exp rawP i (Exchange.line u) c_col m hm l.val (by omega) (by omega))
    have hc1_mask : (v2Layout.c1 (leaves.first u) l).2 =
        V2.Refine.eval5
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 0 (v_joint (atCol 2 j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 1 (v_joint (atCol 2 j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 2 (v_joint (atCol 2 j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 3 (v_joint (atCol 2 j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 4 (v_joint (atCol 2 j))) l.val) := by
      have hl := l.isLt
      change (v2Layout.c1 (Wire.keyAt L (.inl ((i, 0), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + (Exchange.line u).val - 1)))) l).2 = _
      rw [hkey 0 (Exchange.line u)]
      show decodeFAt _ (2 + 128 * l.val + 108) = _
      rw [Nat.add_assoc]
      refine (decodeFAt_leaf _ _ _ (128 * l.val + 108) (by rw [hw0]; omega) (by omega)
        (fun k : Fin 5 => Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj k (v_joint (atCol 2 j))) l.val)
        (fun m hm k h1 h2 => by
          rw [hreqA]
          exact leafBytes0_mask e₀ a_in t_w actOf d_exp rawP i (Exchange.line u) k m hm l.val (by omega) (by omega))).trans ?_
      exact quinticBasis_symm_eq_eval5 _
    have hc2_help : ∀ h_idx : Fin 2, v2Layout.c2 (leaves.second u) l h_idx =
        V2.Refine.eval5
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 0 (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 1 (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 2 (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 3 (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val)
          (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 4 (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val) := fun h_idx => by
      have hl := l.isLt; have hh := h_idx.isLt
      change v2Layout.c2 (Wire.keyAt L (.inl ((i, 1), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + (Exchange.line u).val - 1)))) l h_idx = _
      rw [hkey 1 (Exchange.line u)]
      show decodeFAt _ (2 + 40 * l.val + 20 * h_idx.val) = _
      rw [Nat.add_assoc]
      refine (decodeFAt_leaf _ _ _ (40 * l.val + 20 * h_idx.val) (by rw [hw1]; omega) (by omega)
        (fun k : Fin 5 => Online.valueAt (Exchange.line u)
          (fun j => Concrete.Fibre.Base.proj k (v_joint (atCol ⟨h_idx.val, by omega⟩ j))) l.val)
        (fun m hm k h1 h2 => by
          rw [hreqA]
          exact leafBytes1_val' e₀ a_in t_w actOf d_exp rawP i (Exchange.line u) h_idx k m hm l.val (by omega) (by omega))).trans ?_
      exact quinticBasis_symm_eq_eval5 _
    -- Now combine all 30 columns linearly into `circleLaneEval u qBatch l` (exact same linear algebra as `opening_batch_eq_circleLaneEval`)!
    have hlin_lane : ∀ (f : Fin 30 → Fin 1024 → G) (co : Fin 30 → G),
        (∑ col : Fin 30, co col * Arith.circleLaneEval u (f col) l) =
          Arith.circleLaneEval u (fun j => ∑ col : Fin 30, co col * f col j) l := fun f co => by
      have hch_lin : ∀ k : Fin 4,
          (∑ col : Fin 30, co col * Arith.circleChannel u (f col) k) =
            Arith.circleChannel u (fun j => ∑ col : Fin 30, co col * f col j) k := fun k => by
        unfold Arith.circleChannel; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun col _ => by ring
      have hpull : ∀ (sc : G) (k : Fin 4),
          (∑ col : Fin 30, co col * (sc * Arith.circleChannel u (f col) k)) =
            sc * Arith.circleChannel u (fun j => ∑ col : Fin 30, co col * f col j) k := fun sc k => by
        rw [← hch_lin k, Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      fin_cases l <;>
        simp only [Arith.circleLaneEval, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
          mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hch_lin, hpull]
    have hcol_lane : ∀ col : Col,
        v2Geometry.e (IOP.word D₀ (fill v2Layout c.messages leaves) (u, l) col) =
          Arith.circleLaneEval u (fun j =>
            if hc : col.val < 27 then algebraMap M G (coeffs w_base ⟨col.val, hc⟩ j)
            else if col.val = 27 then algebraMap F G (v_joint (atCol 0 j))
            else if col.val = 28 then algebraMap F G (v_joint (atCol 1 j))
            else algebraMap F G (v_joint (atCol 2 j))) l := fun col => by
      unfold IOP.word RO.fill
      dsimp only
      by_cases hc : col.val < 27
      · simp only [hc, ↓reduceDIte]
        rw [hc1_leaf ⟨col.val, hc⟩]
        change algebraMap F G (algebraMap M F _) = _
        rw [← IsScalarTower.algebraMap_apply M F G]
        have hch : ∀ k : Fin 4, algebraMap M G (Online.channel (Exchange.line u) (coeffs w_base ⟨col.val, hc⟩) k) =
            Arith.circleChannel u (fun j => algebraMap M G (coeffs w_base ⟨col.val, hc⟩ j)) k := fun k => by
          unfold Online.channel Arith.circleChannel Trial.Domain.node; simp [map_sum, map_mul]
        fin_cases l <;>
          simp only [Online.valueAt, Arith.circleLaneEval, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
            ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
            map_add, map_sub, map_mul, hch]
      · simp only [hc, ↓reduceDIte]
        have hev5_lane : ∀ b : Fin 3,
            algebraMap F G (V2.Refine.eval5
              (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 0 (v_joint (atCol b j))) l.val)
              (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 1 (v_joint (atCol b j))) l.val)
              (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 2 (v_joint (atCol b j))) l.val)
              (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 3 (v_joint (atCol b j))) l.val)
              (Online.valueAt (Exchange.line u) (fun j => Concrete.Fibre.Base.proj 4 (v_joint (atCol b j))) l.val)) =
            Arith.circleLaneEval u (fun j => algebraMap F G (v_joint (atCol b j))) l := fun b => by
          rw [valueAt_eval5_eq_local (Exchange.line u) _ _ _ _ _ l]
          have h5eq : ∀ j : Fin 1024, V2.Refine.eval5
              (Concrete.Fibre.Base.proj 0 (v_joint (atCol b j)))
              (Concrete.Fibre.Base.proj 1 (v_joint (atCol b j)))
              (Concrete.Fibre.Base.proj 2 (v_joint (atCol b j)))
              (Concrete.Fibre.Base.proj 3 (v_joint (atCol b j)))
              (Concrete.Fibre.Base.proj 4 (v_joint (atCol b j))) = v_joint (atCol b j) := fun j => by
            exact (quinticBasis_symm_eq_eval5 (fun k => Concrete.Fibre.Base.proj k (v_joint (atCol b j)))).symm.trans
              (Equiv.symm_apply_apply _ _)
          have hch : ∀ k : Fin 4, algebraMap F G (∑ j : Fin 256,
              V2.Refine.eval5
                (Concrete.Fibre.Base.proj 0 (v_joint (atCol b ⟨4 * j.val + k.val, by omega⟩)))
                (Concrete.Fibre.Base.proj 1 (v_joint (atCol b ⟨4 * j.val + k.val, by omega⟩)))
                (Concrete.Fibre.Base.proj 2 (v_joint (atCol b ⟨4 * j.val + k.val, by omega⟩)))
                (Concrete.Fibre.Base.proj 3 (v_joint (atCol b ⟨4 * j.val + k.val, by omega⟩)))
                (Concrete.Fibre.Base.proj 4 (v_joint (atCol b ⟨4 * j.val + k.val, by omega⟩))) *
              algebraMap M F (Concrete.line (2 * (Trial.Domain.factored (Exchange.line u).val).1 ^ 2 - 1) j.val 8)) =
              Arith.circleChannel u (fun j => algebraMap F G (v_joint (atCol b j))) k := fun k => by
            unfold Arith.circleChannel Trial.Domain.node; rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, h5eq, ← IsScalarTower.algebraMap_apply M F G]
          fin_cases l <;>
            (dsimp only; simp only [Arith.circleLaneEval, map_add, map_sub, map_mul, ← IsScalarTower.algebraMap_apply M F G];
             rw [hch 0, hch 1, hch 2, hch 3])
        by_cases hc2 : col.val < 29
        · rw [dite_eq_left hc2, hc2_help ⟨col.val - 27, by omega⟩]
          have h278 : col.val = 27 ∨ col.val = 28 := by omega
          rcases h278 with h27 | h28
          · simp only [h27, ↓reduceIte]; exact hev5_lane 0
          · simp only [h28, show (28 : ℕ) ≠ 27 by decide, ↓reduceIte]; exact hev5_lane 1
        · have h29 : col.val = 29 := by omega
          rw [dite_eq_right hc2, hc1_mask]
          simp only [h29, show (29 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 28 by decide, ↓reduceIte]
          exact hev5_lane 2
    unfold Bword IOP.batch
    let coeff30 : Fin 30 → G := fun col => if h : col.val = 0 then 1 else (r.w .affineBatch : Coeff G) ⟨col.val - 1, by omega⟩
    have hsum30 : v2Geometry.e (IOP.word D₀ (fill v2Layout c.messages leaves) (u, l) 0) +
        ∑ j : Fin 29, (r.w .affineBatch : Coeff G) j • v2Geometry.e (IOP.word D₀ (fill v2Layout c.messages leaves) (u, l) j.succ) =
        ∑ col : Fin 30, coeff30 col * v2Geometry.e (IOP.word D₀ (fill v2Layout c.messages leaves) (u, l) col) := by
      rw [Fin.sum_univ_succ (n := 29)]; simp [coeff30, smul_eq_mul]
    rw [hsum30]
    simp_rw [hcol_lane]
    rw [hlin_lane]
    refine congrArg (fun f => Arith.circleLaneEval u f l) ?_
    funext j
    -- Show `∑ col : Fin 30, coeff30 col * ... = qBatch j`
    rw [Fin.sum_univ_add (a := 27) (b := 3), Fin.sum_univ_three]
    have hb_sum : (∑ col : Fin 27, coeff30 (Fin.castAdd 3 col) *
        (if hc : (Fin.castAdd 3 col).val < 27 then algebraMap M G (coeffs w_base ⟨(Fin.castAdd 3 col).val, hc⟩ j)
          else if (Fin.castAdd 3 col).val = 27 then algebraMap F G (v_joint (atCol 0 j))
          else if (Fin.castAdd 3 col).val = 28 then algebraMap F G (v_joint (atCol 1 j))
          else algebraMap F G (v_joint (atCol 2 j)))) =
        batchBase (Wire.mixers e₀ rawP) w_base j := by
      rw [batchBase_apply_eq]
      refine Finset.sum_congr rfl fun col _ => ?_
      have hcl : (Fin.castAdd 3 col).val < 27 := by simp
      rw [dif_pos hcl]
      refine congrArg₂ (· * ·) ?_ rfl
      by_cases h0 : col.val = 0
      · simp only [coeff30, Fin.val_castAdd, h0, ↓reduceDIte, Wire.mixers, ↓reduceIte]
      · simp only [coeff30, Fin.val_castAdd, h0, ↓reduceDIte]
        rw [hcoins.2.2.2.2.2.2.2.1 ⟨col.val - 1, by omega⟩, dif_pos (show col.val - 1 < 26 by omega)]
        simp only [Wire.mixers, h0, ↓reduceIte]
        rw [if_neg (show ¬ (col.val - 1 + 1 = 0) by omega), show col.val - 1 + 1 = col.val by omega]
    rw [hb_sum]
    unfold qBatch
    rw [Pi.add_apply, batchRest_apply_eq, add_comm]
    have hc3 : ∀ b : Fin 3, coeff30 (Fin.natAdd 27 b) = pts.g b := fun b => by
      have h0 : ¬ ((Fin.natAdd 27 b : Fin 30).val = 0) := by simp
      simp only [coeff30, h0, ↓reduceDIte]
      rw [← haff_g b]
      exact congrArg (fun x : Fin 29 => (r.w .affineBatch : Coeff G) x)
        (Fin.ext (by simp only [Fin.val_natAdd]; omega))
    simp only [hc3]
    simp
  -- Compute `T.V u = foldedEvalAt (reduced pts qBatch) u` for every `u : Line₁`!
  have hleaf_V : ∀ u : Line₁, T.V u = Arith.foldedEvalAt (reduced pts qBatch) u := fun u => by
    have hu_lt : u.1.val < V2.Sound.N := by have := u.1.isLt; change _ < 524288 at this; change _ < 2097152; omega
    have hu_q : u.1.val < V2.Sound.N / 4 := by have := u.1.isLt; change _ < 524288 at this; change _ < 2097152 / 4; omega
    have hs := u.2.isLt
    have hlim_eq : ∀ (b : Fin 2) (m : Fin 5), Payload.limbs (Arith.foldedEvalAt (reduced pts qBatch) u) b m =
        Online.foldedAt ⟨u.1.val, hu_lt⟩ (fun j => Wire.limb (5 * b.val + m.val) (reduced pts qBatch j)) u.2.val :=
      fun b m => limbs_foldedEval_eq (reduced pts qBatch) u ⟨u.1.val, hu_lt⟩ rfl hu_q b m
    have hk2 : Wire.keyAt L (.inl ((i, 2), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u.1.val - 1))) =
        [0x10, Forest.tag (i, 2)] ++ List.ofFn (Online.leafBytes req.arithmetic d_exp rawP (i, 2) ⟨u.1.val, hu_lt⟩) ++
          octets (W.salt (i, 2) ⟨u.1.val, hu_lt⟩) := hkey 2 ⟨u.1.val, hu_lt⟩
    change v2Layout.fold (Wire.keyAt L (.inl ((i, 2), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u.1.val - 1)))) u.2 = _
    rw [hk2]
    show decodeGAt _ (2 + 40 * u.2.val) = _
    refine (decodeGAt_leaf _ _ _ (40 * u.2.val) (by rw [hw2]; omega) (by omega)
      (Payload.limbs (Arith.foldedEvalAt (reduced pts qBatch) u))
      (fun m hm b k h1 h2 => by
        have hb := b.isLt; have hk := k.isLt; have hsu := u.2.isLt
        rw [hreqA, leafBytes2_val e₀ a_in t_w actOf d_exp rawP i ⟨u.1.val, hu_lt⟩ ⟨5 * b.val + k.val, by omega⟩ m hm u.2.val
          (by omega) (by show m / 4 % 10 = 5 * b.val + k.val; omega)]
        rw [folded_eq_gen e₀ a_in t_w actOf d_exp rawP pts rfl v_joint rfl w_base rfl]
        exact congrArg (fun z => octet z m) (hlim_eq b k).symm)).trans (Equiv.symm_apply_apply _ _)
  -- Now `left D₀ mEx T r.w u = 0` for EVERY `u : Line₁`!
  have hleft_zero : ∀ u : Line₁, IOP.left D₀ mEx T r.w u = 0 := fun u => by
    unfold IOP.left V2.Sound.mix
    rw [hcoins.2.2.2.2.2.2.2.2.2.1, hleaf_V u]
    have hU : ∀ k : Lane, IOP.U D₀ mEx T r.w k u = Arith.circleChannel u qBatch k := fun k => by
      change IOP.U D₀ mEx (scaleMessages (RO.fill v2Layout c.messages leaves)) r.w k u = _
      rw [v2Geometry_inv0_scaleMessages (RO.fill v2Layout c.messages leaves) r.w u k]
      have hfn : (fun s => Bword D₀ mEx (RO.fill v2Layout c.messages leaves) r.w (u, s)) = Arith.circleLaneEval u qBatch :=
        funext (hleaf_Bword u)
      rw [hfn]
      have hci := Arith.circle_inv_cancel u qBatch k
      dsimp only at hci
      rw [← hci]
      unfold circleInvMap Replay.hadamardG
      fin_cases k <;>
        (simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, map_mul, map_inv₀,
          map_ofNat, ← IsScalarTower.algebraMap_apply M F G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
         <;> ring)
    have hs4 : ∀ f : Lane → G, ∑ x : Lane, f x = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    rw [hs4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Lane).val = 3 from rfl, pow_zero, mul_one, pow_one, hU]
    have hcub := Arith.circle_cubic_eq_folded u qBatch pts.alpha
    have hlin_eq : 1 * Arith.circleChannel u qBatch 0 + pts.alpha * Arith.circleChannel u qBatch 1 +
        pts.alpha ^ 2 * Arith.circleChannel u qBatch 2 + pts.alpha ^ 3 * Arith.circleChannel u qBatch 3 =
        Arith.circleChannel u qBatch 0 + pts.alpha * (Arith.circleChannel u qBatch 1 +
          pts.alpha * (Arith.circleChannel u qBatch 2 + pts.alpha * Arith.circleChannel u qBatch 3)) := by ring
    show 1 * Arith.circleChannel u qBatch 0 + pts.alpha * Arith.circleChannel u qBatch 1 +
        pts.alpha ^ 2 * Arith.circleChannel u qBatch 2 + pts.alpha ^ 3 * Arith.circleChannel u qBatch 3 -
        Arith.foldedEvalAt (reduced pts qBatch) u = 0
    rw [hlin_eq, hcub]
    have hfev : (∑ j : Fin 256, ProverRefine4.foldGVal (fun n => if h : n < 1024 then qBatch ⟨n, h⟩ else 0) pts.alpha false j.val *
        algebraMap M G (Concrete.line (Trial.Domain.node u) j.val 8)) =
        Arith.foldedEvalAt (reduced pts qBatch) u := by
      unfold Arith.foldedEvalAt
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [foldGVal_reduced_gen pts qBatch j.val j.isLt]
    rw [hfev, sub_self]
  have hcheck : (residualOrd D₀ mEx r.w ord (IOP.left D₀ mEx T r.w)).eval (IOP.rho D₀ mEx r.w) = 0 := by
    unfold residualOrd
    simp only [hleft_zero]
    rw [ofFn_eq_sum_monomial, eval_finsetSum]
    exact Finset.sum_eq_zero fun _ _ => by simp
  -- Compute `rightValue D₀ mEx T r.w u` and prove `readG claims 1 = queryClaimOrd D₀ mEx T r.w ord`!
  have hright_val : ∀ u : Line₁, IOP.rightValue D₀ mEx T r.w u =
      ∑ m : Fin 64, Wire.foldedMessage vRest m.val * algebraMap M G (Concrete.line (V2.Sound.Geom.zNode u.1) m.val 6) := fun u => by
    unfold IOP.rightValue V2.Sound.mix
    rw [hcoins.2.2.2.2.2.2.2.2.2.2.1]
    have hVch : ∀ k : Lane, IOP.Vchan D₀ T k u.1 = Arith.lineChannel u.1 (reduced pts qBatch) k := fun k => by
      unfold IOP.Vchan IOP.channels
      rw [V2.Refine.Rev.v2Geometry_inv1_eq]
      have hfn : (fun s => T.V (u.1, s)) = fun s => Arith.foldedEvalAt (reduced pts qBatch) (u.1, s) :=
        funext fun s => hleaf_V (u.1, s)
      rw [hfn]
      have hli := Arith.line_inv_cancel u (reduced pts qBatch)
      dsimp only at hli
      have hd2 : divisor u 2 = divisor (u.1, 0) 2 := rfl
      have hd3 : divisor u 3 = divisor (u.1, 0) 3 := rfl
      have hd4 : divisor u 4 = divisor (u.1, 0) 4 := rfl
      rw [hd2, hd3, hd4] at hli
      have hlx : V2.Sound.Geom.lineX u.1 = divisor u 2 := by
        unfold V2.Sound.Geom.lineX; rw [V2.Sound.Geom.yNode_eq_domain_node (u.1, 0)]; rfl
      have hly : V2.Sound.Geom.lineY u.1 = divisor u 3 := by
        unfold V2.Sound.Geom.lineY; rw [V2.Sound.Geom.yNode_eq_domain_node (u.1, 3)]; rfl
      have hlz : V2.Sound.Geom.lineZ u.1 = divisor u 4 := by
        unfold V2.Sound.Geom.lineZ divisor; dsimp only; rw [hlx]; rfl
      unfold lineInvMap
      try simp only [hlx, hly, hlz]
      fin_cases k
      · simpa [toG, map_inv₀, map_ofNat, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply M F G] using hli.1
      · simpa [toG, map_inv₀, map_ofNat, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply M F G] using hli.2.1
      · simpa [toG, map_inv₀, map_ofNat, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply M F G] using hli.2.2.1
      · simpa [toG, map_inv₀, map_ofNat, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply M F G] using hli.2.2.2
    have hs4 : ∀ f : Lane → G, ∑ x : Lane, f x = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    rw [hs4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Lane).val = 3 from rfl, pow_zero, mul_one, pow_one, hVch]
    unfold Arith.lineChannel
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hfm : Wire.foldedMessage vRest m.val =
        ProverRefine4.foldGVal (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) pts.beta false m.val :=
      (foldGVal_reduced_eq_foldedMessage_nk (pointsNK e₀ z) qBatch m).symm
    rw [hfm]
    unfold ProverRefine4.foldGVal
    simp only [Bool.false_eq_true, ↓reduceIte,
      dite_eq_left (show 4 * m.val < 256 by omega), dite_eq_left (show 4 * m.val + 1 < 256 by omega),
      dite_eq_left (show 4 * m.val + 2 < 256 by omega), dite_eq_left (show 4 * m.val + 3 < 256 by omega),
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, add_zero]
    ring
  have hclaims1 : readG claims 1 = queryClaimOrd D₀ mEx T r.w ord := by
    rw [show readG claims 1 = readG claims (1 : Fin 2).val from rfl, hclaims_read 1]; unfold claimsNK Wire.dot64
    try simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    unfold queryClaimOrd residualOrd IOP.rho
    rw [hcoins.2.2.2.2.2.2.2.2.2.2.2.1, ofFn_eq_sum_monomial, eval_finsetSum]
    simp_rw [eval_monomial, hright_val, hord_k, Finset.sum_mul]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (n := 64)]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Wire.queryWeight
    have h10 : ((1 : Fin 2) : ℕ) = 1 := rfl
    simp only [h10, one_ne_zero, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hseq : Lines.sequence (challenges rawP) k.rev = Wire.indices L i k := rfl
    rw [hseq, Arith.line_node_4m_eq_replayNode (Wire.indices L i k) m.val, Arith.replayNode_eq_zNode]
    change _ = _ * (algebraMap F G (scalar e₀ rawP 222)) ^ k.val
    rw [← map_pow]; ring
  exact ⟨hcheck, hclaims1⟩
end V2.Complete9.HonestNK
