import complete9.HonestMerkleNK9
import complete9.HonestCoinsNK9
import complete9.HonestAcceptANK9
import complete9.HonestBodiesNK9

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

theorem phase_claims0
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
    (∀ k : Fin 2, readG claims k.val = claimsNK (pointsNK e₀ z) z e₀ rawP vRest k.val) ∧
      readG claims 0 = secondOut D₀ mEx c.messages r.w := by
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
  have hclaims_read : ∀ k : Fin 2, readG claims k.val = claimsNK (pointsNK e₀ z) z e₀ rawP vRest k.val := fun k => by
    have hcl_w : claims = (List.ofFn fun j : Fin (10 * 2) =>
        le32 (Wire.limb j.val (claimsNK (pointsNK e₀ z) z e₀ rawP vRest (j.val / 10))).val).flatten := by
      unfold claims
      rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
      refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
      unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
      rw [ite_eq_right (by decide : ¬ 49 ≤ 30)]
      unfold wideNK
      rw [ite_eq_right (by decide : 49 ≠ 32), ite_eq_right (by decide : 49 ≠ 33),
          ite_eq_right (by decide : 49 ≠ 34), ite_eq_left rfl]
      rfl
    rw [hcl_w]; exact readG_of_words (fun m : Fin 2 => claimsNK (pointsNK e₀ z) z e₀ rawP vRest m.val) k
  -- Identify `firstClaim`, `firstPoly`, `secondPoly` with `roundPolyG`!
  have hfirstClaim : firstClaim D₀ ⟨bodies t r.script, leaves, r.w⟩ =
      ∑ j : Fin 1024, qBatch j * dualWeight_NK (pointsNK e₀ z) j.val := by
    have hb27 : bodies t r.script .ood 0 = Online.body req W L i 27 2400 :=
      hbody_eq 27 ⟨82, by decide⟩ (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
        (by unfold operation; simp) [(3 : UInt8)] 2400 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
    have hb30 : bodies t r.script .affineBatch 0 = Online.body req W L i 30 1800 :=
      hbody_eq 30 ⟨133, by decide⟩ (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
        (by unfold operation; simp) [] 1800 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
    have hb31 : bodies t r.script .kappa 0 = Online.body req W L i 31 40 :=
      hbody_eq 31 ⟨193, by decide⟩ (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
        (by unfold operation; simp [tripleAt]) [] 40 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
    have hinact0 : readG (bodies t r.script .kappa 0) 0 = 0 := by
      rw [hb31]; unfold Online.body
      rw [if_neg (by decide : (31 : ℕ) ≠ 4), if_pos rfl]
      exact readG_replicate_zero 40
    -- All 7 rows of `readAnswers` match `answerAt b_full y1`!
    have hans_all : ∀ (p : Fin 7) (col : Col),
        readAnswers (bodies t r.script .ood 0) (bodies t r.script .affineBatch 0) p col =
          answerAt b_full y1 p.val col := fun p col => by
      unfold readAnswers
      by_cases hp4 : p.val < 4
      · simp only [hp4, ↓reduceIte]; rw [hb27]
        have hb27_w : Online.body req W L i 27 2400 =
            (List.ofFn fun j : Fin (5 * 120) =>
              le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
                (answerAt b_full y1 ((j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5)))).val).flatten := by
          rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
          refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
          unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
          rw [ite_eq_left (by decide : 27 ≤ 30), ite_eq_right (by decide : 27 ≠ 16),
              ite_eq_right (by decide : ¬ 27 < 27), ite_eq_right (by decide : 27 ≠ 30), zero_add]
          rw [V2.ZK5.Concrete.Fibre.Base.component, V2.ZK3.Concrete.Fibre.Base.component]
          rfl
        rw [hb27_w]
        have hrf := readF_of_words (fun m : Fin 120 => answerAt b_full y1 (m.val / 30) (Fin.ofNat 30 m.val)) ⟨30 * p.val + col.val, by omega⟩
        have hd : (30 * p.val + col.val) / 30 = p.val := by omega
        have hm : Fin.ofNat 30 (30 * p.val + col.val) = col := Fin.ext (by simp [Fin.ofNat])
        simp only [Fin.val_mk] at hrf
        rw [hd, hm] at hrf
        exact hrf
      · simp only [hp4, ↓reduceIte]; rw [hb30]
        have hb30_w : Online.body req W L i 30 1800 =
            (List.ofFn fun j : Fin (5 * 90) =>
              le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
                (answerAt b_full y1 (4 + (j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5)))).val).flatten := by
          rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
          refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
          unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
          rw [ite_eq_left (by decide : 30 ≤ 30), ite_eq_right (by decide : 30 ≠ 16),
              ite_eq_right (by decide : ¬ 30 < 27), ite_eq_left rfl]
          rw [V2.ZK5.Concrete.Fibre.Base.component, V2.ZK3.Concrete.Fibre.Base.component]
          rfl
        rw [hb30_w]
        have hrf := readF_of_words (fun m : Fin 90 => answerAt b_full y1 (4 + m.val / 30) (Fin.ofNat 30 m.val)) ⟨30 * (p.val - 4) + col.val, by omega⟩
        have hd : 4 + (30 * (p.val - 4) + col.val) / 30 = p.val := by omega
        have hm : Fin.ofNat 30 (30 * (p.val - 4) + col.val) = col := Fin.ext (by simp [Fin.ofNat])
        simp only [Fin.val_mk] at hrf
        rw [hd, hm] at hrf
        exact hrf
    -- Now expand `firstClaim` using `hinact0`, `hans_all`, `inactive_sum_batch_eq_zero`, and `dualWeight`!
    have hin : ∑ j : Fin 1024, qBatch j * algebraMap F G (W_NK (pointsNK e₀ z) 0 j.val) = 0 := by
      have h1 := inactive_sum_batchNK_eq_zero (pointsNK e₀ z) t_w ht_norm d_exp
        (actOf (Wire.Joint.X d_exp) (copyCh e₀ rawP)) (Wire.mixers e₀ rawP)
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      unfold W_NK
      simp only [↓reduceIte]
      split_ifs <;> first | (simp; rfl) | simp
    have hg_lt : ∀ j : Fin 29, (hj : j.val < 26) →
        (r.w .affineBatch : Coeff G) j = Wire.mixers e₀ rawP ⟨j.val + 1, by omega⟩ := fun j hj => by
      rw [hcoins.2.2.2.2.2.2.2.1 j, dif_pos hj]
    have hp : ∀ p : Fin 7,
        IOP.batch (r.w .affineBatch : Coeff G) (fun col => v2Geometry.e (readAnswers (bodies t r.script .ood 0)
          (bodies t r.script .affineBatch 0) p col)) =
        ∑ j : Fin 1024, qBatch j * algebraMap F G (Concrete.weights pts p.val j.val) := fun p => by
      simp_rw [hans_all p]
      have h := batch_answers_gen_nk pts w_base v_joint p.val p.isLt (Wire.mixers e₀ rawP)
        (by simp [Wire.mixers]) (r.w .affineBatch : Coeff G) hg_lt haff_g
      refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [add_comm]
      rfl
    unfold firstClaim IOP.combined
    dsimp only
    rw [hinact0, hcoins.2.2.2.2.2.2.2.2.1, ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_succ (n := 7)]
    simp only [eval_monomial, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_mul, zero_add, Fin.val_succ]
    have hds : ∑ j : Fin 1024, qBatch j * dualWeight_NK (pointsNK e₀ z) j.val =
        ∑ p : Fin 7, (∑ j : Fin 1024, qBatch j * algebraMap F G (Concrete.weights pts p.val j.val)) *
          algebraMap F G pts.kappa ^ (p.val + 1) :=
      dual_sum_gen pts qBatch hin
    rw [hds]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hp p]
    rfl
  -- `readG claims 0 = secondOut D₀ mEx c.messages r.w`
  have hclaims0 : readG claims 0 = secondOut D₀ mEx c.messages r.w := by
    have hcr0 := hclaims_read 0
    simp only [Fin.val_zero] at hcr0
    rw [hcr0]; unfold claimsNK Wire.dot64
    simp only [↓reduceIte]
    have hb32 : bodies t r.script .fold₀ 0 = Online.body req W L i 32 240 :=
      hbody_eq 32 ⟨196, by decide⟩ (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
        (by unfold operation; simp [foldAt]) [] 240 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
    have hb33 : bodies t r.script .fold₁ 0 = Online.body req W L i 33 272 :=
      hbody_eq 33 ⟨200, by decide⟩ (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
        (by unfold operation; simp [foldAt]) [] 272 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
    have hread32 : ∀ k : Fin 6, readG (bodies t r.script .fold₀ 0) k.val =
        ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) (Wire.degree k.val) := fun k => by
      rw [hb32, roundPolyG_eq_read_C_nk (pointsNK e₀ z) qBatch (Wire.degree k.val) (by unfold Wire.degree; split_ifs <;> omega)]
      have hw : Online.body req W L i 32 240 = (List.ofFn fun j : Fin (10 * 6) =>
          le32 (Wire.limb j.val (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree (j.val / 10))) vRest)).val).flatten := by
        rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
        refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
        unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
        rw [ite_eq_right (by decide : ¬ 32 ≤ 30)]; unfold wideNK; rw [ite_eq_left rfl]; rfl
      rw [hw]; exact readG_of_words (fun m : Fin 6 => V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C (Wire.degree m.val)) vRest) k
    have hread33 : ∀ k : Fin 6, readG ((bodies t r.script .fold₁ 0).drop 32) k.val =
        ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) (Wire.degree k.val) := fun k => by
      have h33 : ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) (Wire.degree k.val) =
          V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree k.val)) vRest :=
        roundPolyG_eq_read_E_nk (pointsNK e₀ z) qBatch (Wire.degree k.val) (by unfold Wire.degree; split_ifs <;> omega)
      rw [hb33, h33]
      have hw : (Online.body req W L i 33 272).drop 32 = (List.ofFn fun j : Fin (10 * 6) =>
          le32 (Wire.limb j.val (V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree (j.val / 10))) vRest)).val).flatten := by
        unfold Online.body
        rw [if_neg (by decide : (33 : ℕ) ≠ 4), if_neg (by decide : (33 : ℕ) ≠ 31), if_pos rfl, List.drop_left' (by simp [octets])]
        refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
        unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
        rw [ite_eq_right (by decide : ¬ 33 ≤ 30)]; unfold wideNK; rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl
      rw [hw]; exact readG_of_words (fun m : Fin 6 => V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E (Wire.degree m.val)) vRest) k
    -- Evaluate `firstOut` via `roundPolyG_c0_add_c4` + `roundPolyG_horner_eval`:
    have hfirstOut : firstOut D₀ mEx c.messages r.w =
        ∑ k ∈ Finset.range 256,
          ProverRefine4.foldGVal (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) pts.alpha false k *
          ProverRefine4.foldGVal (dualWeight_NK (pointsNK e₀ z)) pts.alpha true k := by
      unfold firstOut
      change @Polynomial.eval G _ (r.w .fold₀) (foldRound (bodies t r.script .fold₀ 0) (firstClaim D₀ ⟨bodies t r.script, leaves, r.w⟩)).val = _
      rw [hcoins.2.2.2.2.2.2.2.2.2.1,
        ← Arith.roundPolyG_horner_eval 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) pts.alpha]
      unfold foldRound
      dsimp only
      rw [ofFn_eq_sum_monomial, eval_finsetSum]
      simp only [eval_monomial, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hc4 : firstClaim D₀ ⟨bodies t r.script, leaves, r.w⟩ / 4 - readG (bodies t r.script .fold₀ 0) 0 =
          ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 4 := by
        have hc04 := Arith.roundPolyG_c0_add_c4 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z))
        have hsum1024 : (∑ j ∈ Finset.range (4 * 256), (if h : j < 1024 then qBatch ⟨j, h⟩ else 0) * dualWeight_NK (pointsNK e₀ z) j) =
            firstClaim D₀ ⟨bodies t r.script, leaves, r.w⟩ := by
          rw [hfirstClaim, show 4 * 256 = 1024 by decide, ← Fin.sum_univ_eq_sum_range (n := 1024)]
          refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        rw [hsum1024] at hc04
        have hr0 := hread32 0; unfold Wire.degree at hr0; simp only [Fin.val_zero, show (0 : ℕ) < 4 by decide, ↓reduceIte] at hr0
        rw [hr0, div_eq_mul_inv]; linear_combination (-1 : G) * hc04
      simp only [show ¬(4 : ℕ) < 4 by decide, show ¬(5 : ℕ) < 4 by decide, show ¬(6 : ℕ) < 4 by decide,
        show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 4 by decide, ↓reduceIte, hc4]
      have e0 : readG (bodies t r.script .fold₀ 0) 0 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 0 := hread32 0
      have e1 : readG (bodies t r.script .fold₀ 0) 1 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 1 := hread32 1
      have e2 : readG (bodies t r.script .fold₀ 0) 2 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 2 := hread32 2
      have e3 : readG (bodies t r.script .fold₀ 0) 3 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 3 := hread32 3
      have e4 : readG (bodies t r.script .fold₀ 0) 4 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 5 := hread32 4
      have e5 : readG (bodies t r.script .fold₀ 0) 5 = ProverRefine4.roundPolyG 256 (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) (dualWeight_NK (pointsNK e₀ z)) 6 := hread32 5
      rw [e0, e1, e2, e3, e4, e5]
      ring
    -- Match `foldGVal qBatch pts.alpha false = reduced pts qBatch` and `foldGVal dualWeight_NK (pointsNK e₀ z).alpha true = dual_NK (pointsNK e₀ z)`!
    have hq1_eq : ∀ (k : ℕ) (hk : k < 256), ProverRefine4.foldGVal (fun j => if h : j < 1024 then qBatch ⟨j, h⟩ else 0) pts.alpha false k =
        reduced pts qBatch ⟨k, by omega⟩ := fun k hk => by
      unfold ProverRefine4.foldGVal reduced
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_four,
        dite_eq_left (show 4 * k < 1024 by omega), dite_eq_left (show 4 * k + 1 < 1024 by omega),
        dite_eq_left (show 4 * k + 2 < 1024 by omega), dite_eq_left (show 4 * k + 3 < 1024 by omega)]
      have hf : ∀ r : Fin 4, finProdFinEquiv ((⟨k, hk⟩ : Fin 256), r) = ⟨4 * k + r.val, by omega⟩ := fun r =>
        Fin.ext (by simp [finProdFinEquiv]; omega)
      simp only [hf, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, add_zero, pow_zero, pow_one]
      ring
    have hdual_eq : ∀ k : ℕ, ProverRefine4.foldGVal (dualWeight_NK (pointsNK e₀ z)) pts.alpha true k =
        dual_NK (pointsNK e₀ z) k := fun k => by
      unfold ProverRefine4.foldGVal dual_NK
      simp only [↓reduceIte, div_eq_mul_inv, Finset.sum_range_succ, Finset.sum_range_zero, pointsNK, pts5of3]
      norm_num; ring
    -- Evaluate `secondOut` via `roundPolyG_c0_add_c4` + `roundPolyG_horner_eval` + `foldGVal_reduced_eq_foldedMessage` + `foldGVal_dualWeight_twice_eq_relationWeight`!
    symm
    unfold secondOut
    change @Polynomial.eval G _ (r.w .fold₁) (foldRound ((bodies t r.script .fold₁ 0).drop 32) (firstOut D₀ mEx c.messages r.w)).val = _
    rw [hcoins.2.2.2.2.2.2.2.2.2.2.1]
    have hev2 : (foldRound ((bodies t r.script .fold₁ 0).drop 32) (firstOut D₀ mEx c.messages r.w)).val.eval pts.beta =
        ∑ k ∈ Finset.range 64,
          ProverRefine4.foldGVal (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) pts.beta false k *
          ProverRefine4.foldGVal (dual_NK (pointsNK e₀ z)) pts.beta true k := by
      rw [← Arith.roundPolyG_horner_eval 64 _ (dual_NK (pointsNK e₀ z)) pts.beta]
      unfold foldRound
      dsimp only
      rw [ofFn_eq_sum_monomial, eval_finsetSum]
      simp only [eval_monomial, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hc4 : firstOut D₀ mEx c.messages r.w / 4 - readG ((bodies t r.script .fold₁ 0).drop 32) 0 =
          ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 4 := by
        have hc04 := Arith.roundPolyG_c0_add_c4 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z))
        have hsum256 : (∑ j ∈ Finset.range (4 * 64), (if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) * dual_NK (pointsNK e₀ z) j) =
            firstOut D₀ mEx c.messages r.w := by
          rw [hfirstOut, show 4 * 64 = 256 by decide]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [dite_eq_left hj', hq1_eq j hj', hdual_eq j]
        rw [hsum256] at hc04
        have hr0 := hread33 0; unfold Wire.degree at hr0; simp only [Fin.val_zero, show (0 : ℕ) < 4 by decide, ↓reduceIte] at hr0
        rw [hr0, div_eq_mul_inv]; linear_combination (-1 : G) * hc04
      simp only [show ¬(4 : ℕ) < 4 by decide, show ¬(5 : ℕ) < 4 by decide, show ¬(6 : ℕ) < 4 by decide,
        show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 4 by decide, ↓reduceIte, hc4]
      have e0 : readG ((bodies t r.script .fold₁ 0).drop 32) 0 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 0 := hread33 0
      have e1 : readG ((bodies t r.script .fold₁ 0).drop 32) 1 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 1 := hread33 1
      have e2 : readG ((bodies t r.script .fold₁ 0).drop 32) 2 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 2 := hread33 2
      have e3 : readG ((bodies t r.script .fold₁ 0).drop 32) 3 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 3 := hread33 3
      have e4 : readG ((bodies t r.script .fold₁ 0).drop 32) 4 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 5 := hread33 4
      have e5 : readG ((bodies t r.script .fold₁ 0).drop 32) 5 = ProverRefine4.roundPolyG 64 (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) (dual_NK (pointsNK e₀ z)) 6 := hread33 5
      rw [e0, e1, e2, e3, e4, e5]
      ring
    rw [hev2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hfm : ProverRefine4.foldGVal (fun j => if h : j < 256 then reduced pts qBatch ⟨j, h⟩ else 0) pts.beta false k =
        Wire.foldedMessage vRest k :=
      foldGVal_reduced_eq_foldedMessage_nk (pointsNK e₀ z) qBatch ⟨k, hk'⟩
    have hrw : ProverRefine4.foldGVal (dual_NK (pointsNK e₀ z)) pts.beta true k =
        relationWeightNK (pointsNK e₀ z) k := by
      rw [show dual_NK (pointsNK e₀ z) = ProverRefine4.foldGVal (dualWeight_NK (pointsNK e₀ z)) (pointsNK e₀ z).alpha true from (funext hdual_eq).symm]
      exact foldGVal_dualWeightNK_twice_eq_relationWeightNK (pointsNK e₀ z) k
    rw [hfm, hrw]
  exact ⟨hclaims_read, hclaims0⟩
end V2.Complete9.HonestNK
