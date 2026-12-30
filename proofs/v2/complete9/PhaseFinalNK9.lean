import complete9.HonestMerkleNK9
import complete9.HonestCoinsNK9
import complete9.HonestAcceptANK9
import complete9.HonestBodiesNK9
import complete9.PhaseClaims1NK9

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

theorem phase_final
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
    Chain (fun j => (T.certificate j).val) (IOP.lastPoint D₀ mEx r.w) (lastClaimOrd D₀ mEx T r.w ord) (A.finalEval T.final (IOP.lastPoint D₀ mEx r.w) * A.finalEval (lastWeightOrd D₀ A mEx r.w ord) (IOP.lastPoint D₀ mEx r.w)) := by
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
  obtain ⟨hcheck, hclaims1⟩ := phase_claims1 pay valid H s i hlive hverd hinj
  have hb34 : bodies t (script log) .queries 0 = Online.body req W L i 34 2560 :=
    honest_body_34 pay valid H s i hlive hverd hinj
  have hb49 : bodies t (script log) .finalBatch 0 = claims :=
    honest_body_final pay valid H s i hlive hverd hinj 0 (by norm_num) [] 80
      (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
  have hb_cert : ∀ m : Fin 6, bodies t (script log) .finalRounds m.val = Online.body req W L i (50 + m.val) 80 :=
    fun m => honest_body_cert pay valid H s i hlive hverd hinj m
  have hstart_eq : startLast D₀ ⟨bodies t r.script, leaves, r.w⟩ = lastClaimOrd D₀ mEx T r.w ord := by
    have hscript : r.script = script log := rfl
    have hb49' : (⟨bodies t r.script, leaves, r.w⟩ : Packet D₀).body .finalBatch 0 = claims := by
      show bodies t r.script .finalBatch 0 = claims
      rw [hscript]; exact hb49
    exact startLast_eq_lastClaimOrd''' (bodies t r.script) leaves r.w c.messages T (fillScaled_second v2Layout c.messages leaves) ord claims hb49' hclaims0 hclaims1
  have hTfinal : ∀ j : Tail, T.final j = Wire.foldedMessage vRest j.val := fun j => by
    change Payload.decode (bodies t (script log) .queries 0) j = _
    rw [hb34]
    have hw : Online.body req W L i 34 2560 = (List.ofFn fun k : Fin (10 * 64) =>
        le32 (Wire.limb k.val (Wire.foldedMessage vRest (k.val / 10))).val).flatten := by
      rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
      refine words_eq_ofFn _ _ _ _ _ _ _ (fun k => ?_)
      unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
      rw [ite_eq_right (by decide : ¬ 34 ≤ 30)]; unfold wideNK
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    rw [hw]
    have hrg := readG_of_words (fun m : Tail => Wire.foldedMessage vRest m.val) j
    exact hrg
  have hlastW : ∀ j : Tail, lastWeightOrd D₀ A mEx r.w ord j = dualVectorNK (pointsNK e₀ z) z e₀ rawP j.val := fun j => by
    unfold lastWeightOrd dualVectorNK
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        completeAir_folded_eq_relationWeight pay.data.toStatement pts r.w
          (funext hcoins.2.2.2.2.2.1) hcoins.2.2.2.2.2.2.1 hcoins.2.2.2.2.2.2.2.2.1
          hcoins.2.2.2.2.2.2.2.2.2.1 hcoins.2.2.2.2.2.2.2.2.2.2.1 j,
        completeAir_queryOrd_eq_queryWeight pay.data.toStatement z rawP r.w ord
          hord_k hcoins.2.2.2.2.2.2.2.2.2.2.2.1 j,
        hcoins.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  -- Direct 6-step `running` induction using `Wire.reducePairs` + `quad_restore_eq_cube_round` + `Cube.advance`!
  have hlp_gen : ∀ (k : ℕ) (hk : k < 6),
      IOP.lastPoint D₀ mEx r.w ⟨k, hk⟩ = algebraMap F G (scalar e₀ rawP (228 + 3 * k)) := fun k hk => by
    unfold IOP.lastPoint
    exact (congrArg v2Geometry.e (hcoins.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨k, hk⟩)).trans rfl
  have hred_lower : ∀ (rem k : ℕ) (hk : k + rem = 6) (f0 : ℕ → G) (v : Cube.Vector G rem),
      (∀ j : Fin (2 ^ rem), v j = Wire.reducePairs e₀ rawP f0 k j.val) →
      Cube.evaluate rem v (fun m : Fin rem => IOP.lastPoint D₀ mEx r.w ⟨k + m.val, by omega⟩) =
        Wire.reducePairs e₀ rawP f0 6 0 := by
    intro rem
    induction rem with
    | zero =>
      intro k hk f0 v hv
      have hk6 : k = 6 := by omega
      subst hk6; simpa [Cube.evaluate] using hv 0
    | succ rem ih =>
      intro k hk f0 v hv
      unfold Cube.evaluate
      have hk_lt : k < 6 := by omega
      have hstep_v : ∀ j : Fin (2 ^ rem),
          Cube.lower v (IOP.lastPoint D₀ mEx r.w ⟨k + 0, by omega⟩) j =
            Wire.reducePairs e₀ rawP f0 (k + 1) j.val := fun j => by
        unfold Cube.lower Cube.sectionAt Wire.reducePairs
        simp only [eval_add, eval_C, eval_mul, eval_X]
        have hv' : ∀ x : Fin (2 ^ rem) × Fin 2, v (finProdFinEquiv x) =
            Wire.reducePairs e₀ rawP f0 k (finProdFinEquiv x).val := fun x => hv _
        have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by simp [finProdFinEquiv] <;> omega
        have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by simp [finProdFinEquiv] <;> omega
        rw [hv' (j, 0), hv' (j, 1), h0, h1]
        have hlp : IOP.lastPoint D₀ mEx r.w ⟨k + 0, by omega⟩ = algebraMap F G (scalar e₀ rawP (228 + 3 * k)) :=
          hlp_gen k hk_lt
        rw [hlp]
      have htail : Fin.tail (fun m : Fin (rem + 1) => IOP.lastPoint D₀ mEx r.w ⟨k + m.val, by omega⟩) =
          (fun m : Fin rem => IOP.lastPoint D₀ mEx r.w ⟨(k + 1) + m.val, by omega⟩) := by
        funext m
        exact congrArg (IOP.lastPoint D₀ mEx r.w) (Fin.ext (by show k + (m.val + 1) = k + 1 + m.val; omega))
      rw [htail]
      exact ih (k + 1) (by omega) _ _ hstep_v
  have hrun_cert : ∀ k ≤ 6,
      IOP.Sequential.running (fun j : Fin 6 => quad (bodies t r.script .finalRounds j.val))
        (IOP.lastPoint D₀ mEx r.w) (startLast D₀ ⟨bodies t r.script, leaves, r.w⟩) k =
      ∑ j ∈ Finset.range (2 ^ (6 - k)),
        Wire.reducePairs e₀ rawP (Wire.foldedMessage vRest) k j *
        Wire.reducePairs e₀ rawP (dualVectorNK (pointsNK e₀ z) z e₀ rawP) k j := by
    intro k; induction k with
    | zero =>
      intro _
      rw [IOP.Sequential.running]
      unfold startLast
      change readG (bodies t (script log) .finalBatch 0) 0 + v2Geometry.e (r.w .finalBatch) * readG (bodies t (script log) .finalBatch 0) 1 = _
      have hc0 := hclaims_read 0
      have hc1 := hclaims_read 1
      rw [Fin.val_zero] at hc0
      rw [Fin.val_one] at hc1
      rw [hb49, hc0, hc1]
      unfold claimsNK Wire.dot64 Wire.reducePairs dualVectorNK
      have hE : v2Geometry.e (r.w .finalBatch) = algebraMap F G (scalar e₀ rawP 225) := by
        rw [hcoins.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      simp only [Nat.sub_zero, ↓reduceIte, show (2 : ℕ) ^ 6 = 64 by decide, hE]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.one_ne_zero, if_false, if_true]
      change _ = _ * (_ + algebraMap F G _ * _)
      ring
    | succ k ih =>
      intro hk
      rw [IOP.Sequential.running, dif_pos (by omega : k < 6), ih (by omega)]
      let u_k : Cube.Vector G ((6 - (k + 1)) + 1) := fun j => Wire.reducePairs e₀ rawP (Wire.foldedMessage vRest) k j.val
      let v_k : Cube.Vector G ((6 - (k + 1)) + 1) := fun j => Wire.reducePairs e₀ rawP (dualVectorNK (pointsNK e₀ z) z e₀ rawP) k j.val
      have hdot_eq : (∑ j ∈ Finset.range (2 ^ (6 - k)),
          Wire.reducePairs e₀ rawP (Wire.foldedMessage vRest) k j *
          Wire.reducePairs e₀ rawP (dualVectorNK (pointsNK e₀ z) z e₀ rawP) k j) = IOP.dot u_k v_k := by
        unfold IOP.dot
        rw [show 6 - k = (6 - (k + 1)) + 1 by omega, ← Fin.sum_univ_eq_sum_range]
      rw [hdot_eq]
      have hdiv : 32 / 2 ^ k = 2 ^ (6 - (k + 1)) := by
        have hk5 : k ≤ 5 := by omega
        interval_cases k <;> decide
      have hread_k : ∀ b : Fin 2, readG (bodies t r.script .finalRounds k) b.val =
          certificateAtNK (pointsNK e₀ z) z e₀ rawP vRest k b.val := fun b => by
        change readG (bodies t (script log) .finalRounds (⟨k, by omega⟩ : Fin 6).val) b.val = _
        rw [hb_cert ⟨k, by omega⟩]
        have hw : Online.body req W L i (50 + k) 80 = (List.ofFn fun j : Fin (10 * 2) =>
            le32 (Wire.limb j.val (certificateAtNK (pointsNK e₀ z) z e₀ rawP vRest k (j.val / 10))).val).flatten := by
          rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
          refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_); unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
          rw [ite_eq_right (by omega : ¬ 50 + k ≤ 30)]; unfold wideNK
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              show 50 + k - 50 = k by omega]
          rfl
        rw [hw]; exact readG_of_words (fun m : Fin 2 => certificateAtNK (pointsNK e₀ z) z e₀ rawP vRest k m.val) b
      have hb0 : readG (bodies t r.script .finalRounds k) 0 = ∑ j : Fin (2 ^ (6 - (k + 1))),
          u_k (finProdFinEquiv (j, (0 : Fin 2))) * v_k (finProdFinEquiv (j, (0 : Fin 2))) := by
        refine (hread_k 0).trans ?_; unfold certificateAtNK; rw [hdiv, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by simp [finProdFinEquiv] <;> omega
        simp [u_k, v_k, h0]
      have hb1 : readG (bodies t r.script .finalRounds k) 1 = ∑ j : Fin (2 ^ (6 - (k + 1))),
          (u_k (finProdFinEquiv (j, (1 : Fin 2))) - u_k (finProdFinEquiv (j, (0 : Fin 2)))) *
          (v_k (finProdFinEquiv (j, (1 : Fin 2))) - v_k (finProdFinEquiv (j, (0 : Fin 2)))) := by
        refine (hread_k 1).trans ?_; unfold certificateAtNK; rw [hdiv, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by simp [finProdFinEquiv] <;> omega
        have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by simp [finProdFinEquiv] <;> omega
        simp [u_k, v_k, h0, h1]
      have hrest_eq := quad_restore_eq_cube_round u_k v_k (bodies t r.script .finalRounds k) hb0 hb1
      rw [hrest_eq, Cube.advance, IOP.dot, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlp : IOP.lastPoint D₀ mEx r.w ⟨k, by omega⟩ = algebraMap F G (scalar e₀ rawP (228 + 3 * k)) :=
        hlp_gen k (by omega)
      have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by simp [finProdFinEquiv] <;> omega
      have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by simp [finProdFinEquiv] <;> omega
      simp only [Cube.lower, Cube.sectionAt, eval_add, eval_C, eval_mul, eval_X, u_k, v_k, h0, h1, hlp, Wire.reducePairs]
  have hrun6 := hrun_cert (5 + 1) (by omega)
  have hsub : 6 - (5 + 1) = 0 := rfl
  simp only [hsub, pow_zero, Finset.range_one, Finset.sum_singleton] at hrun6
  have hev_u := hred_lower 6 0 (by omega) (Wire.foldedMessage vRest) T.final
    (fun j => by rw [hTfinal j]; rfl)
  have hev_v := hred_lower 6 0 (by omega) (dualVectorNK (pointsNK e₀ z) z e₀ rawP) (lastWeightOrd D₀ A mEx r.w ord)
    (fun j => by rw [hlastW j]; rfl)
  have hch_cert := IOP.Sequential.boundaries (n := 5)
    (fun j : Fin 6 => quad (bodies t r.script .finalRounds j.val))
    (IOP.lastPoint D₀ mEx r.w) (startLast D₀ ⟨bodies t r.script, leaves, r.w⟩)
  rw [hrun6, hstart_eq] at hch_cert
  have hu : Cube.evaluate 6 T.final (IOP.lastPoint D₀ mEx r.w) =
      Wire.reducePairs e₀ rawP (Wire.foldedMessage vRest) 6 0 := by
    rw [← hev_u]
    exact congrArg (Cube.evaluate 6 T.final) (funext fun m => congrArg (IOP.lastPoint D₀ mEx r.w) (Fin.ext (Nat.zero_add _).symm))
  have hv : Cube.evaluate 6 (lastWeightOrd D₀ A mEx r.w ord) (IOP.lastPoint D₀ mEx r.w) =
      Wire.reducePairs e₀ rawP (dualVectorNK (pointsNK e₀ z) z e₀ rawP) 6 0 := by
    rw [← hev_v]
    exact congrArg (Cube.evaluate 6 (lastWeightOrd D₀ A mEx r.w ord)) (funext fun m => congrArg (IOP.lastPoint D₀ mEx r.w) (Fin.ext (Nat.zero_add _).symm))
  have hA : ∀ f p, A.finalEval f p = Cube.evaluate 6 f p := fun _ _ => rfl
  have hcert : T.certificate = IOP.Sequential.sent (fun j : Fin 6 => quad (bodies t r.script .finalRounds j.val))
      (IOP.lastPoint D₀ mEx r.w) (lastClaimOrd D₀ mEx T r.w ord) := by
    rw [← hstart_eq]; rfl
  rw [hA, hA, hu, hv, hcert]
  exact hch_cert
end V2.Complete9.HonestNK
