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
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.RankUpper V2.NKWallet.Mask.AttemptedNK
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.NKWallet.Join.ArithOpeningLogNK V2.NKWallet.Join.RealCausalNK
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
  V2.ZK5.Concrete.full jointMatrixNK V2.NKWallet.Mask.RealArithNK.freeMapNK jointVecNK

theorem phase_sem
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
    Chain (fun j => (T.semantic j).val) (r.w .masked) T.total (IOP.terminal D₀ A mEx r.w T.answers) := by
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
  have hsem0 := Sequential.semantic D₀ v2Layout ⟨bodies t r.script, leaves, r.w⟩
  have hb16 : bodies t (script log) .eta 0 = Online.body req W L i 16 20 :=
    honest_body_lo pay valid H s i hlive hverd hinj 16 (by norm_num) (op_lo_absorb _ (by norm_num : 16 < 27))
      [(2 : UInt8)] 20 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
  have hb_sem : ∀ j : Fin 10, bodies t (script log) .masked j.val = Online.body req W L i (17 + j.val) 540 := fun j => by
    have h := honest_body_lo pay valid H s i hlive hverd hinj (17 + j.val) (by omega)
      (op_lo_absorb _ (by omega : 17 + j.val < 27)) [(2 : UInt8)] 540
      (by fin_cases j <;> (unfold Exchange.shape; simp)) (by rw [stageOf_masked]; exact j.isLt)
    rw [stageOf_masked] at h; exact h
  have hb27 : bodies t (script log) .ood 0 = Online.body req W L i 27 2400 :=
    honest_body_lo pay valid H s i hlive hverd hinj 27 (by norm_num) (op_row27 _)
      [(3 : UInt8)] 2400 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])
  -- Use the exact model summand chain from `ArithReplaySem`!
  let pts5 := pointsNK e₀ z
  let fix := realFixedNK e₀ t_w (Wire.Joint.X d_exp) rawP (actOf (Wire.Joint.X d_exp) (copyCh e₀ rawP))
  let u := correctedNK pts5 (takeNK (Ydraw e₀ d_exp))
  let f : Payment.Point → F :=
    Payment.NKCopy.summandNK a_in.statement (fullTraceNK pts5 fix u) fix.z fix.theta fix.y fix.mu (Honest.value e₀ 21 z.2)
  have hind : Payment.Individual f := Payment.NKCopy.individualNK _ _ _ _ _ _ _
  have hchain := Payment.partialChain hind pts.x
  let y2 := messageNK pts5 a_in.statement fix (Honest.value e₀ 21 z.2) u
  let last := Payment.NKCopy.terminalAtNK a_in.statement fix.z fix.theta fix.y fix.mu
    (Honest.value e₀ 21 z.2) pts5.x (varyNK pts5 fix u pts5.x)
  have ht29 : ∀ rr, fix.t 29 rr = 0 := fun rr => by
    simp only [fix, realFixedNK, realTraceNK, show (29 : IOP.Col).val = 29 from rfl,
      dite_eq_right (by decide : ¬(29 < 27)), ite_eq_right (by decide : (29 : ℕ) ≠ 27),
      ite_eq_right (by decide : (29 : ℕ) ≠ 28)]
  have hf_eq : (fun pt => Payment.NKCopy.terminalAtNK a_in.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2) pt (varyNK pts5 fix u pt)) = f :=
    hf_eq_gen a_in.statement pts5 fix ht29 u (Honest.value e₀ 21 z.2)
  have hy2 : y2 = Payment.coefficients pts.x f := by
    have hm := messageNK_eq_coefficients pts5 a_in.statement fix (Honest.value e₀ 21 z.2) u
    rw [hf_eq] at hm; exact hm
  have hlast : last = f pts.x := congrFun hf_eq pts.x
  have hlast_end : endValueNK a_in e₀ rawP pts5 b_full y1 = last :=
    hlast_end_gen' a_in e₀ t_w ht_norm (Wire.Joint.X d_exp) rawP
      (actOf (Wire.Joint.X d_exp) (copyCh e₀ rawP)) z rfl d_exp pts5 rfl w_base rfl b_full rfl v_joint rfl y1 rfl
      fix rfl u rfl (Honest.value e₀ 21 z.2) rfl
  have hbody16 : Online.body req W L i 16 20 =
      (List.ofFn fun j : Fin (5 * 1) => le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
        (backward pts y2 last 10)).val).flatten := by
    rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
    unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
    rw [ite_eq_left (by decide : 16 ≤ 30), ite_eq_left rfl]
    rw [V2.ZK5.Concrete.Fibre.Base.component, V2.ZK3.Concrete.Fibre.Base.component]
    rfl
  have htot : T.total = ∑ b : IOP.Bits, f (Payment.bitPoint b) := by
    change readF (bodies t (script log) .eta 0) 0 = _
    rw [hb16, hbody16]
    have hrf := readF_of_words (fun _ : Fin 1 => backward pts y2 last 10) 0
    simp only [Fin.val_zero] at hrf
    rw [hrf, hy2, hlast]
    exact (Wire.recoverRounds pts hind 0).1
  have hrun : ∀ (k : ℕ) (hk : k ≤ 10),
      IOP.Sequential.running (fun j : Fin 10 => sem (bodies t r.script .masked j.val)) (r.w .masked) T.total k =
        if k = 0 then ∑ b : IOP.Bits, f (Payment.bitPoint b)
        else (Payment.partialPoly hind ⟨k - 1, by omega⟩ (V2.Sound.prefixAt ⟨k - 1, by omega⟩ pts.x)).val.eval (pts.x ⟨k - 1, by omega⟩) := by
    intro k; induction k with
    | zero => intro _; simp [IOP.Sequential.running, htot]
    | succ k ih =>
      intro hk
      have hrs := running_succ_lt (K := F) (d := 26) (n := 10)
        (fun j : Fin 10 => sem (bodies t r.script .masked j.val)) (r.w .masked) T.total k (by omega)
      rw [hrs, ih (by omega)]
      let kk : Fin 10 := ⟨k, by omega⟩
      let qpoly := Payment.partialPoly hind kk (V2.Sound.prefixAt kk pts.x)
      have hrec := (Wire.recoverRounds pts hind kk).2
      have hbody_k : bodies t r.script .masked k =
          (List.ofFn fun j : Fin (5 * 27) =>
            le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (sentAt pts y2 last kk ⟨j.val / 5, by omega⟩)).val).flatten := by
        change bodies t (script log) .masked kk.val = _
        rw [hb_sem kk]; rw [body_eq_words _ _ _ _ _ _ (by omega) (by omega) (by omega)]
        refine words_eq_ofFn _ _ _ _ _ _ _ (fun j => ?_)
        unfold req honestReq RealArithInstanceNK.realArithNK; dsimp only
        rw [ite_eq_left (by omega : 17 + kk.val ≤ 30), ite_eq_right (by omega : 17 + kk.val ≠ 16),
            ite_eq_left (by omega : 17 + kk.val < 27)]
        have hj := j.isLt
        have hfk : Fin.ofNat 10 (17 + kk.val - 17) = kk := Fin.ext (by
          show (17 + kk.val - 17) % 10 = kk.val; omega)
        have hfj : Fin.ofNat 27 (j.val / 5) = ⟨j.val / 5, by omega⟩ := Fin.ext (by
          show j.val / 5 % 27 = j.val / 5; omega)
        rw [hfk, hfj]
        rw [V2.ZK5.Concrete.Fibre.Base.component, V2.ZK3.Concrete.Fibre.Base.component]
        rfl
      have hcoeffs : ∀ m : Fin 27, readF (bodies t r.script .masked k) m.val =
          if m.val = 0 then qpoly.val.coeff 0 else qpoly.val.coeff (m.val + 1) := fun m => by
        rw [hbody_k, readF_of_words (sentAt pts y2 last kk) m]
        unfold sentAt
        by_cases hm0 : m.val = 0
        · rw [ite_eq_left hm0, ite_eq_left hm0, hy2, hlast, hrec]
        · rw [ite_eq_right hm0, ite_eq_right hm0, hy2, Payment.recovers pts.x hind]
          have hround : Payment.roundAt ⟨27 * kk.val + m.val, by omega⟩ = kk := Fin.ext (by simp [Payment.roundAt]; omega)
          have hmod : (27 * kk.val + m.val) % 27 = m.val := by omega
          simp only [hround, hmod]; rfl
      have hbound : qpoly.val.eval 0 + qpoly.val.eval 1 =
          if k = 0 then ∑ b : IOP.Bits, f (Payment.bitPoint b)
          else (Payment.partialPoly hind ⟨k - 1, by omega⟩ (V2.Sound.prefixAt ⟨k - 1, by omega⟩ pts.x)).val.eval (pts.x ⟨k - 1, by omega⟩) := by
        cases k with
        | zero => simp only [↓reduceIte]; simpa [qpoly, kk, IOP.boundary] using hchain.first
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          let km1 : Fin 9 := ⟨k', by omega⟩
          simpa [qpoly, kk, km1, IOP.boundary] using hchain.step km1
      rw [Arith.sem_restore_eval_eq qpoly _ ((r.w .masked : Fin 10 → F) kk) hbound (bodies t r.script .masked k) hcoeffs,
          hcoins.2.2.2.2.2.1 kk]
      simp [qpoly, kk]
      rfl
  have hrun10 : IOP.Sequential.running (fun j : Fin 10 => sem (bodies t r.script .masked j.val)) (r.w .masked) T.total 10 =
      f pts.x := by
    rw [hrun 10 le_rfl]; simp only [show (10 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hlast_ev := hchain.last
    exact hlast_ev
  -- Finally show `IOP.terminal D₀ A mEx r.w T.answers = f pts.x`!
  have hans_4 : ∀ (p : Fin 4) (col : Col), T.answers (Fin.castLE (by decide) p) col =
      answerAt b_full y1 p.val col := fun p col => by
    change readAnswers (bodies t (script log) .ood 0) (bodies t (script log) .affineBatch 0)
      (Fin.castLE (by decide) p) col = _
    unfold readAnswers; simp only [Fin.val_castLE, p.isLt, ↓reduceIte]; rw [hb27]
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
    have hrf := readF_of_words (fun m : Fin 120 => answerAt b_full y1 (m.val / 30) (Fin.ofNat 30 m.val))
      ⟨30 * p.val + col.val, by omega⟩
    have hd : (30 * p.val + col.val) / 30 = p.val := by omega
    have hm : Fin.ofNat 30 (30 * p.val + col.val) = col := Fin.ext (by simp [Fin.ofNat])
    simp only [Fin.val_mk] at hrf
    rw [hd, hm] at hrf
    exact hrf
  have hterm_eq : IOP.terminal D₀ A mEx r.w T.answers = f pts.x :=
    (terminal_eq_endValue a_in pay.data.toStatement rfl e₀ rawP pts5 b_full y1 r.w hcoins.1 hcoins.2.1 hcoins.2.2.1
      hcoins.2.2.2.1 hcoins.2.2.2.2.1 hcoins.2.2.2.2.2.1 T.answers hans_4).trans (hlast_end.trans hlast)
  rw [hterm_eq, ← hrun10]
  exact hsem0
end V2.Complete9.HonestNK
