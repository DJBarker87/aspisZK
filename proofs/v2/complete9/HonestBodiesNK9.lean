import complete9.HonestCoinsNK9

/-! Body agreement for the fixed rows, stated once for free variables. -/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling.Fifteen.Arith V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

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


theorem op_row27 (st : Stops) : operation st (1 + 3 * 27) = .absorb 27 := by
  unfold operation; simp

theorem stageOf_final (j : Fin 6) : stageOf (50 + j.val) = (.finalRounds, j.val) := by
  have := j.isLt
  unfold stageOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp

section rows
variable (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
include hlive hverd hinj

theorem honest_body_lo (r : ℕ) (hr : r < 28) (hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) (1 + 3 * r) = .absorb r)
    (tag : Bytes) (n : ℕ) (hsh : Exchange.shape r = some (tag, n))
    (har : (stageOf r).2 < arity (stageOf r).1) :
    bodies (honestTrace H (honestL pay valid H s) i)
      (script (honestRecorded pay valid H s i hlive hverd hinj)) (stageOf r).1 (stageOf r).2 =
      Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i r n :=
  honest_bodies_eq pay valid H s i hlive hverd hinj r ⟨1 + 3 * r, by omega⟩
    (List.mem_append_left _ (List.mem_append_left _ (mem_producerPrefix_triple hr))) hop tag n hsh har

theorem honest_body_final (m : ℕ) (hm : m < 7) (tag : Bytes) (n : ℕ)
    (hsh : Exchange.shape (49 + m) = some (tag, n))
    (har : (stageOf (49 + m)).2 < arity (stageOf (49 + m)).1) :
    bodies (honestTrace H (honestL pay valid H s) i)
      (script (honestRecorded pay valid H s i hlive hverd hinj)) (stageOf (49 + m)).1 (stageOf (49 + m)).2 =
      Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i (49 + m) n :=
  honest_bodies_eq pay valid H s i hlive hverd hinj (49 + m) ⟨224 + 3 * m, by omega⟩
    (List.mem_append_right _ (mem_producerSuffix_final hm)) (op_final_absorb _ m) tag n hsh har

theorem honest_body_34 :
    bodies (honestTrace H (honestL pay valid H s) i)
      (script (honestRecorded pay valid H s i hlive hverd hinj)) .queries 0 =
      Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i 34 2560 :=
  honest_bodies_eq pay valid H s i hlive hverd hinj 34 ⟨204, by decide⟩
    (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
    (by unfold operation; simp) [] 2560 (by unfold Exchange.shape; simp) (by simp [stageOf, arity])

theorem honest_body_cert (j : Fin 6) :
    bodies (honestTrace H (honestL pay valid H s) i)
      (script (honestRecorded pay valid H s i hlive hverd hinj)) .finalRounds j.val =
      Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i (50 + j.val) 80 := by
  have hj := j.isLt
  have h := honest_bodies_eq pay valid H s i hlive hverd hinj (49 + (j.val + 1)) ⟨224 + 3 * (j.val + 1), by omega⟩
    (List.mem_append_right _ (mem_producerSuffix_final (show j.val + 1 < 7 by omega))) (op_final_absorb _ (j.val + 1))
    [] 80 (by fin_cases j <;> (unfold Exchange.shape; simp)) (by rw [show 49 + (j.val + 1) = 50 + j.val by omega, stageOf_final j]; exact hj)
  rw [show 49 + (j.val + 1) = 50 + j.val by omega, stageOf_final j] at h
  exact h

end rows

theorem stageOf_masked (j : Fin 10) : stageOf (17 + j.val) = (.masked, j.val) := by
  have := j.isLt
  unfold stageOf
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp

theorem body_eq_words (c : Online.Request) (w : Online.Coins) (l : Online.Log) (i : Fin 8) (r n : ℕ)
    (h4 : r ≠ 4) (h31 : r ≠ 31) (h33 : r ≠ 33) :
    Online.body c w l i r n = Online.words c w l i r (n / 4) := by
  unfold Online.body; rw [if_neg h4, if_neg h31, if_neg h33]

theorem words_eq_ofFn (c : Online.Request) (w : Online.Coins) (l : Online.Log) (i : Fin 8) (r m : ℕ)
    (v : Fin m → M)
    (h : ∀ j : Fin m, c.arithmetic.body (w.expansion i) (replies l i) r j.val = v j) :
    Online.words c w l i r m = (List.ofFn fun j : Fin m => le32 (v j).val).flatten := by
  unfold Online.words
  congr 2; funext j; rw [h j]

theorem running_succ_lt {K : Type} [Field K] {d n : ℕ} (raw : Fin n → IOP.Short K (d + 1)) (r : Fin n → K)
    (st : K) (k : ℕ) (hk : k < n) :
    IOP.Sequential.running raw r st (k + 1) =
      (IOP.Sequential.restore (raw ⟨k, hk⟩) (IOP.Sequential.running raw r st k)).val.eval (r ⟨k, hk⟩) := by
  rw [IOP.Sequential.running, dif_pos hk]

end V2.Complete9.HonestNK
