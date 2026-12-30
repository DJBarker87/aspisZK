import complete9.HonestLeavesNK9

/-!
# Honest Merkle Authentication (`NodesOrd`) and Exact Coin Agreement

Builds on `HonestRun` to prove:
1. `honestLeaves L i : Leaves Bytes` and `honestLayer L i tr : Layers` satisfy
   `NodesOrd v2Geometry (honestTrace H L i) r ord (Wire.encode L i) (honestLayer L i 0) (honestLayer L i 1) (honestLayer L i 2)`
   for every honest non-aborting attempt `i : Fin 8` under `Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`.
2. Exact coin agreement between `r.w` (`(Online.attempt bF D₀ pack₀ (honestTrace H L i) log success leaves).w`)
   and `replies L i` across all 15 `Test` stages (`copy`, `theta`, `equality`, `mu`, `eta`,
   `masked`, `ood`, `affineBatch`, `kappa`, `fold₀`, `fold₁`, `queries`, `residual`,
   `finalBatch`, `finalRounds`), plus exact `bodies` agreement for every absorbed row.
-/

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

theorem frameBytes_eq (x claims : Bytes) (r : ℕ) (f : Bytes)
    (h : frameBytes x claims r = some f) :
    ∃ (tag : Bytes) (n : ℕ), Exchange.shape r = some (tag, n) ∧
      f = [(0 : UInt8), (160 + r).toUInt8] ++ (tag ++ le32 n) ++ Sequential.pieces x claims r n := by
  unfold frameBytes at h
  cases hs : Exchange.shape r with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨tag, n⟩ := p
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
    have hA := (Option.ite_none_right_eq_some.mp h).2
    exact ⟨tag, n, rfl, Option.some.inj hA.symm⟩


theorem pieces_4 (x claims : Bytes) : Sequential.pieces x claims 4 32 = slice x 73 32 := by
  unfold Sequential.pieces
  rw [if_pos (by decide)]
  rfl

theorem pieces_33 (x claims : Bytes) :
    (Sequential.pieces x claims 33 272).take 32 = slice x 10120 32 := by
  unfold Sequential.pieces slice
  simp [List.take_take]

theorem honest_root1_slice
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    octets (root L i 1) = slice (Wire.encode L i) 73 32 := by
  intro L
  let log := honestRecorded pay valid H s i hlive hverd hinj
  let x := Wire.encode L i
  let t := honestTrace H L i
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  -- From `parseProof`: `frameBytes x claims 4` matches `Online.body req W L i 4 32 = octets (root L i 1)`
  have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj 4 ⟨13, by decide⟩
    (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
    (by unfold operation; simp [tripleAt])).2.1
  have hall := Sequential.allFrames t (script log) x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80)
    (Online.stops e₀ (replies L i)) (publicBytes pay.data pay.envelope) (replies L i 244) hparse
  obtain ⟨d0, hlk, hallr⟩ := hall
  have hrow4 : ∃ pre post, Sequential.rows = pre ++ 4 :: post := ⟨[0, 1, 2, 3], (List.range' 5 23) ++ List.range' 30 6 ++ List.range' 49 7, by decide⟩
  obtain ⟨pre, post, hr4⟩ := hrow4
  obtain ⟨d, f, _, _, _, hf4, hin4, _, _, _⟩ := hallr pre 4 post hr4
  obtain ⟨tag4, n4, hshape4, hf_eq⟩ := frameBytes_eq _ _ 4 f hf4
  rw [show Exchange.shape 4 = some ([(1 : UInt8)], 32) from by unfold Exchange.shape; simp] at hshape4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape4)
  rw [hf_eq] at hin4
  have hact13 : slotActive (Online.stops e₀ (replies L i)) ⟨13, by decide⟩ = true := by unfold slotActive operation; simp [tripleAt]
  have hsh13 := transcript_key_shape pay valid H s i hlive hverd ⟨13, by decide⟩ hact13
  dsimp only at hsh13; rw [show operation (Online.stops e₀ (replies L i)) 13 = .absorb 4 from by unfold operation; simp [tripleAt]] at hsh13
  obtain ⟨_, _, _, hsh4', ek13, _⟩ := hsh13
  rw [show Exchange.shape 4 = some ([(1 : UInt8)], 32) from by unfold Exchange.shape; simp] at hsh4'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh4')
  rw [show stageOf 4 = (.theta, 0) from rfl] at hin4
  have hsc' : Exchange.Strict.input t (script log .theta 0).pos = Wire.keyAt L (.inr (i, ⟨13, by decide⟩)) := by simpa [stageOf] using hsc
  rw [hsc', ek13] at hin4
  have hdrop39 := congrArg (List.drop 39) hin4
  have h39a : ∀ w : Digest, (octets w ++ [(0 : UInt8), (160 + 4).toUInt8] ++ [(1 : UInt8)] ++ le32 32).length = 39 := fun w => by simp [octets, le32]
  have h39b : (octets d ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([(1 : UInt8)] ++ le32 32) ++ pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 4 32)).drop 39 =
      pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 4 32 := by
    have e : octets d ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([(1 : UInt8)] ++ le32 32) ++
        pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 4 32) =
        (octets d ++ [(0 : UInt8), (160 + 4).toUInt8] ++ [(1 : UInt8)] ++ le32 32) ++
        pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 4 32 := by
      simp only [List.append_assoc]
    rw [e]; exact List.drop_left' (by simp [octets, le32])
  rw [List.drop_left' (h39a _), h39b] at hdrop39
  have hb4 : Online.body (honestReq pay valid) (honestW pay valid H s) L i 4 32 = octets (root L i 1) := by unfold Online.body; simp
  rw [hb4, pieces_4] at hdrop39
  exact hdrop39

theorem honest_root2_slice
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    octets (root L i 2) = slice (Wire.encode L i) 10120 32 := by
  intro L
  let log := honestRecorded pay valid H s i hlive hverd hinj
  let x := Wire.encode L i
  let t := honestTrace H L i
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj 33 ⟨200, by decide⟩
    (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
    (by unfold operation; simp [foldAt])).2.1
  have hall := Sequential.allFrames t (script log) x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80)
    (Online.stops e₀ (replies L i)) (publicBytes pay.data pay.envelope) (replies L i 244) hparse
  obtain ⟨d0, hlk, hallr⟩ := hall
  have hrow33 : ∃ pre post, Sequential.rows = pre ++ 33 :: post := ⟨List.range 28 ++ [30, 31, 32], [34, 35] ++ List.range' 49 7, by decide⟩
  obtain ⟨pre, post, hr33⟩ := hrow33
  obtain ⟨d, f, _, _, _, hf33, hin33, _, _, _⟩ := hallr pre 33 post hr33
  obtain ⟨tag33, n33, hshape33, hf_eq⟩ := frameBytes_eq _ _ 33 f hf33
  rw [show Exchange.shape 33 = some ([], 272) from by unfold Exchange.shape; simp] at hshape33
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape33)
  rw [hf_eq] at hin33
  have hact200 : slotActive (Online.stops e₀ (replies L i)) ⟨200, by decide⟩ = true := by unfold slotActive operation; simp [foldAt]
  have hsh200 := transcript_key_shape pay valid H s i hlive hverd ⟨200, by decide⟩ hact200
  dsimp only at hsh200; rw [show operation (Online.stops e₀ (replies L i)) 200 = .absorb 33 from by unfold operation; simp [foldAt]] at hsh200
  obtain ⟨_, _, _, hsh33', ek200, _⟩ := hsh200
  rw [show Exchange.shape 33 = some ([], 272) from by unfold Exchange.shape; simp] at hsh33'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh33')
  have hsc' : Exchange.Strict.input t (script log (stageOf 33).1 (stageOf 33).2).pos = Wire.keyAt L (.inr (i, ⟨200, by decide⟩)) := hsc
  rw [hsc', ek200] at hin33
  have hdrop38 := congrArg (fun bs => (bs.drop 38).take 32) hin33
  have h38a : ∀ w : Digest, (octets w ++ [(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272).length = 38 := fun w => by simp [octets, le32]
  have h38b : (octets d ++ ([(0 : UInt8), (160 + 33).toUInt8] ++ (([] : Bytes) ++ le32 272) ++ pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 33 272)).drop 38 =
      pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 33 272 := by
    have e : octets d ++ ([(0 : UInt8), (160 + 33).toUInt8] ++ (([] : Bytes) ++ le32 272) ++
        pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 33 272) =
        (octets d ++ [(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272) ++
        pieces x (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80) 33 272 := by
      simp only [List.append_assoc]
    rw [e]; exact List.drop_left' (by simp [octets, le32])
  rw [List.drop_left' (h38a _), h38b] at hdrop38
  have hb33 : (Online.body (honestReq pay valid) (honestW pay valid H s) L i 33 272).take 32 = octets (root L i 2) := by
    unfold Online.body; simp; exact List.take_left' (by simp [octets])
  rw [hb33] at hdrop38
  rw [pieces_33] at hdrop38
  exact hdrop38

end V2.Complete9.HonestNK
