import complete9.HonestMerkleNK9
import complete9.HonestCoinsNK9
import complete9.HonestAcceptANK9
import complete9.PhaseSemNK9
import complete9.PhaseClaims0NK9
import complete9.PhaseClaims1NK9
import complete9.PhaseFinalNK9

/-!
# Honest Verifier-Model Acceptance (`WireAcceptance`, `ModelAccepted`)

Thin assembly of the phase theorems (`phase_sem`, `phase_claims0`, `phase_claims1`,
`phase_final`) with the Merkle/stops facts of `HonestMerkle` and the coin facts of `HonestCoins`.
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

/-- Exact `WireAcceptance` for any honest non-aborting attempt `i : Fin 8` under
`Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`. -/
theorem honest_wireAcceptance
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
    V2.Complete9.RevNK.WireAcceptanceNK log succ (honestLeaves L i) pay.data pay.envelope
      (Wire.encode L i)
      (Online.body req W L i 49 80)
      (Online.stops e₀ (replies L i)) := by
  intro req W L log succ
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
  obtain ⟨hcirc, q, hq⟩ := verdict_inr_some_parts L i hverd
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  have hNodes := honest_nodesOrd pay valid H s i hlive hverd hinj
  have hwq := honest_w_queries pay valid H s i hlive hverd hinj q hq
  have hcoins := honest_coins_eq pay valid H s i hlive hverd hinj
  -- 1. `AcceptOrd.distinct` (directly from `circles e₀ z.1.1 ≠ none` + `hcoins`)
  have hdistinct : let o := IOP.points D₀ mEx r.w; o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
    obtain ⟨zz, hz⟩ := Option.ne_none_iff_exists'.mp hcirc
    have hpt : ∀ k : Fin 3, pts.t k = (zz k).val := fun k => points_t_eq rawP zz hz k
    intro o
    have hood := hcoins.2.2.2.2.2.2.1
    show (IOP.points D₀ mEx r.w).1 ≠ (IOP.points D₀ mEx r.w).2.1 ∧
      (IOP.points D₀ mEx r.w).1 ≠ (IOP.points D₀ mEx r.w).2.2 ∧
      (IOP.points D₀ mEx r.w).2.1 ≠ (IOP.points D₀ mEx r.w).2.2
    rw [hood]
    dsimp only
    rw [hpt 0, hpt 1, hpt 2]
    exact ⟨fun h => absurd (zz.injective (Subtype.ext h)) (by decide),
      fun h => absurd (zz.injective (Subtype.ext h)) (by decide),
      fun h => absurd (zz.injective (Subtype.ext h)) (by decide)⟩
  -- 2. `AcceptOrd.first` and `AcceptOrd.second` (from `P9.Absorption.folds`)
  have hfolds : foldIn T.first.val = IOP.claim D₀ mEx T r.w ∧ foldIn T.second.val = firstOut D₀ mEx T r.w :=
    folds_fillScaled v2Layout ⟨bodies t r.script, leaves, r.w⟩ v2Codes leaves
  have hsemantic := phase_sem pay valid H s i hlive hverd hinj
  obtain ⟨_, hclaims0⟩ := phase_claims0 pay valid H s i hlive hverd hinj
  obtain ⟨hcheck, hclaims1⟩ := phase_claims1 pay valid H s i hlive hverd hinj
  have hfinal := phase_final pay valid H s i hlive hverd hinj
  -- Assemble `WireAcceptance`!
  refine ⟨⟨?_, ?_, hclaims0, hclaims1, ⟨hsemantic, hdistinct, hfolds.1, hfolds.2, hcheck, hfinal⟩⟩, hMin,
    honestLayer L i 0, honestLayer L i 1, honestLayer L i 2, hNodes⟩
  · rw [hparse]; simp
  · obtain ⟨perm, hnodes, _⟩ := (nodesOrd_iff_nodes_aligned D₀ t r ord x
      (honestLayer L i 0) (honestLayer L i 1) (honestLayer L i 2)).mp hNodes
    exact ⟨perm, honestLayer L i 0, honestLayer L i 1, honestLayer L i 2, hnodes⟩

#print axioms honest_wireAcceptance
end V2.Complete9.HonestNK
