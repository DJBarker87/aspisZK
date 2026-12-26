import HonestMerkle
import HonestCoins
import HonestAcceptA
import PhaseSem
import PhaseClaims0
import PhaseClaims1
import PhaseFinal

/-!
# Honest Verifier-Model Acceptance (`WireAcceptance`, `ModelAccepted`)

Thin assembly of the phase theorems (`phase_sem`, `phase_claims0`, `phase_claims1`,
`phase_final`) with the Merkle/stops facts of `HonestMerkle` and the coin facts of `HonestCoins`.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Concrete.Dependence
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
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
  MultiRho3.logOf Wire.Joint.realArith Online.stops
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf V2.Coupling.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-- Exact `WireAcceptance` for any honest non-aborting attempt `i : Fin 8` under
`Set.InjOn H {k | k ∈ honestKeys L i}`. -/
theorem honest_wireAcceptance
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let succ := honest_success pay valid H s i hlive hverd hinj
    WireAcceptance log succ (honestLeaves L i) pay.data pay.envelope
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
  let A := Payment.Pin3.completeAir pay.data.toStatement D₀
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

private theorem mk_modelAccepted {pay : Payment.Public} {env : Envelope} {Q : ℕ}
    {z : Exchange.Trace} {x : Bytes}
    (l : List (Fin Q)) (log : Run.Recorded z bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ z log i).isSome)
    (leaves : Leaves Bytes) (claims : Bytes) (stops : Stops)
    (h : WireAcceptance log success leaves pay env x claims stops) :
    ModelAccepted pay env Q z x :=
  ⟨l, log, success, leaves, claims, stops, h⟩

/-- **Prover-to-Verifier Model Acceptance**: for any honest non-aborting attempt `i : Fin 8`
and any collision-free oracle `H` (`Set.InjOn H {k | k ∈ honestKeys L i}`), the released
proof `Wire.encode (release L i q) i` is accepted by `TopIff.ModelAccepted`. -/
theorem honest_modelAccepted
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (q : Sample) (hq : chooseSet (challenges (replies (honestL pay valid H s) i)).1.2 = some q)
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    ModelAccepted pay.data pay.envelope (honestKeys L i).length (honestTrace H L i)
      (Wire.encode (release L i q) i) := by
  intro L
  rw [encode_release_eq L i q hq]
  exact mk_modelAccepted (honestChain L i)
    (honestRecorded pay valid H s i hlive hverd hinj)
    (honest_success pay valid H s i hlive hverd hinj)
    (honestLeaves L i)
    (Online.body (honestReq pay valid) (honestW pay valid H s) L i 49 80)
    (Online.stops e₀ (replies L i))
    (honest_wireAcceptance pay valid H s i hlive hverd hinj)

#print axioms honest_wireAcceptance
#print axioms honest_modelAccepted
end V2.Complete
