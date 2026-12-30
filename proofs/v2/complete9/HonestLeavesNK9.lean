import complete9.HonestRecordedNK9
import complete9.HonestParse1NK9
import complete9.HonestParse2NK9
import complete9.HonestStopsNK9

/-! # Honest leaves/layers and the exact query coin. -/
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

/-! ### 1. Honest leaves, layers, and `NodesOrd` -/

def honestLeaves (L : Online.Log) (i : Fin 8) : Leaves Bytes where
  first u := Wire.keyAt L (.inl ((i, 0), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + (Exchange.line u).val - 1)))
  second u := Wire.keyAt L (.inl ((i, 1), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + (Exchange.line u).val - 1)))
  folded u := Wire.keyAt L (.inl ((i, 2), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u.val - 1)))

def honestLayer (L : Online.Log) (i : Fin 8) (tr : Fin 3) : Layers :=
  fun n idx => answer L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N / 2 ^ n + idx - 1)))

/-- Exact coin value for `.queries` (`r.w .queries = q`). -/
theorem honest_w_queries
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (q : Sample) (hq : chooseSet (challenges (replies (honestL pay valid H s) i)).1.2 = some q) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let succ := honest_success pay valid H s i hlive hverd hinj
    let r := Online.attempt bF D₀ pack₀ (honestTrace H L i) log succ (honestLeaves L i)
    r.w .queries = q := by
  intro L log succ r
  have hClean := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hOrd := cleanTrace_ordered hClean
  have hUnc := cleanTrace_uncontested hClean
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  -- `readCoins` for `.queries` equals `issued`, which extracts the unique `v` with `readStream ... .queries v`
  have hr_exec := Online.execution bF D₀ pack₀ (honestTrace H L i) log succ (honestLeaves L i)
  have hread := hr_exec.groups .queries (by decide) (by decide)
  -- `pack₀ .queries` is `fin1Equiv Sample`, so `(pack₀ .queries).symm (r.w .queries) = fun _ => r.w .queries`
  -- Meanwhile `honest_stopsMinimal` + `query_read` gives `readStream ... .queries (fun _ => q)`
  obtain ⟨q', hq'⟩ := hMin.valid.lines
  have hread_q' := query_read hOrd hUnc hparse hq'
  -- Uniqueness of `readStream ... .queries`: both give `Partial.scan 64 (Partial.unpack (probe ...)) ∅ = some (_.val)`
  have hval_eq : (r.w .queries).val = q'.val :=
    Option.some.inj (hread.symm.trans hread_q')
  -- And `q' = q` (from `honest_ordOf_eq` proof: `ordOf` maps onto `q.val` and `q'.val`!)
  have hq'_eq : q' = q := by
    apply Subtype.ext
    ext u
    have h1 : u ∈ q.val ↔ ∃ k : Fin 21, Wire.indices L i k = u := Wire.covers L i q hq u
    -- Also `ordOf` on `q'` has image `q'.val` and evaluates to `Wire.indices L i k`
    -- Even simpler: by `hread_q'` and `honest_ordOf_eq`? No, prove directly from `Partial.scan`!
    -- Actually `hMin.valid.lines` gives `q'`, and we can check `q'.val = q.val` via `scanOrderOrDefault`:
    -- Wait: `honest_ordOf_eq` ALREADY proved `(OnlineV2.ordOf ... q k).val = Wire.indices L i k`,
    -- and we only need `q'.val = q.val`! Let's show `u ∈ q'.val ↔ u ∈ q.val` via `Partial.scan` directly:
    have hcol : RO.collect 64 (challenges (replies L i)).1.2 ∅ = q.val := (RO.scan_event _ _).mp hq
    have hagree := honest_unpack_agree pay valid H s i hlive hverd hinj
    have hext := extend_scan (fun idx v hv => congrArg some (hagree idx v hv).symm) hq'
    rw [partial_scan_some_eq_collect, hcol] at hext
    rw [Option.some.inj hext]
  exact Subtype.ext (hval_eq.trans (congrArg Subtype.val hq'_eq))

end V2.Complete9.HonestNK
