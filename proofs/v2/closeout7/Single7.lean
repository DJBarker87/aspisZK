import Pool7

noncomputable section
namespace V2.Closeout7
open Compose Redirect2 Campaign SimSound3 V2Model
open Funds2.RuntimeRows24 Funds5 Funds11 Funds12 Funds.UtxoConservation24 Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

variable {I V : Type} [Nonempty I] {h m r L : ℕ} (G : Game I V h m 1 r L 1)
    (W : Wallet G)

/-- One payment, one submission and no prior queries. The full log retains
the verifier requests and their answers. -/
structure Single (spec : VaultCustodySpec G.pool.pid)
    (cpi : CpiMap (Seeds 1) h L) (events : Compose.Sample (Seeds 1) h L → List LedgerEvent24)
    (offers : Compose.Sample (Seeds 1) h L → Nat → Option (Fin 1))
    (external reserveWork U : ℕ) : Prop where
  pool : PoolResult G W spec cpi events offers external reserveWork U
  soundness : mass G.experiment.law G.experiment.starkFailure < 1 / 2^133
  conservation : mass G.experiment.law (chronoFailure G.experiment spec events offers) <
    1 / 2^133 + epsP2Coll24Real (external + reserveWork)
  privacy : ZK3.Close G.experiment.observed (ideal G) privacyLimitWithSeed ∧
    privacyLimitWithSeed < (2:ℝ) ^ (-(3256:ℝ)/25)

variable {events : Compose.Sample (Seeds 1) h L → List LedgerEvent24}
    {offers : Compose.Sample (Seeds 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    (fits : ∀ s x, ScheduleFits (G.queries s x) L 0 1)

include fits in
theorem single {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap (Seeds 1) h L}
    (result : PoolResult G W spec cpi events offers external reserveWork U) :
    Single G W spec cpi events offers external reserveWork U := by
  have len : L ≤ 1369 := (fits (fun _ => 0) (fun _ _ => 0)).1
  obtain ⟨hs, hc⟩ := result.staged 0 fits
  have he : (error 0 1 L : ℝ) < 1 / 2^133 := by
    simpa only [Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (error_single len)
  exact ⟨result, hs.trans_lt he, hc.trans_lt (add_lt_add_left he _),
    result.privacy.2.mono (privacy_single ((wallet_budget W.exec).trans len)), privacy_bits⟩

variable {lmeter : LedgerMeter} {masterKey : PK}
    {meter : Meter h m 1 (Live.Tape 1 r)}
    (paid : accounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter)

include fits paid pre cr

theorem native_pool7 (vault : PK)
    (rt : GenesisExecutedVisibleRuntime G.ledger (.native vault))
    (ctx : GenesisOrderedNoteContext lmeter G.experiment (.native vault)
      masterKey events offers external reserveWork) :
    Single G W (.native vault) rt.cpi events offers external reserveWork U :=
  single G W fits (native_pool7_general G W paid pre cr vault rt ctx)

theorem spl_pool7 (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    (rt : GenesisExecutedVisibleRuntime G.ledger (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContext lmeter G.experiment (.spl token system incinerator sv initial)
      masterKey events offers external reserveWork) :
    Single G W (.spl token system incinerator sv initial) rt.cpi events offers external reserveWork U :=
  single G W fits (spl_pool7_general G W paid pre cr token system incinerator sv initial rt ctx)

#print axioms single
#print axioms native_pool7
#print axioms spl_pool7
end V2.Closeout7
