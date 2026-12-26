import Retry6
import Browser6
import Redirect6
import RealWalletCoupling10
import SettlementExpiry6

noncomputable section
namespace V2.Closeout
open Aeneas Aeneas.Std
open Sound.Geom Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Coupling Coupling.Twelve Coupling.Fifteen AspisV2Prover f5w24_prover
open ClientProof ClientProof.RealWallet10 Complete
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open Funds2.RuntimeRows24 Funds5 Funds11 Funds12 Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 180000

abbrev Seeds := Fin nMax → Digest
variable {I V : Type} {h m Q k : ℕ}
    (G : ExecutedExperiment Seeds I V h m Q k)

/-- Restrict the campaign's payment family to the selected key, preserving
the public bytes, builder arguments and fingerprints. -/
theorem atKey (args : Keys h → I → Args)
    (honest : HonestInputPrecondition10 (payOf G.toExperiment) args Qpriv) (x : Keys h) :
    HonestInputPrecondition10 (fun _ : Unit => payOf G.toExperiment x) (fun _ => args x) Qpriv where
  valid _ := honest.valid x
  fields_match _ := honest.fields_match x
  correct_tree _ := honest.correct_tree x
  budget := honest.budget
  fingerprints _ := honest.fingerprints x

variable (args : Keys h → I → Args)
    (honest : HonestInputPrecondition10 (payOf G.toExperiment) args Qpriv)
    (lo hi : SharedLoPoints) (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)

local notation "family" => (fun x => fun _ : Unit => payOf G.toExperiment x)
local notation "inputs" => (fun x => fun _ : Unit => args x)

/-- Each selected campaign payment starts a separate fresh-wallet experiment. -/
def FreshForKey : Prop :=
  ∀ (x : Keys h) (j : I) (sv : AspisV2.SolanaDigest),
    let p := payOf G.toExperiment x j
    let v := walletValid (family x) (inputs x) (atKey G args honest x) j
    let u := walletInput (family x) (inputs x) (atKey G args honest x) j
    let U := freshTable v2Geometry p v
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    (Honest.chance (coins U nMax) (fun z =>
      driver (H z) u.pub u.trace (z.2 0) = .ok (.Err .AttemptsExhausted)) < 42078 / 10^13) ∧
    (Honest.chance (coins U nMax) (fun z =>
      ¬ AcceptedPublication u (VPub.pubV p) (some (VPub.slicesV p)) sv (H z) (z.2 0)) <
      4208 / 10^12) ∧
    ∀ (O : MultiRho3.Hash) (s : Digest) (i : Fin 8),
      R3.Stop12.live12 v2EquivF_comp (honestW p v O s) (honestL p v O s) i →
      ProverRefine2.HostOracle (block ∘ O) → ProverRefine2.FastOracle (block ∘ O) →
      Retry5.RefinesAttemptAt (StrictRank.check12 v2EquivF_comp Trial.Domain.node)
        (Retry5.schedule u.pub u.trace (block s) lo hi 0#u8 8 rfl i)
        (challenges (replies (honestL p v O s) i))

theorem fresh_bound (alloc : Arith.HonestDeviceAllocations lo hi)
    (av : Refine.Rev.VerifierAllocations) : FreshForKey G args honest lo hi := by
  intro x j sv p v u U H
  obtain ⟨ht, hp, hc⟩ := wallet_clauses (family x) (inputs x) (atKey G args honest x) j
  exact ⟨(fresh_driver_exhausted_bound v2Geometry p (honest.fingerprints x j)
      v u ht hp hc lo hi alloc).1,
    (composed_wallet_noAcceptedPublication (family x) (inputs x) (atKey G args honest x) j lo hi alloc av
      _ _ sv (VPub.commonCaller_pubV p)).trans_lt (by norm_num),
    fun O s i live hh hf =>
      (pinned_row_refines (family x) (inputs x) (atKey G args honest x) j lo hi alloc O s i live hh hf).1⟩

/-- A5 physical and chronological conclusions, redirect resistance, privacy
and fresh completeness for the same family. Expiry applies at the Pool entrypoint. -/
structure PoolResult (spec : VaultCustodySpec G.pool.pid)
    (cpi : CpiMap Seeds h Q) (events : Compose.Sample Seeds h Q → List LedgerEvent24)
    (offers : Compose.Sample Seeds h Q → Nat → Option (Fin k)) (external allowance U : ℕ) : Prop where
  funds : TheoremA5Result G.toExperiment spec events offers external allowance
  resistance : mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤
    privacyLimitWithSeed + tapeLoss + 2 * level (Campaign.work Npriv Qpriv k U)
  privacy : (∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s)) ∧
    Close G.toExperiment.observed G.toExperiment.simulated privacyLimitWithSeed ∧ privacyLimitWithSeed < dy 130
  page : Wrap4.PagePrivacy (V2.ZK.uniformOfFintype (Keys h)) (payOf G.toExperiment) args honest io mode w
  fresh : FreshForKey G args honest lo hi
  expiry : ∀ a ix, AspisV2Pool.processor.process_instruction G.pool.pid a ix = .ok (.Ok ()) →
    Funds3.WholeDispatch24.classifyPoolMagic ix = .asq2 → Expiry6.NotExpired ix

variable (extra : Keys h → Finset Sound.RO.Exchange.Bytes)
    (plans : ∀ x, MultiRho3.Randomness (tableOf G.toExperiment args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf G.toExperiment args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution G.toExperiment (tableOf G.toExperiment args honest extra)
      (fun x z => Runtime.execution (oracleOf G.toExperiment args honest extra x z) io mode (args x)
        (stOf G.toExperiment args honest x) (trOf G.toExperiment args honest x) (supplyOf w) (plans x z) (cb x z))
      (fun _ => .failedSeed))
    (alloc : HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      DurablePublicationContract (oracleOf G.toExperiment args honest extra x z) mode (supplyOf w) (cb x z))
    {lmeter : LedgerMeter} {masterKey : PK}
    {events : Compose.Sample Seeds h Q → List LedgerEvent24}
    {offers : Compose.Sample Seeds h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ} {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter)

include exec alloc published paid pre cr

theorem pool6 {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance) :
    PoolResult G args honest lo hi io mode w spec rt.cpi events offers external allowance U := by
  have cmp := real_wallet_marginal_close10 G.toExperiment args honest extra lo hi (fun _ => .failedSeed)
    io mode w plans cb exec alloc published
  have asks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s) :=
    fun s => exec.observe_sublist s.1 s.2.1 (G.toExperiment.trace s)
  have priv := G.toExperiment.privacy_of_sim cmp
  exact ⟨v2_theoremA5_pin5 G (rt.toGenesisExecutedTraceRuntime asks) ctx,
    redirect_of_wallet G rt.toExecutedVisibleRuntime cmp paid pre cr,
    ⟨asks, priv.1, priv.2.2.2⟩,
    Wrap4.browser_privacy6 (V2.ZK.uniformOfFintype (Keys h)) (payOf G.toExperiment) args honest lo hi io mode w alloc,
    fresh_bound G args honest lo hi (arithAlloc_of_alloc10 alloc) rt.alloc,
    fun _ _ => Expiry6.process_instruction_asq2_not_expired⟩

theorem native_pool6 (vault : PK)
    (rt : GenesisExecutedVisibleRuntime G (.native vault))
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment (.native vault) masterKey events offers external allowance) :
    PoolResult G args honest lo hi io mode w (.native vault) rt.cpi events offers external allowance U :=
  pool6 G args honest lo hi io mode w extra plans cb exec alloc published paid pre cr rt ctx

theorem spl_pool6 (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    (rt : GenesisExecutedVisibleRuntime G (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment (.spl token system incinerator sv initial)
      masterKey events offers external allowance) :
    PoolResult G args honest lo hi io mode w (.spl token system incinerator sv initial)
      rt.cpi events offers external allowance U :=
  pool6 G args honest lo hi io mode w extra plans cb exec alloc published paid pre cr rt ctx

#print axioms fresh_bound
#print axioms pool6
#print axioms native_pool6
#print axioms spl_pool6
end V2.Closeout
