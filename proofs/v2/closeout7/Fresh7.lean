import Retry6
import Wallet7
noncomputable section
namespace V2.Closeout7
open Aeneas Aeneas.Std
open Sound.Geom Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Coupling Coupling.Twelve Coupling.Fifteen AspisV2Prover f5w24_prover
open ClientProof ClientProof.ByteRun9 Coupling.Seven Complete
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open Funds2.RuntimeRows24 Funds5 Funds11 Funds12 Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 180000


private theorem asTest {A : Type} [Fintype A] (law : PMF A) (P : A → Prop) :
    Honest.chance law P = yes (law.bind fun a => PMF.pure (decide (P a))) := by
  rw [yes_bind]
  unfold Honest.chance
  congr 1
  funext a
  by_cases ha : P a <;> simp [ha, yes]

/-- Project the old completeness calculation to a single master seed. -/
theorem firstMaster (U : Finset Exchange.Bytes) (P : MultiRho3.Hash → Digest → Prop) (a : ℕ) :
    Honest.chance (coins U 1) (fun z =>
      P (Fourteen.Adaptive.oracle (fun _ : Unit => U) () z) (z.2 0)) =
    Honest.chance (coins U (a+1)) (fun z =>
      P (Fourteen.Adaptive.oracle (fun _ : Unit => U) () z) (z.2 0)) := by
  rw [asTest, asTest]
  apply congrArg yes
  simp only [coins, PMF.bind_bind, PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext u
  rw [words_succ_split (n := 0), words_succ_split (n := a)]
  simp only [Fourteen.Adaptive.oracle, Fin.cons_zero, PMF.bind_const]

variable {I V : Type} {h m n r L k : ℕ} (G : Game I V h m n r L k)
/-- Restrict the payment family to the selected key, preserving
the public bytes, builder arguments and fingerprints. -/
theorem atKey (args : Keys h → I → Args)
    (honest : Inputs G.payOf args) (x : Keys h) :
    HonestInputPrecondition10 (fun _ : Unit => G.payOf x) (fun _ => args x) 0 where
  valid _ := honest.valid x
  fields_match _ := honest.fields_match x
  correct_tree _ := honest.correct_tree x
  budget := Nat.zero_le _
  fingerprints _ := honest.fingerprints x

variable (args : Keys h → I → Args)
    (honest : Inputs G.payOf args)
    (lo hi : SharedLoPoints) (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)

local notation "family" => (fun x => fun _ : Unit => G.payOf x)
local notation "inputs" => (fun x => fun _ : Unit => args x)

/-- Each selected payment starts a separate fresh-wallet experiment. -/
def FreshForKey : Prop :=
  ∀ (x : Keys h) (j : I) (sv : AspisV2.SolanaDigest),
    let p := G.payOf x j
    let v := walletValid (family x) (inputs x) (atKey G args honest x) j
    let u := walletInput (family x) (inputs x) (atKey G args honest x) j
    let U := freshTable v2Geometry p v
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    (Honest.chance (coins U 1) (fun z =>
      driver (H z) u.pub u.trace (z.2 0) = .ok (.Err .AttemptsExhausted)) < 42078 / 10^13) ∧
    (Honest.chance (coins U 1) (fun z =>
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
  have he := firstMaster U (fun O s =>
    driver O u.pub u.trace s = .ok (.Err .AttemptsExhausted)) (nMax-1)
  have hp' := firstMaster U (fun O s =>
    ¬ AcceptedPublication u (VPub.pubV p) (some (VPub.slicesV p)) sv O s) (nMax-1)
  exact ⟨he.trans_lt (fresh_driver_exhausted_bound v2Geometry p (honest.fingerprints x j)
      v u ht hp hc lo hi alloc).1,
    hp'.trans_lt ((composed_wallet_noAcceptedPublication (family x) (inputs x) (atKey G args honest x) j lo hi alloc av
      _ _ sv (VPub.commonCaller_pubV p)).trans_lt (by norm_num)),
    fun O s i live hh hf =>
      (pinned_row_refines (family x) (inputs x) (atKey G args honest x) j lo hi alloc O s i live hh hf).1⟩

#print axioms firstMaster
#print axioms fresh_bound
end V2.Closeout7
