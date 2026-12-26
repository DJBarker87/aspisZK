import funds12.Step3Discharge
import SatisfierSpend10

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Sound.RO Sound.RO.Exchange Sound.IOP
open ZK3 ZK3.Honest ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Coupling Coupling.Twelve Coupling.Fifteen AspisV2Prover f5w24_prover
open ClientProof ClientProof.RealWallet10 ClientProof.RealWitness10
open ClientProof.Satisfier10 ClientProof.SatisfierSpend10
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open Funds.BoundedCollision Funds.MerkleForest24 Funds.UtxoConservation24
open Funds2.RuntimeRows24 Funds5 Funds5P Funds11 Funds11.NonVacuity
open Funds12 Funds12.Step3Discharge
open Funds10 (Query logOf queries Spent ident paid)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] Construction.made Construction.published
  Fifteen.table Fourteen.Adaptive.oracle Runtime.execution Client.drive byteRun

abbrev Coins := Fin nMax → Digest
abbrev TrialSample := Compose.Sample Coins 1 Qpriv
abbrev TrialGame (k : ℕ := 1) := ExecutedExperiment Coins Unit Digest 1 1 Qpriv k

/-- The wallet requests the recorded withdrawal. The public submissions list
the actual verifier calls in the history. -/
def play {k : ℕ} (P : Pool) (salt : Digest24) (start finish : Funds5P.State)
    (events : List Funds10.Event) (full : Trace) (c : Fin k → Call) : TrialGame k where
  coins := ZK3.uniformOfFintype Coins
  schedule := ⟨fun _ => 0, fun _ => salt⟩
  family := fun _ _ => realPay
  client := fun _ => askSeqV () (keyAt full) (fun d : Digest => PMF.pure d)
    (fun _ d => d) Npriv Qpriv 0
  submittedCalls := fun _ _ i => some (c i)
  fallbackOffer := fun _ _ i => offerOfCall (c i)
  queries := fun _ _ n _ => keyAt full n
  observe := fun _ _ log => (log, List.replicate Npriv (), (log.lookup (keyAt full 0)).getD 0)
  pool := P
  execution := fun out => if out.1 = full then
    ⟨start, finish, events⟩ else ⟨start, start, []⟩
  target := 0

def game (P : Pool) (salt : Digest24) (start finish : Funds5P.State) (q : Query)
    (full : Trace) (c : Call) : TrialGame 1 :=
  play P salt start finish [.deposit 1000000000, .checkpoint, .spend q] full (fun _ => c)

section Wallet
variable {k : ℕ} (P : Pool) (salt : Digest24) (start finish : Funds5P.State)
    (events : List Funds10.Event) (full : Trace) (c : Fin k → Call)
local notation "E" => (ExecutedExperiment.toExperiment (play P salt start finish events full c))

theorem inputs : HonestInputPrecondition10 (payOf E) args0 Qpriv where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := qpriv_le_rMax
  fingerprints _ _ := rfl

local notation "U" => tableOf E args0 (inputs P salt start finish events full c) (extra1 full)

theorem wallet_run {hooks : ∀ x, MultiRho3.Randomness (U x) nMax → Client.Hooks Unit}
    {other : Retry5.Output → Wire.Result} :
    RealWalletExecution E U hooks other where
  coins_uniform := rfl
  queries_covered := fun _ x => covers_key _ (keyAt full)
    (fun n => table_mem _ _ _ _ _ _ _ x (keyAt_mem full x n)) Qpriv []
  observe_eq_drive := by
    intro x z
    have hq : (E).queries z.2 x = fun n _ => keyAt full n := rfl
    have hc : ((E).plan x).client =
        askSeqV () (keyAt full) (fun d : Digest => PMF.pure d) (fun _ d => d) Npriv Qpriv 0 := rfl
    have ho : ∀ r x l, (E).observe r x l =
        (l, List.replicate Npriv (), (l.lookup (keyAt full 0)).getD 0) := fun _ _ _ => rfl
    rw [hq, hc, drive_askSeqV, PMF.pure_map, ho, oracleRun_key]
    have pos : 0 < Qpriv := by unfold Qpriv; positivity
    rw [accAfter_pos _ _ _ pos, lookup_head _ _ _ pos]
    simp
  observe_sublist := fun _ _ log => List.Sublist.refl log

theorem supported (w : Words Qpriv) (tape : byteRun (Step3.requests full) Qpriv [] w = full) :
    ∃ b ∈ (E).law.support, ((E).out b).1 = full ∧
      (E).run b = ⟨start, finish, events⟩ := by
  obtain ⟨r, hr⟩ := (E).coins.support_nonempty
  let x : Keys 1 := fun _ => Step3.key
  refine ⟨(r, x, w), ?_, tape, ite_eq_left tape⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨r, hr, ?_⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨x, ZK.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, ZK.mem_support_uniformOfFintype _, rfl⟩

end Wallet

#print axioms inputs
#print axioms wallet_run
#print axioms supported
end V2.JointWitness
