import RealWalletCoupling10

/-!
# The scheduler-determinism premise (`SchedulerDeterminism`)

`RealWalletExecution.observe_eq_drive` equates `PMF.pure (E.observe ..)` with `Client.drive ..`.
A point mass on the left forces a point mass on the right. This file names that consequence as one
proposition, `WalletOutputDeterministic`, and shows that every `RealWalletExecution` implies it.
It does not change `Experiment` or `RealWalletExecution`.
-/

noncomputable section
namespace V2.ClientProof.RealWallet10

open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false

/-- **Scheduler determinism (premise, obligation 4).** For every key `x` and every pair `z` of
oracle table and master seed, `Client.drive` of the wallet client on the table oracle, with the
worker-scheduling distribution `plans x z` supplied by `hooks`, is a point mass.

Equivalently: the wallet's observable output is a deterministic function of the hash and the master
seed; the order in which prover workers finish, and the receipts they return, do not change what
the client outputs. This is what `RealWalletExecution.observe_eq_drive` forces, because its left
side is `PMF.pure`. It is a premise about the client and the scheduler, not a consequence of the
Rust code: the translated scheduler `Fourteen.Worker.run plan` is a function of a plan drawn from
`plans`, so the premise says that the drawn plan does not influence the output, or that `plans` is
itself a point mass. Randomising the scheduler would require `Experiment.observe` to return a
distribution and every consumer of `RealWalletExecution` to change; that refactor is not attempted. -/
def WalletOutputDeterministic
    {I V : Type} {h m Q k : ℕ}
    (E : Experiment (Fin nMax → Digest) I V h m Q k)
    (U : Keys h → Finset Bytes)
    (hooks : ∀ x, MultiRho3.Randomness (U x) nMax → Client.Hooks I)
    (otherOut : Retry5.Output → Wire.Result) : Prop :=
  ∀ x z, ∃ out,
    Client.drive (Fourteen.Adaptive.oracle U (n := nMax) x z) (hooks x z) otherOut
      (V2.SimSound3.record (E.plan x).client [] []) z.2 [] = PMF.pure out

/-- Every `RealWalletExecution` carries the scheduler-determinism premise. -/
theorem RealWalletExecution.outputDeterministic
    {I V : Type} {h m Q k : ℕ}
    {E : Experiment (Fin nMax → Digest) I V h m Q k}
    {U : Keys h → Finset Bytes}
    {hooks : ∀ x, MultiRho3.Randomness (U x) nMax → Client.Hooks I}
    {otherOut : Retry5.Output → Wire.Result}
    (R : RealWalletExecution E U hooks otherOut) :
    WalletOutputDeterministic E U hooks otherOut := fun x z =>
  ⟨_, (R.observe_eq_drive x z).symm⟩

#print axioms RealWalletExecution.outputDeterministic

end V2.ClientProof.RealWallet10
