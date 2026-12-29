import nkwallet.join.ClientSubmissionNK
import BitReversal8

noncomputable section
namespace V2.ClientProof.Workspace.NK
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch V2.ClientProof.Dispatch.NK
open V2.ClientProof.Workspace
open V2.ClientProof.Interval (Seed Output reversals)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

theorem preparedNK_of_alloc (hw : WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace) (seed : Seed) :
    preparedNK H (fresh w) s t seed := by
  have rev : reversals := V2.ClientProof.bitReversalTotal_proved
  have all := allBuffers H w hw rev
  have hbuf :
      job H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
        (host H) (fast H) s t seed) .c1 fun x a =>
      job H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
        (host H) (fast H) x a) .c2 fun y b =>
      job H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
        (host H) (fast H) y b) .folded fun _ _ => True := by
    intro x a f _
    refine ⟨ClientHash.V2.ClientProof.Interval.c1Filled (host H) (fast H) w hw _ _ rev (all .c1 _ _).1,
      (all .c1 _ _).2, ?_⟩
    intro o _ y b g _
    refine ⟨ClientHash.V2.ClientProof.Interval.c2Filled (host H) (fast H) w hw _ _ rev (all .c2 _ _).1,
      (all .c2 _ _).2, ?_⟩
    intro p _ z c k _
    exact ⟨ClientHash.V2.ClientProof.Interval.foldedFilled (host H) (fast H) w hw _ _ rev (all .folded _ _).1,
      (all .folded _ _).2, fun _ _ => trivial⟩
  have htasks := restore H w hw _ .c1 _ _ hbuf fun x a first =>
    restore H w hw _ .c2 _ _ first fun y b second =>
    restore H w hw _ .folded _ _ second fun _ _ h => h
  have hpend := combine H w _ .c1 _ _ (submittedFirstNK H s t seed) htasks fun x a first =>
    combine H w _ .c2 _ _ (submittedSecondNK H x a) first fun y b second =>
    combine H w _ .folded _ _ (submittedFoldedNK H y b) second fun _ _ _ => trivial
  have hneed := submit H w hw _ .c1 _ _ hpend fun x a first =>
    submit H w hw _ .c2 _ _ first fun y b second =>
    submit H w hw _ .folded _ _ second fun _ _ _ => trivial
  simpa only [preparedNK, submitIff H w hw] using hneed

#print axioms preparedNK_of_alloc
end V2.ClientProof.Workspace.NK
