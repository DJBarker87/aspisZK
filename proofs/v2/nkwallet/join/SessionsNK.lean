import nkwallet.join.SharedClientNK
import Sessions

noncomputable section
namespace V2.ClientProof.Dispatch.NK
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (pos Seed Output)
open Coordinator (Next Response convert)
open V2.ClientProof.Dispatch (Allocation Ready whole branch send reached next)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (alloc : Allocation)

local notation "startNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt (host H) (fast H)
local notation "oneNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H)
local notation "twoNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H)
local notation "lastStageNK" => ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded (host H) (fast H)
variable (s : CPublic) (t : CTrace) (seed : Seed)

def stagesNK (parallel : Bool) : Session :=
  branch (startNK s t seed) fun x a sa => send H alloc parallel .c1 a sa fun va =>
  branch (oneNK x va) fun y b sb => send H alloc parallel .c2 b sb fun vb =>
  branch (twoNK y vb) fun z c sc => send H alloc parallel .folded c sc fun vc =>
  Coordinator.finish (lastStageNK z vc)

def preparedNK : Prop :=
  reached H alloc (startNK s t seed) .c1 fun x va =>
  reached H alloc (oneNK x va) .c2 fun y vb =>
  reached H alloc (twoNK y vb) .folded fun _ _ => True

theorem sequentialNK (plan : Plan) (h : preparedNK H alloc s t seed) :
    run plan (stagesNK H alloc s t seed true) = serial (stagesNK H alloc s t seed false) := by
  unfold preparedNK reached at h
  unfold stagesNK
  let f := fun (_ : Bool) z vc => Coordinator.finish (lastStageNK z vc)
  let g := fun par y vb => branch (twoNK y vb) fun z c sc => send H alloc par .folded c sc (f par z)
  let m := fun par x va => branch (oneNK x va) fun y b sb => send H alloc par .c2 b sb (g par y)
  apply next H alloc _ .c1 plan m
  intro x a sa ha
  obtain ⟨u, h1⟩ := h x a sa ha
  refine ⟨u, ?_⟩
  apply next H alloc _ .c2 plan g
  intro y b sb hb
  obtain ⟨v, h2⟩ := h1 y b sb hb
  refine ⟨v, ?_⟩
  apply next H alloc _ .folded plan f
  intro z c sc hc
  obtain ⟨w, _⟩ := h2 z c sc hc
  exact ⟨w, session plan _⟩

#print axioms sequentialNK
end V2.ClientProof.Dispatch.NK
