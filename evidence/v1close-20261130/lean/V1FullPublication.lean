import AuditSimulator
import V1FiniteImage

noncomputable section
open Classical
set_option pp.fullNames true
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace V1Close
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.ComposeTerminal31P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.PrivacyGame PTOP.PrivacyGame.Chain
namespace FixedPayment
open PTOP.Satisfier PTOP.Satisfier.Payment
attribute [local irreducible] call pre Native.g baselineInput62 nativeG063
  ReplayImageX publishX gameTree62 withCoins50

/-- Extract the entire semantic publication; no projection of its fields. -/
def publicationsIn (o : Observation31 (Publication × List (Bytes × State))) : Finset Publication :=
  match o with
  | .inr (some (_, (p, _))) => {p}
  | _ => ∅

def emptyPublication : Publication := ⟨(0,0,0),[],[],[]⟩

/-- This fixed-payment finite support is not a public-only uniform carrier.
It is used only to restate the existing one-fixed-payment bound losslessly. -/
def fullSupport : Finset Publication :=
  insert emptyPublication
    ((observationSupport62 call initialStore id).biUnion publicationsIn ∪
    (Finset.univ : Finset (PC50 × State)).biUnion (fun cp =>
      (Finset.univ : Finset (ReplayImageX Native.g rep ext (withCoins50 call cp.1) initialStore id cp.2)).image
        (fun p => p.val.1)))

abbrev FullPublication := ↥fullSupport

def fullPublish (p : Publication) : FullPublication :=
  if h : p ∈ fullSupport then ⟨p,h⟩ else
    ⟨emptyPublication, by unfold fullSupport; exact Finset.mem_insert_self _ _⟩

theorem fullPublish_decode (p : Publication) (h : p ∈ fullSupport) :
    (fullPublish p).val = p := by
  simp only [fullPublish, dite_eq_left h]

theorem observation_publication_mem (k : Fin 8) (p : Publication) (log : List (Bytes × State))
    (h : (.inr (some (k,(p,log))) : Observation31 (Publication × List (Bytes × State))) ∈
      observationSupport62 call initialStore id) : p ∈ fullSupport := by
  unfold fullSupport
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  exact ⟨.inr (some (k,(p,log))), h, Finset.mem_singleton_self p⟩

theorem model_publication_mem (pc : PC50) (pv : State)
    (p : ReplayImageX Native.g rep ext (withCoins50 call pc) initialStore id pv) :
    p.val.1 ∈ fullSupport := by
  unfold fullSupport
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  exact member_dependent_image
    (P := fun cp : PC50 × State => ReplayImageX Native.g rep ext (withCoins50 call cp.1) initialStore id cp.2)
    (fun _ p => p.val.1) (pc,pv) p

theorem real_publication_decodes (pc : PC50) (H : ↥(AD57 call initialStore) → State)
    (k : Fin 8) (p : Publication) (log : List (Bytes × State))
    (h : real (gameTree62 call initialStore id pc) H = .inr (some (k,(p,log)))) :
    (fullPublish p).val = p := by
  apply fullPublish_decode
  apply observation_publication_mem k p log
  rw [← h]
  exact real_supported62 call initialStore id pc H

theorem model_publication_decodes (pc : PC50) (pv : State)
    (p : ReplayImageX Native.g rep ext (withCoins50 call pc) initialStore id pv) :
    (fullPublish p.val.1).val = p.val.1 :=
  fullPublish_decode _ (model_publication_mem pc pv p)

/-- All protocol arguments are the pinned Payment/Native definitions, and the
entire semantic publication is retained through the finite encoding above.
This is a bound against baselineInput62, not yet against a PublicView simulator. -/
def real_payment_full_privacy (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 call initialStore) State (Obs62 call initialStore fullPublish) R Q1 Q2) :=
  audit_payment_any_publication fullPublish platform std trailing d

def real_payment_full_privacy_100 (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 call initialStore) State (Obs62 call initialStore fullPublish) R Q1 Q2) :=
  le_trans (real_payment_full_privacy platform std trailing d)
    (privacy_one_spend_eps_100 Q1 Q2 0 (by norm_num))

#print axioms fullPublish_decode
#print axioms observation_publication_mem
#print axioms model_publication_mem
#print axioms real_publication_decodes
#print axioms model_publication_decodes
#print axioms real_payment_full_privacy
#print axioms real_payment_full_privacy_100
end FixedPayment
end V1Close
