import AspisPrivacyCertificate63_70lm
import AspisPrivacyCertificate63_70ft
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

set_option maxRecDepth 4096
/-- Exact RAW-overlap matched exposure. Both one-run site censuses, the
original publication equality, and nonpublishing emptiness are supplied here.
No matched_exposure_added, census, stability, or output-construction premise. -/
theorem native_publishing_exposure_pair70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishingRawExposurePair70 s0 store publish0 := by
  intro x u v gu gv cl overlap e f he hf site ns
  by_cases published : ∃ k p,
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k p
  · obtain ⟨k,pu,hu⟩ := published
    obtain ⟨precheck,target,reached,stage⟩ := native_published_stage63 (withCoins50 s0 (jointCoins62 u)) store
      (nativeHash68 s0 store x u) k pu hu
    have range := reached_range50 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k target reached
    let kfin : Fin 8 := ⟨k,by omega⟩
    obtain ⟨pv,hv⟩ := published_same_class69 s0 store x u v kfin pu cl hu
    have pubEq := native_publishing_publication70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap kfin pu pv hu hv
    have nsF : (callSite36s f.1.1).2 ≠ .statement := by rw [←site]; exact ns
    have left := native_publishing_replay_site_census70 s0 store publish0 guard_added c2width_added x u gu kfin pu hu e he ns
    have right := native_publishing_replay_site_census70 s0 store publish0 guard_added c2width_added x v gv kfin pv hv f hf nsF
    have supportEq : (callSite36s e.1.1 ∈ publishingReplaySites70 kfin.val pu) ↔
        (callSite36s f.1.1 ∈ publishingReplaySites70 kfin.val pv) := by rw [pubEq,site]
    have exposure := left.trans (supportEq.trans right.symm)
    rw [sim_published_replay69 s0 store publish0 x u kfin pu hu,
      sim_published_replay69 s0 store publish0 x v kfin pv hv]
    change (∀ a ∈ replayLogX s0.publicInput pu s0.variant (nativeHash68 s0 store x u s0.publicInput.pubBytes)
      (u (.inr (kfin,.nonce))) (nativeReader62 (nativeHistory68 s0 store x u) k) (nativeReader62 (nativeHistory68 s0 store x u) k), a.1 ≠ e.1.2) ↔
      (∀ a ∈ replayLogX s0.publicInput pv s0.variant (nativeHash68 s0 store x v s0.publicInput.pubBytes)
      (v (.inr (kfin,.nonce))) (nativeReader62 (nativeHistory68 s0 store x v) k) (nativeReader62 (nativeHistory68 s0 store x v) k), a.1 ≠ f.1.2)
    rw [no_output_read_iff70,no_output_read_iff70]
    exact not_congr exposure
  · have nonplain : ∀ k p, (eval (nativeHash68 s0 store x u)
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p := by
      intro k p hp
      rw [labelled_guarded_native36s] at hp
      exact published ⟨k,p,hp⟩
    have output := nonpublished_output_same_class69 s0 store publish0 x u v cl nonplain
    rw [←output,native_nonpublished_sim69 s0 store publish0 x u nonplain]
    have empty (o : CallOutcome21) : outputReads62 (nonpublishedView69 (Pi := Pi) o) = [] := by
      cases o <;> rfl
    simp only [empty,List.not_mem_nil,false_implies,implies_true]

#print axioms native_publishing_exposure_pair70
end PTOP.AspisPrivacyCertificate62
