import ProgrammedJointG4
import ProgrammedMaskedObserver
import ProgrammedSuffixCoins

/-! Simulated side of the masked analytic observer at a reached-and-allowed
cut. The observer is built from a reference draw d0 (sharing the actual draw's
later simulator seeds and own-prover seeds); the actual draw d supplies the
table, the reached receipt and the continuation. -/
noncomputable section
open Classical
set_option autoImplicit false
/- The generic cut observer elaborated its finite-carrier equality by the classical
instance; prefer it here so instantiated lemmas carry the same instance term. -/
attribute [local instance 2000] Classical.propDecidable
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate62 PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)

theorem g4_jointRA (D : Finset Bytes) (outside : Bytes → State) (Q1 Q2 k : Nat)
    (d0 d : Draw Secrets Bytes State Seed) (C : Campaign Public Witness Request Publication Bytes State Ctx) (c : Ctx)
    (replyOf : Request → Observation31 (Pi × List (Bytes × State)) → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Bytes) (A := State) (Ctx := Ctx) → Bool)
    (obs : Observation31 (Pi × List (Bytes × State))) (anchor : Bytes)
    (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (c' : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Bytes State Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (hfront : evalProgram d.oracle (prefixProgram RP E k d0 C c) = front)
    (reached : front.result = .selected c' r deliver next st ss k j o)
    (ra : RA RP front = true)
    (hsc : ∀ i, k < i → d0.simSamplerCoins i = d.simSamplerCoins i)
    (hcc : ∀ i, k < i → d0.simCodeCoins i = d.simCodeCoins i)
    (hown : ∀ o, d0.ownCoins o = d.ownCoins o) (hfam : d0.family = d.family)
    (agree : ∀ q, q ∉ D → outside q = d.oracle q)
    (cover : ∀ e ∈ outputReads62 obs, e.1 ∈ D)
    (beforeWithin : queries d.oracle (prefixProgram RP E k d0 C c) ≤ Q1)
    (afterWithin : queries (fun q => (det62 (fun q => q = anchor) obs q).getD (d.oracle q))
      (after RP E d0 replyOf test obs front) ≤ Q2) :
    G4 (fun obs (q : D) => det62 (fun q => q = anchor) obs q.val)
      (observerRA RP E D outside Q1 Q2 k d0 C c replyOf test) ((fun q => d.oracle q.val),obs) =
    jointAfter RP E d test front (fun q => q = anchor) d.oracle (replyOf r obs,outputReads62 obs) := by
  let H' := fun q => (det62 (fun q => q = anchor) obs q).getD (d.oracle q)
  have outside' : ∀ q, q ∉ D → outside q = H' q := by
    intro q hq
    have hd : det62 (fun q => q = anchor) obs q = none :=
      detOfLog_none39.mpr (Or.inr (by
        intro e he eq
        exact hq (eq ▸ cover e he)))
    simpa only [H',hd,Option.getD_none] using agree q hq
  have bv : real (observer RP E D outside Q1 Q2 k d0 C c replyOf test).before (fun q => d.oracle q.val) =
      some front := by
    dsimp only [observer,cappedTwoPhase]
    rw [twoPhase_before D outside d.oracle agree,cap_exact d.oracle Q1 _ beforeWithin,hfront]
  unfold G4
  change real ((observerRA RP E D outside Q1 Q2 k d0 C c replyOf test).after obs
    (real (observerRA RP E D outside Q1 Q2 k d0 C c replyOf test).before (fun q => d.oracle q.val)))
    (fun q => H' q.val) = _
  rw [observerRA_before,bv,observerRA_after_ra RP E D outside Q1 Q2 k d0 C c replyOf test obs front ra]
  dsimp only [observer,cappedTwoPhase,twoPhase]
  rw [compileOutside_run D outside H' outside']
  simp only [cappedAfter,mapResult,evalProgram_bind,cap_exact H' Q2 _ afterWithin,evalProgram,Option.getD_some]
  rw [after_reply RP E d0 replyOf test obs front c' r deliver next st ss k j o reached,
    after_draw_congr RP E d d0 k hsc hcc hown hfam _ test _ front c' r deliver next st ss j o reached]
  have equalityBinding : (fun a b : Bytes => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Bytes) := Subsingleton.elim _ _
  first
    | rfl
    | (rw [equalityBinding]; rfl)
    | (unfold jointAfter; rw [equalityBinding])

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.g4_jointRA
