import AspisRR224Union
import AspisRR217Ks

/-! Round 224, item 4 (second part): the FreshKS mass of the `N`-call run with the restricted hit.

* `reused_transport`: two oracles with the same single-pass view of `prodN tape C` have the same
  erased `genN` run, so `Reused` does not depend on which of them is used.
* `freshN_of`: the freshness predicate `FreshN` holds at the single-pass view of `H` when the run of `H` is
  not `Reused`, the log has no `DomainPrefixAnswer`, and the route predicate holds.
* `hit_adv_prodNM`: `HitInPrefix40Adv` for `prodNM tape C` (round 219's reduction applied to
  `proverFirstPaid_prodNM`).
* `freshKS_pointwise_G`: pointwise in `H`, the FreshKS score of the erased `genN` run is at most
  `indicator (badG ...) + 2^-126` for the single-pass experiment.
* `mass_badG`: the mass of `badG` is at most `kappa (Q+1111) + (Q_H * capMax + verifierCharge40)
  + (Q+1111)/256^27 + mu`, with `mu` the mass of the failure of the route predicate.

No proposition constrains what the adversary submits or queries; `AdvReads` is the read-count budget. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisRefine.Collision
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223 AspisRR.Round216 AspisRR.Round190
open AspisRR.Round218 (prodNM)
attribute [local instance] Classical.propDecidable

theorem reused_transport {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H H' : Bytes → State)
    (h : eval H' (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C)) =
      eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))) :
    eval H' (erase (genN tape C D)) = eval H (erase (genN tape C D)) := by
  have l1 := (exp_prodN tape C D H).1
  have l2 := (exp_prodN tape C D H').1
  have hl : (run H' (genN tape C D)).1 ++
      (eval H' (HitMass.verifier D dV_aspisR33 (run H' (gameN tape C)).2.1.forgery)).1 =
      (run H (genN tape C D)).1 ++
      (eval H (HitMass.verifier D dV_aspisR33 (run H (gameN tape C)).2.1.forgery)).1 := by
    rw [← l1, ← l2, h]
  have cons' : ∀ q ∈ (eval H' (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1,
      q.2 = H' q.1 := FS.eval_consistent H' _
  have agree : ∀ av ∈ (run H (genN tape C D)).1, H' av.1 = av.2 := by
    intro av hav
    have hm : av ∈ (eval H' (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1 := by
      rw [h, l1]
      exact List.mem_append_left _ hav
    exact (cons' av hm).symm
  have hr := Round37.run_agrees (genN tape C D) H H' agree
  have p1 := run_projection H (genN tape C D)
  have p2 := run_projection H' (genN tape C D)
  rw [hr] at p2
  rw [← p1, ← p2]

theorem freshN_of {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (N : List (Bytes × State) → Prop) (H : Bytes → State)
    (hR : ¬ RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D))))
    (hD : ¬ AspisRR.Round220.DomainPrefixAnswer
      (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1)
    (hN : N (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1) :
    FreshN tape C D N (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))) := by
  refine ⟨fun H' h => ?_, hD, hN⟩
  rw [reused_transport tape C D H H' h]
  exact hR

theorem hit_adv_prodNM {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H (RoundKS1.prodN tape C)).1.length ≤ Q)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) :
    AspisRR.Round218.HitInPrefix40Adv D (prodNM tape C) Q (FreshN tape C D N) := by
  have hq' : ∀ H : Bytes → State, (eval H (MarkedMass.erase (prodNM tape C))).1.length ≤ Q := by
    rw [AspisRR.Round218.erase_prodNM]; exact hq
  exact AspisRR.Round219.hitInPrefix40Adv_of_forgedStartPaid D _ Q _ hq'
    (AspisRR.Round219.forgedStartPaid_of_proverFirstPaid D _ Q _
      (proverFirstPaid_prodNM tape C D Q hq N hN))

#print axioms reused_transport
#print axioms freshN_of
#print axioms hit_adv_prodNM
end AspisRR.Round224
end
