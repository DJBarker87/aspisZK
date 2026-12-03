import AspisRR224Visits
import AspisRR228Class

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round231
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round224 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

theorem vagree_subRun {Tape O : Type} (H : Bytes → State)
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (agree : TableAgrees H h.table) (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ i hh qq, TableAgrees H hh.table → VAgree H (k (i, hh, qq))) :
    VAgree H (seq (subRun P h q) k) := by
  induction P generalizing h q with
  | done i => exact tail i h q agree
  | ask a next ih =>
    exact ih (H a) _ _ (agrees_put H h.table agree a)

theorem vagree_gameNK {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    VAgree H (gameNK sample code nc pc D C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih =>
    exact ih (H a) j xs hs (q+1) ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc
      (agrees_put H h.table agree a)
  | call f ih =>
    apply vagree_lift
    have good := track_agrees H (sample j (nc j)) h agree
    rw [track_eval] at good ⊢
    apply vagree_invoke H (code (pc j)) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc good'
  | submit P f ih =>
    apply vagree_subRun H P h q agree
    intro i hh qq good
    apply vagree_lift
    have good' := track_agrees H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 i) hh good
    rw [track_eval] at good' ⊢
    exact ih _ j xs hs qq _ _ good'

theorem genNK_visit_agree {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK tape C D)).2.2.2) : TableAgrees H v.history.table := by
  apply vagree_member H _ _ v hv
  apply vagree_gameNK
  intro a w h
  simp [Round168.Fixed.initial, emptyTable] at h

theorem genNK_visit_root_drawn {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK tape C D)).2.2.2)
    (hx : v.publicInput = Round155.fixedPublic)
    (hc : v.call = callRecN tape H v.history v.history.replies.length) :
    Round163Core.indexedValue (saltsN tape v.history) (baseN v.history.replies.length) H 18 0 ∈
      (Round47.drawn v.publicInput v.history v.call).roots :=
  visit_root_drawn tape H v (genNK_visit_agree tape C D H v hv) hx hc

/-- Every honest call before a selected submission draws its root in the prefix. -/
theorem prefix_call_root_drawn {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      ∀ (before between after : List KBlk) (S CL : List (Bytes × State))
        (w : Invocation SRun) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = before ++ KBlk.call S CL w :: (between ++ KBlk.sub L inp ok V :: after) →
        w ∈ (before ++ KBlk.call S CL w :: between).flatMap KBlk.vis ∧
        Round163Core.indexedValue (saltsN tape w.history)
          (baseN w.history.replies.length) H 18 0 ∈
          (Round47.drawn w.publicInput w.history w.call).roots := by
  obtain ⟨bs, _, _, vs, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, vs, ?_⟩
  intro before between after S CL w L V inp ok eq
  have good' := good
  rw [eq] at good'
  obtain ⟨_, hp, hh, hc, _, _⟩ := good_splitK tape D H before
    (between ++ KBlk.sub L inp ok V :: after) S CL w 0 good'
  simp only [Nat.zero_add] at hh hc
  have hw : w ∈ (run H (genNK tape C D)).2.2.2 := by
    rw [vs, eq]
    simp [List.flatMap_append, KBlk.vis]
  refine ⟨?_, genNK_visit_root_drawn tape C D H w hw hp ?_⟩
  · simp [List.flatMap_append, KBlk.vis]
  · simpa [hh] using hc

#print axioms prefix_call_root_drawn
#print axioms vagree_subRun
#print axioms vagree_gameNK
#print axioms genNK_visit_agree
#print axioms genNK_visit_root_drawn
end AspisRR.Round231
end
