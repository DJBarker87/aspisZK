import AspisRR224First

/-! Round 224, item 3: `ProverFirstPaid` for the `N`-call prover.

`FreshN tape C D N` is the freshness predicate of `HitInPrefix40Adv` at the single-pass run of
`prodN tape C`: for every oracle `H'` with the same single-pass view the proof is not `Reused`
(`RootSplit.Reused (Round47.own (genN tape C D))`, the committed roots of the stored bytes are not
roots produced by the honest visits), the log contains no `DomainPrefixAnswer` (round 221 gives its mass),
and the log satisfies the route predicate `N` (`N = (not Ev)` with round 216's mass for the current model;
`N = True` with `NodeSepModel` for the item-29 node format).

`proverFirstPaid_prodNM`: for the marked prover `prodNM tape C`, a prover trace budget `Q` and
a route `N` with `hN : N (L ++ V) -> NodeInert L`, `ProverFirstPaid D (prodNM tape C) Q (FreshN tape C D N)`.
The proof applies `first_read_paid_or_reused` to the view of `genN` and transports its premises
from the premises of `ProverFirstPaid` (round 224's `exp_prodN`, `charged_log_prefix`, `forgedFirst_prodN`).
No premise restricts what the adversary submits or queries; `hq` is the query-count budget
`(eval H (prodN tape C)).1.length <= Q`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223
open AspisRR.Round218 (prodNM)
open AspisRR.Round219 (firstMark)
attribute [local instance] Classical.propDecidable

def FreshN {n : Nat} (tape : Nat → State) (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (N : List (Bytes × State) → Prop) (view : RawCutProverCompiler.RunView) : Prop :=
  (∀ H' : Bytes → State,
      eval H' (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C)) = view →
      ¬ RootSplit.Reused (Round47.own (genN tape C D)) (eval H' (erase (genN tape C D)))) ∧
    ¬ AspisRR.Round220.DomainPrefixAnswer view.1 ∧ N view.1

set_option linter.constructorNameAsVariable false in
theorem proverFirstPaid_prodNM {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H (RoundKS1.prodN tape C)).1.length ≤ Q)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) :
    AspisRR.Round219.ProverFirstPaid D (prodNM tape C) Q (FreshN tape C D N) := by
  intro H ha hc hf hit a hdata hmem
  rw [AspisRR.Round218.erase_prodNM] at ha hc hf hdata hmem
  obtain ⟨⟨n0, hn0, hff⟩, hmemC, own, pend, g, P', m, c', hd, hb, hbad⟩ := hdata
  obtain ⟨hlog, hacc⟩ := exp_prodN tape C D H
  have ha' : ((run H (genN tape C D)).2.1).2 = true := by rw [← hacc]; exact ha
  obtain ⟨hR, hDPA, hNN⟩ := hf
  have hR' := hR H rfl
  set V := (eval H (HitMass.verifier D dV_aspisR33 (run H (gameN tape C)).2.1.forgery)).1 with hV
  have inert : NodeInert (run H (genN tape C D)).1 := by
    apply hN _ V
    rw [← hlog]
    exact hNN
  have budget : FS.firstReads (fun _ => none) (run H (genN tape C D)).1 ≤ Q + 1111 := by
    have h1 := TraceAppend.firstReads_le_append emptyTable (run H (genN tape C D)).1 V
    rw [← hlog] at h1
    exact h1.trans (projected_first_reads D (RoundKS1.prodN tape C) Q hq H)
  have hcoll : ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q + 1111)
      ((run H (genN tape C D)).1, ()) := by
    intro hh
    apply hc
    change BinRawByteCollisionTargets.event SelectedTranscriptParams.params.iv (Q + 1111)
      (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C)))
    unfold BinRawByteCollisionTargets.event
    change hitsBad _ emptyTable (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1
    rw [hlog]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ hh
  have hdpa : ¬ AspisRR.Round220.DomainPrefixAnswer (run H (genN tape C D)).1 := by
    intro ⟨i, a1, u, hi, hu⟩
    apply hDPA
    refine ⟨i, a1, u, ?_, hu⟩
    change (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1[i]? = _
    rw [hlog, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hfirst : firstCell (chainR33 (pr D) (run H (gameN tape C)).2.1.forgery.stored H
      (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof n0) =
      some a := by
    rw [← forgedFirst_prodN tape C D H n0]
    exact hff
  have hin : a ∈ (run H (gameN tape C)).1.map Prod.fst := by
    have ev := RoundKS1.prodN_eval tape C H
    rw [ev] at hmem
    exact hmem
  have hpre := charged_log_prefix tape C D H
  have hgen := genN_log_rows tape C D H
  have hsub : ∀ q ∈ (eval H (ChargePrefix.charged D (RoundKS1.prodN tape C))).1,
      q ∈ (run H (genN tape C D)).1 := by
    intro q hq'
    rw [hpre] at hq'
    rw [hgen]
    rcases List.mem_append.mp hq' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  have hT : ∀ b w, tableBefore emptyTable
      (eval H (ChargePrefix.charged D (RoundKS1.prodN tape C))).1 a b = some w →
      (b, w) ∈ (run H (genN tape C D)).1 := by
    intro b w h
    rcases tableBefore_cells a emptyTable _ b w h with h' | h'
    · simp [emptyTable] at h'
    · exact hsub _ h'
  have hdec : AspisRows40.FinalStarts.decFinal a
      (tableBefore emptyTable (eval H (ChargePrefix.charged D (RoundKS1.prodN tape C))).1 a) ≠ none := by
    rw [hd]; simp
  have key := first_read_paid_or_reused tape C D H SelectedTranscriptParams.params.iv (Q + 1111)
    ((run H (genN tape C D)).1, ()) rfl budget ha' inert n0 hn0 a hfirst hin _ hT hdec
  rcases key with h | h | h | h
  · exact h
  · exact absurd h hR'
  · exact absurd h hcoll
  · exact absurd h hdpa

#print axioms proverFirstPaid_prodNM
end AspisRR.Round224
end
