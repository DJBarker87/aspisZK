import AspisRR339Chrono

/-! Round 339 (L2): H1 of round 335, outside the two existing charged events (the
combined Merkle collision and the node-C target) and the new `PrestartLeafRead`. The
other hypotheses are the read budget and the same-boundary `acceptedResidual` event.
Generic in the sampler; the honest code is `callCodeN item29Node tape`.
FIXTURE SCOPE: every honest call is at one fixed EMPTY public input, a transcript fixture,
not a spend. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98 AspisRR.Round331 AspisRR.Round334 AspisRR.Round321 AspisRR.Round323
open Round50 (TreeBuild RecordedInputs)
open AspisR1.BinMerkle32Path

theorem selected_inventory_or_prestart {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C))).1)
    (noPrestart : ¬ Round338.PrestartLeafRead item29Node 262144
      (blocksAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial))
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree) (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      Semantics.Instance v id t (committedRoot p kind) ∧
      Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      v ∈ f.beforeCalls := by
  obtain ⟨p, q, kind, owner, v, id, t, d, i, f, cand, inst, rc, card, cut, addr, len, fresh,
    prefixEq, fin⟩ := Round335.selected_residual_chronological_reduction tape sample nc pc D fallback
      C H pre post L V inp split iv Q budget noCollision noTarget coins residual
  rcases fin with h | ⟨_, hall⟩
  · exact ⟨p, q, kind, owner, v, id, t, d, i, f, cand, inst, rc, card, cut, addr, len, fresh,
      prefixEq, h⟩
  · exfalso
    apply noPrestart
    obtain ⟨event, l, lr, _, _, _, _, before, between, L', V', inp', ok', psplit, lo, hi, _, _⟩ :=
      hall ⟨0, by norm_num⟩
    have mem : v ∈ pre.flatMap KBlk.vis := List.mem_of_getElem? cand.2.2.2.1
    exact earlier_verifier_prestart item29Node tape sample nc pc C D
      (RoundKS14.decision RoundKS14.separatedNode) H pre post L V inp split v mem event t l lr
      before between L' V' inp' ok' psplit lo hi

#print axioms selected_inventory_or_prestart
end AspisRR.Round339
end
