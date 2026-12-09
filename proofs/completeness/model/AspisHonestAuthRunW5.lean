import AspisHonestMerkleWireW5
import AspisHonestFrontW5

/-! W5b, part 6 (1 December 2026): the honest run of AspisHonestFrontW5 with committed roots is in
`HonestW5` AND its stored wire passes all three Merkle authentications at the run's own query
vector, at every oracle, off the row-31 event.

The roots are those of the committed data `c1 c2 v s` under `H`
(`root kind = layer H (fun i => H (preimage c1 c2 v s kind i)) 18 0`, as in
HonestFrozenRoots): the trace root is row 0's root, the C2 root is written into row 2 by the
semantic rule (`setRoot`), the folded root into row 30 by the opening rule (`setFoldedRoot`).
Stages: rows 0..33 are run first (they do not see the stored bytes); `q` is the decoded row-31
reply of that run; the node regions are built for that `q` (AspisHonestMerkleWireW5) and the packed
openings hold the committed leaves at the sampled indices (`c1Q q c1`, ..); then the front, the
data and the certificate follow as in AspisHonestExistsW5.

    honestW5_authenticated : ¬ Row31Refused (chalAt [] H pub B 31).1 →
      ∃ p q tr data, HonestW5 x w H p q tr data q0 ∧ (eval H (verifyMergedAll p q)).2 = true

Model statements; no Rust refinement asserted here. The committed data `c1 c2 v s` and the
rules are parameters: their relation to the spend (the trace, the folding) is W1/W4/W7. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAuthRunW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW natVec uvecg)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5 HonestMerkleWireW5

theorem semOf_setRoot (Pf : Nat → LiteralTranscript.Prefix)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (r1 : State) :
    semOf Pf (fun P => HonestStoredRoots.setRoot (semRule P) r1) =
      HonestStoredRoots.setRoot (semOf Pf semRule) r1 := rfl

theorem oOf_setFolded (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) (r2 : State) :
    oOf Pf (fun P => HonestStoredRoots.setFoldedRoot (openRule P) r2) =
      HonestStoredRoots.setFoldedRoot (oOf Pf openRule) r2 := rfl

/-- NON-VACUITY WITH AUTHENTICATION, at every oracle, off the row-31 event of the run. -/
theorem honestW5_authenticated (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State) :
    let root := fun kind => HonestSparseTree.layer H
      (fun i => H (HonestPackedOpenings.preimage c1 c2 v s kind i)) 18 0
    let B := baseRule (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
      (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ p q tr data, HonestW5 x w H p q tr data q0 ∧
      (eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  intro root B hok
  obtain ⟨q, hq⟩ := queries_ok D E [] H pub B 40 (by omega) _
    (base_31 (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
      (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule _) hok
  obtain ⟨n0, n1, n2, hauth⟩ := authenticated_any H q
    (semOf (prefixOf [] H pub B) semRule) (oOf (prefixOf [] H pub B) openRule) c1 c2 v s
  have hb := base_front (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
    (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule H pub
    (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 x htag hpub hok
  set pre := preH (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
    (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule H pub
    (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 with hpre
  set sem := semH (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
    (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule H pub with hsem
  set o := oH (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) (root 0) c1w c2w
    (fun P => HonestStoredRoots.setFoldedRoot (openRule P) (root 2)) vRule H pub with ho
  have hq' : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]
    exact hq
  have hh := holds_mk D E pre sem pub B (fun P => HonestStoredRoots.setRoot (semRule P) (root 1))
    (root 0) c1w c2w o vRule rhoMsg H x hb q (chalVal (chalAt (S0 pre) H pub B 32))
    (dataOf (S0 pre) H pub B o (fun P => HonestStoredRoots.setRoot (semRule P) (root 1))
      ⟨S0 pre, sem⟩ q) hq' rfl rfl
  refine ⟨_, q, _, _, ⟨_, hh⟩, ?_⟩
  obtain ⟨-, -, hall⟩ := hauth (pairsOf pre H pub
    (natVec (dataOf (S0 pre) H pub B o (fun P => HonestStoredRoots.setRoot (semRule P) (root 1))
      ⟨S0 pre, sem⟩ q).f)
    (uvecg LiteralOpeningView.eK (dataOf (S0 pre) H pub B o
      (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) ⟨S0 pre, sem⟩ q) q
      (SelectedChallengeMap.rhoOf (chalVal (chalAt (S0 pre) H pub B 32)))) B)
  have hpre' : pre = front (root 0)
      (HonestStoredRoots.setRoot (semOf (prefixOf [] H pub B) semRule) (root 1))
      (HonestStoredRoots.setFoldedRoot (oOf (prefixOf [] H pub B) openRule) (root 2))
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 := by
    rw [hpre, ← semOf_setRoot, ← oOf_setFolded]
  have hsem' : sem = semBytes
      (HonestStoredRoots.setRoot (semOf (prefixOf [] H pub B) semRule) (root 1))
      (HonestStoredRoots.setFoldedRoot (oOf (prefixOf [] H pub B) openRule) (root 2)) := by
    rw [hsem, ← semOf_setRoot, ← oOf_setFolded]
  have e : (⟨storedOf pre H pub
      (natVec (dataOf (S0 pre) H pub B o (fun P => HonestStoredRoots.setRoot (semRule P) (root 1))
        ⟨S0 pre, sem⟩ q).f)
      (uvecg LiteralOpeningView.eK (dataOf (S0 pre) H pub B o
        (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) ⟨S0 pre, sem⟩ q) q
        (SelectedChallengeMap.rhoOf (chalVal (chalAt (S0 pre) H pub B 32)))) B, sem⟩ : Parsed) =
      HonestStoredRoots.result (root 0) (root 1) (root 2) (semOf (prefixOf [] H pub B) semRule)
        (oOf (prefixOf [] H pub B) openRule) (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2
        (pairsOf pre H pub
          (natVec (dataOf (S0 pre) H pub B o (fun P => HonestStoredRoots.setRoot (semRule P) (root 1))
            ⟨S0 pre, sem⟩ q).f)
          (uvecg LiteralOpeningView.eK (dataOf (S0 pre) H pub B o
            (fun P => HonestStoredRoots.setRoot (semRule P) (root 1)) ⟨S0 pre, sem⟩ q) q
            (SelectedChallengeMap.rhoOf (chalVal (chalAt (S0 pre) H pub B 32)))) B) := by
    unfold storedOf
    conv_lhs => arg 1; arg 1; rw [hpre']
    conv_lhs => arg 2; rw [hsem']
    rfl
  rw [e]
  exact hall

#print axioms semOf_setRoot
#print axioms oOf_setFolded
#print axioms honestW5_authenticated
end AspisRefine.HonestAuthRunW5
