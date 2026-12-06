import AspisRR223Forged
import OraclePortRootBytesC6

/-! Round 224, item 1 (forged side): the forged first root is a committed root of the stored bytes.

For an accepted terminal run, the first root `root` (the erased message of row 0, `.initial root`)
satisfies `committedRoot p 0 = root` for the parse `p` of the stored bytes (`parseSummed stored = some p`).
The proof reads the alignment clause of the Aspis parser (`parsedS`: the erased row 0 of the first 33
rounds is `.initial root'` with `bytes root' = root0 p`) at the index-0 round of the final prefix
(`TP_erased_rounds`, round 222) and applies `OraclePortRootBytesC6.initial`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Round77 AspisRR.Round222

theorem forged_root_committed (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (ha : (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).2 = true)
    (root : State) (h0 : LiteralTranscript.erase (MS D stored H pub pf 0) = .initial root) :
    ∃ p, AspisOneTx.parseSummed stored = some p ∧ OraclePortBatchDraft.committedRoot p 0 = root := by
  have hfinal : (eval H (AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf)).2 =
      (eval H (AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix (TP D stored H pub pf 40))
        (LiteralTranscript.erase (pf 40)))).2 := by
    unfold AspisR33.Decision.verifier
    rw [eval_bind]
    have h := congrArg Prod.snd (AspisR33.rows_eval (AspisR33.pr D) stored H pub pf 40 0)
    change (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).2 =
      AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf (0 + 40) at h
    show (eval H (AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).2)
      (LiteralTranscript.erase (pf 40)))).2 = _
    rw [h]
  rw [hfinal] at ha
  obtain ⟨_, _, p, hp⟩ := dV_accept_details stored _ _ H ha
  obtain ⟨hparse, _, hal, _⟩ := AspisOneTx.parsedS stored _ p hp
  obtain ⟨_, _, _, ⟨root', c, row0, bytes0⟩, _⟩ := hal
  obtain ⟨c0, at0⟩ := TP_erased_rounds D stored H pub pf 0 (by omega)
  simp only [AspisOneTx.take33] at row0
  rw [List.getElem?_take_of_lt (show 0 < 33 by omega)] at row0
  have e := congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  simp only [h0] at e
  have e' : root = root' := by injection e
  subst e'
  exact ⟨p, hparse, OraclePortRootBytesC6.initial p root bytes0.symm⟩

#print axioms forged_root_committed
end AspisRR.Round224
end
