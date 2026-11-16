import AspisFinalRoundStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisR1
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- The existing final-message payload decoder, with no padding or truncation. -/
noncomputable def finalRoundPairModel (bytes : Slice U8) :
    Option (AspisWideTower.WideExact × AspisWideTower.WideExact) :=
  if h : bytes.val.length = 64 then
    AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage (codecModelBytes bytes)
      (by simp [codecModelBytes,h])))
  else none

/-- Two strict source reads agree with the existing decodePairS, including
noncanonical failure. This exposes both reads for the actual body theorem. -/
theorem final_round_pair_reads (bytes : Slice U8) (h : bytes.val.length = 64) :
    ∃ (a b : Option aspis_core.field.wide_exact.WideExact),
      aspis_core.field.wide_exact.WideExact.from_le_bytes (codecTake 32 bytes) = Result.ok a ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes (codecPairRight bytes) = Result.ok b ∧
      finalRoundPairModel bytes =
        (do let x ← a.map absE; let y ← b.map absE; some (x,y)) := by
  obtain ⟨a,ha,ea,ca⟩ := wide_from_le_bytes_refines (codecTake 32 bytes)
  obtain ⟨b,hb,eb,cb⟩ := wide_from_le_bytes_refines (codecPairRight bytes)
  refine ⟨a,b,ha,hb,?_⟩
  unfold finalRoundPairModel
  rw [dif_pos h]
  unfold AspisOneTx.decodePairS
  simp only [LiteralTranscript.erase]
  rw [AspisRows40.Protocol.payloadOf_final]
  simp only [Option.bind_some]
  rw [codec_model_pair64 _ (by simp [codecModelBytes,h])]
  have hl : codecModelBytes (codecTake 32 bytes) = (codecModelBytes bytes).take 32 := by
    simp [codecModelBytes,codecTake,List.map_take]
  have hr : codecModelBytes (codecPairRight bytes) = ((codecModelBytes bytes).drop 32).take 32 := by
    simp [codecModelBytes,codecPairRight,List.map_drop]
    omega
  rw [←hl,←hr,←ea,←eb]

/-- Modulo form is total; the source-loop bound proves this is 34+b. -/
def finalRoundRow (b : Nat) : U8 := U8.ofNatCore ((34+b)%256) (Nat.mod_lt _ (by decide))

theorem final_round_row (b : Usize) (hb : b.val < 6) :
    U8.wrapping_add aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_ROUND
      (UScalar.cast .U8 b) = finalRoundRow b.val := by
  apply UScalar.val_eq_imp
  rw [(final_round_tag_no_wrap b hb).2]
  simp only [finalRoundRow,U8.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega : 34+b.val < 256)]

inductive FinalRoundOutcome where
  | abort
  | parse (state : State)
  | done (rounds : List (QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact)) (state : State)

/-- A source specification of the certificate/challenge schedule. Its
success branch feeds the unchanged finalClaim; no acceptance model is changed. -/
noncomputable def finalRoundSchedule (H : Oracle) (certificate : Slice U8) :
    Nat → Nat → State → FinalRoundOutcome
  | 0, _, s => .done [] s
  | n+1, b, s =>
    if 64*b+64 ≤ certificate.val.length then
      match finalRoundPairModel (finalRoundBytes certificate b) with
      | none => .parse s
      | some (c0,c2) =>
        let st := finalRoundDuplex H s (finalRoundRow b) (finalRoundBytes certificate b)
        match finalRoundSchedule H certificate n (b+1) st.2 with
        | .abort => .abort
        | .parse s' => .parse s'
        | .done rs s' => .done ((R0P.SemSource.qm31Sample st.1,c0,c2)::rs) s'
    else .abort

/-- A successful schedule contains exactly one triple per source round. -/
theorem final_round_schedule_length (H : Oracle) (certificate : Slice U8) (n b : Nat)
    (s s' : State) (rs : List (QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hr : finalRoundSchedule H certificate n b s = .done rs s') : rs.length = n := by
  induction n generalizing b s s' rs with
  | zero => cases hr; rfl
  | succ n ih =>
    simp only [finalRoundSchedule] at hr
    split at hr
    · cases hp : finalRoundPairModel (finalRoundBytes certificate b) with
      | none => simp [hp] at hr
      | some p =>
        rcases p with ⟨c0,c2⟩
        simp only [hp] at hr
        cases hn : finalRoundSchedule H certificate n (b+1)
            (finalRoundDuplex H s (finalRoundRow b) (finalRoundBytes certificate b)).2 with
        | abort => simp [hn] at hr
        | parse s1 => simp [hn] at hr
        | done tail s1 =>
          simp only [hn,FinalRoundOutcome.done.injEq] at hr
          rcases hr with ⟨rfl,rfl⟩
          simp [ih _ _ _ _ hn]
    · simp at hr

#print axioms final_round_pair_reads
#print axioms final_round_row
#print axioms final_round_schedule_length
end AspisRefine
