import AspisRR320Boundaries
import AspisRR320CallReads
import AspisRR302Final

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.RoundKSC2 AspisRR.RoundKSC3
open AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- Prefix lengths are bounded structurally, with the honest programs kept opaque. -/
theorem counted_length_le {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (S B : Nat)
    (hs : ∀ j, (eval H (sample j (nc j))).1.length ≤ S)
    (hc : ∀ j x h, (eval H (code (pc j) x h)).1.length ≤ B)
    (hv : ∀ inp, (eval H (AspisR33.HitMass.verifier D d inp)).1.length ≤ 1111)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    (eval H (countedSegmentAt sample code nc pc D d C j h i)).1.length ≤
      askReadsAt sample code nc pc D d H C j h + n*(S+B) + k*1111 := by
  induction C generalizing j h i with
  | stop => simp [countedSegmentAt, askReadsAt, eval]
  | ask a f ih =>
      simp only [countedSegmentAt, askReadsAt, eval, List.length_cons]
      have ht := ih (H a) j ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ i
      omega
  | @call n k f ih =>
      simp only [countedSegmentAt, askReadsAt, eval_bind, track_eval, List.length_append]
      let xh := (eval H (track (sample j (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      have ht := ih rh.1.reply (j+1) ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
      have hsample := hs j
      have hcode := hc j xh.1 xh.2
      dsimp only [rh, xh] at ht hcode
      simp only [track_eval] at ht hcode
      simp only [Nat.succ_mul]
      omega
  | @submit n k P f ih =>
      cases i with
      | zero =>
          simp only [countedSegmentAt, askReadsAt, eval_bind, track_eval, eval,
            List.length_append, List.length_nil, Nat.add_zero]
          omega
      | succ i =>
          simp only [countedSegmentAt, askReadsAt, eval_bind, track_eval, List.length_append]
          let ph := (eval H (track P h)).2
          let vh := (eval H (track (AspisR33.HitMass.verifier D d ph.1) ph.2)).2
          have ht := ih vh.1 j vh.2 i
          dsimp only [vh, ph] at ht
          simp only [track_eval] at ht
          have hpass := hv (eval H P).2
          simp only [Nat.succ_mul]
          omega

/-- The entire campaign's prover segments are part of its issued log. -/
theorem advReads_le_log (D : LiteralByteProtocol.Decoder) (d : Decision)
    (A : RoundKS2.Adv) (H : Bytes → State) : ∀ k L verdicts,
    RoundKS4.advReads D d A H k L verdicts ≤
      (eval H (RoundKS2.camp D d A k L verdicts)).1.length := by
  intro k
  induction k with
  | zero => intro L verdicts; simp [RoundKS4.advReads, RoundKS2.camp, eval]
  | succ k ih =>
      intro L verdicts
      rw [RoundKS3.camp_log_succ, List.length_append]
      have ht := ih (L ++ (eval H (AspisR33.HitMass.original D d (A L verdicts))).1)
        (verdicts ++ [(eval H (AspisR33.HitMass.original D d (A L verdicts))).2])
      have hl := congrArg (fun v => v.1.length)
        (AspisR33.HitMass.original_eval D d (A L verdicts) H)
      simp only [List.length_append] at hl
      simp only [RoundKS4.advReads]
      omega

/-- A conservative total-prover-read budget, including previous verifier passes. -/
def totalReadBound (Q_H k n : Nat) : Nat := Q_H + n*786507 + (k+1)*1111

theorem total_reads_le {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) (H : Bytes → State) :
    RoundKS4.advReads D (decision separatedNode)
      (prodNK item29Node (Round196.extTape t) C D (decision separatedNode) fallback)
      H k [] [] ≤ totalReadBound Q_H k n := by
  have hb := budget t ht H
  cases k with
  | zero => simp only [RoundKS4.advReads, Nat.zero_le]
  | succ m =>
      let tape := Round196.extTape t
      let d := decision separatedNode
      let A := prodNK item29Node tape C D d fallback
      obtain ⟨r, hr⟩ := Round302.camp_last_log D d A H m [] []
      obtain ⟨inp, hi, hc⟩ := campaign_marked_boundary_separated item29Node tape C D fallback H m (by omega)
      change (eval H (RoundKS2.camp D d A (m+1) [] [])).2[m]? = _ at hc
      rw [hc] at hr
      have he := congrArg Prod.fst (Option.some.inj hr)
      have hp := congrArg (fun v => v.1.length)
        (eraseOrigin_eval H (markedPrefix item29Node tape C D d m))
      rw [erase_originSegmentAt] at hp
      simp only [List.length_map] at hp
      have hs : ∀ j, (eval H (Round196.sampleN tape j (Round155.tape j))).1.length ≤ 262145 := by
        intro j
        exact le_of_eq (Round196.sampleN_length tape H j)
      have hlen := counted_length_le (Round196.sampleN tape) (callCodeN item29Node tape)
        Round155.tape Round155.tape D d H 262145 524362 hs
        (fun j x h => call_read_count item29Node tape _ x h H)
        (fun inp => RoundKSC2.verifier_reads_nodeC D inp H) C 0 Round168.Fixed.initial m
      have hv := RoundKSC2.verifier_reads_nodeC D inp H
      have ha := advReads_le_log D d A H (m+1) [] []
      have heLen := congrArg List.length he
      simp only [List.nil_append, List.length_append, List.length_map] at heLen
      dsimp only [tape, d, A] at ha hlen heLen hp
      unfold totalReadBound
      omega

#print axioms counted_length_le
#print axioms advReads_le_log
#print axioms total_reads_le
end AspisRR.Round320
end
