import AspisRR318Model
import AspisRR317Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




def countedSegmentAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → Program Bytes State (Option Input)
  | _, _, .stop, _, _, _ => .done none
  | _, _, .ask a f, j, h, i => .ask a fun v =>
      countedSegmentAt sample code nc pc D d (f v) j
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      bind (track (sample j (nc j)) h) fun xh =>
        bind (track (code (pc j) xh.1 xh.2) xh.2) fun rh =>
          countedSegmentAt sample code nc pc D d (f rh.1.reply) (j+1)
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      bind (track P h) fun ih =>
        match i with
        | 0 => .done (some ih.1)
        | i+1 => bind (track (AspisR33.HitMass.verifier D d ih.1) ih.2) fun vh =>
            countedSegmentAt sample code nc pc D d (f vh.1) j vh.2 i

theorem countedSegmentAt_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp := by
  induction C generalizing j h i with
  | stop => omega
  | ask a f ih =>
    simp only [countedSegmentAt, eval]
    exact ih (H a) _ _ _ hi
  | call f ih =>
    simp only [countedSegmentAt, eval_bind]
    exact ih _ _ _ _ hi
  | submit P f ih =>
    cases i with
    | zero =>
      refine ⟨(eval H P).2, ?_⟩
      simp only [countedSegmentAt, eval_bind, track_eval, eval]
    | succ i =>
      simp only [countedSegmentAt, eval_bind, track_eval]
      exact ih _ _ _ _ (by omega)

/-- Mark direct and submission-program reads as asks and honest-call reads as honest. -/
def originSegmentAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → OriginProgram (Option Input)
  | _, _, .stop, _, _, _ => .done none
  | _, _, .ask a f, j, h, i => .ask a fun v =>
      originSegmentAt sample code nc pc D d (f v) j
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      bindOrigin (markOrigin false (track (sample j (nc j)) h)) fun xh =>
        bindOrigin (markOrigin false (track (code (pc j) xh.1 xh.2) xh.2)) fun rh =>
          originSegmentAt sample code nc pc D d (f rh.1.reply) (j+1)
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      bindOrigin (markOrigin true (track P h)) fun ih =>
        match i with
        | 0 => .done (some ih.1)
        | i+1 => bindOrigin (markOrigin true (track (AspisR33.HitMass.verifier D d ih.1) ih.2)) fun vh =>
            originSegmentAt sample code nc pc D d (f vh.1) j vh.2 i

theorem erase_originSegmentAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    eraseOrigin (originSegmentAt sample code nc pc D d C j h i) =
      countedSegmentAt sample code nc pc D d C j h i := by
  induction C generalizing j h i with
  | stop => rfl
  | ask a f ih => simp only [originSegmentAt, eraseOrigin, countedSegmentAt]; congr 1; funext v; exact ih v _ _ _
  | call f ih =>
      simp only [originSegmentAt, erase_bindOrigin, erase_markOrigin, countedSegmentAt]
      congr 1; funext xh; congr 1; funext rh; exact ih _ _ _ _
  | submit P f ih =>
      simp only [originSegmentAt, erase_bindOrigin, erase_markOrigin, countedSegmentAt]
      congr 1; funext xh
      cases i with
      | zero => rfl
      | succ i =>
          simp only [erase_bindOrigin, erase_markOrigin]
          congr 1; funext vh; exact ih _ _ _ _

/-- Adversary-origin reads, including submission programs, during an interleaved run. -/
def askReadsAt {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    {n k : Nat} → CampNK n k → Nat → History → Nat
  | _, _, .stop, _, _ => 0
  | _, _, .ask a f, j, h => 1 + askReadsAt sample code nc pc D d H (f (H a)) j
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩
  | _, _, .call f, j, h =>
      let xh := (eval H (track (sample j (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      askReadsAt sample code nc pc D d H (f rh.1.reply) (j+1)
        ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩
  | _, _, .submit P f, j, h =>
      let ih := (eval H (track P h)).2
      let vh := (eval H (track (AspisR33.HitMass.verifier D d ih.1) ih.2)).2
      (eval H P).1.length + askReadsAt sample code nc pc D d H (f vh.1) j vh.2


/-- The budget is solely an ask-read count, at the chosen execution decision. -/
def AdvBudgetNKAt {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (Q_H : Nat) : Prop :=
  ∀ (t : Fin n → State), Function.Injective t → ∀ H : Bytes → State,
    askReadsAt (Round196.sampleN (Round196.extTape t)) (Round196.callCodeN (Round196.extTape t))
      Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial ≤ Q_H

theorem countedSegmentAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    countedSegmentAt sample code nc pc D AspisR33.dV_aspisR33 C j h i =
      countedSegment sample code nc pc D C j h i := by
  induction C generalizing j h i with
  | stop => rfl
  | ask a f ih =>
      simp only [countedSegmentAt, countedSegment]
      congr 1; funext v; exact ih v _ _ _
  | call f ih =>
      simp only [countedSegmentAt, countedSegment]
      congr 1; funext xh; congr 1; funext rh; exact ih _ _ _ _
  | submit P f ih =>
      simp only [countedSegmentAt, countedSegment]
      congr 1; funext xh
      cases i with
      | zero => rfl
      | succ i =>
          dsimp only
          congr 1; funext vh; exact ih _ _ _ _

theorem originSegmentAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    originSegmentAt sample code nc pc D AspisR33.dV_aspisR33 C j h i =
      originSegment sample code nc pc D C j h i := by
  induction C generalizing j h i with
  | stop => rfl
  | ask a f ih =>
      simp only [originSegmentAt, originSegment]
      congr 1; funext v; exact ih v _ _ _
  | call f ih =>
      simp only [originSegmentAt, originSegment]
      congr 1; funext xh; congr 1; funext rh; exact ih _ _ _ _
  | submit P f ih =>
      simp only [originSegmentAt, originSegment]
      congr 1; funext xh
      cases i with
      | zero => rfl
      | succ i =>
          dsimp only
          congr 1; funext vh; exact ih _ _ _ _

theorem askReadsAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askReadsAt sample code nc pc D AspisR33.dV_aspisR33 H C j h =
      askReads sample code nc pc D H C j h := by
  induction C generalizing j h with
  | stop => rfl
  | ask a f ih => simp only [askReadsAt, askReads, ih]
  | call f ih => simp only [askReadsAt, askReads, ih]
  | submit P f ih => simp only [askReadsAt, askReads, ih]

theorem AdvBudgetNKAt_old {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) :
    AdvBudgetNKAt C D AspisR33.dV_aspisR33 Q_H ↔ AdvBudgetNK C D Q_H := by
  simp only [AdvBudgetNKAt, AdvBudgetNK, askReadsAt_old]

#print axioms countedSegmentAt_present

#print axioms erase_originSegmentAt

#print axioms countedSegmentAt_old

#print axioms originSegmentAt_old

#print axioms askReadsAt_old

#print axioms AdvBudgetNKAt_old

end AspisRR.Round318
end
