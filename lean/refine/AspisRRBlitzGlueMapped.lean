import AspisRRRealReuseKS

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.MemoizedProgramLaw (eval)
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
/-- Nr includes the mapped verifier passes; hb alone gives this explicit cap. -/
theorem mapped_reads_of_budget
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh S I k : Nat) (hver : E.verify = verifyI D)
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I) :
    ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] [])).1.length ≤
        Qh + S + I + k * 1111 := by
  intro H
  have hm := AspisRR.RoundKSC2.camp_length_nodeC D (advOf pad (coupledOf RP E ctx C d)) H k [] []
  have hr := reads_le D pad (coupledOf RP E ctx C d) H k
  obtain ⟨r1, r2, r3, _, _⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
  rw [coupledOf_oracle, hver] at r1 r2 r3
  obtain ⟨b1, b2, b3⟩ := hb H
  dsimp only at r1 r2 r3
  dsimp only [dsep] at hr
  unfold ownReads at hr
  exact le_trans hm (by omega)
end AspisRR.BlitzGlue
#check @AspisRR.BlitzGlue.mapped_reads_of_budget
#print axioms AspisRR.BlitzGlue.mapped_reads_of_budget
end
