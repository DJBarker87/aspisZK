import F2MorningWitnessSHACharge

/-! The exact witness and first-contact key guess use one counted packet. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)

variable {Secrets Witness Req Pub Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Req Pub Bytes State Unit Store SimStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public Witness Pub Bytes State Unit Seed)
variable (x0 : AspisRR.Public)
variable (p : Explicit AspisRR.Public Witness Req Pub Bytes State Unit)

def witnessPacket (v : WView Bytes State Seed) (family : Secrets) :=
  let O := Function.uncurry (pubOracle RP.base family)
  let tree := advTree RP env () x0 v p
  (tree.eval O realKDF, qs realKDF (tree.toKQ O))

variable (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

theorem originalWitnessTest_packetWin (d : Draw Secrets Bytes State Seed) :
    originalWitnessTest RP env toIn D interp hok coins () x0 p d =
      packetWin (fun _ : Unit => RP.base) toIn D interp hok coins ()
        (witnessPacket RP env x0 p (wview d) d.family) := by
  rw [originalWitnessTest_scan]
  unfold packetWin packetCandidates witnessPacket extTree
  rw [AspisE2E.F2Count.run_scan]
  rfl

theorem packetProbe_witnessPacket (v : WView Bytes State Seed) (family : Secrets) :
    packetProbe (fun _ : Unit => RP.base) toIn D interp hok coins ()
      (witnessPacket RP env x0 p v family) =
    run realKDF (contactExt AspisRREnv.realSourceParser toIn D interp hok coins RP
      ((advTree RP env () x0 v p).eval (Function.uncurry (pubOracle RP.base family)) realKDF)) := rfl

theorem originalWitnessTest_sha_or_packetWin (d : Draw Secrets Bytes State Seed)
    (dom : Finset Bytes) (H : Bytes → State) (hReplace : ∀ q ∈ dom, H q = d.oracle q)
    (h : originalWitnessTest RP env toIn D interp hok coins () x0 p d) :
    packetWin (fun _ : Unit => RP.base) toIn D interp hok coins ()
      (witnessPacket RP env x0 p (wview {d with oracle := H}) d.family) ∨
    campaignEscapes RP env () (forget realKDF p) dom {d with oracle := H} := by
  classical
  by_cases he : campaignEscapes RP env () (forget realKDF p) dom {d with oracle := H}
  · exact Or.inr he
  · apply Or.inl
    have hne : ¬ campaignEscapes RP env () (forget realKDF p) dom d := by
      intro ht
      apply he
      have hTrace := pscheduled_sim_congr RP env {d with oracle := H} d rfl rfl rfl rfl
        (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0
      dsimp only [campaignEscapes] at *
      rw [hTrace]
      exact (escapes_of_agree dom d.oracle H hReplace _ _).mp ht
    have hr := probe_sha_agree_raw RP env AspisRREnv.realSourceParser () x0 p realKDF d H
      (pureExtract toIn D interp hok coins)
      (fun q hq => hReplace q (by
        by_contra hdom
        exact hne ⟨q, hq, hdom⟩))
    have hw : originalWitnessTest RP env toIn D interp hok coins () x0 p {d with oracle := H} := by
      rw [originalWitnessTest_scan] at h ⊢
      rw [hr.1, hr.2]
      exact h
    exact (originalWitnessTest_packetWin RP env x0 p toIn D interp hok coins _) ▸ hw

#print axioms originalWitnessTest_sha_or_packetWin
#print axioms originalWitnessTest_packetWin
#print axioms packetProbe_witnessPacket
end AspisE2E.F2Morning.Probe
