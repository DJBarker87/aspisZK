import AspisRRBlitzLevelAggregate
import AspisRRBlitzLevelReplay

/-! Scalar sharpened bridge for the actual coupled programs. All internal passes,
including patch-touching/suppressed submissions, pay one verifierCharge40. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevelBound
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge AspisRR.RealSimSplit
open AspisRR.BlitzLevel AspisRR.BlitzLevelBridge AspisRR.BlitzLevelReplay
open AspisRR.RealKSBridge2 (simLive SimLiveBelow)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment (Table)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RoundKSC2 (campOrigins)
open AspisRR.RoundKSC3 (segmentRouteDec routeMassDec)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRowStarts40 (verifierCharge40)
open AspisPerStep.RowStarts (capMax capMax_nonneg)

variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- No new structural premise: the actual campaign schedule satisfies PassShape. -/
theorem coupled_cost
    (RP : ProgProvider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Public Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (hver : E.verify = verifyI D) (T : Table Bytes State) :
    ownCost T ((coupledOf RP E ctx C d).run (verifyI D) d.oracle) ≤
      (simLive ((coupledOf RP E ctx C d).run (verifyI D) d.oracle):ℚ) * capMax +
        (subEvents (entries (simJournal RP E ctx C d)):ℚ) * verifierCharge40 := by
  have hs := pscheduled_passShape RP E d C ctx RP.base.initial RP.base.simInitial 0 0 0
  rw [hver] at hs
  exact shaped_cost RP.base D d.oracle _ hs OracleState.empty [] T

/-- The missing aggregate route budget, now derived for the actual coupling. -/
theorem coupled_routeMass
    (RP : ProgProvider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Public Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (N k : Nat) (hver : E.verify = verifyI D)
    (hLive : SimLiveBelow D (coupledOf RP E ctx C d) N)
    (hk : ∀ H : Bytes → State, subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    routeMassDec NodeDec D (advO pad (coupledOf RP E ctx C d)) k ≤
      (N:ℚ)*capMax + (k:ℚ)*verifierCharge40 := by
  have pointwise : ∀ H : Bytes → State,
      segmentRouteDec NodeDec (fun _ => none)
        (eval H (campOrigins D (advO pad (coupledOf RP E ctx C d)) k [] [])).2.2 ≤
          (N:ℚ)*capMax + (k:ℚ)*verifierCharge40 := by
    intro H
    have h1 := campaign_route_le_cost D pad (coupledOf RP E ctx C d) H k
    have h2 := coupled_cost RP E ctx D C {d with oracle := H} hver (fun _ => none)
    rw [coupledOf_oracle] at h2
    have hcap := mul_le_mul_of_nonneg_right (show (simLive ((coupledOf RP E ctx C d).run (verifyI D) H):ℚ) ≤ N from by
      exact_mod_cast hLive H) capMax_nonneg
    have hvc : (0:ℚ) ≤ verifierCharge40 := le_trans (by positivity) AspisNumeric.verifierCharge40_ge
    have hpass := mul_le_mul_of_nonneg_right (show (subEvents (entries (simJournal RP E ctx C {d with oracle := H})):ℚ) ≤ k from by
      exact_mod_cast hk H) hvc
    exact h1.trans (h2.trans (add_le_add hcap hpass))
  unfold routeMassDec
  have h := OracleProgramLawExt.lazyMean_le_of_eval
    (campOrigins D (advO pad (coupledOf RP E ctx C d)) k [] [])
    (AspisV8R19.MemoizedProgramLaw.Program.done () : AspisV8R19.MemoizedProgramLaw.Program Bytes State Unit)
    (fun v => segmentRouteDec NodeDec (fun _ => none) v.2.2)
    (fun _ => (N:ℚ)*capMax + (k:ℚ)*verifierCharge40) pointwise
  exact h.trans (le_of_eq rfl)

/-- SHARPENED BRIDGE. Its only premises are the existing model verifier identity,
lazy-law guard, budgets and simulator live count. No route/pass bound is assumed. -/
theorem ksbridge_level
    (RP : ProgProvider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Public Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh S N I k : Nat) (hver : E.verify = verifyI D)
    (hG : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (hLive : SimLiveBelow D (coupledOf RP E ctx C d) N) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail Input.statement RelS (extF D c) ((coupledOf RP E ctx C d).run (verifyI D) H))) ≤
      Klevel Qh N (Qh+S+I) k := by
  have hbP : ∀ H, segCount .caller ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ Qh ∧
      segCount .sim ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ S ∧
      segCount .iv ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ I ∧
      subCount ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ k := by
    intro H
    obtain ⟨r1,r2,r3,_,r5⟩ := coupled_reads_le RP E ctx C {d with oracle := H}
    obtain ⟨b1,b2,b3,b4⟩ := hb H
    rw [coupledOf_oracle, hver] at r1 r2 r3 r5
    dsimp only at r1 r2 r3 r5
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hr := coupled_routeMass RP E ctx D C d pad N k hver hLive (fun H => (hb H).2.2.2)
  have h := ksbridge_route D olaw pad (coupledOf RP E ctx C d) Qh S I k hG hbP
  exact h.trans (by unfold Kroute Klevel; nlinarith [hr])

end AspisRR.BlitzLevelBound
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelBound.coupled_cost
#print axioms AspisRR.BlitzLevelBound.coupled_cost
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelBound.coupled_routeMass
#print axioms AspisRR.BlitzLevelBound.coupled_routeMass
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelBound.ksbridge_level
#print axioms AspisRR.BlitzLevelBound.ksbridge_level
end
