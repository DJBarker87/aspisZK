import AspisRRBlitzBoundaryCost

/-! Scalar sharpened bridge for the actual coupled programs. All internal passes,
including patch-touching/suppressed submissions, pay one verifierCharge40. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge AspisRR.RealSimSplit
open AspisRR.BlitzLevel AspisRR.BlitzLevelBridge AspisRR.BlitzLevelReplay
open AspisRR.RealKSBridge2 (SimLiveBelow)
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

variable {Publication Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- No new structural premise: the actual campaign schedule satisfies PassShape. -/
theorem coupled_cost
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p)) (T : Table Bytes State) :
    AspisRR.BlitzLevel.ownCost T ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) d.oracle) ≤
      (AspisRR.RealKSBridge2.simLive ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) d.oracle):ℚ) * capMax +
        (subEvents (entries (simJournal RP E ctx C d)):ℚ) * verifierCharge40 := by
  have hs := pscheduled_passShape RP E d C ctx RP.base.initial RP.base.simInitial 0 0 0
  have he : E.verify = fun p => verifyI D (toIn p) := funext hver
  rw [he] at hs
  rw [run_map toIn E.verify (verifyI D) hver, ownCost_map, simLive_map]
  rw [he]
  exact shaped_cost toIn RP.base D d.oracle _ hs OracleState.empty [] T

/-- The missing aggregate route budget, now derived for the actual coupling. -/
theorem coupled_routeMass
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (N k : Nat) (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hLive : SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N)
    (hk : ∀ H : Bytes → State, subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    routeMassDec NodeDec D (advO pad (mapProg toIn (coupledOf RP E ctx C d))) k ≤
      (N:ℚ)*capMax + (k:ℚ)*verifierCharge40 := by
  have pointwise : ∀ H : Bytes → State,
      segmentRouteDec NodeDec (fun _ => none)
        (eval H (campOrigins D (advO pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).2.2 ≤
          (N:ℚ)*capMax + (k:ℚ)*verifierCharge40 := by
    intro H
    have h1 := campaign_route_le_cost D pad (mapProg toIn (coupledOf RP E ctx C d)) H k
    have h2 := coupled_cost RP E ctx D C {d with oracle := H} toIn hver (fun _ => none)
    rw [coupledOf_oracle] at h2
    have hcap := mul_le_mul_of_nonneg_right (show (AspisRR.RealKSBridge2.simLive ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H):ℚ) ≤ N from by
      exact_mod_cast hLive H) capMax_nonneg
    have hvc : (0:ℚ) ≤ verifierCharge40 := le_trans (by positivity) AspisNumeric.verifierCharge40_ge
    have hpass := mul_le_mul_of_nonneg_right (show (subEvents (entries (simJournal RP E ctx C {d with oracle := H})):ℚ) ≤ k from by
      exact_mod_cast hk H) hvc
    exact h1.trans (h2.trans (add_le_add hcap hpass))
  unfold routeMassDec
  have h := OracleProgramLawExt.lazyMean_le_of_eval
    (campOrigins D (advO pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])
    (AspisV8R19.MemoizedProgramLaw.Program.done () : AspisV8R19.MemoizedProgramLaw.Program Bytes State Unit)
    (fun v => segmentRouteDec NodeDec (fun _ => none) v.2.2)
    (fun _ => (N:ℚ)*capMax + (k:ℚ)*verifierCharge40) pointwise
  exact h.trans (le_of_eq rfl)

/-- SHARPENED BRIDGE. Its only premises are the existing model verifier identity,
lazy-law guard, budgets and simulator live count. No route/pass bound is assumed. -/
theorem ksbridge_level
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Public Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh S N I k : Nat) (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hG : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (hLive : SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail Input.statement RelS (extF D c) ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H))) ≤
      Klevel Qh N (Qh+S+I) k := by
  have hbP : ∀ H, segCount .caller ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H) ≤ Qh ∧
      segCount .sim ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H) ≤ S ∧
      segCount .iv ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H) ≤ I ∧
      subCount ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H) ≤ k := by
    intro H
    obtain ⟨r1,r2,r3,_,r5⟩ := coupled_reads_le RP E ctx C {d with oracle := H}
    obtain ⟨b1,b2,b3,b4⟩ := hb H
    rw [coupledOf_oracle] at r1 r2 r3 r5
    dsimp only at r1 r2 r3 r5
    simp only [run_map toIn E.verify (verifyI D) hver, seg_map, sub_map]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hr := coupled_routeMass RP E ctx D C d pad N k toIn hver hLive (fun H => (hb H).2.2.2)
  have h := ksbridge_route D olaw pad (mapProg toIn (coupledOf RP E ctx C d)) Qh S I k hG hbP
  exact h.trans (by unfold Kroute Klevel; nlinarith [hr])


open AspisRR.RealAssembleFinal
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealAssemble

 theorem hK_level
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (Qh S N I k : Nat)
    (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst,
      SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extPub toIn D c)
        ((coupledOf RP E ctx C d).run E.verify H))) ≤ Klevel Qh N (Qh + S + I) k := by
  intro d hd
  obtain ⟨pad,hG⟩ := hG d hd
  have h := ksbridge_level RP E ctx D olaw C d pad Qh S N I k toIn hver hG (hb d hd) (hLive d hd)
  have he : RP.base.publicationStatement = fun p => (toIn p).statement := funext hstmt
  simpa only [run_map toIn E.verify (verifyI D) hver, ← fail_map, he, extPub, cmean_eq_mean] using h

 theorem mapped_reads_of_budget
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh S I k : Nat) (toIn : Publication → Input)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C {d with oracle := H})) verOrigin ≤ I) :
    ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1.length ≤
        Qh + S + I + k * 1111 := by
  intro H
  have hm := AspisRR.RoundKSC2.camp_length_nodeC D (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) H k [] []
  have hr := reads_le D pad (mapProg toIn (coupledOf RP E ctx C d)) H k
  obtain ⟨r1,r2,r3,_,_⟩ := coupled_reads_le RP E ctx C {d with oracle := H}
  rw [coupledOf_oracle] at r1 r2 r3
  obtain ⟨b1,b2,b3⟩ := hb H
  dsimp only at r1 r2 r3
  unfold ownReads at hr
  simp only [run_map toIn E.verify (verifyI D) hver, seg_map] at hr
  dsimp only [dsep] at hr
  exact le_trans hm (by omega)

set_option pp.maxSteps 20 in
#check @coupled_cost
#print axioms coupled_cost
set_option pp.maxSteps 20 in
#check @ksbridge_level
#print axioms ksbridge_level
set_option pp.maxSteps 20 in
#check @hK_level
#print axioms hK_level
set_option pp.maxSteps 20 in
#check @mapped_reads_of_budget
#print axioms mapped_reads_of_budget
end AspisRR.BlitzBoundary
end
