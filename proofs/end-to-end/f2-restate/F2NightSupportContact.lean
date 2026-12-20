import F2NightSupportMerge
import F2NightJointContact

/-! Evaluate the support-metered merge at the original first contact. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Journal forget)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisR1.SpendRelation
open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec

abbrev SupportScan := CheckedTree × (Nat × Nat)

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords
  materializeRootBank materializeCloseBank closeLane countJoint meterJoint

def checkedSupport (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) : SupportScan :=
  match parsed with
  | none => (.ret none, 0, 0)
  | some decoded =>
    match bank () with
    | none => (.ret none, 0, 0)
    | some lanes =>
      let joint := meterJoint W (fun lane => (closeLane lanes lane).1)
      (listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows),
        (closeBankTotals (some lanes)).2, joint.2)

private theorem checkedSupport_tree (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) :
    (checkedSupport parsed W bank).1 = (checkedJoint parsed W bank).1 := by
  cases parsed with
  | none => rfl
  | some decoded =>
    cases h : bank () <;> simp only [checkedSupport, checkedJoint, h, meterJoint_result]

private theorem checkedSupport_work (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) :
    (checkedSupport parsed W bank).2.2 ≤
      (checkedJoint parsed W bank).2.2 * (1048576 * 29) := by
  cases parsed with
  | none => exact Nat.zero_le _
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedSupport, checkedJoint, h, Nat.zero_mul, Nat.le_refl]
    | some lanes =>
      simp only [checkedSupport, checkedJoint, h]
      exact meterJoint_work W _

def materializedSupport {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State))
    (pub : Publication) : SupportScan :=
  let W := recoveredWords toIn D t pub
  checkedSupport (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => (materializeRootBank interp hok W coins).map (materializeCloseBank W))

theorem materializedSupport_tree {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedSupport toIn D interp hok coins t pub).1 = extFastQ toIn D interp hok coins t pub :=
  (checkedSupport_tree _ _ _).trans (materializedJoint_tree toIn D interp hok coins t pub)

theorem materializedSupport_work {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedSupport toIn D interp hok coins t pub).2.2 ≤ 9539575349248 :=
  (checkedSupport_work _ _ _).trans
    (Nat.mul_le_mul_right (1048576 * 29) (materializedJoint_work toIn D interp hok coins t pub))

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedSupport extFastQ

def supportContact
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (materializedSupport toIn D interp hok coins)
    (entries z.1.journal) (cTbl z.1.journal)

theorem supportContact_tree
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (supportContact V RP toIn D interp hok coins z).1 =
      (materializedPhase V RP toIn D interp hok coins z).1 := by
  have h : (fun t pub => (materializedSupport toIn D interp hok coins t pub).1) =
      extFastQ toIn D interp hok coins := by
    funext t pub
    exact materializedSupport_tree toIn D interp hok coins t pub
  exact ((countedContact_tree RP.base V _ _ _).trans
    (congrArg (fun ext => scanPhase RP V ext z) h)).trans
    (materializedPhase_tree V RP toIn D interp hok coins z).symm

theorem supportContact_work
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (supportContact V RP toIn D interp hok coins z).2.2 ≤ 9539575349248 := by
  unfold supportContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact Nat.zero_le _
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    exact materializedSupport_work toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub

theorem supportContact_queries
    (F : (Fin 16 → M31Exact) → Fin 16 → M31Exact)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (supportContact V RP toIn D interp hok coins z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 :=
  congrArg (qs F) (supportContact_tree V RP toIn D interp hok coins z)

theorem supportContact_perm_le
    (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (qs F (supportContact V RP toIn D interp hok coins z).1).length ≤ 8000 := by
  rw [supportContact_queries]
  exact materializedPhase_perm_le V RP toIn D interp hok coins F z

theorem supportCampaign_observation
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (supportContact V RP toIn D interp hok coins z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [supportContact_tree]
  exact materializedCampaign_observation V RP toIn D interp hok coins E ctx x0 O v p

#print axioms materializedSupport_tree
#print axioms materializedSupport_work
#print axioms supportContact_tree
#print axioms supportContact_work
#print axioms supportContact_queries
#print axioms supportContact_perm_le
#print axioms supportCampaign_observation

end AspisE2E.F2Night
