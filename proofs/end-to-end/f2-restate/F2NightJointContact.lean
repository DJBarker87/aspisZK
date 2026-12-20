import F2NightJointScan
import F2NightMaterializedContact

/-! Charge the joint merge only at the witness game's selected publication
and its original prefix of public-oracle answers. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Journal)
open AspisE2E.F2CountExt AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1.SpendRelation (Wspend)
open AspisWideTower CompPoly CompPoly.GuruswamiSudan

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)

attribute [local irreducible] materializedJoint extFastQ

def jointContact
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (fun t pub =>
    let out := materializedJoint toIn D interp hok coins t pub
    (out.1, out.2.1.2, out.2.2)) (entries z.1.journal) (cTbl z.1.journal)

theorem jointContact_tree
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (jointContact V RP toIn D interp hok coins z).1 =
      (materializedPhase V RP toIn D interp hok coins z).1 := by
  have h : (fun t pub => (materializedJoint toIn D interp hok coins t pub).1) =
      extFastQ toIn D interp hok coins := by
    funext t pub
    exact materializedJoint_tree toIn D interp hok coins t pub
  exact ((countedContact_tree RP.base V _ _ _).trans
    (congrArg (fun ext => scanPhase RP V ext z) h)).trans
    (materializedPhase_tree V RP toIn D interp hok coins z).symm

theorem jointContact_work
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (jointContact V RP toIn D interp hok coins z).2.2 ≤ 313712 := by
  unfold jointContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact Nat.zero_le _
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    exact materializedJoint_work toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub

theorem jointContact_queries
    (F : (Fin 16 → M31Exact) → Fin 16 → M31Exact)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (jointContact V RP toIn D interp hok coins z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 :=
  congrArg (qs F) (jointContact_tree V RP toIn D interp hok coins z)

#print axioms jointContact_tree
#print axioms jointContact_work
#print axioms jointContact_queries

end AspisE2E.F2Night
