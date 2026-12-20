import F2NightFullNumeratorScan
import F2NightEncoderDistanceContact

/-! Charge the complete prepared numerator at the actual journal prefix. -/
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

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedFullNumerator materializedJoint

/-- The three charges are for distance numerators, support numerators, and
shared table construction. Branches without a contact have zero charge. -/
def fullNumeratorContact (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) × Nat :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => (.ret [], (0, 0), 0)
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let out := materializedFullNumerator charge toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub
      (out.1.1.map (fun result => match result with
          | some w => [(RP.base.publicationStatement pub, w)]
          | none => []), out.1.2, out.2)
    | _ => (.ret [], (0, 0), 0)

theorem fullNumeratorContact_prefix (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (fullNumeratorContact V RP toIn D interp hok coins charge z).2 =
      match firstContactPos RP.base V (entries z.1.journal) with
      | none => ((0, 0), 0)
      | some pos =>
        match (entries z.1.journal)[pos]? with
        | some (.event (.submitted _ pub true)) =>
          let out := materializedFullNumerator charge toIn D interp hok coins
            (cTbl z.1.journal (pos + 1)) pub
          (out.1.2, out.2)
        | _ => ((0, 0), 0) := by
  unfold fullNumeratorContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, _, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]

theorem fullNumeratorContact_cost (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let w := (fullNumeratorContact V RP toIn D interp hok coins charge z).2
    w.1.1 + w.1.2 + w.2 ≤ 9100896 * charge.fullCap + charge.setupCap := by
  rw [fullNumeratorContact_prefix]
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact Nat.zero_le _
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    obtain ⟨_, hd, hs, hb⟩ := materializedFullNumerator_spec charge toIn D interp hok coins
      (cTbl z.1.journal (pos + 1)) pub
    have hp := Nat.add_le_add hd hs
    rw [← Nat.mul_assoc, ← Nat.add_mul] at hp
    have hrequests : 3248 + 313712 * 29 = 9100896 := by norm_num
    rw [hrequests] at hp
    exact Nat.add_le_add hp hb

theorem fullNumeratorContact_numeric
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let p := (fullNumeratorContact V RP toIn D interp hok coins .products z).2
    let a := (fullNumeratorContact V RP toIn D interp hok coins .additions z).2
    p.1.1 + p.1.2 + p.2 ≤ 2457350543838416 ∧ a.1.1 + a.1.2 + a.2 ≤ 2464526418452696 := by
  have hp := fullNumeratorContact_cost V RP toIn D interp hok coins .products z
  have ha := fullNumeratorContact_cost V RP toIn D interp hok coins .additions z
  have hpCap : 9100896 * BasisCharge.products.fullCap + BasisCharge.products.setupCap =
      2457350543838416 := by norm_num [BasisCharge.fullCap, BasisCharge.setupCap]
  have haCap : 9100896 * BasisCharge.additions.fullCap + BasisCharge.additions.setupCap =
      2464526418452696 := by norm_num [BasisCharge.fullCap, BasisCharge.setupCap]
  rw [hpCap] at hp
  rw [haCap] at ha
  exact ⟨hp, ha⟩

theorem fullNumeratorContact_tree (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (fullNumeratorContact V RP toIn D interp hok coins charge z).1 =
      (encoderDistanceContact V RP toIn D interp hok coins z).1 := by
  rw [congrArg Prod.fst (encoderDistanceContact_result V RP toIn D interp hok coins z),
    encoderContact_tree, ← jointContact_tree]
  unfold fullNumeratorContact jointContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx, (materializedFullNumerator_spec charge toIn D interp hok coins
      (cTbl z.1.journal (pos + 1)) pub).1]
    rfl

theorem fullNumeratorContact_queries (charge : BasisCharge) (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (fullNumeratorContact V RP toIn D interp hok coins charge z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 := by
  rw [fullNumeratorContact_tree]
  exact encoderDistanceContact_queries V RP toIn D interp hok coins F z

theorem fullNumeratorCampaign_observation (charge : BasisCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (fullNumeratorContact V RP toIn D interp hok coins charge z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [fullNumeratorContact_tree]
  exact encoderDistanceCampaign_observation V RP toIn D interp hok coins E ctx x0 O v p

#print axioms fullNumeratorContact_prefix
#print axioms fullNumeratorContact_cost
#print axioms fullNumeratorContact_numeric
#print axioms fullNumeratorContact_tree
#print axioms fullNumeratorContact_queries
#print axioms fullNumeratorCampaign_observation

end AspisE2E.F2Night
