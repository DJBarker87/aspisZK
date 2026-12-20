import F2NightNumeratorSupport
import F2NightSupportContact

/-! Charge the two numerator basis folds at the exact first-contact prefix. -/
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
open AspisRRFastDec AspisWide.NaturalBasisComputable

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords
  materializeRootBank materializeCloseBank numeratorCloseBank closeLane numeratorJoint
  meterJoint countJoint

def checkedNumerator (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) : SupportScan :=
  match parsed with
  | none => (.ret none, 0, 0)
  | some decoded =>
    match bank () with
    | none => (.ret none, 0, 0)
    | some roots =>
      let table := initialBasisTable
      let lanes := numeratorCloseBank table charge W roots
      let joint := numeratorJoint table charge W (fun lane => (closeLane lanes.1 lane).1)
      (listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows), lanes.2, joint.2)

private theorem checkedNumerator_spec (charge : BasisCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Unit → Option RootBank) :
    let a := checkedNumerator charge parsed W bank
    let b := checkedJoint parsed W (fun _ => (bank ()).map (materializeCloseBank W))
    a.1 = b.1 ∧
      a.2.1 ≤ (closeBankTotals ((bank ()).map (materializeCloseBank W))).1 * charge.cap ∧
      a.2.2 ≤ b.2.2 * (29 * charge.cap) := by
  cases parsed with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedNumerator, checkedJoint, h, Option.map_none,
        closeBankTotals, Nat.zero_mul, Nat.le_refl, and_self]
    | some roots =>
      simp only [checkedNumerator, checkedJoint, h, Option.map_some, numeratorCloseBank_result]
      rw [numeratorJoint_result, meterJoint_result]
      exact ⟨rfl, numeratorCloseBank_le charge W roots, numeratorJoint_le charge W _⟩

def materializedNumerator {Publication : Type} (charge : BasisCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State))
    (pub : Publication) : SupportScan :=
  let W := recoveredWords toIn D t pub
  checkedNumerator charge (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)

theorem materializedNumerator_spec {Publication : Type} (charge : BasisCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State))
    (pub : Publication) :
    let out := materializedNumerator charge toIn D interp hok coins t pub
    out.1 = (materializedJoint toIn D interp hok coins t pub).1 ∧
      out.2.1 ≤ 3248 * charge.cap ∧ out.2.2 ≤ 313712 * (29 * charge.cap) := by
  let W := recoveredWords toIn D t pub
  obtain ⟨ht, hd, hs⟩ := checkedNumerator_spec charge
    (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)
  exact ⟨ht, hd.trans (Nat.mul_le_mul_right _ (materialized_close_work interp hok W coins).1),
    hs.trans (Nat.mul_le_mul_right _ (materializedJoint_work toIn D interp hok coins t pub))⟩

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedNumerator materializedJoint

def numeratorContact (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (materializedNumerator charge toIn D interp hok coins)
    (entries z.1.journal) (cTbl z.1.journal)

theorem numeratorContact_prefix (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (numeratorContact V RP toIn D interp hok coins charge z).2 =
      match firstContactPos RP.base V (entries z.1.journal) with
      | none => (0, 0)
      | some pos =>
        match (entries z.1.journal)[pos]? with
        | some (.event (.submitted _ pub true)) =>
          (materializedNumerator charge toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub).2
        | _ => (0, 0) := by
  unfold numeratorContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]

theorem numeratorContact_total (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let w := (numeratorContact V RP toIn D interp hok coins charge z).2
    w.1 + w.2 ≤ 9100896 * charge.cap := by
  rw [numeratorContact_prefix]
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact Nat.zero_le _
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    obtain ⟨_, hd, hs⟩ := materializedNumerator_spec charge toIn D interp hok coins
      (cTbl z.1.journal (pos + 1)) pub
    exact (Nat.add_le_add hd hs).trans_eq (by rw [← Nat.mul_assoc, ← Nat.add_mul])

theorem numeratorContact_tree (charge : BasisCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (numeratorContact V RP toIn D interp hok coins charge z).1 =
      (supportContact V RP toIn D interp hok coins z).1 := by
  rw [supportContact_tree, ← jointContact_tree]
  unfold numeratorContact jointContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx, (materializedNumerator_spec charge toIn D interp hok coins
      (cTbl z.1.journal (pos + 1)) pub).1]

theorem numeratorContact_queries (charge : BasisCharge) (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (numeratorContact V RP toIn D interp hok coins charge z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 := by
  rw [numeratorContact_tree]
  exact supportContact_queries V RP toIn D interp hok coins F z

theorem numeratorCampaign_observation (charge : BasisCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (numeratorContact V RP toIn D interp hok coins charge z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [numeratorContact_tree]
  exact supportCampaign_observation V RP toIn D interp hok coins E ctx x0 O v p

#print axioms materializedNumerator_spec
#print axioms numeratorContact_prefix
#print axioms numeratorContact_total
#print axioms numeratorContact_tree
#print axioms numeratorContact_queries
#print axioms numeratorCampaign_observation

end AspisE2E.F2Night
