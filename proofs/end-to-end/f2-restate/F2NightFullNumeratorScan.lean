import F2NightFullNumeratorPasses
import F2NightBasisContact

/-! Materialize the full numerator arithmetic at the reached scan. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1
open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal
open AspisRR.RealStatement AspisWX
open AspisWide.InitialForwardEncoderBaseV9

attribute [local irreducible] initialBasisTable buildInitialBasis initialLiftTables
  fullNumeratorBuilder fullNumeratorBank fullNumeratorJoint materializeCloseBank closeLane
  materializeRootBank recoveredWords SemanticPublicWire.parsePublic

def BasisCharge.setupCap : BasisCharge → Nat
  | .products => 268045328 + 525312
  | .additions => 268179480 + 527360

def BasisCharge.pick (charge : BasisCharge) (cost : Nat × Nat) : Nat :=
  match charge with
  | .products => cost.1
  | .additions => cost.2

private theorem addSetup_le {basis minus plus b l : Nat}
    (hb : basis ≤ b) (hl : minus + plus ≤ l) :
    basis + minus + plus ≤ b + l :=
  (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add hb hl)

private theorem pickSetup_le (charge : BasisCharge) (basis minus plus : Nat × Nat)
    (hb : basis.1 ≤ 268045328 ∧ basis.2 ≤ 268179480)
    (hl : minus.1 + plus.1 ≤ 525312 ∧ minus.2 + plus.2 ≤ 527360) :
    charge.pick basis + charge.pick minus + charge.pick plus ≤ charge.setupCap := by
  cases charge
  · exact addSetup_le hb.1 hl.1
  · exact addSetup_le hb.2 hl.2

private def fullNumeratorFromRoots (build : NumeratorBuilder) (decoded : R0P.Public M31Exact)
    (W : Fin 29 → InitialWord WideExact) (roots : RootBank) : SupportScan :=
  let lanes := fullNumeratorBank build W roots
  let joint := fullNumeratorJoint build W (fun lane => (closeLane lanes.1 lane).1)
  (listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows), lanes.2, joint.2)

private theorem fullNumeratorFromRoots_spec (build : NumeratorBuilder) (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (decoded : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) (roots : RootBank) :
    let lanes := materializeCloseBank W roots
    let reference := checkedJoint (some decoded) W (fun _ => some lanes)
    let out := fullNumeratorFromRoots build decoded W roots
    out.1 = reference.1 ∧
      out.2.1 ≤ (closeBankTotals (some lanes)).1 * cap ∧
      out.2.2 ≤ reference.2.2 * (29 * cap) := by
  obtain ⟨hd, hdc⟩ := fullNumeratorBank_spec build cap hv hc W roots
  obtain ⟨hs, hsc⟩ := fullNumeratorJoint_spec build cap hv hc W
    (fun lane => (closeLane (materializeCloseBank W roots) lane).1)
  simp only [fullNumeratorFromRoots, checkedJoint, hd, hs, meterJoint_result]
  exact ⟨True.intro, hdc, hsc⟩

attribute [local irreducible] fullNumeratorFromRoots sharedFullNumerator

private def checkedNumeratorWith (prepare : Unit → NumeratorBuilder × Nat)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Unit → Option RootBank) : SupportScan × Nat :=
  match parsed with
  | none => ((.ret none, 0, 0), 0)
  | some decoded =>
    match bank () with
    | none => ((.ret none, 0, 0), 0)
    | some roots =>
      let tables := prepare ()
      (fullNumeratorFromRoots tables.1 decoded W roots, tables.2)

private theorem checkedNumeratorWith_spec (prepare : Unit → NumeratorBuilder × Nat)
    (cap setupCap : Nat)
    (hv : ∀ m, ((prepare ()).1 m).1 = encodeInitialC m)
    (hc : ∀ m, ((prepare ()).1 m).2 ≤ cap) (hb : (prepare ()).2 ≤ setupCap)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Unit → Option RootBank) :
    let out := checkedNumeratorWith prepare parsed W bank
    let reference := checkedJoint parsed W (fun _ => (bank ()).map (materializeCloseBank W))
    out.1.1 = reference.1 ∧
      out.1.2.1 ≤ (closeBankTotals ((bank ()).map (materializeCloseBank W))).1 * cap ∧
      out.1.2.2 ≤ reference.2.2 * (29 * cap) ∧ out.2 ≤ setupCap := by
  cases parsed with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedNumeratorWith, checkedJoint, h, Option.map_none,
        closeBankTotals, Nat.zero_mul, Nat.le_refl, true_and, Nat.zero_le]
    | some roots =>
      obtain ⟨ht, hd, hs⟩ := fullNumeratorFromRoots_spec (prepare ()).1 cap hv hc decoded W roots
      simp only [checkedNumeratorWith, h, Option.map_some]
      exact ⟨ht, hd, hs, hb⟩

private def prepareFullNumerator (charge : BasisCharge) (_ : Unit) : NumeratorBuilder × Nat :=
  let basis := buildInitialBasis ()
  let lifts := initialLiftTables WideExact
  (fullNumeratorBuilder basis.1 lifts.1.1 lifts.2.1 charge,
    charge.pick basis.2 + charge.pick lifts.1.2 + charge.pick lifts.2.2)

private theorem prepareFullNumerator_value (charge : BasisCharge) :
    (prepareFullNumerator charge ()).1 = sharedFullNumerator charge := by
  simp only [prepareFullNumerator, buildInitialBasis_value]
  unfold sharedFullNumerator
  rfl

private theorem prepareFullNumerator_cost (charge : BasisCharge) :
    (prepareFullNumerator charge ()).2 ≤ charge.setupCap := by
  let lifts := initialLiftTables WideExact
  exact pickSetup_le charge (buildInitialBasis ()).2 lifts.1.2 lifts.2.2 buildInitialBasis_counts
    (initialLiftTables_counts (K := WideExact))

attribute [local irreducible] prepareFullNumerator checkedNumeratorWith

/-- Both passes share the basis and lift tables. Setup is reached only after
the parse and root bank succeed. The two pass charges are kept separately. -/
def checkedFullNumerator (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) : SupportScan × Nat :=
  checkedNumeratorWith (prepareFullNumerator charge) parsed W bank

theorem checkedFullNumerator_spec (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    let out := checkedFullNumerator charge parsed W bank
    let reference := checkedJoint parsed W (fun _ => (bank ()).map (materializeCloseBank W))
    out.1.1 = reference.1 ∧
      out.1.2.1 ≤ (closeBankTotals ((bank ()).map (materializeCloseBank W))).1 * charge.fullCap ∧
      out.1.2.2 ≤ reference.2.2 * (29 * charge.fullCap) ∧ out.2 ≤ charge.setupCap :=
  checkedNumeratorWith_spec (prepareFullNumerator charge) charge.fullCap charge.setupCap
    (fun m => by
      rw [prepareFullNumerator_value]
      exact (sharedFullNumerator_spec charge m).1)
    (fun m => by
      rw [prepareFullNumerator_value]
      exact (sharedFullNumerator_spec charge m).2)
    (prepareFullNumerator_cost charge) parsed W bank

def materializedFullNumerator {Publication : Type} (charge : BasisCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    SupportScan × Nat :=
  let W := recoveredWords toIn D t pub
  checkedFullNumerator charge (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    W (fun _ => materializeRootBank interp hok W coins)

theorem materializedFullNumerator_spec {Publication : Type} (charge : BasisCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    let out := materializedFullNumerator charge toIn D interp hok coins t pub
    out.1.1 = (materializedJoint toIn D interp hok coins t pub).1 ∧
      out.1.2.1 ≤ 3248 * charge.fullCap ∧ out.1.2.2 ≤ 313712 * (29 * charge.fullCap) ∧
      out.2 ≤ charge.setupCap := by
  let W := recoveredWords toIn D t pub
  obtain ⟨ht, hd, hs, hb⟩ := checkedFullNumerator_spec charge
    (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)
  exact ⟨ht, hd.trans (Nat.mul_le_mul_right _ (materialized_close_work interp hok W coins).1),
    hs.trans (Nat.mul_le_mul_right _ (materializedJoint_work toIn D interp hok coins t pub)), hb⟩

#print axioms checkedFullNumerator_spec
#print axioms materializedFullNumerator_spec

end AspisE2E.F2Night
