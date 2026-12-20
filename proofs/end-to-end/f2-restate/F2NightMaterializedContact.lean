import F2NightMaterializedScan
import F2NightWitness

/-! Carry the decoder-work count through the witness game's first-contact
selection and its original public-oracle table prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1.SpendRelation (Wspend)
open AspisWideTower CompPoly CompPoly.GuruswamiSudan

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (P : Provider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

def countedContact
    (ext : List (Bytes × State) → Publication → CheckedTree × (Nat × Nat))
    (L : List (Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  match firstContactPos P V L with
  | none => (.ret [], 0, 0)
  | some pos =>
    match L[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let out := ext (tbl (pos + 1)) pub
      (out.1.map (fun result =>
        match result with
        | some w => [(P.publicationStatement pub, w)]
        | none => []), out.2)
    | _ => (.ret [], 0, 0)

theorem countedContact_tree
    (ext : List (Bytes × State) → Publication → CheckedTree × (Nat × Nat))
    (L : List (Entry Public Request Publication Bytes State Ctx))
    (tbl : Nat → List (Bytes × State)) :
    (countedContact P V ext L tbl).1 = permScan P V (fun t pub => (ext t pub).1) L tbl := by
  unfold countedContact permScan
  cases h : firstContactPos P V L with
  | none => rfl
  | some pos =>
    obtain ⟨_, _, _, hx, _⟩ := firstContactPos_spec P V L pos h
    simp only [hx]
    congr 1
    funext result
    cases result <;> rfl

variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)

def materializedPhase
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (materializedExt toIn D interp hok coins)
    (entries z.1.journal) (cTbl z.1.journal)

attribute [local irreducible] materializedExt extFastQ

theorem materializedPhase_tree
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (materializedPhase V RP toIn D interp hok coins z).1 =
      scanPhase RP V (extFastQ toIn D interp hok coins) z := by
  have h : (fun t pub => (materializedExt toIn D interp hok coins t pub).1) =
      extFastQ toIn D interp hok coins := by
    funext t pub
    exact materializedExt_tree toIn D interp hok coins t pub
  exact (countedContact_tree RP.base V _ _ _).trans
    (congrArg (fun ext => scanPhase RP V ext z) h)

theorem materializedPhase_work
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let cost := (materializedPhase V RP toIn D interp hok coins z).2
    cost.1 ≤ 29 * 112 ∧ cost.2 ≤ 29 * (112 * 1048576) := by
  unfold materializedPhase countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    exact materializedExt_work toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub

/-- Ordered width-16 queries at any answering function and any campaign journal. -/
theorem materializedPhase_queries
    (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (materializedPhase V RP toIn D interp hok coins z).1 =
      qs F (scanPhase RP V (extFastQ toIn D interp hok coins) z) :=
  congrArg (qs F) (materializedPhase_tree V RP toIn D interp hok coins z)

theorem materializedPhase_perm_le
    (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (qs F (materializedPhase V RP toIn D interp hok coins z).1).length ≤ 8000 := by
  rw [materializedPhase_queries]
  exact permScan_count_le RP.base V F _ _ _ 8000 (qs_extFast_le_8000 F toIn D interp hok coins)

theorem materializedCampaign_observation
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (materializedPhase V RP toIn D interp hok coins z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [materializedPhase_tree]
  have h := witnessPerm_run RP E V ctx x0 O R0P.poseidonPermutation v p
    (extFastQ toIn D interp hok coins)
  have he : (fun t pub => run R0P.poseidonPermutation (extFastQ toIn D interp hok coins t pub)) =
      AspisRRFastDec.extFast toIn D interp hok coins := by
    funext t pub
    exact run_extFast toIn D interp hok coins t pub
  simpa only [witnessPerm, F2WitnessIdeal.run_bind, run_map, inducedKDF_real, he] using h

#print axioms countedContact_tree
#print axioms materializedPhase_tree
#print axioms materializedPhase_work
#print axioms materializedPhase_queries
#print axioms materializedPhase_perm_le
#print axioms materializedCampaign_observation

end AspisE2E.F2Night
