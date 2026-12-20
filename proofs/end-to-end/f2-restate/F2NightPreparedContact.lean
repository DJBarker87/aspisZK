import F2NightPreparedScan
import F2NightFullNumeratorContact

/-! Charge both prepared passes at the original first-contact journal prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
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
open AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedPrepared materializedFieldEncoder materializedFullNumerator

def preparedContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) × Nat × (Nat × Nat) :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => (.ret [], (0, 0), 0, 0, 0)
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let out := materializedPrepared charge sym toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub
      (out.tree.map (fun result => match result with
        | some w => [(RP.base.publicationStatement pub, w)]
        | none => []), (out.distancePreparation, out.supportPreparation), out.setup,
        out.distanceSymbols, out.supportSymbols)
    | _ => (.ret [], (0, 0), 0, 0, 0)

theorem preparedContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := preparedContact V RP toIn D interp hok coins charge sym z
    out.1 = (fullNumeratorContact V RP toIn D interp hok coins charge z).1 ∧
      out.2.1.1 ≤ 3248 * charge.fullCap ∧ out.2.1.2 ≤ 313712 * (29 * charge.fullCap) ∧
      out.2.2.1 ≤ charge.setupCap ∧
      (out.1, out.2.2.2) = fieldContact V RP toIn D interp hok coins sym z := by
  unfold preparedContact fullNumeratorContact fieldContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    let tbl := cTbl z.1.journal (pos + 1)
    obtain ⟨ht, hd, hs, hb, he⟩ := materializedPrepared_spec charge sym toIn D interp hok coins tbl pub
    have hr := (materializedFullNumerator_spec charge toIn D interp hok coins tbl pub).1
    let render := fun tree : CheckedTree => tree.map (fun result => match result with
      | some w => [(RP.base.publicationStatement pub, w)]
      | none => [])
    exact ⟨congrArg render (ht.trans hr.symm), hd, hs, hb,
      congrArg (fun out : SupportScan => (render out.1, out.2)) he⟩

attribute [local irreducible] preparedContact fullNumeratorContact fieldContact

theorem preparedContact_bounds (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := preparedContact V RP toIn D interp hok coins charge sym z
    out.2.1.1 + out.2.1.2 + out.2.2.1 ≤ 9100896 * charge.fullCap + charge.setupCap ∧
      out.2.2.2.1 + out.2.2.2.2 ≤ 9542981124096 * sym.cap := by
  obtain ⟨_, hd, hs, hb, he⟩ := preparedContact_spec V RP toIn D interp hok coins charge sym z
  have hn := Nat.add_le_add hd hs
  rw [← Nat.mul_assoc, ← Nat.add_mul] at hn
  have n : 3248 + 313712 * 29 = 9100896 := by norm_num
  rw [n] at hn
  refine ⟨Nat.add_le_add hn hb, ?_⟩
  have hc := fieldContact_total V RP toIn D interp hok coins sym z
  exact (congrArg (fun pair : Nat × Nat => pair.1 + pair.2) (congrArg Prod.snd he)).le.trans hc

theorem preparedContact_queries (charge : BasisCharge) (sym : EncoderCharge) (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (preparedContact V RP toIn D interp hok coins charge sym z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 := by
  rw [(preparedContact_spec V RP toIn D interp hok coins charge sym z).1]
  exact fullNumeratorContact_queries V RP toIn D interp hok coins charge F z

theorem preparedContact_perm_le (charge : BasisCharge) (sym : EncoderCharge) (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (qs F (preparedContact V RP toIn D interp hok coins charge sym z).1).length ≤ 8000 := by
  rw [preparedContact_queries]
  exact materializedPhase_perm_le V RP toIn D interp hok coins F z

theorem preparedCampaign_observation (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (preparedContact V RP toIn D interp hok coins charge sym z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [(preparedContact_spec V RP toIn D interp hok coins charge sym _).1]
  exact fullNumeratorCampaign_observation V RP toIn D interp hok coins charge E ctx x0 O v p

def preparedCampaign (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact (List (Public × Wspend) × List Public) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    (preparedContact V RP toIn D interp hok coins charge sym z).1.map fun cs => (cs, z.2)

theorem preparedCampaign_queries (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    let campaign := campaignPhase RP E ctx x0 O v p
    qs F (preparedCampaign V RP toIn D interp hok coins charge sym E ctx x0 O v p) =
      qs F campaign ++ qs F (materializedPhase V RP toIn D interp hok coins (run F campaign)).1 := by
  rw [preparedCampaign, qs_bind, qs_map, preparedContact_queries]

theorem preparedCampaign_perm_le (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)
    (qa : Nat) (ha : AspisE2E.F2Count.Within p qa) :
    (qs F (preparedCampaign V RP toIn D interp hok coins charge sym E ctx x0 O v p)).length ≤
      2 * qa + 8000 := by
  rw [preparedCampaign_queries, List.length_append]
  exact Nat.add_le_add (campaignPhase_count_le RP E ctx x0 O F v p qa ha)
    (materializedPhase_perm_le V RP toIn D interp hok coins F _)

theorem preparedCampaign_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    run R0P.poseidonPermutation (preparedCampaign V RP toIn D interp hok coins charge sym E ctx x0 O v p) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  rw [preparedCampaign, F2WitnessIdeal.run_bind, run_map]
  exact preparedCampaign_observation V RP toIn D interp hok coins charge sym E ctx x0 O v p

#print axioms preparedContact_spec
#print axioms preparedContact_bounds
#print axioms preparedContact_queries
#print axioms preparedContact_perm_le
#print axioms preparedCampaign_observation
#print axioms preparedCampaign_queries
#print axioms preparedCampaign_perm_le
#print axioms preparedCampaign_run

end AspisE2E.F2Night
