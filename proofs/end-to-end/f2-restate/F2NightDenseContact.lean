import F2NightDensePrepared
import F2NightPreparedContact

/-! Carry the concrete interpolation meter through the original
first-contact selector and the exact campaign query tree. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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
open AspisR1.GSConcreteInterpolation (initial)
open AspisRRFastDec

abbrev PreparedContactResult (Public : Type) :=
  PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) × Nat × (Nat × Nat)

structure DenseContactResult (Public : Type) where
  result : PreparedContactResult Public
  interpolation : InterpolationWork
  rootRequests : Nat

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)

def denseContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    DenseContactResult Public :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => ⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
      let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
      let measured := densePreparedAt charge sym parsed W coins
      let out := measured.1
      ⟨(out.tree.map (fun w => match w with
        | some w => [(RP.base.publicationStatement pub, w)]
        | none => []), (out.distancePreparation, out.supportPreparation), out.setup,
        out.distanceSymbols, out.supportSymbols), measured.2.1, measured.2.2⟩
    | _ => ⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩

attribute [local irreducible] densePreparedAt checkedPrepared concreteMeteredBank
  recoveredWords SemanticPublicWire.parsePublic

theorem denseContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := denseContact V RP toIn D coins charge sym z
    out.result = preparedContact V RP toIn D initial denseInitial_interpOK coins charge sym z ∧
      out.rootRequests ≤ 29 * (1025 * 112) := by
  unfold denseContact preparedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    let tbl := cTbl z.1.journal (pos + 1)
    let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
    let W := recoveredWords toIn D tbl pub
    have hc := densePreparedAt_value charge sym parsed W coins
    have hr := densePreparedAt_cursor charge sym parsed W coins
    let render (out : PreparedScan) : PreparedContactResult Public :=
      (out.tree.map (fun w => match w with
        | some w => [(RP.base.publicationStatement pub, w)]
        | none => []), (out.distancePreparation, out.supportPreparation), out.setup,
        out.distanceSymbols, out.supportSymbols)
    unfold materializedPrepared
    exact ⟨congrArg render hc, hr⟩

attribute [local irreducible] denseContact preparedContact

theorem denseContact_bounds (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := denseContact V RP toIn D coins charge sym z
    out.rootRequests ≤ 29 * (1025 * 112) ∧
      out.result.2.1.1 + out.result.2.1.2 + out.result.2.2.1 ≤ 9100896 * charge.fullCap + charge.setupCap ∧
      out.result.2.2.2.1 + out.result.2.2.2.2 ≤ 9542981124096 * sym.cap := by
  obtain ⟨he, hr⟩ := denseContact_spec V RP toIn D coins charge sym z
  exact ⟨hr, by
    rw [he]
    exact preparedContact_bounds V RP toIn D initial denseInitial_interpOK coins charge sym z⟩

def denseCampaign (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact (List (Public × Wspend) × List Public) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    (denseContact V RP toIn D coins charge sym z).result.1.map fun cs => (cs, z.2)

theorem denseCampaign_tree (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    denseCampaign V RP toIn D coins charge sym E ctx x0 O v p =
      preparedCampaign V RP toIn D initial denseInitial_interpOK coins charge sym E ctx x0 O v p := by
  unfold denseCampaign preparedCampaign
  congr 1
  funext z
  rw [(denseContact_spec V RP toIn D coins charge sym z).1]

theorem denseCampaign_ordered (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    let campaign := campaignPhase RP E ctx x0 O v p
    qs F (denseCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F campaign ++
        qs F (materializedPhase V RP toIn D initial denseInitial_interpOK coins (run F campaign)).1 := by
  rw [denseCampaign_tree]
  exact preparedCampaign_queries V RP toIn D initial denseInitial_interpOK coins charge sym E ctx x0 O v p F

theorem denseCampaign_perm_le (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)
    (qa : Nat) (ha : AspisE2E.F2Count.Within p qa) :
    (qs F (denseCampaign V RP toIn D coins charge sym E ctx x0 O v p)).length ≤ 2 * qa + 8000 := by
  rw [denseCampaign_tree]
  exact preparedCampaign_perm_le V RP toIn D initial denseInitial_interpOK coins charge sym
    E ctx x0 O v p F qa ha

theorem denseCampaign_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    run R0P.poseidonPermutation (denseCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (extFast toIn D initial denseInitial_interpOK coins) v) := by
  rw [denseCampaign_tree]
  exact preparedCampaign_run V RP toIn D initial denseInitial_interpOK coins charge sym E ctx x0 O v p

/-- Return the meters from the same contact evaluation as the observation. -/
def denseCampaignWithWork (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact ((List (Public × Wspend) × List Public) ×
      InterpolationWork × Nat × (Nat × Nat) × Nat × (Nat × Nat)) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let measured := denseContact V RP toIn D coins charge sym z
    measured.result.1.map fun cs => ((cs, z.2), measured.interpolation, measured.rootRequests,
      measured.result.2.1, measured.result.2.2.1, measured.result.2.2.2)

theorem denseCampaignWithWork_queries (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    qs F (denseCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (denseCampaign V RP toIn D coins charge sym E ctx x0 O v p) := by
  rw [denseCampaignWithWork, denseCampaign, qs_bind, qs_bind, qs_map, qs_map]

theorem denseCampaignWithWork_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    let z := run F (campaignPhase RP E ctx x0 O v p)
    let measured := denseContact V RP toIn D coins charge sym z
    run F (denseCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      ((run F measured.result.1, z.2), measured.interpolation, measured.rootRequests,
        measured.result.2.1, measured.result.2.2.1, measured.result.2.2.2) := by
  rw [denseCampaignWithWork, F2WitnessIdeal.run_bind, run_map]

#print axioms denseContact_spec
#print axioms denseContact_bounds
#print axioms denseCampaign_tree
#print axioms denseCampaign_ordered
#print axioms denseCampaign_perm_le
#print axioms denseCampaign_run
#print axioms denseCampaignWithWork_queries
#print axioms denseCampaignWithWork_run

end AspisE2E.F2Night
