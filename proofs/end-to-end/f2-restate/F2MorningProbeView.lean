import F2CountWitness
import F2MorningWalletMarginal
import MultiRpl
import AspisRRTableEnv

/-! Identify exactly which components of the draw the explicit
first-contact replay consumes. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealComposition AspisRR.RealStatement AspisRR.RealAssemble
open AspisE2E.F2Count

section Generic
variable {Secrets Public Witness Request Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Pub Q A Ctx Seed)

theorem compileJ_view_congr (v w : WView Q A Seed) (x0 : Public)
    (hO : v.oracle = w.oracle)
    (hSim : ∀ i c r x ss,
      simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
        simPhaseCall RP i c r x ss (w.simSamplerCoins i) (w.simCodeCoins i))
    (hOwn : ∀ i c x witness, E.ownProve c x witness (v.ownCoins i) = E.ownProve c x witness (w.ownCoins i))
    (p : Explicit Public Witness Request Pub Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    compileJ RP E v x0 p c st ss i j o s = compileJ RP E w x0 p c st ss i j o s := by
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | call r deliver next ih =>
    simp only [compileJ]
    split <;> simp only [hSim, hO, ih]
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih | advance _ _ ih | kdf _ _ ih =>
    simp only [compileJ, hO, hOwn, ih]

end Generic

section Concrete
open V1Close
open ManySpend ManySpend.Multi ManySpend.PublicSampler ManySpend.FiniteLaw
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PTOP.AspisPrivacyCertificate50P
open AspisR1 AspisRR.TableEnv

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
variable (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
variable (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

abbrev ReplayCoin (P : Fin m → PublicProtocol pivot F E) := PC50 × (∀ j, Multi.TapeFor P j)

def replayCoin (P : Fin m → PublicProtocol pivot F E) (s : Multi.TableSeed P) : ReplayCoin P :=
  (s.simCoins, s.tapes)

/-- The original simulator never uses the real-coin component of its
sampler seed or the other two coin fields of the witness view. -/
def normalizeView (P : Fin m → PublicProtocol pivot F E) (filler : Multi.TableSeed P)
    (v : WView Bytes State (Multi.TableSeed P)) : WView Bytes State (Multi.TableSeed P) :=
  ⟨v.oracle, fun i => {v.simSamplerCoins i with realCoins := filler.realCoins},
    fun _ => filler, fun _ => filler⟩

theorem advTree_normalizeView (D : LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (v : WView Bytes State (MultiTable.Seed rows)) (filler : MultiTable.Seed rows)
    (x0 : AspisRR.Public) (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit) :
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    advTree RP Env () x0 v p = advTree RP Env () x0 (normalizeView (MultiTable.protocols rows) filler v) p := by
  dsimp only [advTree]
  apply compileJ_view_congr
  · rfl
  · intro i c r x ss
    rfl
  · intro i c x w
    rfl

/-- Recover the exact normalized view from a table and the simulator's
realized per-ordinal reduced seeds, using the fixed `Rest` functions. -/
def restoreView (P : Fin m → PublicProtocol pivot F E) (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (table : ↥dom → State) (sim : Fin n → ReplayCoin P) :
    WView Bytes State (Multi.TableSeed P) :=
  ⟨fun q => if h : q ∈ dom then table ⟨q,h⟩ else rest.outside q,
    fun i => if h : i < n then ⟨rest.tailSeed.realCoins,(sim ⟨i,h⟩).1,(sim ⟨i,h⟩).2⟩ else rest.tailSeed,
    fun _ => rest.tailSeed, fun _ => rest.tailSeed⟩

theorem normalizeView_draw (P : Fin m → PublicProtocol pivot F E) (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (table : ↥dom → State) (real sim : Fin n → Multi.TableSeed P) :
    normalizeView P rest.tailSeed (wview (MultiRpl.drawOfInd P dom n rest table real sim)) =
      restoreView P dom n rest table (fun i => replayCoin P (sim i)) := by
  dsimp only [normalizeView, restoreView, MultiRpl.drawOfInd, wview, MultiCampaign.drawOf]

  congr 1
  funext i
  by_cases hi : i < n
  · simp only [MultiCampaign.seedAt, dite_eq_left hi, replayCoin]
  · simp only [MultiCampaign.seedAt, dite_eq_right hi]

def replayCoinLaw (P : Fin m → PublicProtocol pivot F E) (wallet : Law PC50) : Law (ReplayCoin P) :=
  bind wallet fun sim => push (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes => (sim,tapes))

theorem replayCoin_seed_expectation (P : Fin m → PublicProtocol pivot F E) (wallet : Law PC50)
    (test : ReplayCoin P → ℚ) :
    expectation (Multi.tableSeedLaw P wallet) (fun s => test (replayCoin P s)) =
      expectation (replayCoinLaw P wallet) test := by
  simp only [Multi.tableSeedLaw, replayCoinLaw, replayCoin, expectation_bind, expectation_push, expectation_const]

/-- At a fixed public protocol roster, the reduced replay view is driven
by the original independent SHA table and simulator product tape law. -/
theorem normalizedView_law (P : Fin m → PublicProtocol pivot F E) (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (test : WView Bytes State (Multi.TableSeed P) → ℚ) :
    expectation (MultiRpl.lawInd P dom n rest wallet)
      (fun d => test (normalizeView P rest.tailSeed (wview d))) =
    expectation (uniformLaw (↥dom → State)) (fun table =>
      expectation (tapeLaw (replayCoinLaw P wallet) n)
        (fun sim => test (restoreView P dom n rest table sim))) := by
  rw [MultiRpl.lawInd_expectation]
  simp only [normalizeView_draw, expectation_const]
  apply congrArg (expectation (uniformLaw (↥dom → State)))
  funext table
  exact expectation_tapeLaw_project _ _ (replayCoin P) (replayCoin_seed_expectation P wallet) n (fun sim => test (restoreView P dom n rest table sim))

end Concrete

#print axioms compileJ_view_congr
#print axioms advTree_normalizeView
#print axioms normalizeView_draw
#print axioms normalizedView_law
end AspisE2E.F2Morning.Probe
