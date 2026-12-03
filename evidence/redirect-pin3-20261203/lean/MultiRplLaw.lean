import MultiLaw
import RplTapeResample
import RplSwapInterface
import AspisRRBlitzGlueAudit

/-! Decoupled campaign law `MultiRpl.lawInd` over `Multi.TableSeed` and coordinate
resampling / Fubini lemmas for `ManySpend.Multi.piLaw`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.RplProduct ManySpend.PublicSampler
open AspisRR.RealCoupling AspisRR.RealHidden AspisRR.RealSwap AspisRR.BlitzGlue

/-- Redrawing coordinate `i` of a dependent product `piLaw` independently preserves expectation. -/
theorem piLaw_resample : ∀ (m : Nat) (T : Fin m → Type) (draws : ∀ i, Law (T i))
    (i : Fin m) (test : (∀ k, T k) → ℚ),
    expectation (Multi.piLaw m T draws) test =
      expectation (Multi.piLaw m T draws) (fun other =>
        expectation (draws i) (fun t =>
          test (fun k => if h : k = i then h ▸ t else other k))) := by
  intro m
  induction m with
  | zero => intro T draws i; exact Fin.elim0 i
  | succ m ih =>
    intro T draws i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro test
      simp only [Multi.piLaw, expectation_bind, expectation_push]
      have hupd (head : T 0) (tail : ∀ k : Fin m, T k.succ) (t : T 0) :
          (fun k : Fin (m + 1) => if h : k = 0 then h ▸ t else Fin.cases head tail k) =
            Fin.cases t tail := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp
        · simp [Fin.succ_ne_zero]
      simp only [hupd, expectation_const]
      exact expectation_comm (draws 0) (Multi.piLaw m (fun k => T k.succ) (fun k => draws k.succ))
        (fun t tail => test (Fin.cases t tail))
    · intro test
      simp only [Multi.piLaw, expectation_bind, expectation_push]
      apply congrArg (expectation (draws 0))
      funext head
      have hupd (tail : ∀ k : Fin m, T k.succ) (t : T j.succ) :
          (fun k : Fin (m + 1) => if h : k = j.succ then h ▸ t else Fin.cases head tail k) =
            Fin.cases head (fun k : Fin m => if h : k = j then h ▸ t else tail k) := by
        funext k
        refine Fin.cases ?_ (fun l => ?_) k
        · simp [(Fin.succ_ne_zero j).symm]
        · by_cases h : l = j
          · subst h; simp
          · have h' : l.succ ≠ j.succ := fun eq => h (Fin.succ_injective _ eq)
            simp [h, h']
      simp only [hupd]
      exact ih (fun k => T k.succ) (fun k => draws k.succ) j (fun tail => test (Fin.cases head tail))

section TableLaw
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)

abbrev Seed := Multi.TableSeed P

def updateSeed (j : Fin m) (s : Seed P) (s' : Multi.LocalSeed P j) : Seed P where
  realCoins := s'.realCoins
  simCoins := s'.simCoins
  tapes := fun k => if h : k = j then h ▸ s'.publicTape else s.tapes k

def embedSeed (j : Fin m) (other : ∀ k, Multi.TapeFor P k) (s' : Multi.LocalSeed P j) : Seed P where
  realCoins := s'.realCoins
  simCoins := s'.simCoins
  tapes := fun k => if h : k = j then h ▸ s'.publicTape else other k

theorem projectSeed_updateSeed (j : Fin m) (s : Seed P) (s' : Multi.LocalSeed P j) :
    Multi.projectSeed P j (updateSeed P j s s') = s' := by
  cases s'; simp [Multi.projectSeed, updateSeed]

theorem projectSeed_embedSeed (j : Fin m) (other : ∀ k, Multi.TapeFor P k) (s' : Multi.LocalSeed P j) :
    Multi.projectSeed P j (embedSeed P j other s') = s' := by
  cases s'; simp [Multi.projectSeed, embedSeed]

theorem updateSeed_embedSeed (j : Fin m) (other : ∀ k, Multi.TapeFor P k)
    (s1 s2 : Multi.LocalSeed P j) :
    updateSeed P j (embedSeed P j other s1) s2 = embedSeed P j other s2 := by
  cases s1; cases s2
  simp only [updateSeed, embedSeed, Multi.TableSeed.mk.injEq, true_and]
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Exact Fubini decomposition of `Multi.tableSeedLaw` into an outer draw of the
other coordinates and an inner draw of row `j`'s single-protocol `PublicCampaign.seedLaw`. -/
theorem tableSeedLaw_embed_expectation (wallet : Law PC50) (j : Fin m)
    (test : Seed P → ℚ) :
    expectation (Multi.tableSeedLaw P wallet) test =
      expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
        expectation (PublicCampaign.seedLaw pivot (P j).g (P j).base (P j).words
          (protocolLayout (P j)) (P j).tower (P j).ext (P j).terminal
          (P j).queryPoint (P j).foldPoint wallet) (fun sj =>
            test (embedSeed P j other sj))) := by
  simp only [Multi.tableSeedLaw, PublicCampaign.seedLaw, expectation_bind, expectation_push]
  have hinner (real : PC50) :
      expectation wallet (fun sim =>
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          test ⟨real, sim, tapes⟩)) =
      expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
        expectation wallet (fun sim =>
          expectation (Multi.rowTapeLaw P j) (fun t =>
            test (embedSeed P j other ⟨real, sim, t⟩)))) := by
    have hstep (sim : PC50) :
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          test ⟨real, sim, tapes⟩) =
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
          expectation (Multi.rowTapeLaw P j) (fun t =>
            test (embedSeed P j other ⟨real, sim, t⟩))) :=
      piLaw_resample m (Multi.TapeFor P) (Multi.rowTapeLaw P) j (fun tapes => test ⟨real, sim, tapes⟩)
    simp only [hstep]
    exact expectation_comm wallet (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) _
  simp only [hinner]
  rw [expectation_comm wallet (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P))]
  rfl

/-- Independent real and simulator table-seed records at every finite ordinal. -/
def drawOfInd (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (table : ↥D → State) (real sim : Fin n → Seed P) :
    HonestCall.Draw Unit Bytes State (Seed P) :=
  { MultiCampaign.drawOf P D n rest table real with
    simSamplerCoins := MultiCampaign.seedAt P rest.tailSeed sim
    simCodeCoins := MultiCampaign.seedAt P rest.tailSeed sim }

/-- Decoupled table campaign law: shared oracle table, independent real and simulator seed tapes. -/
def lawInd (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    Law (HonestCall.Draw Unit Bytes State (Seed P)) :=
  bind (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
    bind (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun real =>
      push (tapeLaw (Multi.tableSeedLaw P wallet) n) (drawOfInd P D n rest table real)))

theorem lawInd_expectation (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (test : HonestCall.Draw Unit Bytes State (Seed P) → ℚ) :
    expectation (lawInd P D n rest wallet) test =
      expectation (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun real =>
          expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun sim =>
            test (drawOfInd P D n rest table real sim)))) := by
  simp only [lawInd, expectation_bind, expectation_push]

def oracleLawInd (D : Finset Bytes) (rest : MultiCampaign.Rest P) : Law (Bytes → State) :=
  push (FiniteLaw.uniformLaw (↥D → State)) (fun table q => if h : q ∈ D then table ⟨q, h⟩ else rest.outside q)

def coinsLawInd (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) (k : Nat) :
    Law (Seed P × Seed P) :=
  push (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun sim =>
    (MultiCampaign.seedAt P rest.tailSeed sim k, MultiCampaign.seedAt P rest.tailSeed sim k))

def jlawInd (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) (k : Nat) :
    Law (CallDraw Bytes State (Seed P)) :=
  bind (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
    push (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun sim =>
      ((MultiCampaign.drawOf P D n rest table sim).oracle,
        (MultiCampaign.seedAt P rest.tailSeed sim k, MultiCampaign.seedAt P rest.tailSeed sim k))))

theorem seedAt_resample {n : Nat} (fallback : Seed P) (original fresh : Fin n → Seed P) (k : Nat) :
    MultiCampaign.seedAt P fallback (resampleTape k original fresh) =
      fun m => if m = k then MultiCampaign.seedAt P fallback fresh k
               else MultiCampaign.seedAt P fallback original m := by
  funext i
  by_cases hk : k < n
  · by_cases hi : i < n
    · by_cases he : i = k
      · subst i; simp [MultiCampaign.seedAt, resampleTape, replaceSeed, hk]
      · have hf : (⟨i, hi⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h => he (congrArg Fin.val h)
        simp [MultiCampaign.seedAt, resampleTape, replaceSeed, hk, hi, he, hf]
    · have he : i ≠ k := fun h => hi (h ▸ hk)
      simp [MultiCampaign.seedAt, resampleTape, hk, hi, he]
  · by_cases he : i = k
    · subst i; simp [MultiCampaign.seedAt, resampleTape, hk]
    · simp [MultiCampaign.seedAt, resampleTape, hk, he]

theorem setOC_drawOfInd (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (table freshTable : ↥D → State) (real sim fresh : Fin n → Seed P) (k : Nat) :
    setOC (drawOfInd P D n rest table real sim) k
      ((MultiCampaign.drawOf P D n rest freshTable fresh).oracle,
        (MultiCampaign.seedAt P rest.tailSeed fresh k, MultiCampaign.seedAt P rest.tailSeed fresh k)) =
    drawOfInd P D n rest freshTable real (resampleTape k sim fresh) := by
  unfold setOC setCoins drawOfInd MultiCampaign.drawOf
  congr 1 <;> exact (seedAt_resample P rest.tailSeed sim fresh k).symm

theorem lawInd_oracleResample (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    OracleResample (lawInd P D n rest wallet) (oracleLawInd P D rest) := by
  intro ev
  change (lawInd P D n rest wallet).mass ev =
    expectation (lawInd P D n rest wallet) (fun d =>
      (oracleLawInd P D rest).mass (fun H => ev { d with oracle := H }))
  simp only [mass_expectation, lawInd_expectation, oracleLawInd, expectation_push]
  have replaceOracle (table fresh : ↥D → State) (real sim : Fin n → Seed P) :
      { drawOfInd P D n rest table real sim with
        oracle := fun q => if h : q ∈ D then fresh ⟨q, h⟩ else rest.outside q } =
      drawOfInd P D n rest fresh real sim := rfl
  simp only [replaceOracle, expectation_const]
  rw [expectation_comm (FiniteLaw.uniformLaw (↥D → State)) (tapeLaw (Multi.tableSeedLaw P wallet) n)]
  apply congrArg (expectation (tapeLaw (Multi.tableSeedLaw P wallet) n))
  funext real
  exact expectation_comm (FiniteLaw.uniformLaw (↥D → State)) (tapeLaw (Multi.tableSeedLaw P wallet) n)
    (fun table sim => indicator (ev (drawOfInd P D n rest table real sim)))

theorem lawInd_coinResample (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    CoinResample (lawInd P D n rest wallet) (coinsLawInd P n rest wallet) := by
  intro k ev
  change (lawInd P D n rest wallet).mass ev =
    expectation (lawInd P D n rest wallet) (fun d =>
      (coinsLawInd P n rest wallet k).mass (fun sig => ev (setCoins d k sig)))
  simp only [mass_expectation, lawInd_expectation, coinsLawInd, expectation_push]
  have replaceCoins (table : ↥D → State) (real sim fresh : Fin n → Seed P) :
      setCoins (drawOfInd P D n rest table real sim) k
        (MultiCampaign.seedAt P rest.tailSeed fresh k, MultiCampaign.seedAt P rest.tailSeed fresh k) =
      drawOfInd P D n rest table real (resampleTape k sim fresh) :=
    setOC_drawOfInd P D n rest table table real sim fresh k
  simp only [replaceCoins]
  apply congrArg (expectation (FiniteLaw.uniformLaw (↥D → State)))
  funext table
  apply congrArg (expectation (tapeLaw (Multi.tableSeedLaw P wallet) n))
  funext real
  exact tape_redraw_nat (Multi.tableSeedLaw P wallet) n k
    (fun sim => indicator (ev (drawOfInd P D n rest table real sim)))

theorem jlawInd_product_expectation (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (k : Nat) (test : CallDraw Bytes State (Seed P) → ℚ) :
    expectation (jlawInd P D n rest wallet k) test =
      expectation (oracleLawInd P D rest) (fun H =>
        expectation (coinsLawInd P n rest wallet k) (fun sig => test (H, sig))) := by
  simp only [jlawInd, oracleLawInd, coinsLawInd, expectation_bind, expectation_push]
  rfl

theorem jlawInd_below_expectation (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (k : Fin n) (test : CallDraw Bytes State (Seed P) → ℚ) :
    expectation (jlawInd P D n rest wallet k.val) test =
      expectation (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
        expectation (Multi.tableSeedLaw P wallet) (fun seed =>
          test (fun q => if hq : q ∈ D then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))) := by
  simp only [jlawInd, expectation_bind, expectation_push, MultiCampaign.drawOf,
    MultiCampaign.seedAt, dif_pos k.isLt]
  apply congrArg (expectation (FiniteLaw.uniformLaw (↥D → State)))
  funext table
  exact ManySpend.RplProduct.tape_marginal (Multi.tableSeedLaw P wallet) n k
    (fun seed => test (fun q => if hq : q ∈ D then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))

end TableLaw
end ManySpend.MultiRpl
end
#print axioms ManySpend.MultiRpl.piLaw_resample
#print axioms ManySpend.MultiRpl.tableSeedLaw_embed_expectation
#print axioms ManySpend.MultiRpl.lawInd_oracleResample
#print axioms ManySpend.MultiRpl.lawInd_coinResample
#print axioms ManySpend.MultiRpl.jlawInd_below_expectation
