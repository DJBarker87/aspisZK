import F2MorningActualRowLaw
import F2MorningSharedRootLabels
import AspisRRTableInst
import MultiRplLaw

/-! The concrete MultiRpl table law can share each simulator owner's
challenge and response tape across unvisited rows. The real tape and
the shared oracle draw retain their original laws. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1200

noncomputable section
namespace AspisE2E.F2Morning

open HonestCall HonestCall.Rev2 ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.AspisPrivacyCertificate50P
open AspisRR.Table AspisRR.TableRoot AspisRR.TableB4 AspisRR.TablePrefix

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)

def sharedTableSeedLaw (wallet : Law PC50) : Law (MultiTable.Seed rows) :=
  bind wallet fun real => bind wallet fun sim =>
    push (sharedRootTranscriptTapes (multiRowParams rows serialize))
      (fun tapes => ⟨real, sim, tapes⟩)

theorem sharedTableSeedLaw_coordinate (wallet : Law PC50) (row : Fin m)
    (test : Multi.LocalSeed (MultiTable.protocols rows) row → ℚ) :
    expectation (sharedTableSeedLaw rows serialize wallet)
      (fun seed => test (Multi.projectSeed (MultiTable.protocols rows) row seed)) =
    expectation (Multi.tableSeedLaw (MultiTable.protocols rows) wallet)
      (fun seed => test (Multi.projectSeed (MultiTable.protocols rows) row seed)) := by
  simp only [sharedTableSeedLaw, Multi.tableSeedLaw, expectation_bind, expectation_push, Multi.projectSeed]
  apply congrArg (expectation wallet)
  funext real
  apply congrArg (expectation wallet)
  funext sim
  let P := MultiTable.protocols rows
  let score := fun tape : Multi.TapeFor P row => test ⟨real, sim, tape⟩
  exact (sharedRootTranscriptTapes_coordinate (multiRowParams rows serialize) row score).trans
    (Multi.piLaw_coordinate m (Multi.TapeFor P) (Multi.rowTapeLaw P) row score).symm

def sharedTableLaw (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50) :
    Law (Draw Unit Bytes State (MultiTable.Seed rows)) :=
  bind (uniformLaw (↥D → State)) fun table =>
    bind (tapeLaw (Multi.tableSeedLaw (MultiTable.protocols rows) wallet) n) fun real =>
      push (tapeLaw (sharedTableSeedLaw rows serialize wallet) n)
        (MultiRpl.drawOfInd (MultiTable.protocols rows) D n rest table real)

theorem sharedTableLaw_oracleResample
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50) :
    AspisRR.RealCoupling.OracleResample (sharedTableLaw rows serialize D n rest wallet)
      (MultiRpl.oracleLawInd (MultiTable.protocols rows) D rest) := by
  intro event
  let P := MultiTable.protocols rows
  let O := uniformLaw (↥D → State)
  let R := tapeLaw (Multi.tableSeedLaw P wallet) n
  let S := tapeLaw (sharedTableSeedLaw rows serialize wallet) n
  change (sharedTableLaw rows serialize D n rest wallet).mass event =
    expectation (sharedTableLaw rows serialize D n rest wallet) (fun d =>
      (MultiRpl.oracleLawInd P D rest).mass (fun H => event {d with oracle := H}))
  simp only [mass_expectation, sharedTableLaw, MultiRpl.oracleLawInd, expectation_bind, expectation_push]
  change expectation O (fun table => expectation R (fun real => expectation S (fun sim =>
      PTOP.T1AssemblyPivot.indicator (event (MultiRpl.drawOfInd P D n rest table real sim))))) =
    expectation O (fun table => expectation R (fun real => expectation S (fun sim => expectation O (fun fresh =>
      PTOP.T1AssemblyPivot.indicator (event { MultiRpl.drawOfInd P D n rest table real sim with
        oracle := fun q => if h : q ∈ D then fresh ⟨q, h⟩ else rest.outside q })))))
  have replaceOracle (table fresh : ↥D → State) (real sim : Fin n → MultiTable.Seed rows) :
      { MultiRpl.drawOfInd P D n rest table real sim with
        oracle := fun q => if h : q ∈ D then fresh ⟨q, h⟩ else rest.outside q } =
      MultiRpl.drawOfInd P D n rest fresh real sim := rfl
  simp only [replaceOracle, expectation_const]
  rw [expectation_comm O R]
  apply congrArg (expectation R)
  funext real
  exact expectation_comm O S
    (fun table sim => PTOP.T1AssemblyPivot.indicator (event (MultiRpl.drawOfInd P D n rest table real sim)))

private theorem witnesses_bind {A B : Type} (L : Law A) (f : A → Law B) {b : B}
    (h : b ∈ (bind L f).weights.map Prod.fst) :
    ∃ a, a ∈ L.weights.map Prod.fst ∧ b ∈ (f a).weights.map Prod.fst := by
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hw
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem witnesses_push {A B : Type} (L : Law A) (f : A → B) {b : B}
    (h : b ∈ (push L f).weights.map Prod.fst) :
    ∃ a, a ∈ L.weights.map Prod.fst ∧ f a = b := by
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

private theorem tape_coordinate_support {A : Type} (L : Law A) :
    ∀ n (tape : Fin n → A),
      tape ∈ (tapeLaw L n).weights.map Prod.fst → ∀ i, tape i ∈ L.weights.map Prod.fst := by
  intro n
  induction n with
  | zero => intro tape h i; exact Fin.elim0 i
  | succ n ih =>
    intro tape h
    rw [tapeLaw] at h
    obtain ⟨head, he, ht⟩ := witnesses_bind _ _ h
    obtain ⟨tail, htape, rfl⟩ := witnesses_push _ _ ht
    refine Fin.cases ?_ (fun i => ?_)
    · simpa only [Fin.cons_zero] using he
    · simpa only [Fin.cons_succ] using ih tail htape i

theorem sharedTableSeedLaw_support (wallet : Law PC50) (seed : MultiTable.Seed rows)
    (h : seed ∈ (sharedTableSeedLaw rows serialize wallet).weights.map Prod.fst) :
    ∃ tape : Fin PTOP.CallLawPivot.K → RootTranscript, ∀ row j,
      rootAttemptTranscript (p := multiRowParams rows serialize row) (seed.tapes row j) = tape j := by
  obtain ⟨real, _, hReal⟩ := witnesses_bind _ _ h
  obtain ⟨sim, _, hSim⟩ := witnesses_bind _ _ hReal
  obtain ⟨rowTapes, hRows, rfl⟩ := witnesses_push
    (sharedRootTranscriptTapes (multiRowParams rows serialize)) (fun tapes => (⟨real, sim, tapes⟩ : MultiTable.Seed rows)) hSim
  exact sharedRootTranscriptTapes_support (multiRowParams rows serialize) rowTapes hRows

theorem sharedTableLaw_support
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (hd : d ∈ (sharedTableLaw rows serialize D n rest wallet).weights.map Prod.fst) (i : Fin n) :
    ∃ tape : Fin PTOP.CallLawPivot.K → RootTranscript, ∀ row j,
      rootAttemptTranscript (p := multiRowParams rows serialize row)
        ((d.simSamplerCoins i.val).tapes row j) = tape j := by
  obtain ⟨table, _, hTable⟩ := witnesses_bind _ _ hd
  obtain ⟨real, _, hReal⟩ := witnesses_bind _ _ hTable
  obtain ⟨sim, hSim, rfl⟩ := witnesses_push
    (tapeLaw (sharedTableSeedLaw rows serialize wallet) n)
    (MultiRpl.drawOfInd (MultiTable.protocols rows) D n rest table real) hReal
  have hCoin : (MultiRpl.drawOfInd (MultiTable.protocols rows) D n rest table real sim).simSamplerCoins
      i.val = sim i := by
    simp only [MultiRpl.drawOfInd, MultiCampaign.seedAt, dite_eq_left i.isLt, Fin.eta]
  rw [hCoin]
  exact sharedTableSeedLaw_support rows serialize wallet _ (tape_coordinate_support _ n sim hSim i)

theorem sharedTableLaw_executionWithCalls
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (fallback : Fin m) (entry : Nat → Fin m) {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : RplWire → List Bytes) (Env : EnvP F (MultiTable.Seed rows)) (C : CampP F)
    (test : (PRun AspisRR.Public Request RplWire Bytes State Unit (Bool × WalletStore × WalletStore) ×
      (Nat → Bytes → AspisRR.BlitzAll5.ProviderRootCall)) → ℚ) :
    let T := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
    let observe := fun d : DrawT (MultiTable.Seed rows) =>
      test (pexecution T Env .simulated () C d,
        fun owner addr => tableCallS (multiRowParams rows serialize) T rd Env C d d.oracle owner addr)
    expectation (sharedTableLaw rows serialize D n rest wallet)
      observe =
    expectation (MultiRpl.lawInd (MultiTable.protocols rows) D n rest wallet)
      observe := by
  let T := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let td : TableDraw D n (MultiTable.Seed rows) :=
    ⟨MultiRpl.drawOfInd P D n rest, rest.outside, rest.tailSeed, (fun _ _ _ _ => rfl),
      (fun _ _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ _ _ _ _ => rfl),
      (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl)⟩
  let observe := fun d : DrawT (MultiTable.Seed rows) =>
    (pexecution T Env .simulated () C d, fun owner addr => tableCallS prm T rd Env C d d.oracle owner addr)
  change expectation (sharedTableLaw rows serialize D n rest wallet) (fun d => test (observe d)) = _
  simp only [sharedTableLaw, MultiRpl.lawInd_expectation, expectation_bind, expectation_push]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  apply congrArg (expectation (tapeLaw (Multi.tableSeedLaw P wallet) n))
  funext real
  exact expectation_of_usesOneRow (fun row => RowSeed (prm row)) rd.proj
    (sharedTableSeedLaw rows serialize wallet) (Multi.tableSeedLaw P wallet)
    (sharedTableSeedLaw_coordinate rows serialize wallet) n _
    (tableExecutionWithCalls_usesOneRow prm T rd Env C fallback td table real) test

theorem sharedTableLaw_execution
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (fallback : Fin m) (entry : Nat → Fin m) {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : RplWire → List Bytes) (Env : EnvP F (MultiTable.Seed rows)) (C : CampP F)
    (test : PRun AspisRR.Public Request RplWire Bytes State Unit (Bool × WalletStore × WalletStore) → ℚ) :
    let T := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    expectation (sharedTableLaw rows serialize D n rest wallet)
      (fun d => test (pexecution T Env .simulated () C d)) =
    expectation (MultiRpl.lawInd (MultiTable.protocols rows) D n rest wallet)
      (fun d => test (pexecution T Env .simulated () C d))  :=
  sharedTableLaw_executionWithCalls rows serialize D n rest wallet fallback entry side initial simInitial
    cost charges exposed Env C (fun z => test z.1)

open AspisRR.MergeA AspisRR.SplitA AspisRR.RealSimSplit
open AspisRR.BlitzAll7 (patchesBeforeCall NoEarlierBelowRootPatch)
open AspisRR.RealReuseKS (RootShape)
open PTOP.T1AssemblyPivot (indicator)

theorem sharedTableLaw_earlierBelowRoot
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (fallback : Fin m) (entry : Nat → Fin m) {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : RplWire → List Bytes) (Env : EnvP F (MultiTable.Seed rows)) (C : CampP F) :
    let T := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
    let callS := tableCallS (multiRowParams rows serialize) T rd Env C
    let event := EarlierBelowRootPatchHitD T Env () C callS
    (sharedTableLaw rows serialize D n rest wallet).mass event =
      (MultiRpl.lawInd (MultiTable.protocols rows) D n rest wallet).mass event := by
  intro T rd callS event
  simp only [mass_expectation]
  exact sharedTableLaw_executionWithCalls rows serialize D n rest wallet fallback entry side initial simInitial
    cost charges exposed Env C (fun z => indicator (∃ owner addr, ShownByD z.1.journal owner ∧
      InstalledBy z.1.journal owner addr ∧ RootShape addr ∧
      ¬ NoEarlierBelowRootPatch (patchesBeforeCall z.1.journal owner) (z.2 owner addr)))

open AspisRR.RealReuseKS AspisRR.FixB
open AspisV8R19.MemoizedProgramLaw (eval)

theorem sharedTableLaw_rootBounds
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (fallback : Fin m) (entry : Nat → Fin m) {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : RplWire → List Bytes) (Env : EnvP F (MultiTable.Seed rows)) (C : CampP F)
    {O : Type} (prog : DrawT (MultiTable.Seed rows) → AspisRR.RealKSBridge.LProgram Bytes State O)
    (N : Nat) (extra : List State)
    (count : ∀ d ∈ (sharedTableLaw rows serialize D n rest wallet).weights.map Prod.fst,
      ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N) :
    let T := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let prm := multiRowParams rows serialize
    let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
    let law := sharedTableLaw rows serialize D n rest wallet
    ProviderCallInventoryDK T Env () law C n 1408 (tableCallS prm T rd Env C)
      (fun d owner k => tableInvOf1408 prm T rd n d owner fallback k) ∧
    TargetHitBound law prog (coinTargets n (absLabels prm T rd) extra)
      ((N : ℚ) * ((extra.length + n * 10464 : Nat) : ℚ) / Fintype.card State) := by
  intro T prm rd law
  have common (d : DrawT (MultiTable.Seed rows)) (hd : d ∈ law.weights.map Prod.fst)
      (i : Fin n) (r : Fin m) (j : Fin PTOP.CallLawPivot.K) :
      rootAttemptTranscript (p := prm r) ((rd.proj r (d.simSamplerCoins i.val)).publicTape j) =
      rootAttemptTranscript (p := prm fallback) ((rd.proj fallback (d.simSamplerCoins i.val)).publicTape j) := by
    obtain ⟨tape, ht⟩ := sharedTableLaw_support rows serialize D n rest wallet d hd i
    exact (ht r j).trans (ht fallback j).symm
  refine ⟨sharedTC_providerCallInventoryDK prm T rd Env law C n fallback ?_,
    sharedTranscript_targetHitBound prm T rd law prog n N extra fallback count ?_⟩
  · intro d hd i r j
    exact congrArg Sigma.fst (common d hd i r j)
  · intro d hd i hi r j
    exact common d hd ⟨i, hi⟩ r j

#print axioms sharedTableSeedLaw_coordinate
#print axioms sharedTableLaw_support
#print axioms sharedTableLaw_oracleResample
#print axioms sharedTableLaw_execution
#print axioms sharedTableLaw_executionWithCalls
#print axioms sharedTableLaw_earlierBelowRoot
#print axioms sharedTableLaw_rootBounds
end AspisE2E.F2Morning
