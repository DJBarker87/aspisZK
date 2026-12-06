import MultiRplTrPrivacy
import MultiRplLaw
import RplTapeProduct
import RplScheduledCongr
import AspisRRBlitzEventInterface

/-! `AspisRR.BlitzEvent.FamilyVisibleTransportFor` (`hTransport` of
`AspisRRFixEFinal.rr_contract_generic_final_fixE_of_withheld`) for
`ManySpend.MultiTable.provider` at the decoupled table law `MultiRpl.lawInd`
for every finite carrier `dom` containing `MultiCampaign.commonCarrier`,
with the unrounded `tableEps0Unrounded`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRplTr

open V1Close
open ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw ManySpend.PublicProvider
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open ManySpend.TraceFold ManySpend.MultiCut ManySpend.Cover
open HonestCall HonestCall.Rev2
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

attribute [local irreducible] callDraw callStore tapeExpect simLaw Finset.univ Fintype.card

local notation "Wire" => ManySpend2.AspisPublication.Publication

private def realMode : World → Bool | .real => true | .simulated => false

private theorem mem_push_fst {T Z : Type} (L : Law T) (f : T → Z) {y : Z} :
    y ∈ (push L f).weights.map Prod.fst ↔ ∃ x ∈ L.weights.map Prod.fst, f x = y := by
  change y ∈ (L.weights.map (fun z => (f z.1, z.2))).map Prod.fst ↔ _
  rw [List.map_map]
  simp only [List.mem_map, Function.comp_def, Prod.exists]
  constructor
  · rintro ⟨x, wx, hx, rfl⟩
    exact ⟨x, ⟨x, wx, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, wx, hx, rfl⟩, hEq⟩
    exact ⟨x, wx, hx, hEq⟩

private theorem mem_bind_fst {T Z : Type} (L : Law T) (f : T → Law Z) {y : Z} :
    y ∈ (bind L f).weights.map Prod.fst ↔ ∃ x ∈ L.weights.map Prod.fst, y ∈ (f x).weights.map Prod.fst := by
  change y ∈ (L.weights.flatMap (fun z => (f z.1).weights.map (fun y => (y.1, z.2 * y.2)))).map Prod.fst ↔ _
  simp only [List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨_, w, ⟨x, wx, hx, y', wy, hy, hEq⟩, rfl⟩
    injection hEq with h1 _
    subst h1
    exact ⟨x, ⟨x, wx, hx, rfl⟩, y', wy, hy, rfl⟩
  · rintro ⟨_, ⟨x, wx, hx, rfl⟩, y', wy, hy, hEq⟩
    exact ⟨y', wx * wy, ⟨x, wx, hx, y', wy, hy, rfl⟩, hEq⟩

private theorem pobservation_pexecution_real
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    pobservation (pexecution RP E .real ctx C d) = observation (execution RP.base E .real ctx C d) := by
  unfold pobservation observation
  have h := pexecution_real RP E ctx C d
  rw [h.1, h.2.1]

section TableCarrierTransport

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Every draw in `MultiCampaign.law` lies on the diagonal of `MultiRpl.lawInd`. -/
theorem law_mem_lawInd (P : Fin m → PublicProtocol pivot F E) (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (hd : d ∈ (MultiCampaign.law P D n rest wallet).weights.map Prod.fst) :
    d ∈ (MultiRpl.lawInd P D n rest wallet).weights.map Prod.fst := by
  unfold MultiCampaign.law at hd
  rw [mem_bind_fst] at hd
  rcases hd with ⟨table, htable, hpush⟩
  rw [mem_push_fst] at hpush
  rcases hpush with ⟨tape, htape, rfl⟩
  unfold MultiRpl.lawInd
  rw [mem_bind_fst]
  refine ⟨table, htable, ?_⟩
  rw [mem_bind_fst]
  refine ⟨tape, htape, ?_⟩
  rw [mem_push_fst]
  exact ⟨tape, htape, rfl⟩

/-- Enlarging the carrier `smallC ⊆ bigC` only adds draws to `MultiRpl.lawInd`. -/
theorem lawInd_support_subset (P : Fin m → PublicProtocol pivot F E) (n : Nat)
    (rest : MultiCampaign.Rest P) (smallC bigC : Finset Bytes) (hsub : smallC ⊆ bigC)
    (wallet : Law PC50) (d : Draw Unit Bytes State (Multi.TableSeed P))
    (hd : d ∈ (MultiRpl.lawInd P smallC n rest wallet).weights.map Prod.fst) :
    d ∈ (MultiRpl.lawInd P bigC n rest wallet).weights.map Prod.fst := by
  rw [MultiRpl.lawInd, mem_bind_fst] at hd ⊢
  obtain ⟨table, _, hd2⟩ := hd
  rw [mem_bind_fst] at hd2
  obtain ⟨real, hreal, hd3⟩ := hd2
  rw [mem_push_fst] at hd3
  obtain ⟨sim, hsim, rfl⟩ := hd3
  let tableBig : ↥bigC → State := fun q => if hq : q.val ∈ smallC then table ⟨q.val, hq⟩ else rest.outside q.val
  obtain ⟨w, hw, _⟩ := ManySpend.Cover.positive_uniform tableBig
  refine ⟨tableBig, List.mem_map.mpr ⟨(tableBig, w), hw, rfl⟩, ?_⟩
  rw [mem_bind_fst]
  refine ⟨real, hreal, ?_⟩
  rw [mem_push_fst]
  refine ⟨sim, hsim, ?_⟩
  have horacle : (fun q => if hq : q ∈ bigC then tableBig ⟨q, hq⟩ else rest.outside q) =
      (fun q => if hq : q ∈ smallC then table ⟨q, hq⟩ else rest.outside q) := by
    funext q
    by_cases h1 : q ∈ bigC
    · simp [h1, tableBig]
    · have h2 : q ∉ smallC := fun h => h1 (hsub h)
      simp [h1, h2]
  simp only [MultiRpl.drawOfInd, MultiCampaign.drawOf, horacle]

/-- Exact law transport between `MultiRpl.lawInd` and `MultiCampaign.law` for
every schedule, campaign, and execution event. -/
theorem lawInd_execution_mass {SimSample : Type} (P : Fin m → PublicProtocol pivot F E)
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (Multi.TableSeed P) PC50 SimSample)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (Multi.TableSeed P))
    (mode : Nat → World) (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (wallet : Law PC50) (c : Unit)
    (event : PRun AspisRR.Public ManySpend.Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (MultiRpl.lawInd P D n rest wallet).mass (fun d => event (pscheduledExecution RP env mode c C d)) =
    (MultiCampaign.law P D n rest wallet).mass (fun d => event (pscheduledExecution RP env mode c C d)) := by
  simp only [mass_expectation, MultiRpl.lawInd_expectation, MultiCampaign.law, expectation_bind, expectation_push]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  have hfac : ∀ real sim : Fin n → Multi.TableSeed P,
      indicator (event (pscheduledExecution RP env mode c C (MultiRpl.drawOfInd P D n rest table real sim))) =
      indicator (event (pscheduledExecution RP env mode c C (MultiCampaign.drawOf P D n rest table
        (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)))) := by
    intro real sim
    have htr : pscheduled RP env mode (MultiRpl.drawOfInd P D n rest table real sim) C c
        RP.base.initial RP.base.simInitial 0 0 0 =
      pscheduled RP env mode (MultiCampaign.drawOf P D n rest table
        (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) C c
        RP.base.initial RP.base.simInitial 0 0 0 := by
      apply Rpl.scheduled_active_records RP env mode
        (MultiRpl.drawOfInd P D n rest table real sim)
        (MultiCampaign.drawOf P D n rest table
          (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) rfl rfl
      · intro k hk
        constructor <;> simp [MultiRpl.drawOfInd, MultiCampaign.drawOf, MultiCampaign.seedAt,
          RplProduct.selectTape, hk, realMode]
      · intro k hk
        constructor <;> simp [MultiRpl.drawOfInd, MultiCampaign.drawOf, MultiCampaign.seedAt,
          RplProduct.selectTape, hk, realMode]
    have hex : pscheduledExecution RP env mode c C (MultiRpl.drawOfInd P D n rest table real sim) =
        pscheduledExecution RP env mode c C (MultiCampaign.drawOf P D n rest table
          (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) := by
      unfold pscheduledExecution; rw [htr]; rfl
    rw [hex]
  simp only [hfac]
  exact RplProduct.tape_select (Multi.tableSeedLaw P wallet) n
    (fun k => realMode (mode k.val))
    (fun tape => indicator (event (pscheduledExecution RP env mode c C (MultiCampaign.drawOf P D n rest table tape))))

variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP" =>
  MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows

set_option hygiene false in
local notation "P" => MultiTable.protocols rows

variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

/-- Unrounded `FamilyVisibleTransportFor` (`hTransport` of
`AspisRRFixEFinal.rr_contract_generic_final_fixE_of_withheld`) for
`MultiTable.provider` at `MultiRpl.lawInd` for EVERY finite carrier `dom`
containing `MultiCampaign.commonCarrier ... C`, with `tableEps0Unrounded`. -/
theorem familyVisibleTransport_lawInd_unrounded_of_superset
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (dom : Finset Bytes)
    (hsub : MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C ⊆ dom)
    (realBudget : CampaignBudget (RP).base env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)) b .real C)
    (simBudget : PCampaignBudget RP env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)) b .simulated C)
    (proveBudget : ∀ (world : World), ∀ d ∈
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np) :
    AspisRR.BlitzEvent.FamilyVisibleTransportFor RP env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys))
      C (tableEps0Unrounded n V Pw Np (initial.nonces.length + simInitial.nonces.length) epsChk b) := by
  intro test
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let U := MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C
  let DC := MultiCampaign.commonCarrier P RP env n rest wallet U C
  have hrealUnit : (fun d : Draw Unit Bytes State Seed =>
      test d.family (observation (execution (RP).base env .real () C d))) =
      (fun d => test () (pobservation (pexecution RP env .real () C d))) := by
    funext d; cases d.family; rw [pobservation_pexecution_real]
  have hsimUnit : (fun d : Draw Unit Bytes State Seed =>
      test d.family (pobservation (pexecution RP env .simulated () C d))) =
      (fun d => test () (pobservation (pexecution RP env .simulated () C d))) := by
    funext d; cases d.family; rfl
  have hRealInd :
      (MultiRpl.lawInd P dom n rest wallet).mass (fun d => test () (pobservation (pexecution RP env .real () C d))) =
      (MultiCampaign.law P dom n rest wallet).mass (fun d => test () (pobservation (pexecution RP env .real () C d))) :=
    lawInd_execution_mass P RP env (fun _ => .real) dom n rest C wallet () (fun z => test () (pobservation z))
  have hSimInd :
      (MultiRpl.lawInd P dom n rest wallet).mass (fun d => test () (pobservation (pexecution RP env .simulated () C d))) =
      (MultiCampaign.law P dom n rest wallet).mass (fun d => test () (pobservation (pexecution RP env .simulated () C d))) :=
    lawInd_execution_mass P RP env (fun _ => .simulated) dom n rest C wallet () (fun z => test () (pobservation z))
  have hbDom : CampaignBudget (RP).base env () (MultiCampaign.law P dom n rest wallet) b .real C :=
    fun d hd => realBudget d (law_mem_lawInd P dom n rest wallet d hd)
  have hbDC : CampaignBudget (RP).base env () (MultiCampaign.law P DC n rest wallet) b .real C :=
    fun d hd => realBudget d (lawInd_support_subset P n rest DC dom hsub wallet d (law_mem_lawInd P DC n rest wallet d hd))
  have hsimDC : PCampaignBudget RP env () (MultiCampaign.law P DC n rest wallet) b .simulated C :=
    fun d hd => simBudget d (lawInd_support_subset P n rest DC dom hsub wallet d (law_mem_lawInd P DC n rest wallet d hd))
  have hproveDC : ∀ (world : World), ∀ d ∈ (MultiCampaign.law P DC n rest wallet).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np :=
    fun world d hd => proveBudget world d (lawInd_support_subset P n rest DC dom hsub wallet d (law_mem_lawInd P DC n rest wallet d hd))
  have hRealCar := law_real_observation_carrier rows fallback entry side initial simInitial cost charges
    serialize exposed env n rest C wallet b horizon dom hsub hbDom hbDC (fun obs => test () obs)
  have hSimCar := law_sim_observation_carrier rows fallback entry side initial simInitial cost charges
    serialize exposed env n rest C wallet dom hsub (fun obs => test () obs)
  have hDist := visibleTransport_law_unrounded rows fallback entry side initial simInitial cost charges
    serialize exposed env n rest C distinct b horizon V Pw Np verifyReads ownReads
    hbDC hsimDC hproveDC (fun obs => test () obs)
  have h1 := le_trans (le_max_left _ _) hDist
  change (MultiRpl.lawInd P dom n rest wallet).mass _ ≤ (MultiRpl.lawInd P dom n rest wallet).mass _ + _
  rw [hrealUnit, hsimUnit, hRealInd, hSimInd, hRealCar, hSimCar]
  exact sub_le_iff_le_add'.mp h1

/-- No-own-proving specialization (`Pw = 0`, `Np = 0`): when `env.ownProve`
always returns `.done none` and no own-prove replies occur in the journal. -/
theorem familyVisibleTransport_lawInd_unrounded_noOwn_of_superset
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (b : Budget) (horizon : b.calls ≤ n)
    (V : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (hNoOwn : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed),
      env.ownProve x pub w seed = .done none)
    (dom : Finset Bytes)
    (hsub : MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C ⊆ dom)
    (realBudget : CampaignBudget (RP).base env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)) b .real C)
    (simBudget : PCampaignBudget RP env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)) b .simulated C)
    (noOwnReplies : ∀ (world : World), ∀ d ∈
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length = 0) :
    AspisRR.BlitzEvent.FamilyVisibleTransportFor RP env ()
      (MultiRpl.lawInd P dom n rest (PublicCampaign.walletLaw mu nu side.keys))
      C (tableEps0Unrounded n V 0 0 (initial.nonces.length + simInitial.nonces.length) epsChk b) :=
  familyVisibleTransport_lawInd_unrounded_of_superset rows fallback entry side initial simInitial cost charges
    serialize exposed env n rest C distinct b horizon V 0 0 verifyReads
    (fun x pub w seed H => by simp [hNoOwn x pub w seed, ManySpend.FiniteTree.queries])
    dom hsub realBudget simBudget
    (fun world d hd => Nat.le_of_eq (noOwnReplies world d hd))

end TableCarrierTransport
end ManySpend.MultiRplTr
end
