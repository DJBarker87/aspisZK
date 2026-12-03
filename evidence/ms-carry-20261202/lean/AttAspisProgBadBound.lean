/- Attempt-count port of AspisProgBadBound.lean at b9abdd62844.
Source SHA-256: 21f390f52b8995b6865b11cdca7a151ff805ec23b8c40ab04b35f658a9087717.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisProgBadBound
import AttAspisPublicOracleSafety
import AttPublicCampaignSelected
import AttPublicCampaignCandidateIndependence
import ProgBadAllModes
import ProgrammedKeyEventBinding
import AspisPublicOracleSafety
import PublicCampaignSelected
import PublicCutDraws
import ProgrammedKeyCounting
import AbstractCutBound

/-! The ProgrammingBad mass of the actual Aspis campaign law, bound call by call.

Every ProgrammingBad event of a cutoff hybrid is a non-installed patch of ONE
simulated call `j`, located at that call's own installation (ProgBadLocalize).
For the public simulator that means: an address of call `j`'s replay patch list
was already read or patched before installation, or that list holds one address
with two answers. The state before installation is fixed by the seek to `j`, which
never inspects seed `j`; seed `j` is an independent draw of the campaign law.
Hence the mass is bounded by two ONE-CALL properties of the public draw alone,
`SimPatchFresh` (a fixed list of addresses is hit by the replay patches with
probability at most (length) * epsP) and `SimPatchConsistent` (one address with
two answers, probability at most epsC), and a path bound `T` on the oracle
footprint reached before a call. No campaign-level probability is assumed. -/
noncomputable section
open Classical
namespace ManySpend.AttPublicCampaign
open ManySpend.PublicCampaign hiding DropCore SimPatchConsistent SimPatchFresh allsim_pb_mass aspis_sim_read_never_patched core_expect drawOracle_replace drawPatches draw_replace drop_any drop_mass dropped_mass_any front indicator_le_or indicator_nonneg' law_selected pb_mass prefixProgram_independent prefix_selected simPhase_drop simReads_public simSafe_public
open ManySpend.AttPublicCampaign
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
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open  ManySpend.FiniteLaw ManySpend.CampaignSplice
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases public_answers simPhase_trace simulated_safe_of_valid
open ManySpend.AttProvider
open scoped BigOperators
open PTOP.AspisPrivacyCertificate62
open ManySpend2.AspisPublication (PublicShape)


theorem indicator_nonneg' (p : Prop) : 0 ≤ indicator p := by
  unfold indicator; split_ifs <;> norm_num

theorem indicator_le_or (p q r : Prop) (h : p → q ∨ r) :
    indicator p ≤ indicator q + indicator r := by
  have hq0 := indicator_nonneg' q
  have hr0 := indicator_nonneg' r
  by_cases hp : p
  · have h1 : indicator p = 1 := by unfold indicator; rw [if_pos hp]
    rcases h hp with hq | hr
    · have : indicator q = 1 := by unfold indicator; rw [if_pos hq]
      linarith
    · have : indicator r = 1 := by unfold indicator; rw [if_pos hr]
      linarith
  · have : indicator p = 0 := by unfold indicator; rw [if_neg hp]
    linarith

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Replay patches of the public draw (view, wallet coins, public anchor answer, tape). -/
def drawPatches (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) : List (Bytes × State) :=
  outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape)

set_option hygiene false in
local notation "DP" => drawPatches pivot g base words layout tower ext terminal queryPoint foldPoint
  earlyGuard traceGuard guard4

set_option hygiene false in
local notation "SL" => seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint

/-- ONE-CALL premise (public draw only, no campaign): a fixed list of addresses
is hit by the replay patches of one fresh seed with probability at most
(list length) * epsP, for every public view and every anchor answer. -/
def SimPatchFresh (wallet : Law PC50) (epsP : ℚ) : Prop :=
  ∀ (v : PublicView) (dig : State) (R : List Bytes),
    expectation (SL wallet) (fun seed => indicator (∃ z ∈ DP v seed.simCoins dig seed.publicTape, z.1 ∈ R)) ≤
      R.length * epsP

/-- ONE-CALL premise (public draw only): the replay patches of one fresh seed
carry one address with two answers with probability at most epsC. -/
def SimPatchConsistent (wallet : Law PC50) (epsC : ℚ) : Prop :=
  ∀ (v : PublicView) (dig : State),
    expectation (SL wallet) (fun seed => indicator (ManySpend.ProgBad.Incons (DP v seed.simCoins dig seed.publicTape))) ≤
      epsC

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
variable (policy : Request → Prop)

/-- The failure of call `j`'s installation, read off the seek receipt `fr`, the
oracle `H` and the selected seed `sc` only. -/
def DropCore (j : Nat)
    (fr : PRun AspisRR.Public Request ManySpend.AttSampler.Wire Bytes State Unit
      (Cut AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit WalletStore WalletStore))
    (H : Bytes → State) (sc : S pivot g base words layout tower ext terminal queryPoint foldPoint) : Prop :=
  ∃ (r : Request) (dl : Bool)
    (nx : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j' o : Nat),
    fr.result = .selected () r dl nx st ss j j' o ∧ Allowed policy r ∧
    ((∃ z ∈ DP (adapterView variant available r.publicInput ss) sc.simCoins
        (effective fr.final.patches H r.publicInput.pubBytes) sc.publicTape,
        z.1 ∈ ManySpend.ProgBad.footprint
          ({fr.final with reads := (r.publicInput.pubBytes, Origin.simulator j .code) :: fr.final.reads} :
            OracleState Bytes State)) ∨
      ManySpend.ProgBad.Incons (DP (adapterView variant available r.publicInput ss) sc.simCoins
        (effective fr.final.patches H r.publicInput.pubBytes) sc.publicTape))

set_option hygiene false in
local notation "DC" => DropCore pivot g base words layout tower ext terminal queryPoint foldPoint
  earlyGuard traceGuard guard4 variant available policy

/-- For a FIXED seek receipt, averaging over the selected seed only. -/
theorem core_expect (wallet : Law PC50) (epsP epsC T : ℚ)
    (hP : SimPatchFresh pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 wallet epsP)
    (hC : SimPatchConsistent pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 wallet epsC)
    (hP0 : 0 ≤ epsP) (hC0 : 0 ≤ epsC) (j : Nat)
    (fr : PRun AspisRR.Public Request ManySpend.AttSampler.Wire Bytes State Unit
      (Cut AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit WalletStore WalletStore))
    (H : Bytes → State)
    (foot : ((ManySpend.ProgBad.footprint fr.final).length : ℚ) + 1 ≤ T) :
    expectation (SL wallet) (fun sc => indicator (DC j fr H sc)) ≤ T * epsP + epsC := by
  have hT : (0 : ℚ) ≤ T := le_trans (by positivity) foot
  cases hr : fr.result with
  | finished z =>
    have zero : ∀ sc, indicator (DC j fr H sc) = 0 := by
      intro sc
      unfold indicator
      rw [if_neg]
      rintro ⟨r, dl, nx, st, ss, j', o, h, _⟩
      rw [hr] at h
      cases h
    simp only [zero, expectation_const]
    exact add_nonneg (mul_nonneg hT hP0) hC0
  | selected c' r dl nx st ss i j' o =>
    let pts := fun sc : S pivot g base words layout tower ext terminal queryPoint foldPoint =>
      DP (adapterView variant available r.publicInput ss) sc.simCoins
        (effective fr.final.patches H r.publicInput.pubBytes) sc.publicTape
    let R := ManySpend.ProgBad.footprint
      ({fr.final with reads := (r.publicInput.pubBytes, Origin.simulator j .code) :: fr.final.reads} :
        OracleState Bytes State)
    have pt : ∀ sc, indicator (DC j fr H sc) ≤
        indicator (∃ z ∈ pts sc, z.1 ∈ R) + indicator (ManySpend.ProgBad.Incons (pts sc)) := by
      intro sc
      apply indicator_le_or
      rintro ⟨r', dl', nx', st', ss', j'', o', h, _, hcase⟩
      rw [hr] at h
      cases h
      exact hcase
    have hR : (R.length : ℚ) = ((ManySpend.ProgBad.footprint fr.final).length : ℚ) + 1 := by
      simp only [R, ManySpend.ProgBad.footprint, List.length_append, List.length_map, List.length_cons]
      push_cast
      ring
    calc expectation (SL wallet) (fun sc => indicator (DC j fr H sc))
        ≤ expectation (SL wallet) (fun sc =>
            indicator (∃ z ∈ pts sc, z.1 ∈ R) + indicator (ManySpend.ProgBad.Incons (pts sc))) :=
          expectation_mono _ _ _ pt
      _ = expectation (SL wallet) (fun sc => indicator (∃ z ∈ pts sc, z.1 ∈ R)) +
            expectation (SL wallet) (fun sc => indicator (ManySpend.ProgBad.Incons (pts sc))) := by
          unfold expectation
          exact listExpect_add _ _ _
      _ ≤ R.length * epsP + epsC := add_le_add (hP _ _ R) (hC _ _)
      _ ≤ T * epsP + epsC := by
          rw [hR]
          nlinarith

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
variable (family : Nat → Witness F)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
  (exposed : ManySpend.AttSampler.Wire → List Bytes)

set_option hygiene false in
local notation "RP" => ManySpend.AttProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

/-- The canonical installation of one simulated public call fails only by a
prior read/patch of a replay address, or by an inconsistent replay list. -/
theorem simPhase_drop (i : Nat) (r : Request) (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (s : OracleState Bytes State) (q : Bytes) (a : State) (out : PatchOutcome)
    (hm : Aux.patch i q a out ∈ auxOf ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H s).journal)
    (hne : out ≠ .installed) :
    (∃ z ∈ DP (adapterView variant available x st) sc.simCoins (effective s.patches H x.pubBytes) sc.publicTape,
        z.1 ∈ ManySpend.ProgBad.footprint
          ({s with reads := (x.pubBytes, Origin.simulator i .code) :: s.reads} : OracleState Bytes State)) ∨
      ManySpend.ProgBad.Incons
        (DP (adapterView variant available x st) sc.simCoins (effective s.patches H x.pubBytes) sc.publicTape) := by
  rw [simPhase_trace pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r x st sc cc] at hm
  cases hp : findPatch s.patches x.pubBytes with
  | none =>
    simp only [coalesce, PTrace.runFrom, auxOf, hp, aux_append, aux_map_inr, List.nil_append,
      List.append_nil] at hm
    exact ManySpend.ProgBad.install_drop_cases i _ _ q a out hm hne
  | some p =>
    simp only [coalesce, PTrace.runFrom, auxOf, hp, aux_append, aux_map_inr, List.singleton_append,
      List.append_nil, List.mem_cons, reduceCtorEq, false_or] at hm
    exact ManySpend.ProgBad.install_drop_cases i _ _ q a out hm hne

variable (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
  (S pivot g base words layout tower ext terminal queryPoint foldPoint))
  (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)

/-- Receipt of the seek to ordinal `j` under an ARBITRARY mode schedule. -/
def front (mode : Nat → World) (j : Nat) (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  (seek RP env mode j d C () (RP).base.initial (RP).base.simInitial 0 0 0).runFrom d.oracle OracleState.empty

set_option hygiene false in
local notation "FR" => front pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C

theorem simSafe_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    SafePatches PublicShape (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) := by
  intro family' i c r ss sc cc allowed
  cases c
  exact simulated_safe_of_valid pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r r.publicInput ss sc cc allowed.1

/-- The public simulator asks only the public anchor of an allowed request. -/
theorem simReads_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    ManySpend.ReadShape.ReadsOnly (fun _ q => PublicShape q)
      (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) := by
  intro family' i c r ss sc cc allowed
  cases c
  rw [simPhase_trace pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r]
  exact ⟨ManySpend2.AspisPublication.public_shape r.publicInput allowed.1, fun _ => trivial⟩

/-- Aspis instance, EVERY mode schedule: a read of a simulator phase (in
particular a self-read) is never answered from a patch. -/
theorem aspis_sim_read_never_patched (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    ∀ o q own, Aux.patchedRead o q own ∈ auxOf (canonicalExecution RP env mode () C d).journal →
      ∀ i ph, o ≠ .simulator i ph :=
  ManySpend.ProgBad.sim_read_never_patched RP env PublicShape (simSafe_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed)
    (simReads_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed) mode d C ()

/-- Every dropped patch of an ARBITRARY mode schedule is the installation
failure of one logged simulated call. -/
theorem drop_any (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (bad : ∃ k, DroppedPatch k (auxOf (canonicalExecution RP env mode () C d).journal)) :
    ∃ j, (∃ r x, Entry.event (.request j r x) ∈ entries (canonicalExecution RP env mode () C d).journal) ∧
      DC j (FR mode j d) d.oracle (d.simSamplerCoins j) := by
  obtain ⟨k, owner, q, a, out, hm, hne, _⟩ := bad
  obtain ⟨c', r, dl, nx, st, ss, j, o, hsel, hpart⟩ :=
    ManySpend.ProgBad.patch_localize RP env mode d C () owner q a out hm
  obtain ⟨_, hal, hphase⟩ := ManySpend.ProgBad.checked_patch RP _ d owner c' r st ss _ _ owner q a out hpart
  cases c'
  have hd := simPhase_drop pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed owner r r.publicInput ss
    (d.simSamplerCoins owner) (d.simCodeCoins owner) d.oracle _ q a out hphase hne
  exact ⟨owner, ⟨r, _, ManySpend.ProgBad.selected_request_entry RP env mode owner d C () () r dl nx st ss j o hsel⟩,
    r, dl, nx, st, ss, j, o, hsel, hal, hd⟩

/-- One ordinal, arbitrary mode: the campaign law's mass of call `j`'s failure. -/
theorem drop_mass (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (epsP epsC T : ℚ)
    (hP : SimPatchFresh pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsP)
    (hC : SimPatchConsistent pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsC)
    (hP0 : 0 ≤ epsP) (hC0 : 0 ≤ epsC) (mode : Nat → World)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)),
      ((ManySpend.ProgBad.footprint (FR mode j d).final).length : ℚ) + 1 ≤ T)
    (j : Fin n) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => DC j.val (FR mode j.val d) d.oracle (d.simSamplerCoins j.val)) ≤ T * epsP + epsC := by
  rw [law_selected pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet j]
  apply expectation_le_const
  intro table
  apply expectation_le_const
  intro other
  have hfront : ∀ sel, FR mode j.val (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table (replaceSeed other j sel)) =
      FR mode j.val (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table other) := by
    intro sel
    unfold front
    rw [ManySpend.ProgBad.seek_draw_congr RP env mode j.val
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table (replaceSeed other j sel))
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table other) rfl rfl
      (fun i hi => by
        have e := seedAt_replace_ne pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed other j sel i hi
        exact ⟨e, e, e, e⟩) C]
    rfl
  have hcoin : ∀ sel, (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table (replaceSeed other j sel)).simSamplerCoins j.val = sel :=
    fun sel => seedAt_replace_eq pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed other j sel
  have horacle : ∀ sel, (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table (replaceSeed other j sel)).oracle =
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table other).oracle := fun _ => rfl
  simp only [hfront, hcoin, horacle]
  exact core_expect pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy wallet epsP epsC T hP hC hP0 hC0 j.val _ _ (foot j.val _)

/-- ARBITRARY mode schedule, summed over every call ordinal: the mass of
"some call's patch is dropped" is at most n * (T * epsP + epsC). -/
theorem dropped_mass_any (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (epsP epsC T : ℚ)
    (hP : SimPatchFresh pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsP)
    (hC : SimPatchConsistent pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsC)
    (hP0 : 0 ≤ epsP) (hC0 : 0 ≤ epsC) (mode : Nat → World)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)),
      ((ManySpend.ProgBad.footprint (FR mode j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env mode () C d).journal → j < n) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => ∃ k, DroppedPatch k (auxOf (canonicalExecution RP env mode () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  calc _ ≤ (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
        (fun d => ∃ j ∈ Finset.range n, DC j (FR mode j d) d.oracle (d.simSamplerCoins j)) := by
        apply HonestCall.RevPublic.mass_mono
        intro d bad
        obtain ⟨j, ⟨r, x, he⟩, hcore⟩ := drop_any pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C mode d bad
        exact ⟨j, Finset.mem_range.mpr (horizon d j r x he), hcore⟩
    _ ≤ ∑ j ∈ Finset.range n, (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
        (fun d => DC j (FR mode j d) d.oracle (d.simSamplerCoins j)) :=
        HonestCall.RevPublic.mass_exists_finset _ _ _
    _ ≤ ∑ _j ∈ Finset.range n, (T * epsP + epsC) := by
        apply Finset.sum_le_sum
        intro j hj
        exact drop_mass pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C D n rest wallet epsP epsC T hP hC hP0 hC0 mode foot
          ⟨j, Finset.mem_range.mp hj⟩
    _ = n * (T * epsP + epsC) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Cutoff hybrid `m`, any ordinal `k`: ProgrammingBad equals DroppedPatch there. -/
theorem pb_mass (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (epsP epsC T : ℚ)
    (hP : SimPatchFresh pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsP)
    (hC : SimPatchConsistent pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsC)
    (hP0 : 0 ≤ epsP) (hC0 : 0 ≤ epsC) (m : Nat)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)),
      ((ManySpend.ProgBad.footprint (FR (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env (cutoff m) () C d).journal → j < n) (k : Nat) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => ProgrammingBad k (auxOf (canonicalExecution RP env (cutoff m) () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  refine le_trans (HonestCall.RevPublic.mass_mono _ _ _ ?_)
    (dropped_mass_any pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C D n rest wallet epsP epsC T hP hC hP0 hC0 (cutoff m) foot horizon)
  intro d bad
  exact ⟨k, (ManySpend.ProgBad.cutoff_pb_iff_dropped RP env PublicShape (simSafe_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed)
    (simReads_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed) m d C () k).mp bad⟩

/-- ALL-SIMULATED run (every call simulated), summed over calls:
mass of "some ordinal is ProgrammingBad" = mass of "some patch dropped"
(no ForeignPatchRead there) is at most n * (T * epsP + epsC). -/
theorem allsim_pb_mass (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (epsP epsC T : ℚ)
    (hP : SimPatchFresh pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsP)
    (hC : SimPatchConsistent pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 wallet epsC)
    (hP0 : 0 ≤ epsP) (hC0 : 0 ≤ epsC)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)),
      ((ManySpend.ProgBad.footprint (FR (fun _ => .simulated) j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env (fun _ => .simulated) () C d).journal → j < n) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => ∃ k, ProgrammingBad k (auxOf (canonicalExecution RP env (fun _ => .simulated) () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  refine le_trans (HonestCall.RevPublic.mass_mono _ _ _ ?_)
    (dropped_mass_any pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C D n rest wallet epsP epsC T hP hC hP0 hC0 (fun _ => .simulated) foot horizon)
  rintro d ⟨k, bad⟩
  exact ⟨k, (ManySpend.ProgBad.allsim_pb_iff_dropped RP env PublicShape (simSafe_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed)
    (simReads_public pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 variant available policy domain allocateWeights allocateEvaluation serialize family familyTyped familyValid allocation initial simInitial cost charges exposed) d C () k).mp bad⟩

end Simulator
end ManySpend.AttPublicCampaign
end
#print axioms ManySpend.AttPublicCampaign.core_expect
#print axioms ManySpend.AttPublicCampaign.simPhase_drop
#print axioms ManySpend.AttPublicCampaign.aspis_sim_read_never_patched
#print axioms ManySpend.AttPublicCampaign.drop_any
#print axioms ManySpend.AttPublicCampaign.dropped_mass_any
#print axioms ManySpend.AttPublicCampaign.allsim_pb_mass
#print axioms ManySpend.AttPublicCampaign.drop_mass
#print axioms ManySpend.AttPublicCampaign.pb_mass
