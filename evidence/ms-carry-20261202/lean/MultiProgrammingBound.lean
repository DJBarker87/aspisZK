import MultiProgrammingDrop

noncomputable section
open Classical
namespace ManySpend.MultiProg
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

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
local notation "Wire" => ManySpend2.AspisPublication.Publication
set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

open scoped BigOperators
open ManySpend.FiniteLaw ManySpend.CampaignSplice HonestCall.RevPublic
open ManySpend2.AspisPublication (PublicShape)
set_option hygiene false in
local notation "Ps" => MultiTable.protocols rows
set_option hygiene false in
local notation "WLaw" => PublicCampaign.walletLaw mu nu side.keys
set_option hygiene false in
local notation "epsP" => ManySpend.SimFresh.epsPProved
set_option hygiene false in
local notation "epsC" => ManySpend.SimCons.epsCProved


set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows
set_option hygiene false in
local notation "DP" => patches rows fallback serialize

variable (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit Seed)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
set_option hygiene false in
local notation "FR" => front rows fallback entry side initial simInitial cost charges serialize exposed env C
set_option hygiene false in
local notation "DC" => DropCore rows fallback entry serialize
/-- One ordinal, arbitrary mode: the campaign law's mass of call `j`'s failure. -/
theorem drop_mass (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest Ps)
    (T : ℚ)
    (mode : Nat → World)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (Seed)),
      ((ManySpend.ProgBad.footprint (FR mode j d).final).length : ℚ) + 1 ≤ T)
    (j : Fin n) :
    (MultiCampaign.law Ps D n rest WLaw).mass
      (fun d => DC j.val (FR mode j.val d) d.oracle (d.simSamplerCoins j.val)) ≤ T * epsP + epsC := by
  rw [MultiCampaign.law_selected Ps D n rest WLaw j]
  apply expectation_le_const
  intro table
  apply expectation_le_const
  intro other
  have hfront : ∀ sel, FR mode j.val (MultiCampaign.drawOf Ps D n rest table (replaceSeed other j sel)) =
      FR mode j.val (MultiCampaign.drawOf Ps D n rest table other) := by
    intro sel
    unfold front
    rw [ManySpend.ProgBad.seek_draw_congr RP env mode j.val
      (MultiCampaign.drawOf Ps D n rest table (replaceSeed other j sel))
      (MultiCampaign.drawOf Ps D n rest table other) rfl rfl
      (fun i hi => by
        have e := MultiCampaign.seedAt_replace_ne Ps n rest.tailSeed other j sel i hi
        exact ⟨e, e, e, e⟩) C]
    rfl
  have hcoin : ∀ sel, (MultiCampaign.drawOf Ps D n rest table (replaceSeed other j sel)).simSamplerCoins j.val = sel :=
    fun sel => MultiCampaign.seedAt_replace_eq Ps n rest.tailSeed other j sel
  have horacle : ∀ sel, (MultiCampaign.drawOf Ps D n rest table (replaceSeed other j sel)).oracle =
      (MultiCampaign.drawOf Ps D n rest table other).oracle := fun _ => rfl
  simp only [hfront, hcoin, horacle]
  exact core_expect rows fallback entry side serialize T j.val _ _ (foot j.val _)


/-- ARBITRARY mode schedule, summed over every call ordinal: the mass of
"some call's patch is dropped" is at most n * (T * epsP + epsC). -/
theorem dropped_mass_any (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest Ps)
    (T : ℚ)
    (mode : Nat → World)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (Seed)),
      ((ManySpend.ProgBad.footprint (FR mode j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env mode () C d).journal → j < n) :
    (MultiCampaign.law Ps D n rest WLaw).mass
      (fun d => ∃ k, DroppedPatch k (auxOf (canonicalExecution RP env mode () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  calc _ ≤ (MultiCampaign.law Ps D n rest WLaw).mass
        (fun d => ∃ j ∈ Finset.range n, DC j (FR mode j d) d.oracle (d.simSamplerCoins j)) := by
        apply HonestCall.RevPublic.mass_mono
        intro d bad
        obtain ⟨j, ⟨r, x, he⟩, hcore⟩ := drop_any rows fallback entry side initial simInitial cost charges serialize exposed env C mode d bad
        exact ⟨j, Finset.mem_range.mpr (horizon d j r x he), hcore⟩
    _ ≤ ∑ j ∈ Finset.range n, (MultiCampaign.law Ps D n rest WLaw).mass
        (fun d => DC j (FR mode j d) d.oracle (d.simSamplerCoins j)) :=
        HonestCall.RevPublic.mass_exists_finset _ _ _
    _ ≤ ∑ _j ∈ Finset.range n, (T * epsP + epsC) := by
        apply Finset.sum_le_sum
        intro j hj
        exact drop_mass rows fallback entry side initial simInitial cost charges serialize exposed env C D n rest T mode foot
          ⟨j, Finset.mem_range.mp hj⟩
    _ = n * (T * epsP + epsC) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Cutoff hybrid `m`, any ordinal `k`: ProgrammingBad equals DroppedPatch there. -/
theorem pb_mass (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest Ps)
    (T : ℚ)
    (m : Nat)
    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (Seed)),
      ((ManySpend.ProgBad.footprint (FR (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env (cutoff m) () C d).journal → j < n) (k : Nat) :
    (MultiCampaign.law Ps D n rest WLaw).mass
      (fun d => ProgrammingBad k (auxOf (canonicalExecution RP env (cutoff m) () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  refine le_trans (HonestCall.RevPublic.mass_mono _ _ _ ?_)
    (dropped_mass_any rows fallback entry side initial simInitial cost charges serialize exposed env C D n rest T (cutoff m) foot horizon)
  intro d bad
  exact ⟨k, (ManySpend.ProgBad.cutoff_pb_iff_dropped RP env PublicShape (simSafe_public rows fallback entry side initial simInitial cost charges serialize exposed)
    (simReads_public rows fallback entry side initial simInitial cost charges serialize exposed) m d C () k).mp bad⟩

/-- ALL-SIMULATED run (every call simulated), summed over calls:
mass of "some ordinal is ProgrammingBad" = mass of "some patch dropped"
(no ForeignPatchRead there) is at most n * (T * epsP + epsC). -/
theorem allsim_pb_mass (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest Ps)
    (T : ℚ)

    (foot : ∀ (j : Nat) (d : Draw Unit Bytes State (Seed)),
      ((ManySpend.ProgBad.footprint (FR (fun _ => .simulated) j d).final).length : ℚ) + 1 ≤ T)
    (horizon : ∀ d j r x, Entry.event (.request j r x) ∈
      entries (canonicalExecution RP env (fun _ => .simulated) () C d).journal → j < n) :
    (MultiCampaign.law Ps D n rest WLaw).mass
      (fun d => ∃ k, ProgrammingBad k (auxOf (canonicalExecution RP env (fun _ => .simulated) () C d).journal)) ≤
        n * (T * epsP + epsC) := by
  refine le_trans (HonestCall.RevPublic.mass_mono _ _ _ ?_)
    (dropped_mass_any rows fallback entry side initial simInitial cost charges serialize exposed env C D n rest T (fun _ => .simulated) foot horizon)
  rintro d ⟨k, bad⟩
  exact ⟨k, (ManySpend.ProgBad.allsim_pb_iff_dropped RP env PublicShape (simSafe_public rows fallback entry side initial simInitial cost charges serialize exposed)
    (simReads_public rows fallback entry side initial simInitial cost charges serialize exposed) d C () k).mp bad⟩

end ManySpend.MultiProg
end
#print axioms ManySpend.MultiProg.drop_mass
#print axioms ManySpend.MultiProg.dropped_mass_any
#print axioms ManySpend.MultiProg.pb_mass
#print axioms ManySpend.MultiProg.allsim_pb_mass
