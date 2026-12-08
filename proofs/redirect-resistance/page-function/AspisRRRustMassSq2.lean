import AspisRRRustMassSq1
import AspisRRRustMassNum
import AspisRRRustGameModel

/-! Step 3 of job rg5: squeeze-query count bound for a whole real campaign in
`InClass b` (`squeezeCount ≤ work + calls * 928 + submissions * 1111`), and the
closed union mass bound:
`lawB.mass (Coll ∨ CircleStepHit) ≤ (work + submissions + calls) / 2^101`
for both `InClass b` campaigns and `toModel` of `CtxInClass b` campaigns, with
no hypothesis left except class membership, budget limits, and carrier `hdom`.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRRRustMass

open Classical V1Close
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisBlitzRustBad (circleCeiling)
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RealCoupling (progRun)
open AspisRR.RealStatement (realLog)
open AspisRREnv (InClass CampBounded ProgReadsBounded verifyI_reads_le_1111)
open AspisRR.RustGame (CtxCampaign CtxInClass toModel inClass_toModel)
open HonestCall HonestCall.Rev2
open ManySpend
open ManySpend.Capacity (providerReadCap)
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 (rrTableCarrier)
open PTOP.AspisPrivacyCertificate50P (PC50 CoinCoord50)

section RealCampaignSqueeze

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Squeeze-query cap for a real campaign in `InClass b` using
`MultiTable.provider` (`providerSqueezeCap = 928` squeeze reads per honest call)
and `modelEnvT` (`≤ 1111` reads per submission). -/
def realNsq (b : HonestCall.Budget) : Nat :=
  b.work + b.calls * providerSqueezeCap + b.submissions * 1111

private theorem progReadsBounded_squeeze {O : Type} (H : Bytes → State) :
    ∀ (q : Nat) (p : HonestCall.Program Bytes State O),
      ProgReadsBounded q p → squeezeCount (progRun H p).2 ≤ q := by
  intro q p h
  induction p generalizing q with
  | done o => simp [progRun, squeezeCount]
  | ask a next ih =>
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      simp only [progRun, squeezeCount_cons]
      have := ih (H a) q' (h (H a))
      split_ifs <;> omega

private theorem multiTable_checkedCall_real_squeeze
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State)
    (i : Nat) (c : Unit) (r : ManySpend.Request) (st ss : WalletStore) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    squeezeCount (logReads ((checkedCall RP.base .real d i c r st ss).run H).2) ≤
      providerSqueezeCap := by
  cases c
  dsimp only [checkedCall]
  split_ifs
  · simp only [Trace.run, logReads, List.filterMap_cons]
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    have hb1 := trace_bind_reads H (phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i () r
      (RP.base.publicOf d.family () r) st (d.samplerCoins i) (d.codeCoins i)) (fun z => .done (z.1, z.2, ss))
    rw [hb1.1, Trace.run, List.append_nil]
    simp only [phaseCall, Trace.run, List.filterMap_cons]
    have hb2 := trace_bind_reads H
      (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := RplWire) (Ctx := Unit) (.sampler i)
        ((RP.base.honest d.family).sampler i () r (RP.base.publicOf d.family () r) st (d.samplerCoins i)))
      (fun z => .mark (.codeStarts i) (HonestCall.lift (Public := AspisRR.Public)
        (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit) (.code i)
        ((RP.base.honest d.family).code i () r (RP.base.publicOf d.family () r) z.1 z.2 (d.codeCoins i))))
    rw [hb2.1]
    change squeezeCount (logReads (_ ++ _)) ≤ providerSqueezeCap
    rw [logReads_append, squeezeCount_append]
    have hsamp : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := RplWire) (Ctx := Unit) (.sampler i)
        (.done ((d.samplerCoins i).realCoins, st))).run H) =
        (((d.samplerCoins i).realCoins, st), []) := rfl
    simp only [RP, MultiTable.provider, HonestCall.Provider.honest, hsamp]
    rw [show logReads [] = [] from rfl, squeezeCount_nil, Nat.zero_add]
    simp only [Trace.run]
    change squeezeCount (logReads ((Trace.run H (HonestCall.lift (Public := AspisRR.Public)
      (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit) (.code i) _)).2)) ≤
      providerSqueezeCap
    erw [ManySpend.PublicProvider.nativeCode_run]
    have hmap : ∀ (l : List (Bytes × State)),
        logReads (l.map (fun qa => HonestCall.Entry.read (Public := AspisRR.Public)
          (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
          (.code i) qa.1 qa.2)) = l := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih => simp [logReads, ih]
    rw [hmap]
    exact native_squeeze_envelope H _ st.nonces
  · simp [Trace.run, logReads, squeezeCount]

private theorem game_real_squeeze_le_campBounded
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    ∀ q k n c st ss i j o, CampBounded q k n C →
      squeezeCount (logReads ((game RP.base Env .real d C c st ss i j o).run H).2) ≤
        q + n * providerSqueezeCap + k * 1111 := by
  dsimp only
  induction C with
  | stop b =>
    intro q k n c st ss i j o _
    simp [game, Trace.run, logReads, squeezeCount]
  | ask q0 next ih =>
    intro q k n c st ss i j o h
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      simp only [game, Trace.run]
      rw [show logReads (.read .requester q0 (H q0) :: _) = (q0, H q0) :: logReads _ from rfl]
      rw [squeezeCount_cons]
      exact le_trans
        (Nat.add_le_add (show (if isSqueezeQuery q0 then 1 else 0) ≤ 1 by split_ifs <;> omega)
          (ih (H q0) q' k n c _ _ i j o (h (H q0))))
        (by omega)
  | call r deliver next ih =>
    intro q k n c st ss i j o h
    cases n with
    | zero => exact False.elim h
    | succ n' =>
      simp only [game]
      rw [(trace_bind_reads H _ _).1, logReads_append, squeezeCount_append]
      have hc := multiTable_checkedCall_real_squeeze rows fallback entry side initial simInitial
        cost charges serialize exposed d H i c r st ss
      dsimp only at hc
      simp only [Trace.run]
      rw [logReads_event]
      set z := (checkedCall (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base .real d i c r st ss).run H
      have hrec := ih (if deliver then some z.1.1 else none) q k n' c z.1.2.1 z.1.2.2
        (i + 1) j o (h (if deliver then some z.1.1 else none))
      have hmul : (n' + 1) * providerSqueezeCap = providerSqueezeCap + n' * providerSqueezeCap := by ring
      exact le_trans (Nat.add_le_add hc hrec) (by omega)
  | prove x w next _ =>
    intro q k n c st ss i j o h
    exact False.elim h
  | submit code next ih =>
    intro q k n c st ss i j o h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      obtain ⟨q1, q2, hq12, hcode, hnext⟩ := h
      simp only [game]
      rw [(trace_bind_reads H _ _).1, logReads_append, squeezeCount_append]
      set z1 := (external (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base .requester code st ss).run H
      have h1 := external_reads (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base H .requester code st ss
      rw [h1.1]
      have hsq1 : squeezeCount (progRun H code).2 ≤ q1 := progReadsBounded_squeeze H q1 code hcode
      rw [(trace_bind_reads H _ _).1, logReads_append, squeezeCount_append]
      set z2 := (external (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base (.verifier j)
        ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1) z1.1.2.1 z1.1.2.2).run H
      have h2 := external_reads (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base H (.verifier j)
        ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1) z1.1.2.1 z1.1.2.2
      rw [h2.1]
      have hsq2 : squeezeCount (progRun H ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1)).2 ≤ 1111 :=
        le_trans (squeezeCount_le_length _) (verifyI_reads_le_1111 D (ManySpend.RplPrem.toInput parse z1.1.1) H)
      simp only [Trace.run]
      rw [logReads_event]
      have hrec := ih z2.1.1 q2 k' n c z2.1.2.1 z2.1.2.2 i (j + 1) o (hnext z2.1.1)
      have hmul : (k' + 1) * 1111 = 1111 + k' * 1111 := by ring
      exact le_trans (Nat.add_le_add hsq1 (Nat.add_le_add hsq2 hrec)) (by omega)
  | advance proposed next ih =>
    intro q k n c st ss i j o h
    simp only [game, Trace.run, logReads, List.filterMap_cons]
    exact ih q k n _ st ss i j o h

/-- Every real run of a campaign `C ∈ InClass b` makes at most
`realNsq b = b.work + b.calls * 928 + b.submissions * 1111` squeeze queries,
for every draw `d` and oracle `H`. -/
theorem realLog_squeeze_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    squeezeCount (logReads (realLog RP Env () C { d with oracle := H })) ≤ realNsq b := by
  dsimp only [realLog, execution, realNsq]
  exact game_real_squeeze_le_campBounded rows fallback entry side initial simInitial cost charges
    serialize exposed D parse { d with oracle := H } H C b.work b.submissions b.calls ()
    initial simInitial 0 0 0 hC

/-- Closed union rare-event bound for any real campaign `C ∈ InClass b`:
`lawB.mass (Coll ∨ CircleStepHit) ≤ (work + submissions + calls) / 2^101`,
with no hypothesis left except `InClass b C`, the budget limits, and `hdom`. -/
theorem real_rare_union_mass_closed
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b) (logReads (realLog RP Env () C d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C d))) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  dsimp only
  have hsq := real_rare_union_mass_sq rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad rest b dom C hC hdom (realNsq b)
    (fun d _ H => realLog_squeeze_le rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b C hC d H)
  have hnum := rare_events_num_sq b.work b.submissions b.calls providerSqueezeCap hw hs hc
    providerSqueezeCap_le_4000000
  dsimp only at hsq hnum
  exact le_trans hsq hnum

/-- Closed union rare-event bound for the real run of `toModel pubOf adm C`
for any `CtxCampaign` `C ∈ CtxInClass b`. -/
theorem real_rare_union_mass_toModel {Sub : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (pubOf : Sub → RplWire) (adm : Sub → Bool)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire Sub Bytes State Unit)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b (toModel (Witness := ManySpend.Witness F) pubOf adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    let C' := toModel (Witness := ManySpend.Witness F) pubOf adm C
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b) (logReads (realLog RP Env () C' d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C' d))) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 :=
  real_rare_union_mass_closed rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad rest b dom
    (toModel (Witness := ManySpend.Witness F) pubOf adm C) hw hs hc
    (inClass_toModel pubOf adm b C hC) hdom

end RealCampaignSqueeze

#check @realLog_squeeze_le
#check @real_rare_union_mass_closed
#check @real_rare_union_mass_toModel
#print axioms realLog_squeeze_le
#print axioms real_rare_union_mass_closed
#print axioms real_rare_union_mass_toModel

end AspisRRRustMass
end
