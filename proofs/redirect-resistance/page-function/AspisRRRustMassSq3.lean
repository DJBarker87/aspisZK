import AspisRRRustMassSq2
import AspisRRRustMassCover
import AspisRRRustJoinFinal

/-! Step 4 of job rg5: link the closed rare-event union bound of
`AspisRRRustMassSq2` to `DisagreeSym`, `CollEvent`, `CircleEvent`, and the
final Rust-verifier redirect-resistance theorems of `AspisRRRustJoinFinal`.

Key results:
1. `allModelReads_eq_logReads_realLog`: `allModelReads` is definitionally
   `logReads (realLog ... (toModel ...) d)`.
2. `collEventN_or_circleEvent_imp_coll_or_circleStepHit` and
   `disagreeSym_imp_coll_or_circleStepHit`: deterministic containment on every
   draw `d`, bounding the UNION event directly without double-counting `Coll`.
3. `collEvent_or_circleEvent_mass_le`:
   `lawB.mass (CollEvent ∨ CircleEvent) ≤ (work + submissions + calls) / 2^101`.
4. `disagreeSym_mass_le_rust`:
   `lawB.mass (DisagreeSym ...) ≤ (work + submissions + calls) / 2^101`.
5. `redirect_resistance_rust_table_closed_of_dom` and
   `redirect_resistance_rust_table_compiled_closed_of_dom`:
   final Rust-verifier redirect-resistance theorems with `epsColl + epsCircle`
   eliminated and replaced by `(work + submissions + calls) / 2^101` (total
   concrete error `2 * (work + submissions + calls) / 2^101`).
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
open AspisR1.LiteralByteProtocol (Decoder)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisBlitzRustBad (circlePointsCoincideCtx)
open AspisRR.TableEnv AspisRR.Table AspisRR.TableGlue
open AspisRR.RealCoupling AspisRR.RealStatement AspisRR.RealDeliveredB AspisRR.RealWitnessGame
open AspisRR.RealKSBridge (verifyI RelS)
open AspisRR.RealAssemble AspisRR.BlitzAll7 AspisRR.FixD AspisRR.FixE
open AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin
open HonestCall HonestCall.Rev2
open ManySpend
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P (PC50 CoinCoord50)

/-! ### 1. Exact identity `allModelReads = logReads (realLog ...)` and mass monotonicity -/

theorem oracleTable_eq_logReads {Public Request Publication Ctx : Type}
    (log : HonestCall.Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Ctx)) :
    HonestCall.oracleTable log = logReads log := by
  induction log with
  | nil => rfl
  | cons e tl ih =>
    cases e with
    | read o q a => exact congrArg ((q, a) :: ·) ih
    | event ev => exact ih

theorem allModelReads_eq_logReads_realLog
    {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample Sub : Type}
    (RP : ProgProvider Secrets Public Witness Request RplWire Bytes State Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness RplWire Bytes State Ctx Seed)
    (pubOf : Sub → RplWire) (adm : Sub → Bool)
    (c : Ctx)
    (C : CtxCampaign Public Request RplWire Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) :
    allModelReads RP.base Env pubOf adm c C d =
      logReads (realLog RP Env c (toModel (Witness := Witness) pubOf adm C) d) :=
  oracleTable_eq_logReads _

private theorem law_mass_mono {T : Type} (law : HonestCall.Law T) (A B : T → Prop)
    (h : ∀ x, A x → B x) : law.mass A ≤ law.mass B := by
  have h1 := law_mass_union_of_imp law A B (fun _ => False) (fun x hx => Or.inl (h x hx))
  have h0 : law.mass (fun _ => False) = 0 := law_mass_eq_zero_of_false law _ (fun _ => id)
  linarith

/-! ### 2. Draw-by-draw deterministic union containment -/

section DeterministicLink

variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

theorem circleEvent_imp_coll_or_circleStepHit
    (P : Provider Secrets Public Witness Request RplWire Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness RplWire Bytes State Ctx Seed)
    (D : Decoder) (d0 : Input)
    (hver : ∀ p, E.verify p = verifyI D (ManySpend.RplPrem.toInput rustParser p))
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request RplWire EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hN : (allModelReads P E (pubOf d0) adm c C d).length ≤ N)
    (hCirc : CircleEvent P E d0 c C d) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (allModelReads P E (pubOf d0) adm c C d, ()) ∨
    CircleStepHit (allModelReads P E (pubOf d0) adm c C d) := by
  rcases hCirc with ⟨s, hmem, _hadm, hcoinc⟩
  rcases modelSubs_mem_decompose P E (pubOf d0) adm d C c P.initial P.simInitial 0 0 0 s true hmem
    with ⟨_hv, pre, suf, hlog⟩
  rw [hver (pubOf d0 s)] at hlog
  have hall_eq : allModelReads P E (pubOf d0) adm c C d =
      pre ++ (progRun d.oracle (verifyI D (rustInput d0 s))).2 ++ suf := hlog
  have hcons : ∀ av ∈ allModelReads P E (pubOf d0) adm c C d, av.2 = d.oracle av.1 :=
    fun av hav => oracleTable_trace_run_consistent d.oracle _ av hav
  have hsub : ∀ av ∈ (progRun d.oracle (verifyI D (rustInput d0 s))).2,
      av ∈ allModelReads P E (pubOf d0) adm c C d := by
    intro av hav
    rw [hall_eq]
    exact List.mem_append_left suf (List.mem_append_right pre hav)
  exact circlePointsCoincide_cover_len D d0 s d.oracle
    (allModelReads P E (pubOf d0) adm c C d) N hcons hN hsub hcoinc

theorem collEventN_or_circleEvent_imp_coll_or_circleStepHit
    (P : Provider Secrets Public Witness Request RplWire Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness RplWire Bytes State Ctx Seed)
    (D : Decoder) (d0 : Input)
    (hver : ∀ p, E.verify p = verifyI D (ManySpend.RplPrem.toInput rustParser p))
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request RplWire EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hN : (allModelReads P E (pubOf d0) adm c C d).length ≤ N)
    (h : CollEventN P E (pubOf d0) adm N c C d ∨ CircleEvent P E d0 c C d) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (allModelReads P E (pubOf d0) adm c C d, ()) ∨
    CircleStepHit (allModelReads P E (pubOf d0) adm c C d) := by
  rcases h with hcoll | hcirc
  · exact Or.inl hcoll
  · exact circleEvent_imp_coll_or_circleStepHit P E D d0 hver N c C d hN hcirc

theorem disagreeSym_imp_coll_or_circleStepHit
    (P : Provider Secrets Public Witness Request RplWire Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness RplWire Bytes State Ctx Seed)
    (D : Decoder) (d0 : Input)
    (hver : ∀ p, E.verify p = verifyI D (ManySpend.RplPrem.toInput rustParser p))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request RplWire EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hN : (allModelReads P E (pubOf d0) adm c C d).length ≤ N)
    (hDis : DisagreeSym P E (pubOf d0) adm rustVerdict c C d) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (allModelReads P E (pubOf d0) adm c C d, ()) ∨
    CircleStepHit (allModelReads P E (pubOf d0) adm c C d) :=
  collEventN_or_circleEvent_imp_coll_or_circleStepHit P E D d0 hver N c C d hN
    (disagreeSym_imp_collEventN_or_circle P E D d0 hver ContractNe ContractMap ContractAny
      ContractUnwrap ContractReserve ContractClone hBox N c C d hN hDis)

end DeterministicLink

/-! ### 3. Closed mass bounds for `CollEvent ∨ CircleEvent`, `DisagreeSym`, and final Rust theorems -/

section ClosedMass

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

private theorem allModelReads_len_le_realNtot
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 : Input) (b : HonestCall.Budget)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (hC : CtxInClass b C)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    (allModelReads RP.base Env (pubOf d0) adm () C d).length ≤ realNtot b := by
  dsimp only
  have h1 := realProg_reads_le rows fallback entry side initial simInitial cost charges
    serialize exposed D rustParser b
    (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
    (inClass_toModel (pubOf d0) adm b C hC) d d.oracle
  rw [eval_realProg_reads] at h1
  rw [allModelReads_eq_logReads_realLog
    (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
    (modelEnvT (F := F) (MultiTable.Seed rows) D rustParser) (pubOf d0) adm () C d]
  exact h1

/-- Direct union mass bound for `CollEvent ∨ CircleEvent` on any `CtxCampaign`
in `CtxInClass b` (bounds the union directly without double-counting `Coll`). -/
theorem collEvent_or_circleEvent_mass_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d =>
      CollEvent RP.base Env (pubOf d0) adm () C d ∨
      CircleEvent RP.base Env d0 () C d) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  let C' := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C
  have hmono : lawB.mass (fun d =>
      CollEvent RP.base Env (pubOf d0) adm () C d ∨ CircleEvent RP.base Env d0 () C d) ≤
      lawB.mass (fun d =>
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
          (logReads (realLog RP Env () C' d), ()) ∨
        CircleStepHit (logReads (realLog RP Env () C' d))) := by
    apply law_mass_mono
    intro d hd
    have hlen := allModelReads_len_le_realNtot rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 b C hC d
    have hN : CollEventN RP.base Env (pubOf d0) adm (realNtot b) () C d ∨
        CircleEvent RP.base Env d0 () C d :=
      hd.imp (collEvent_imp_collEventN RP.base Env (pubOf d0) adm (realNtot b) () C d hlen) id
    rw [← allModelReads_eq_logReads_realLog RP Env (pubOf d0) adm () C d]
    exact collEventN_or_circleEvent_imp_coll_or_circleStepHit RP.base Env D d0
      (modelEnvT_hver (F := F) (MultiTable.Seed rows) D rustParser)
      (realNtot b) () C d hlen hN
  exact le_trans hmono
    (real_rare_union_mass_toModel rows fallback entry side initial simInitial cost charges
      serialize exposed D rustParser pad rest b dom (pubOf d0) adm C hw hs hc hC hdom)

/-- Closed mass bound for `DisagreeSym` under the Rust verdict and six library rows:
`lawB.mass (DisagreeSym ...) ≤ (work + submissions + calls) / 2^101`.
Directly replaces `epsColl + epsCircle` in `AspisRRRustJoinFinal`. -/
theorem disagreeSym_mass_le_rust
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (DisagreeSym RP.base Env (pubOf d0) adm rustVerdict () C) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  let C' := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C
  have hmono : lawB.mass (DisagreeSym RP.base Env (pubOf d0) adm rustVerdict () C) ≤
      lawB.mass (fun d =>
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
          (logReads (realLog RP Env () C' d), ()) ∨
        CircleStepHit (logReads (realLog RP Env () C' d))) := by
    apply law_mass_mono
    intro d hDis
    have hlen := allModelReads_len_le_realNtot rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 b C hC d
    rw [← allModelReads_eq_logReads_realLog RP Env (pubOf d0) adm () C d]
    exact disagreeSym_imp_coll_or_circleStepHit RP.base Env D d0
      (modelEnvT_hver (F := F) (MultiTable.Seed rows) D rustParser)
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hBox (realNtot b) () C d hlen hDis
  exact le_trans hmono
    (real_rare_union_mass_toModel rows fallback entry side initial simInitial cost charges
      serialize exposed D rustParser pad rest b dom (pubOf d0) adm C hw hs hc hC hdom)

/-- Closed abstract-table redirect-resistance theorem for the real Rust verifier
(`rustVerdict`, `adm`, `pubOf d0`, `rustParser`) WITHOUT `hA`, WITHOUT `ClaimsBoxOK`,
and WITHOUT unresolved `epsColl`/`epsCircle` terms: total concrete error is
`2 * (work + submissions + calls) / 2^101`. -/
theorem redirect_resistance_rust_table_closed_of_dom
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) ≤
      2 * (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101) +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
            (extPub (ManySpend.RplPrem.toInput rustParser) D c))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  by_cases hBox : ClaimsBoxOK
  · have hSym := redirect_resistance_rust_table_sym_of_dom rows fallback entry side
      initial simInitial cost charges serialize exposed D rustParser pad x0 rest b dom
      (pubOf d0) adm rustVerdict C distinct hrowsTag hpos hw hs hc hm hinit hC hdom
    have hDis := disagreeSym_mass_le_rust rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 pad rest b dom C
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hBox hw hs hc hC hdom
    dsimp only at hSym hDis
    linarith
  · have hzero : lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) = 0 :=
      law_mass_eq_zero_of_false lawB _ (fun d =>
        not_redirectContract_ctxRealLog_of_false RP.base realSourceParser
          Env.contextStep (pubOf d0) rustVerdict () C d
          (fun s => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox s d.oracle))
    have hModel := redirect_resistance_table_of_dom rows fallback entry side
      initial simInitial cost charges serialize exposed D rustParser pad x0 rest b dom
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
      distinct hrowsTag hpos hw hs hc hm hinit (inClass_toModel (pubOf d0) adm b C hC) hdom
    have hModelNN : 0 ≤ lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) d)) :=
      law_mass_nonneg lawB _
    have hErrNN : (0 : ℚ) ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
      positivity
    linarith

end ClosedMass

section CompiledTableClosed

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.OnePayment.AllPay
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Closed compiled-table redirect-resistance theorem for the real Rust verifier
WITHOUT `hA`, WITHOUT `ClaimsBoxOK`, and WITHOUT `epsColl`/`epsCircle`. -/
theorem redirect_resistance_rust_table_compiled_closed_of_dom
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = mu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : CtxInClass b C)
    (hdom : rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base Env.contextStep (pubOf d0) rustVerdict () C d)) ≤
      2 * (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101) +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
            (extPub (ManySpend.RplPrem.toInput rustParser) D c))) :=
  redirect_resistance_rust_table_closed_of_dom (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 rest b dom C
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

end CompiledTableClosed

#check @allModelReads_eq_logReads_realLog
#check @collEvent_or_circleEvent_mass_le
#check @disagreeSym_mass_le_rust
#check @redirect_resistance_rust_table_closed_of_dom
#check @redirect_resistance_rust_table_compiled_closed_of_dom

#print axioms allModelReads_eq_logReads_realLog
#print axioms collEvent_or_circleEvent_mass_le
#print axioms disagreeSym_mass_le_rust
#print axioms redirect_resistance_rust_table_closed_of_dom
#print axioms redirect_resistance_rust_table_compiled_closed_of_dom

end AspisRRRustMass
end
