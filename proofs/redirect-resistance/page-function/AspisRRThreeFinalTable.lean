import AspisWXRrFinalM2Core
import AspisRRRustMassSq3
import AspisRROwnFreeLaw

/-!
# AspisRRThreeFinalTable: Closed abstract-table redirect-resistance theorem

Combines:
- A: `AspisWX.redirect_resistance_table_of_dom_first` (single dominating extractor `X'`,
  `witnessAdversaryFirst`),
- B: `AspisRR.RustJoin` (`rustVerdict`, `adm`, `pubOf d0`, `rustParser`, without `hA` and
  without `ClaimsBoxOK`, via `rust_redirect_mass_le_model_add_disagreeSym`),
- rg5: `AspisRRRustMass.disagreeSym_mass_le_rust` (`mass(DisagreeSym) ≤ (work+submissions+calls)/2^101`),
- C: `AspisRROwnFree.own_redirect_mass_le_of_inline_bound` (gate-free `OwnCampaign`,
  arbitrary `own`, in `OwnInClass own b`).

Total concrete error is `(work + submissions + calls) / 2^100` with no `RareEventsMassBound`,
no `epsColl`, and no `epsCircle`.
-/

namespace AspisRRThreeFinal

open Classical
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.PublicCut ManySpend.PrefixCandidates
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.Rpl.Openings ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzBoundary AspisRR.BlitzEvent
open AspisRR.Table AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Closed abstract-table redirect-resistance theorem for `CtxCampaign` with the real Rust
verifier (`rustVerdict`, `adm`, `pubOf d0`, `rustParser`), without `hA` and without
`ClaimsBoxOK`, using the single dominating extractor `X'` and `witnessAdversaryFirst`, with
total concrete error `(work + submissions + calls) / 2^100`. -/
theorem redirect_resistance_rust_table_final_first_of_dom
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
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
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ctxRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) X') := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  have hModel := redirect_resistance_table_of_dom_first rows fallback entry side
    initial simInitial cost charges serialize exposed D rustParser pad x0 X' hDom rest b dom
    (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C)
    distinct hrowsTag hpos hw hs hc hm hinit (inClass_toModel (pubOf d0) adm b C hC) hdom
  have hHalf :
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 =
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 := by ring
  by_cases hBox : ClaimsBoxOK
  · have hInert := multiTable_observeInert rows fallback entry side initial simInitial cost charges serialize exposed
    have hCouple := rust_redirect_mass_le_model_add_disagreeSym RP.base hInert Env realSourceParser
      (pubOf d0) adm rustVerdict () C lawB
    have hDis := disagreeSym_mass_le_rust rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 pad rest b dom C
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hBox hw hs hc hC hdom
    dsimp only [realLog] at hModel
    dsimp only at hDis
    linarith
  · have hzero : lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ctxRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict () C d)) = 0 :=
      law_mass_eq_zero_of_false lawB _ (fun d =>
        not_redirectContract_ctxRealLog_of_false RP.base realSourceParser
          (fun _ _ => ()) (pubOf d0) rustVerdict () C d
          (fun s => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox s d.oracle))
    have hModelNN : 0 ≤ lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm C) d)) :=
      law_mass_nonneg lawB _
    have hErrNN : (0 : ℚ) ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
      positivity
    linarith

/-- Closed abstract-table redirect-resistance theorem for gate-free `OwnCampaign` with the
real Rust verifier (`rustVerdict`), single dominating extractor `X'` (`witnessAdversaryFirst`),
and total concrete error `(work + submissions + calls) / 2^100` at any carrier `dom ⊇ rrTableCarrier`. -/
theorem redirect_resistance_final_table_of_dom
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod X') := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  exact own_redirect_mass_le_of_inline_bound RP.base realSourceParser (fun _ _ => ())
    (pubOf d0) rustVerdict own b () C lawB _ hC (fun hctx =>
      redirect_resistance_rust_table_final_first_of_dom rows fallback entry side
        initial simInitial cost charges serialize exposed D d0 pad x0 X' hDom rest b dom
        (inlineFree (fun _ _ => ()) own C () 0)
        ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
        distinct hrowsTag hpos hw hs hc hm hinit hctx hdom)

/-- Closed abstract-table redirect-resistance theorem at the canonical carrier `rrTableCarrier`. -/
theorem redirect_resistance_final_table
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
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
    (hC : OwnInClass own b C) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
    let dom := rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b Cmod
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
        (witnessAdversaryFirst RPL Env realSourceParser () x0 Cmod X') :=
  redirect_resistance_final_table_of_dom rows fallback entry side
    initial simInitial cost charges serialize exposed D d0 pad x0 X' hDom rest own b
    (rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)))
    C ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hpos hw hs hc hm hinit hC (Finset.Subset.refl _)

#check @redirect_resistance_rust_table_final_first_of_dom
#check @redirect_resistance_final_table_of_dom
#check @redirect_resistance_final_table

#print axioms redirect_resistance_rust_table_final_first_of_dom
#print axioms redirect_resistance_final_table_of_dom
#print axioms redirect_resistance_final_table

end AspisRRThreeFinal
