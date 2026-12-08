import AspisRRAuxAvgDom
import AspisRRFastDecFinal

/-! Averaged-public compiled-schedule redirect-resistance theorems with arbitrary public side data
`aux : I → Aux` and fast randomised extractor `extFast (ManySpend.RplPrem.toInput rustParser) D interp hok`
for an arbitrary interpolation backend `interp` satisfying `InterpOK interp`. Total concrete error
is `(work + submissions + calls) / 2^100 + 1 / 2^126`, plus the mean over `Bank.Coins` of the
witness advantage term for one adversary `A c' (pd, aux)`. -/

namespace AspisRRAux

open AspisRRFastDec
open Classical V1Close
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisRRAvgDom

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section CompiledAvgAuxFastDec

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with arbitrary public
side data `aux : I → Aux`, gate-free `OwnCampaign`, real Rust verifier (`rustVerdict`), and
fast randomised extractor `extFast ... interp hok` fixed before the draw `Phi`, at any carrier
`dom ⊇ tableUnionCarrier`. Total concrete error `(work + submissions + calls) / 2^100 + 1 / 2^126`. -/
theorem redirect_resistance_final_averaged_public_aux_of_dom_fastDec
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = mu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = nu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (hdom : tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd : I → NonemptyPublicSchedule × Aux := fun k => (pdOfCompiled sched hnonempty k, aux k)
        let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.1.length (pd i').1.2)
          (fixedEntry (pd i').1.1.length (pd i').1.2)
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1.1 (pd i').2) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1.1 (pd i').2) (camp (pd i').1.1 (pd i').2) () 0))
      else ∅) ⊆ dom) :
    let camp' : List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs a) (camp xs a) () 0)
    let A : Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1.1)) :=
      fun c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧
            (pdOfCompiled sched hnonempty j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pdOfCompiled sched hnonempty j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
                (fun p => p.1.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
                (fun p => pubInOfSchedule p.1.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (fun k => (pdOfCompiled sched hnonempty k, aux k))
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (fun k => (pdOfCompiled sched hnonempty k, aux k))
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1 (aux i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1 (aux i)) ()
            (camp (pdOfCompiled sched hnonempty i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
    mean (fun c' : Bank.Coins =>
      tableLawExp Phi (fun i =>
        if hi : i ∈ Phi.weights.map Prod.fst then
          let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (fun k => (pdOfCompiled sched hnonempty k, aux k))
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i
          let RPL := MultiRpl.provider rows
            (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
            initial simInitial cost charges serialize exposed
          let wallet := PublicCampaign.walletLaw mu nu
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
          let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
            (rest (pdOfCompiled sched hnonempty i).1 (aux i)) wallet
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A c' (pdOfCompiled sched hnonempty i, aux i))
        else 0)) :=
  redirect_resistance_final_averaged_public_aux_of_avgDom Phi sched hnonempty aux
    earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D d0 pad x0
    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
    (1 / (2 : ℚ) ^ 126) (by positivity)
    (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
    rest own b dom camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC hdom

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with arbitrary public
side data `aux : I → Aux` and `extFast ... interp hok` at the canonical union carrier
`tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_aux_fastDec
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWire))
    (b : HonestCall.Budget)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWire EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = mu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = nu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd : I → NonemptyPublicSchedule × Aux := fun k => (pdOfCompiled sched hnonempty k, aux k)
        let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.1.length (pd i').1.2)
          (fixedEntry (pd i').1.1.length (pd i').1.2)
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1.1 (pd i').2) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1.1 (pd i').2) (camp (pd i').1.1 (pd i').2) () 0))
      else ∅)
    let camp' : List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs a) (camp xs a) () 0)
    let A : Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1.1)) :=
      fun c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧
            (pdOfCompiled sched hnonempty j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pdOfCompiled sched hnonempty j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
                (fun p => p.1.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
                (fun p => pubInOfSchedule p.1.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (fun k => (pdOfCompiled sched hnonempty k, aux k))
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (fun k => (pdOfCompiled sched hnonempty k, aux k))
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1 (aux i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1 (aux i)) ()
            (camp (pdOfCompiled sched hnonempty i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
    mean (fun c' : Bank.Coins =>
      tableLawExp Phi (fun i =>
        if hi : i ∈ Phi.weights.map Prod.fst then
          let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (fun k => (pdOfCompiled sched hnonempty k, aux k))
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i
          let RPL := MultiRpl.provider rows
            (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
            initial simInitial cost charges serialize exposed
          let wallet := PublicCampaign.walletLaw mu nu
            (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing mu nu walletKeys i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
          let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
            (rest (pdOfCompiled sched hnonempty i).1 (aux i)) wallet
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A c' (pdOfCompiled sched hnonempty i, aux i))
        else 0)) :=
  redirect_resistance_final_averaged_public_aux_of_dom_fastDec Phi sched hnonempty aux
    earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D d0 pad x0 interp hok rest own b _ camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC
    (Finset.Subset.refl _)

end CompiledAvgAuxFastDec

#check @redirect_resistance_final_averaged_public_aux_of_dom_fastDec
#check @redirect_resistance_final_averaged_public_aux_fastDec

#print axioms redirect_resistance_final_averaged_public_aux_of_dom_fastDec
#print axioms redirect_resistance_final_averaged_public_aux_fastDec

end AspisRRAux
