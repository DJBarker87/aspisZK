import AspisRRAvgDomFinal

/-! Averaged-public compiled-schedule redirect-resistance theorems with arbitrary public side data
`aux : I → Aux`, instantiating `PD := NonemptyPublicSchedule × Aux`. The strategy (`camp`, `own`,
`rest`) and the single witness adversary `A` depend on the drawn instance `i` through both its
typed public statement list and its auxiliary public value `aux i`. No hypothesis on `aux`. -/

namespace AspisRRAux

open Classical V1Close
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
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

section CompiledAvgAux

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private theorem tableLawExp_mean_comm {T Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (law : HonestCall.Law T) (g : Coins' → T → ℚ) :
    tableLawExp law (fun x => mean (fun c' : Coins' => g c' x)) =
      mean (fun c' : Coins' => tableLawExp law (fun x => g c' x)) := by
  unfold tableLawExp
  rw [← AspisRR.RealAssembleFinal.cmean_eq_mean, AspisRR.RealAssemble.cmean_wsum g law.weights]
  simp only [AspisRR.RealAssembleFinal.cmean_eq_mean]

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with arbitrary public
side data `aux : I → Aux`, for gate-free `OwnCampaign` with the real Rust verifier (`rustVerdict`),
randomised extractor `X' : Coins' → Extractor` fixed before the draw `Phi` and satisfying
`AvgDominates`, and total concrete error `(work + submissions + calls) / 2^100 + δ` at any
carrier `dom ⊇ tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_aux_of_avgDom
    {I W Aux Coins' : Type} [Fintype Coins'] [Nonempty Coins']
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
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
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
    let A : Coins' → ∀ (p : NonemptyPublicSchedule × Aux),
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
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1 (aux j)) (X' c')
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
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
    mean (fun c' : Coins' =>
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
        else 0)) := by
  intro camp' A
  let g : Coins' → I → ℚ := fun c' i =>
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
    else 0
  rw [← tableLawExp_mean_comm Phi g]
  apply tableLawExp_le_const_add Phi _ _ (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ)
  intro i hi
  simp only [hi, ↓reduceDIte, g]
  have hsub := Finset.Subset.trans (subset_tableUnionCarrier (Phi.weights.map Prod.fst) _ i hi) hdom
  simp only [hi, ↓reduceDIte] at hsub
  have hdistinct_i : Function.Injective (fun j =>
      (avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
        (fun p => p.1.1.length)
        (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
        (fun p => pubInOfSchedule p.1.1)
        (fun _ _ _ => readyFn)
        (fun _ _ => true) (fun _ => true)
        (fun k => (pdOfCompiled sched hnonempty k, aux k))
        (witOfCompiled sched hnonempty)
        (walOfCompiled sched hnonempty) i j).publicInput) := by
    intro j₁ j₂ hpub
    have h₁ := congrArg Multi.Row.publicInput
      (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
        (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₁)
    have h₂ := congrArg Multi.Row.publicInput
      (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
        (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₂)
    have hidx := hdistinct i hi (h₁.symm.trans (hpub.trans h₂))
    exact Fin.ext (congrArg (fun k : Fin (sched i).length => k.val) hidx)
  have hpt := redirect_resistance_final_table_of_avgDom
    (avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
      (fun p => p.1.1.length)
      (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
      (fun p => pubInOfSchedule p.1.1)
      (fun _ _ _ => readyFn)
      (fun _ _ => true) (fun _ => true)
      (fun k => (pdOfCompiled sched hnonempty k, aux k))
      (witOfCompiled sched hnonempty)
      (walOfCompiled sched hnonempty) i)
    (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
    (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
    (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform reserve trailing mu nu walletKeys i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
    initial simInitial cost charges serialize exposed
    D d0 pad x0 X' δ hδ hDom
    (rest (pdOfCompiled sched hnonempty i).1 (aux i))
    (own (pdOfCompiled sched hnonempty i).1 (aux i)) b dom
    (camp (pdOfCompiled sched hnonempty i).1 (aux i))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hdistinct_i
    (fun j => pubInOfSchedule_tag (pdOfCompiled sched hnonempty i).1 j)
    hpos hw hs hc
    (by simpa [pdOfCompiled, publicSchedule_length] using hm i hi)
    hinit
    (hC i hi)
    hsub
  have hAeq : ∀ c' : Coins',
      witnessAdversaryFirst
        (MultiRpl.provider
          (avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (fun k => (pdOfCompiled sched hnonempty k, aux k))
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i)
          (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed)
        (modelEnvT (F := F)
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
            (pdOfCompiled sched hnonempty i).1)) D rustParser)
        realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty i).1 (aux i)) (X' c') =
      A c' (pdOfCompiled sched hnonempty i, aux i) := by
    intro c'
    have hex : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧
        (pdOfCompiled sched hnonempty j, aux j) =
          (pdOfCompiled sched hnonempty i, aux i) := ⟨i, hi, rfl⟩
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hgen : ∀ (p₁ p₂ : NonemptyPublicSchedule × Aux) (hp : p₁ = p₂)
        (w₁ : Fin p₁.1.1.length → ManySpend.Witness F)
        (w₂ : Fin p₂.1.1.length → ManySpend.Witness F)
        (wl₁ : Fin p₁.1.1.length → WalletStore)
        (wl₂ : Fin p₂.1.1.length → WalletStore)
        (s₁ : Multi.ScheduleSide
          (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
          (fixedFallback p₁.1.1.length p₁.1.2) (fixedEntry p₁.1.1.length p₁.1.2) mu nu 0)
        (s₂ : Multi.ScheduleSide
          (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
            (fun p => p.1.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
            (fun p => pubInOfSchedule p.1.1)
            (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
          (fixedFallback p₂.1.1.length p₂.1.2) (fixedEntry p₂.1.1.length p₂.1.2) mu nu 0),
        witnessAdversaryFirst
          (MultiRpl.provider
            (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
              (fun p => p.1.1.length)
              (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
              (fun p => pubInOfSchedule p.1.1)
              (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₂ w₂ wl₂)
            (fixedFallback p₂.1.1.length p₂.1.2) (fixedEntry p₂.1.1.length p₂.1.2) s₂
            initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F)
            (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₂.1.1)) D rustParser)
          realSourceParser () x0 (camp' p₂.1.1 p₂.2) (X' c') =
        Eq.ndrec (motive := fun q : NonemptyPublicSchedule =>
            WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 q.1)))
          (witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowAt (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
                (fun p => p.1.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
                (fun p => pubInOfSchedule p.1.1)
                (fun _ _ _ => readyFn) (fun _ _ => true) (fun _ => true) p₁ w₁ wl₁)
              (fixedFallback p₁.1.1.length p₁.1.2) (fixedEntry p₁.1.1.length p₁.1.2) s₁
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₁.1.1)) D rustParser)
            realSourceParser () x0 (camp' p₁.1.1 p₁.2) (X' c'))
          (congrArg Prod.fst hp) := by
      intro p₁ p₂ hp
      subst hp
      intro w₁ w₂ wl₁ wl₂ s₁ s₂
      exact table_witnessAdversaryFirst_eq_of_samePublicFace
        (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p₁.1.1))
        _ _ realSourceParser D rustParser x0 (camp' p₁.1.1 p₁.2) (X' c')
        (avgRpl_samePublicFace (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun p => fixedFallback p.1.1.length p.1.2)
          (fun p => fixedEntry p.1.1.length p.1.2)
          (fun _ _ => true) (fun _ => true)
          serialize initial simInitial cost charges exposed p₁ w₂ w₁ wl₂ wl₁ s₂ s₁)
    exact hgen
      (pdOfCompiled sched hnonempty hex.choose, aux hex.choose)
      (pdOfCompiled sched hnonempty i, aux i)
      hex.choose_spec.2
      (witOfCompiled sched hnonempty hex.choose) (witOfCompiled sched hnonempty i)
      (walOfCompiled sched hnonempty hex.choose) (walOfCompiled sched hnonempty i)
      (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
        platform reserve trailing mu nu walletKeys hex.choose
        (hdistinct hex.choose hex.choose_spec.1) (hreturned hex.choose hex.choose_spec.1)
        (hwt hex.choose hex.choose_spec.1) (het hex.choose hex.choose_spec.1)
        (hmu hex.choose hex.choose_spec.1) (hnu hex.choose hex.choose_spec.1)
        (hguards hex.choose hex.choose_spec.1) (hready hex.choose hex.choose_spec.1))
      (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
        platform reserve trailing mu nu walletKeys i
        (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
        (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
  dsimp only at hpt
  refine hpt.trans (le_of_eq ?_)
  apply congrArg (fun t => ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ + t)
  apply congrArg mean
  funext c'
  exact congrArg (witnessAdvantageAnyX _ _ _ _) (hAeq c')

/-- Closed averaged-public compiled-schedule redirect-resistance theorem with arbitrary public
side data `aux : I → Aux` and `AvgDominates` at the canonical union carrier `tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public_aux_avgDom
    {I W Aux Coins' : Type} [Fintype Coins'] [Nonempty Coins']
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
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput rustParser) D X' δ)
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
    let A : Coins' → ∀ (p : NonemptyPublicSchedule × Aux),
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
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1 (aux j)) (X' c')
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
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + δ +
    mean (fun c' : Coins' =>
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
    D d0 pad x0 X' δ hδ hDom rest own b _ camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC
    (Finset.Subset.refl _)

end CompiledAvgAux

#check @redirect_resistance_final_averaged_public_aux_of_avgDom
#check @redirect_resistance_final_averaged_public_aux_avgDom

#print axioms redirect_resistance_final_averaged_public_aux_of_avgDom
#print axioms redirect_resistance_final_averaged_public_aux_avgDom

end AspisRRAux
