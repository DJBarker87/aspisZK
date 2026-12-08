import AspisWXRrFinalM2Avg
import RrFixAvgPublic

/-! Averaged COMPILED model-level redirect resistance with PUBLIC data only,
ONE extraction (`witnessAdversaryFirst`), and an arbitrary dominating extractor `X'`
fixed before the draw (`Dominates`).

Restates `RrFixAvgPublic` (`redirect_resistance_table_compiled_averaged_public_of_dom` and
`redirect_resistance_table_compiled_averaged_public`) using `AspisWXRrFinalM2Avg`'s
one-extraction averaged theorem:
- `pd i := pdOfCompiled sched hnonempty i : NonemptyPublicSchedule` is the list of typed
  public statements `publicSchedule (sched i)` and nothing else.
- `X'` is fixed before the draw (`Dominates (ManySpend.RplPrem.toInput parse) D X'`).
- The witness adversary `A (pd i)` is ONE function of `pd i` (no coin parameter, no mean
  over extractor coins), invoking `X'` at most once at the first honest-contact position. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace AspisWX

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.Indep AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Averaged compiled model-level redirect resistance with PUBLIC data only, ONE extraction
(`witnessAdversaryFirst`), and an arbitrary dominating extractor `X'` fixed before the draw,
at any finite carrier `dom ⊇ tableUnionCarrier ...`.

`pd i := pdOfCompiled sched hnonempty i` is the list of typed public statements and nothing
else; `X'` is fixed before the draw; the witness adversary `A` is one function of `pd i`
(no coin parameter, no mean over extractor coins).

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_compiled_averaged_public_of_dom_first
    {I : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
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
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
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
      InClass b (camp (publicSchedule (sched i))))
    (hdom : tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd := pdOfCompiled sched hnonempty
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' initial simInitial cost charges serialize exposed D parse pad
          (rest (pd i').1) b (camp (pd i').1)
      else ∅) ⊆ dom) :
    let A : ∀ (p : NonemptyPublicSchedule),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled sched hnonempty)
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pdOfCompiled sched hnonempty j).1)) D parse)
            realSourceParser () x0 (camp (pdOfCompiled sched hnonempty j).1) X'
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pdOfCompiled sched hnonempty i))
      else 0) := by
  have hres := redirect_resistance_table_averaged_of_dom_first
    (F := F) (E := E) (I := I) (PD := NonemptyPublicSchedule)
    (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
    (fun p => p.1.length)
    (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
    (fun p => pubInOfSchedule p.1)
    (fun _ _ _ => readyFn)
    (fun p => fixedFallback p.1.length p.2)
    (fun p => fixedEntry p.1.length p.2)
    (fun _ _ => true) (fun _ => true)
    serialize initial simInitial cost charges exposed
    D parse pad x0 X' hDom (fun p => rest p.1) mu nu b dom Phi
    (pdOfCompiled sched hnonempty)
    (witOfCompiled sched hnonempty)
    (walOfCompiled sched hnonempty)
    (fun i hi => compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform reserve trailing mu nu walletKeys i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
    (fun p => camp p.1)
    hpos hw hs hc hinit
    (fun i hi => by simpa [pdOfCompiled, publicSchedule_length] using hm i hi)
    (fun i hi j₁ j₂ hpub => by
      have h₁ := congrArg Multi.Row.publicInput
        (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
          (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₁)
      have h₂ := congrArg Multi.Row.publicInput
        (avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn (sched i) (hnonempty i)
          (hguards i hi) (hready i hi) (hwt i hi) (het i hi) j₂)
      have hidx := hdistinct i hi (h₁.symm.trans (hpub.trans h₂))
      exact Fin.ext (congrArg (fun k : Fin (sched i).length => k.val) hidx))
    (fun i _ j => pubInOfSchedule_tag (pdOfCompiled sched hnonempty i).1 j)
    (fun i hi => by
      have h : (pdOfCompiled sched hnonempty i).1 = publicSchedule (sched i) := rfl
      rw [h]
      exact hC i hi)
    hdom
  dsimp only at hres ⊢
  refine (le_of_eq ?_).trans (hres.trans (le_of_eq ?_))
  · rfl
  · apply congrArg (fun t => ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 + t)
    apply congrArg (tableLawExp Phi)
    funext i
    by_cases hi : i ∈ Phi.weights.map Prod.fst
    · simp only [hi, ↓reduceDIte]
      apply congrArg (witnessAdvantageAnyX _ _ _ _)
      by_cases h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧
          pdOfCompiled sched hnonempty j = pdOfCompiled sched hnonempty i
      · simp only [h, ↓reduceDIte]
        have hsub : ∀ {Witness : Type} (p : NonemptyPublicSchedule) (j : I)
            (hpd : pdOfCompiled sched hnonempty j = p)
            (x : WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pdOfCompiled sched hnonempty j).1))),
            Eq.ndrec (motive := fun q : NonemptyPublicSchedule =>
                WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State
                  (Multi.TableSeed ((fun p : NonemptyPublicSchedule =>
                    protOfSchedule earlyGuard traceGuard guard4 p.1) q))) x hpd =
            Eq.ndrec (motive := fun q : NonemptyPublicSchedule =>
                WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State
                  (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 q.1))) x hpd := by
          intro Witness p j hpd x
          cases hpd
          rfl
        exact hsub _ _ h.choose_spec.2 _
      · simp only [h, ↓reduceDIte]
        rfl
    · simp only [hi, ↓reduceDIte]

/-- Canonical union-carrier form of `redirect_resistance_table_compiled_averaged_public_of_dom_first`.

The theorem holds for any dominating extractor, also for the unbounded classical one, for which the last term can be 1; it becomes a number only for an extractor with a running time, together with the one-wayness assumption.
A complete list decoder is satisfied by enumeration; that a fast published decoder computes the required polynomial is taken from the literature and is not proved in Lean. -/
theorem redirect_resistance_table_compiled_averaged_public_first
    {I : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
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
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput parse) D X')
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (b : HonestCall.Budget)
    (camp : List TypedPublic →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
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
      InClass b (camp (publicSchedule (sched i)))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pdOfCompiled sched hnonempty i').1.length (pdOfCompiled sched hnonempty i').2)
          (fixedEntry (pdOfCompiled sched hnonempty i').1.length (pdOfCompiled sched hnonempty i').2)
          side' initial simInitial cost charges serialize exposed D parse pad
          (rest (pdOfCompiled sched hnonempty i').1) b (camp (pdOfCompiled sched hnonempty i').1)
      else ∅)
    let A : ∀ (p : NonemptyPublicSchedule),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => readyFn)
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled sched hnonempty)
                (witOfCompiled sched hnonempty)
                (walOfCompiled sched hnonempty) j)
              (fixedFallback (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (fixedEntry (pdOfCompiled sched hnonempty j).1.length (pdOfCompiled sched hnonempty j).2)
              (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pdOfCompiled sched hnonempty j).1)) D parse)
            realSourceParser () x0 (camp (pdOfCompiled sched hnonempty j).1) X'
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
          (witOfCompiled sched hnonempty)
          (walOfCompiled sched hnonempty) i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled sched hnonempty)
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pdOfCompiled sched hnonempty i))
      else 0) :=
  redirect_resistance_table_compiled_averaged_public_of_dom_first
    Phi sched hnonempty earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D parse pad x0 X' hDom rest b _ camp hpos hw hs hc hinit hm hdistinct
    hreturned hwt het hmu hnu hguards hready hC Finset.Subset.rfl

end AspisWX
end

#print axioms AspisWX.redirect_resistance_table_compiled_averaged_public_of_dom_first
#print axioms AspisWX.redirect_resistance_table_compiled_averaged_public_first
