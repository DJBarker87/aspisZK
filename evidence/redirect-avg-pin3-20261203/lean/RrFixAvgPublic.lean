import RrFinalM2Avg
import RrFixPublicFactor

/-! Audit 20 Findings A & C repair: averaged model-level redirect resistance for a random
schedule of compiled relayer payments where the public observer's view is ONLY
`pd i := publicSchedule (sched i) : List TypedPublic` — the list of typed public statements
`I3.publicOf32 payment compiled` in schedule order, and nothing else (`m = (pd i).length`,
with `0 < m`).

Key repairs over `RrFinalM2AvgCompiled`:
- **No guard/readiness leak (Finding A.1)**: the guard triple `(earlyGuard, traceGuard, guard4)`
  and readiness predicate `readyFn : Nat → Fin 16 → Bool` are fixed BEFORE the draw (the same
  constants for every instance `i` and every row `j`). On `Phi`'s support, every payment's
  effects are required to match these fixed constants. As verified in `RrFixRealGuards`, the
  model's real guards (`PTOP.Satisfier.Payment.earlyGuard`, `traceGuard`, `guard4` in
  `SatCall.lean`) are fixed public tests on the challenges and its real availability
  `(PTOP.Satisfier.Payment.data t).available` is the constant `fun _ => true`.
- **No routing leak (Finding A.2)**: `fallback` and `entry` are NOT per-instance arguments;
  they are fixed from the table length alone (`fixedFallback` = row 0,
  `fixedEntry n` = row `min n (m - 1)` for `0 < m`, surjective by `fixedEntry_surjective`).
- **Typed public schedule only**: `camp`, `rest`, and the simulated-world witness adversary
  `A (pd i) c` depend ONLY on `pd i : List TypedPublic` (plus the `Prop` proof `0 < length`,
  which carries zero witness data) and fixed pre-draw parameters / coins `c`, with no residual
  function of `i`.
- **Schedule order**: The order of the rows is the honest user's schedule and is treated as public.
- **Terminal/statement binding remark (Finding C)**: Abstract `RrFinalM2Core` does not bind
  `(rows j).protocol.terminal` to `(rows j).publicInput`; the compiled form (`compiledRows`,
  via `Compile.compiledSourceModel` and `compiledRow_protocol_eq_protOfPublic` / `terminal_factors`,
  and `avgRow_eq_compiledRow` below) carries that binding, and the external claim quotes the
  compiled form. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.RrFix

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2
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

/-- Nonempty list of typed relayer public statements (`0 < xs.length` is a `Prop` carrying
zero witness data; the payload is strictly `xs : List TypedPublic`). -/
abbrev NonemptyPublicSchedule := { xs : List TypedPublic // 0 < xs.length }

/-- Public observer view of instance `i`: the typed public schedule `publicSchedule (sched i)`. -/
def pdOfCompiled {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) (i : I) : NonemptyPublicSchedule :=
  ⟨publicSchedule (sched i), by rw [publicSchedule_length]; exact hnonempty i⟩

/-- Secret witnesses of instance `i`, indexed by the public schedule length. -/
def witOfCompiled {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) (i : I)
    (j : Fin (pdOfCompiled sched hnonempty i).1.length) : ManySpend.Witness F :=
  (compiledRows (sched i) ⟨j.val, by simpa [pdOfCompiled, publicSchedule_length] using j.isLt⟩).witness

/-- Secret wallets of instance `i`, indexed by the public schedule length. -/
def walOfCompiled {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) (i : I)
    (j : Fin (pdOfCompiled sched hnonempty i).1.length) : WalletStore :=
  (compiledRows (sched i) ⟨j.val, by simpa [pdOfCompiled, publicSchedule_length] using j.isLt⟩).wallet

/-- Every row of the `avgRowAt` table built from `publicSchedule s` and fixed guards/readiness
is equal to the corresponding `compiledRow s[idx]` of `compiledRows s`. -/
theorem avgRow_eq_compiledRow
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (s : List CompiledPayment) (hpos : 0 < s.length)
    (hguards : ∀ j : Fin s.length,
      s[j].effects.earlyGuard = earlyGuard ∧
      s[j].effects.traceGuard = traceGuard ∧
      s[j].effects.guard4 = guard4)
    (hready : ∀ (j : Fin s.length) (t : Nat), (s[j].effects.data t).available = readyFn t)
    (wt : ∀ (j : Fin s.length) material key, s[j].effects.allocateWeights material key = true)
    (et : ∀ (j : Fin s.length) query, s[j].effects.allocateEvaluation query = true)
    (j : Fin (publicSchedule s).length) :
    let idx : Fin s.length := ⟨j.val, by simpa [publicSchedule_length] using j.isLt⟩
    avgRowAt (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
      (fun p => p.1.length)
      (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
      (fun p => pubInOfSchedule p.1)
      (fun _ _ _ => readyFn)
      (fun _ _ => true) (fun _ => true)
      ⟨publicSchedule s, by rw [publicSchedule_length]; exact hpos⟩
      (fun k => (compiledRows s ⟨k.val, by simpa [publicSchedule_length] using k.isLt⟩).witness)
      (fun k => (compiledRows s ⟨k.val, by simpa [publicSchedule_length] using k.isLt⟩).wallet)
      j = compiledRow s[idx] := by
  intro idx
  have hitem : (publicSchedule s)[j] = I3.publicOf32 s[idx].payment s[idx].compiled :=
    List.getElem_map (f := fun c : CompiledPayment => I3.publicOf32 c.payment c.compiled)
      (l := s) (i := j.val) (h := j.isLt)
  have hprot : protOfSchedule earlyGuard traceGuard guard4 (publicSchedule s) j =
      (compiledRow s[idx]).protocol := by
    dsimp only [protOfSchedule]
    rw [hitem]
    exact (compiledRow_protocol_eq_protOfPublic earlyGuard traceGuard guard4 s[idx]
      (hguards idx).1 (hguards idx).2.1 (hguards idx).2.2).symm
  have hpub : pubInOfSchedule (publicSchedule s) j = (compiledRow s[idx]).publicInput := by
    dsimp only [pubInOfSchedule]
    rw [hitem]
    exact (compiledRow_publicInput_eq_sourcePublic s[idx]).symm
  have haw : (fun _ _ => true) = s[idx].effects.allocateWeights :=
    (funext fun m => funext fun k => wt idx m k).symm
  have hae : (fun _ => true) = s[idx].effects.allocateEvaluation :=
    (funext fun q => et idx q).symm
  have hrd : (fun _ => readyFn) = AllPay.ready s[idx].effects :=
    (compiledRow_ready_eq s[idx] readyFn (hready idx)).symm
  dsimp only [avgRowAt, compiledRows, compiledRow]
  rw [hprot, hpub, haw, hae, hrd]
  rfl

/-- `ScheduleSide` for the `avgRows` table of a compiled schedule with fixed guards, fixed
readiness, and fixed length-indexed routing (`fixedFallback`, `fixedEntry`). -/
theorem compiledAvgRows_side
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (i : I)
    (hdistinct : Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ j : Fin (sched i).length, (sched i)[j].effects.mu = mu)
    (hnu : ∀ j : Fin (sched i).length, (sched i)[j].effects.nu = nu)
    (hguards : ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t) :
    Multi.ScheduleSide
      (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
        (fun p => p.1.length)
        (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
        (fun p => pubInOfSchedule p.1)
        (fun _ _ _ => readyFn)
        (fun _ _ => true) (fun _ => true)
        (pdOfCompiled sched hnonempty)
        (witOfCompiled sched hnonempty)
        (walOfCompiled sched hnonempty) i)
      (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
      (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
      mu nu 0 := by
  have hrow : ∀ j : Fin (pdOfCompiled sched hnonempty i).1.length,
      avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
        (fun p => p.1.length)
        (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
        (fun p => pubInOfSchedule p.1)
        (fun _ _ _ => readyFn)
        (fun _ _ => true) (fun _ => true)
        (pdOfCompiled sched hnonempty)
        (witOfCompiled sched hnonempty)
        (walOfCompiled sched hnonempty) i j =
      compiledRow (sched i)[(⟨j.val, by simpa [pdOfCompiled, publicSchedule_length] using j.isLt⟩ : Fin (sched i).length)] := by
    intro j
    exact avgRow_eq_compiledRow earlyGuard traceGuard guard4 readyFn
      (sched i) (hnonempty i) hguards hready hwt het j
  apply schedule_side _ _ _ ?_ mu nu 0
  · intro j
    rw [hrow j]
    let idx : Fin (sched i).length := ⟨j.val, by simpa [pdOfCompiled, publicSchedule_length] using j.isLt⟩
    exact compiledRow_side (sched i)[idx] platform range reserve mapRow optionEq andT andW trailing
      (hreturned idx) (hwt idx) (het idx) mu nu (hmu idx) (hnu idx) walletKeys 0 (le_refl 0)
  · intro j₁ j₂ hpub
    have h₁ := congrArg Multi.Row.publicInput (hrow j₁)
    have h₂ := congrArg Multi.Row.publicInput (hrow j₂)
    have heq : (compiledRows (sched i) ⟨j₁.val, by simpa [pdOfCompiled, publicSchedule_length] using j₁.isLt⟩).publicInput =
        (compiledRows (sched i) ⟨j₂.val, by simpa [pdOfCompiled, publicSchedule_length] using j₂.isLt⟩).publicInput := by
      exact h₁.symm.trans (hpub.trans h₂)
    have hidx := hdistinct heq
    exact Fin.ext (congrArg (fun k : Fin (sched i).length => k.val) hidx)

theorem pubInOfSchedule_tag (xs : List TypedPublic) (j : Fin xs.length) :
    (pubInOfSchedule xs j).tag = 2 := rfl

attribute [local irreducible] protOfPublic protOfSchedule pubInOfSchedule

/-- Repaired averaged model-level redirect resistance for a random schedule of compiled relayer
payments, at any unified finite carrier `dom ⊇ tableUnionCarrier ...`.

The public observer's view is `pd i := pdOfCompiled sched hnonempty i` whose payload is
`publicSchedule (sched i) : List TypedPublic` (the list of typed public statements in schedule
order, and nothing else). The guard triple `(earlyGuard, traceGuard, guard4)`, readiness
predicate `readyFn`, wallet law `(mu, nu)`, store/wire parameters, campaign family
`camp : List TypedPublic → Campaign ...`, and
`rest : ∀ xs : List TypedPublic, MultiCampaign.Rest (protOfSchedule ... xs)` are all fixed
before `i` is drawn. Routing is fixed from the table length alone (`fixedFallback` = row 0,
`fixedEntry n` = row `min n (m - 1)`, surjective by `fixedEntry_surjective`). The order of
the rows is the honest user's schedule and is treated as public. -/
theorem redirect_resistance_table_compiled_averaged_public_of_dom
    {I : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    -- Fixed guard triple and readiness predicate (chosen before the draw, independent of `i`):
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    -- Platform / stdlib rows (fixed before the draw):
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    -- Fixed wallet law, stores, wire/verifier parameters (all independent of `i`):
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    -- Budget & store bounds:
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    -- Per-instance compiled-schedule hypotheses on `Phi`'s support:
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
    -- Fixed-guard and fixed-readiness hypotheses on `Phi`'s support (Audit 20 Finding A):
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
          platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' initial simInitial cost charges serialize exposed D parse pad
          (rest (pd i').1) b (camp (pd i').1)
      else ∅) ⊆ dom) :
    let A : ∀ (p : NonemptyPublicSchedule) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun p c =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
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
                platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pdOfCompiled sched hnonempty j).1)) D parse)
            realSourceParser () x0 (camp (pdOfCompiled sched hnonempty j).1) (extPub (ManySpend.RplPrem.toInput parse) D c)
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
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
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
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pdOfCompiled sched hnonempty i) c))
      else 0) := by
  have hres := redirect_resistance_table_averaged_of_dom (F := F) (E := E) (I := I) (PD := NonemptyPublicSchedule)
    (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
    (fun p => p.1.length)
    (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
    (fun p => pubInOfSchedule p.1)
    (fun _ _ _ => readyFn)
    (fun p => fixedFallback p.1.length p.2)
    (fun p => fixedEntry p.1.length p.2)
    (fun _ _ => true) (fun _ => true)
    serialize initial simInitial cost charges exposed
    D parse pad x0 (fun p => rest p.1) mu nu b dom Phi
    (pdOfCompiled sched hnonempty)
    (witOfCompiled sched hnonempty)
    (walOfCompiled sched hnonempty)
    (fun i hi => compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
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
      apply congrArg AspisV8R19.OracleResampling.mean
      funext c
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

/-- Canonical union-carrier form of `redirect_resistance_table_compiled_averaged_public_of_dom`. -/
theorem redirect_resistance_table_compiled_averaged_public
    {I : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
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
          platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        rrTableCarrier rows
          (fixedFallback (pdOfCompiled sched hnonempty i').1.length (pdOfCompiled sched hnonempty i').2)
          (fixedEntry (pdOfCompiled sched hnonempty i').1.length (pdOfCompiled sched hnonempty i').2)
          side' initial simInitial cost charges serialize exposed D parse pad
          (rest (pdOfCompiled sched hnonempty i').1) b (camp (pdOfCompiled sched hnonempty i').1)
      else ∅)
    let A : ∀ (p : NonemptyPublicSchedule) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1)) :=
      fun p c =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pdOfCompiled sched hnonempty j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled sched hnonempty j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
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
                platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj))
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pdOfCompiled sched hnonempty j).1)) D parse)
            realSourceParser () x0 (camp (pdOfCompiled sched hnonempty j).1) (extPub (ManySpend.RplPrem.toInput parse) D c)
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
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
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
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu
          (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform range reserve mapRow optionEq andT andW trailing mu nu walletKeys i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pdOfCompiled sched hnonempty i).1) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pdOfCompiled sched hnonempty i) c))
      else 0) :=
  redirect_resistance_table_compiled_averaged_public_of_dom
    Phi sched hnonempty earlyGuard traceGuard guard4 readyFn
    platform range reserve mapRow optionEq andT andW trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D parse pad x0 rest b _ camp hpos hw hs hc hinit hm hdistinct
    hreturned hwt het hmu hnu hguards hready hC Finset.Subset.rfl

end ManySpend.RrFix
end

#print axioms ManySpend.RrFix.avgRow_eq_compiledRow
#print axioms ManySpend.RrFix.compiledAvgRows_side
#print axioms ManySpend.RrFix.redirect_resistance_table_compiled_averaged_public_of_dom
#print axioms ManySpend.RrFix.redirect_resistance_table_compiled_averaged_public
