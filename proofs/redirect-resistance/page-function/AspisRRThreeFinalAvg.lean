import AspisRRThreeFinalCompiled
import AspisWXAvgPublic

/-!
# AspisRRThreeFinalAvg: Closed averaged compiled-payment redirect-resistance theorem

Joins:
- A: `AspisWX.redirect_resistance_table_compiled_averaged_public_of_dom_first` (single
  dominating extractor `X'` fixed before the draw, `witnessAdversaryFirst` as a function
  of the public schedule only),
- B + rg5: `rust_redirect_mass_le_model_add_disagreeSym` + `disagreeSym_mass_le_rust`
  (`rustVerdict`, without `hA` and without `ClaimsBoxOK`, discharging `DisagreeSym` at
  `(work + submissions + calls) / 2^101`),
- C: `AspisRROwnFree` (gate-free `OwnCampaign` and `own` both as functions of the public
  schedule `List TypedPublic` only).

Total concrete error is `(work + submissions + calls) / 2^100` with no `RareEventsMassBound`,
no `epsColl`, and no `epsCircle`.
-/

namespace AspisRRThreeFinal

open Classical
open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWireA := ManySpend2.AspisPublication.Publication

private theorem list_sum_map_le {α : Type} (l : List α) (u v : α → ℚ)
    (h : ∀ x ∈ l, u x ≤ v x) :
    (l.map u).sum ≤ (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : u a ≤ v a := h a List.mem_cons_self
      have ht : (t.map u).sum ≤ (t.map v).sum :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      linarith

private theorem list_sum_map_add {α : Type} (l : List α) (u v : α → ℚ) :
    (l.map (fun a => u a + v a)).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem tableLawExp_mono_final {T : Type} (law : HonestCall.Law T) (f g : T → ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ g x) :
    tableLawExp law f ≤ tableLawExp law g := by
  unfold tableLawExp
  apply list_sum_map_le
  intro p hp
  exact mul_le_mul_of_nonneg_left (h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) (law.nonnegative p hp)

private theorem tableLawExp_add_final {T : Type} (law : HonestCall.Law T) (f g : T → ℚ) :
    tableLawExp law (fun x => f x + g x) = tableLawExp law f + tableLawExp law g := by
  unfold tableLawExp
  have h : law.weights.map (fun p => p.2 * (f p.1 + g p.1)) =
      law.weights.map (fun p => p.2 * f p.1 + p.2 * g p.1) := by
    congr 1
    funext p
    ring
  rw [h]
  exact list_sum_map_add law.weights (fun p => p.2 * f p.1) (fun p => p.2 * g p.1)

private theorem tableLawExp_const_final {T : Type} (law : HonestCall.Law T) (c : ℚ) :
    tableLawExp law (fun _ => c) = c := by
  unfold tableLawExp
  have hmul : ∀ l : List (T × ℚ), (l.map (fun p => p.2 * c)).sum = (l.map Prod.snd).sum * c := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  rw [hmul, law.normalized, one_mul]

/-- Pointwise closed Rust-vs-model transfer for a gate-free `OwnCampaign` without `hA` and
without `ClaimsBoxOK`: `mass(ownRealLog rustVerdict) ≤ mass(model realLog) + (work+submissions+calls)/2^101`. -/
private theorem own_rust_redirect_mass_le_closed
    {FA EA W : Type} [Field FA] [Field EA] [Fintype FA] [Fintype EA]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot FA EA) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireA → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply RplWireA))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request RplWireA EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : OwnInClass own b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness FA) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) own C () 0)) ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := FA) (MultiTable.Seed rows) D rustParser
    let Cctx := inlineFree (fun _ _ => ()) own C () 0
    let Cmod := toModel (Witness := ManySpend.Witness FA) (pubOf d0) adm Cctx
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser
      (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict own () C d)) ≤
      lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () Cmod d)) +
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := FA) (MultiTable.Seed rows) D rustParser
  let Cctx := inlineFree (fun _ _ => ()) own C () 0
  let Cmod := toModel (Witness := ManySpend.Witness FA) (pubOf d0) adm Cctx
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
  rw [own_redirect_mass_eq_ctx]
  by_cases hBox : ClaimsBoxOK
  · have hInert := multiTable_observeInert rows fallback entry side initial simInitial cost charges serialize exposed
    have hCouple := rust_redirect_mass_le_model_add_disagreeSym RP.base hInert Env realSourceParser
      (pubOf d0) adm rustVerdict () Cctx lawB
    have hCtx : CtxInClass b Cctx := ctxInClass_inlineFree (fun _ _ => ()) own b C () 0 hC
    have hDis := disagreeSym_mass_le_rust rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 pad rest b dom Cctx
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hBox hw hs hc hCtx hdom
    dsimp only [realLog]
    dsimp only at hDis
    linarith
  · have hzero : lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ctxRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict () Cctx d)) = 0 :=
      law_mass_eq_zero_of_false lawB _ (fun d =>
        not_redirectContract_ctxRealLog_of_false RP.base realSourceParser
          (fun _ _ => ()) (pubOf d0) rustVerdict () Cctx d
          (fun s => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox s d.oracle))
    have hModelNN : 0 ≤ lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (realLog RP Env () Cmod d)) :=
      law_mass_nonneg lawB _
    have hErrNN : (0 : ℚ) ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
      positivity
    linarith

/-- Closed averaged compiled-payment redirect resistance over a finite law `Phi` on schedules,
at any carrier `dom ⊇ tableUnionCarrier ...`: `camp` and `own` depend ONLY on `List TypedPublic`,
`X'` is fixed before the draw, the verifier is the real Rust verifier `rustVerdict` without `hA`
and without `ClaimsBoxOK`, and total concrete error is `(work + submissions + calls) / 2^100`. -/
theorem redirect_resistance_final_averaged_public_of_dom
    {I W : Type}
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireA → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWireA) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWireA))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWireA EntryContext Bytes State Unit)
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
      OwnInClass (own (publicSchedule (sched i))) b (camp (publicSchedule (sched i))))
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
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1) (camp (pd i').1) () 0))
      else ∅) ⊆ dom) :
    let camp' : List TypedPublic →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWireA Bytes State Unit :=
      fun xs => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs) (camp xs) () 0)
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
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1) X'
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
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1) ()
            (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (A (pdOfCompiled sched hnonempty i))
      else 0) := by
  intro camp' A
  have hC' : ∀ i ∈ Phi.weights.map Prod.fst, InClass b (camp' (publicSchedule (sched i))) :=
    fun i hi => inClass_toModel (pubOf d0) adm b _
      (ctxInClass_inlineFree (fun _ _ => ()) _ b _ () 0 (hC i hi))
  have hbase := AspisWX.redirect_resistance_table_compiled_averaged_public_of_dom_first
    Phi sched hnonempty earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D rustParser pad x0 X' hDom rest b dom camp'
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC' hdom
  have hlhs :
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
            (rest (pdOfCompiled sched hnonempty i).1) wallet
          lawB.mass (fun d => RedirectContract RP.base realSourceParser
            (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
              (own (pdOfCompiled sched hnonempty i).1) ()
              (camp (pdOfCompiled sched hnonempty i).1) d))
        else 0) ≤
      tableLawExp Phi (fun i =>
        (if hi : i ∈ Phi.weights.map Prod.fst then
          let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
            (fun p => p.1.length)
            (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1)
            (fun p => pubInOfSchedule p.1)
            (fun _ _ _ => readyFn)
            (fun _ _ => true) (fun _ => true)
            (pdOfCompiled sched hnonempty)
            (witOfCompiled sched hnonempty)
            (walOfCompiled sched hnonempty) i
          let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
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
            (rest (pdOfCompiled sched hnonempty i).1) wallet
          lawB.mass (fun d => RedirectContract RP.base realSourceParser
            (realLog RP Env () (camp' (pdOfCompiled sched hnonempty i).1) d))
        else 0) +
        ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101) := by
    apply tableLawExp_mono_final
    intro i hi
    simp only [hi, ↓reduceDIte]
    have hdom_i := Finset.Subset.trans (subset_tableUnionCarrier (Phi.weights.map Prod.fst) _ i hi) hdom
    simp only [hi, ↓reduceDIte] at hdom_i
    exact own_rust_redirect_mass_le_closed _
      (fixedFallback (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
      (fixedEntry (pdOfCompiled sched hnonempty i).1.length (pdOfCompiled sched hnonempty i).2)
      (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
        platform reserve trailing mu nu walletKeys i
        (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
        (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi))
      initial simInitial cost charges serialize exposed D d0 pad
      (rest (pdOfCompiled sched hnonempty i).1)
      (own (pdOfCompiled sched hnonempty i).1) b dom
      (camp (pdOfCompiled sched hnonempty i).1)
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hw hs hc (hC i hi) hdom_i
  rw [tableLawExp_add_final, tableLawExp_const_final] at hlhs
  have hHalf :
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 =
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 := by ring
  linarith

/-- Closed averaged compiled-payment redirect resistance at the canonical union carrier
`tableUnionCarrier`. -/
theorem redirect_resistance_final_averaged_public
    {I W : Type}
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
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWireA → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := RplWireA) (Q := Bytes) (A := State))
    (hDom : Dominates (ManySpend.RplPrem.toInput rustParser) D X')
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply RplWireA))
    (b : HonestCall.Budget)
    (camp : List TypedPublic →
      OwnCampaign AspisRR.Public W ManySpend.Request RplWireA EntryContext Bytes State Unit)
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
      OwnInClass (own (publicSchedule (sched i))) b (camp (publicSchedule (sched i)))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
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
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) (own (pd i').1) (camp (pd i').1) () 0))
      else ∅)
    let camp' : List TypedPublic →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWireA Bytes State Unit :=
      fun xs => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) (own xs) (camp xs) () 0)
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
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4
                (pdOfCompiled sched hnonempty j).1)) D rustParser)
            realSourceParser () x0 (camp' (pdOfCompiled sched hnonempty j).1) X'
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
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict
            (own (pdOfCompiled sched hnonempty i).1) ()
            (camp (pdOfCompiled sched hnonempty i).1) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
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
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pdOfCompiled sched hnonempty i).1) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (A (pdOfCompiled sched hnonempty i))
      else 0) :=
  redirect_resistance_final_averaged_public_of_dom
    Phi sched hnonempty earlyGuard traceGuard guard4 readyFn
    platform reserve trailing
    mu nu walletKeys initial simInitial cost charges serialize exposed
    D d0 pad x0 X' hDom rest own b _ camp
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC
    (Finset.Subset.refl _)

#check @redirect_resistance_final_averaged_public_of_dom
#check @redirect_resistance_final_averaged_public

#print axioms redirect_resistance_final_averaged_public_of_dom
#print axioms redirect_resistance_final_averaged_public

end AspisRRThreeFinal
