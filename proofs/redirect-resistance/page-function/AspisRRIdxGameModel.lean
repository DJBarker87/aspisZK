import AspisRRIdxGameDefs
import AspisRRRustGameLaw
import AttProvider

/-! Step (2): Model functional call `Fmodel` for `MultiTable.provider` with
`ManySpend.AttProvider.nativeReply`, and proof that `MultiTable.provider`'s own reply
and nonce store equal `Fmodel`'s with the attempt index forgotten (using
`ManySpend2.HistoryInert.honest_inert`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxGame

open Classical
open V1Close ManySpend ManySpend.PublicProvider ManySpend.Multi ManySpend.MultiTable
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RustGame

section Model

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Functional model call of the table provider with `AttProvider.nativeReply`
(returning `Reply WireI × NonceStore`). Uses the selected row's wallet history as
a fixed dummy history; `Fmodel_eq_with_history` shows the result is independent of
history. -/
def Fmodel
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8) : IdxHonestFn :=
  fun r H pc store =>
    let x := r.publicInput
    let w := Multi.scheduleFamily rows entry r.note
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    let z := AspisV8R19.MemoizedProgramLaw.eval H
      (honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x row.wallet.history) pc) store)
    (ManySpend.AttProvider.nativeReply serialize x pc z.2, z.2.store)

/-- Forgetting the attempt index from `AttProvider.nativeReply` recovers
`PublicProvider.nativeReply`. -/
theorem attNativeReply_map_fst (serialize : PVSim.Causal.Serializer8)
    (x : AspisRR.Public) (pc : PC50) (r : CallResult21) :
    (ManySpend.AttProvider.nativeReply serialize x pc r).map Prod.fst =
      ManySpend.PublicProvider.nativeReply serialize x pc r := by
  unfold ManySpend.AttProvider.nativeReply ManySpend.PublicProvider.nativeReply
  cases r.outcome <;> rfl

/-- `Fmodel` is invariant under replacing the dummy history by any `hist : AspisRR.History`. -/
theorem Fmodel_eq_with_history
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (r : ManySpend.Request) (H : Bytes → State) (pc : PC50) (store : NonceStore)
    (hist : AspisRR.History) :
    Fmodel rows fallback entry serialize r H pc store =
      let x := r.publicInput
      let w := Multi.scheduleFamily rows entry r.note
      let j := Multi.lookup rows fallback x
      let row := rows j
      let P := row.protocol
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21 (withCoins50
          (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
            P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            row.aw row.ae w x hist) pc) store)
      (ManySpend.AttProvider.nativeReply serialize x pc z.2, z.2.store) := by
  dsimp only [Fmodel]
  let x := r.publicInput
  let w := Multi.scheduleFamily rows entry r.note
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hcall :
      honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x row.wallet.history) pc) store =
      honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x hist) pc) store :=
    (ManySpend2.HistoryInert.honest_inert
      (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x row.wallet.history) pc)
      hist store).symm
  rw [hcall]

/-- The table provider's `code` phase returns the reply and nonce store of `Fmodel`
with the attempt index forgotten. -/
theorem multiTable_code_eq_Fmodel
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (i : Nat) (c : Unit) (r : ManySpend.Request) (pc : PC50)
    (st : WalletStore) (seed : MultiTable.Seed rows) (H : Bytes → State) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let x := r.publicInput
    let w := Multi.scheduleFamily rows entry r.note
    let res := (progRun H (RP.base.code i c r x w pc st seed)).1
    let fm := Fmodel rows fallback entry serialize r H pc st.nonces
    res.1 = fm.1.map Prod.fst ∧ res.2.nonces = fm.2 := by
  cases c
  dsimp only [MultiTable.provider]
  let x := r.publicInput
  let w := Multi.scheduleFamily rows entry r.note
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hlift := lift_run_eq_progRun
    (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
    (.code i) H
    (PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
      i () r x w pc st (Multi.projectSeed (protocols rows) j seed))
  have hrun := PublicProvider.nativeCode_run pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae
    serialize i r x w pc st (Multi.projectSeed (protocols rows) j seed) H
  have h1 :
      (progRun H
        (PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
          i () r x w pc st (Multi.projectSeed (protocols rows) j seed))).1 =
      (let z := AspisV8R19.MemoizedProgramLaw.eval H
          (honestCallGuarded21 (withCoins50
            (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
              P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              row.aw row.ae w x st.history) pc) st.nonces)
       (PublicProvider.nativeReply serialize x pc z.2,
         {(retainReads st z.1) with nonces := z.2.store})) := by
    have hfst := congrArg Prod.fst (hlift.symm.trans hrun)
    exact hfst
  rw [h1, Fmodel_eq_with_history rows fallback entry serialize r H pc st.nonces st.history]
  exact ⟨(attNativeReply_map_fst serialize x pc _).symm, rfl⟩

/-- Full `phaseCall` version for `MultiTable.provider`: running the honest phase call
returns the reply and nonce store of `Fmodel` with the attempt index forgotten. -/
theorem multiTable_phaseCall_eq_Fmodel
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (i : Nat) (c : Unit) (r : ManySpend.Request) (st : WalletStore) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let res := ((phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i c r
      (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)).run d.oracle).1
    let fm := Fmodel rows fallback entry serialize r d.oracle (d.samplerCoins i).realCoins st.nonces
    res.1 = fm.1.map Prod.fst ∧ res.2.nonces = fm.2 := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  have hlift := lift_run_eq_progRun
    (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
    (.code i) d.oracle
    (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
      (d.samplerCoins i).realCoins st (d.codeCoins i))
  have hres :
      ((phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i c r
        (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)).run d.oracle).1 =
      (progRun d.oracle (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
        (d.samplerCoins i).realCoins st (d.codeCoins i))).1 :=
    congrArg Prod.fst hlift
  rw [hres]
  exact multiTable_code_eq_Fmodel rows fallback entry side initial simInitial cost charges
    serialize exposed i c r (d.samplerCoins i).realCoins st (d.codeCoins i) d.oracle

end Model

#check @Fmodel
#check @attNativeReply_map_fst
#check @Fmodel_eq_with_history
#check @multiTable_code_eq_Fmodel
#check @multiTable_phaseCall_eq_Fmodel
#print axioms multiTable_code_eq_Fmodel
#print axioms multiTable_phaseCall_eq_Fmodel

end AspisRRIdxGame
