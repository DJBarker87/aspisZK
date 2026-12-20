import F2NightObserveRoster

/-! Instantiate the handed-nullifier premise of the keyed headline with
compiler-trace keys indexed by the existing schedule bound. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Morning

open HonestCall
open AspisE2E.F2Law AspisE2E.F2Night
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisWideTower CompPoly CompPoly.GuruswamiSudan
open PTOP.R2L
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisRRPage AspisRRFastDec AspisRROwnFree AspisRRIdxGame
open PTOP.Satisfier HonestCall.Rev2 AspisE2E.F2Keyed
open AspisRR.RealStatement AspisRR.RealSimSplit AspisRR.RealWitnessGame
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.RrFix
open AspisRRPageOut3Final7 AspisRRPageOut
open AspisRRPageOut3Contract

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Index the compiled trace keys by the schedule bound already used in
the keyed theorem. Extra indices repeat the last scheduled row. -/
def scheduleTraceKey {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i, 0 < (sched i).length) (i : I) (j : Fin (2 ^ 20)) : Key :=
  let row := fixedEntry (sched i).length (hnonempty i) j.val
  traceInputKey (sched i)[row].compiled

private def scheduleTraceSalts {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i, 0 < (sched i).length) (i : I) (j : Fin (2 ^ 20)) : List Key :=
  let row := fixedEntry (sched i).length (hnonempty i) j.val
  [traceInputSalt (sched i)[row].compiled]

private theorem scheduleTraceLookup {I : Type} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i, 0 < (sched i).length) (i : I) (hm : (sched i).length ≤ 2 ^ 20)
    (row : Fin (sched i).length) :
    ∃ (j : Fin (2 ^ 20)) (slot : Nat),
      traceInputKey (sched i)[row].compiled = scheduleTraceKey sched hnonempty i j ∧
      (scheduleTraceSalts sched hnonempty i j)[slot]? =
        some (traceInputSalt (sched i)[row].compiled) := by
  let j : Fin (2 ^ 20) := ⟨row.val, row.isLt.trans_le hm⟩
  have he : fixedEntry (sched i).length (hnonempty i) j.val = row := by
    apply Fin.ext
    change min row.val ((sched i).length - 1) = row.val
    have hr := row.isLt
    exact Nat.min_eq_left (by omega)
  exact ⟨j, 0, by simp [scheduleTraceKey, he], by simp [scheduleTraceSalts, he]⟩

/-- The headline's exact `hHon` conclusion for this explicit key family.
The finite row coverage follows from the existing schedule-size premise. -/
theorem observe_honestNF_scheduleTraceKey {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20) :
    ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (drawLaw sched rest b dom s c')).weights.map Prod.fst,
      let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
        A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
        hdistinct hreturned hwt het hmu hnu s c' ω
      ∀ u ∈ obs.handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key,
          u.nullifier = R0P.nullifierHash (scheduleTraceKey sched hnonempty ω.1 j) salt := by
  intro s c' ω hω
  let L := drawLaw sched rest b dom s c'
  apply observe_honestNF_of_traceRoster Phi sched hnonempty aux availState ioOk ioNext s0
    contents_exact htz A_avail rngCap initial simInitial cost charges exposed D d0 x0
    interp hok own camp hdistinct hreturned hwt het hmu hnu s c' L
    (scheduleTraceKey sched hnonempty) (scheduleTraceSalts sched hnonempty) _ ω hω
  intro t ht row
  exact scheduleTraceLookup sched hnonempty t.1 (hm t.1 (joint_support Phi L t ht).1) row

#print axioms scheduleTraceLookup
#print axioms observe_honestNF_scheduleTraceKey

end AspisE2E.F2Morning
