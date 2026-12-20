import F2NightRosterTrace

/-! Apply the private-trace lookup in the frozen F2 witness observation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open HonestCall
open AspisE2E.F2Law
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

/-- The `hHon` conclusion for the actual F2 observation. The roster lookup
is supplied at each scheduled row and the proof uses it at actual parsed
calls only. -/
theorem observe_honestNF_of_traceRoster {I S UA W Aux : Type}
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
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (L : ∀ i, Law (TapeDraw sched i))
    {NU : Nat} (keys : I → Fin NU → Key) (salts : I → Fin NU → List Key)
    (hRoster : ∀ (ω : Σ i, TapeDraw sched i), ω ∈ (Law.sigmaD Phi L).weights.map Prod.fst →
      ∀ i : Fin (sched ω.1).length, ∃ (j : Fin NU) (slot : Nat),
        traceInputKey (sched ω.1)[i].compiled = keys ω.1 j ∧
        (salts ω.1 j)[slot]? = some (traceInputSalt (sched ω.1)[i].compiled))
    (ω : Σ i, TapeDraw sched i) (hω : ω ∈ (Law.sigmaD Phi L).weights.map Prod.fst) :
    let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz A_avail rngCap
      initial simInitial cost charges exposed D d0 x0 interp hok own camp hdistinct hreturned hwt het hmu hnu s c' ω
    ∀ u ∈ obs.handed.filterMap AspisRREnv.realSourceParser.parse,
      ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (keys ω.1 j) salt := by
  dsimp only
  have hi := (joint_support Phi L ω hω).1
  unfold observe
  rw [dite_eq_left hi]
  apply firstObservation_honestNF_of_traceRoster (cs := sched ω.1) (hn := hnonempty ω.1)
    (salts := salts ω.1)
  · exact F2Fac.actual_eq _ _ _ _ _ _ _ _ _
  · exact hreturned ω.1 hi
  · intro i u hu
    exact hRoster ω hω i

#print axioms observe_honestNF_of_traceRoster

end AspisE2E.F2Night
