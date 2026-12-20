import F2MorningReplayCommonSeed

/-! Fixed common coins supply the original counted driver without
putting its dependent simulator protocol tags in the ROM input. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealSwap
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open ManySpend ManySpend.Multi ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P (PC50)
open PVSim.Causal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Row pivot K E) (fallback : Fin m) (entry : Nat → Fin m) (serialize : Serializer8)
private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script (K : Type) := Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
private abbrev Receipt := PRun AspisRR.Public Request Pub Bytes State Unit (Bool × WalletStore × WalletStore)

variable (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
  WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
variable (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))

/-- A tape with one shared ordinal source per call has the same complete
driver law as the original eagerly sampled independent row tapes. -/
theorem driver_common_expectation {D : Nat} [Nonempty (Fin D)]
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    (hPhase : RP.simulateP = MultiRpl.phases rows fallback serialize)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (hRoute : ∀ r, RP.base.allowed () r → Allowed (schedulePolicy rows entry) r)
    (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
    (O : Unit × Request → Option AspisRR.Public)
    (hO : ∀ r, RP.base.allowed () r → O ((),r) = some r.publicInput)
    (F : Point → WitnessHardnessN1.Key) (wallet : Law PC50) (n : Nat) (p : Script K)
    (hCalls : CallsBelow n (forget F p)) (st ss : WalletStore) (s : OracleState Bytes State)
    (test : (Receipt × List AspisRR.Public) × List Point → ℚ) :
    let P := MultiTable.protocols rows
    let runView := fun coins =>
      let q := (compileJ RP env (withReplayCoins rows v n coins) x0 p () st ss 0 0 0 s).toKQ O
      test (run F q,qs F q)
    expectation (tapeLaw (replayCoinLaw P wallet) n) runView =
      expectation (tapeLaw (commonOrdinalLaw D wallet) n)
        (fun t => runView (fun i => fromCommonOrdinals P cover (t i))) := by
  intro P runView
  let C := compileDraw rows entry serialize RP env x0 O v.oracle v.ownCoins p st ss 0 0 0 s
  let M := push (commonOrdinalLaw D wallet) (fromCommonOrdinals P cover)
  have hFits : C.Fits F n :=
    compileDraw_fits rows entry serialize RP env v x0 O F p st ss 0 0 0 n s hCalls
  rw [driver_selected_expectation rows fallback entry serialize RP env hPhase hdistinct hRoute v x0 O hO
      F wallet n p hCalls st ss s test]
  change expectation (DrawTree.selected F wallet (fun j => FiniteDraw.eval (rowDraw (P j))) C) test = _
  rw [← DrawTree.selected_expectation_congr F wallet (Multi.rowTapeLaw P)
    (fun j => FiniteDraw.eval (rowDraw (P j))) (fun j t => (rowDraw_expectation P j t).symm)]
  rw [← DrawTree.eager_coins_expectation F (replayCoin P (v.simSamplerCoins 0)) wallet
    (Multi.rowTapeLaw P) M (commonOrdinal_coordinate P cover wallet) C n hFits test]
  rw [expectation_tapeLaw_project (commonOrdinalLaw D wallet) M _ (fun t => (expectation_push _ _ _).symm)]
  apply congrArg (expectation (tapeLaw M n))
  funext xs
  let w := withReplayCoins rows v n xs
  have ht (k : Fin n) : replayCoin P (w.simSamplerCoins (0+k.val)) = xs k := by
    simp only [Nat.zero_add, w, withReplayCoins, k.isLt, dite_eq_left, replayCoin]
  have he := DrawTree.eager_resolve F (replayCoin P (v.simSamplerCoins 0)) C
    (fun k => replayCoin P (w.simSamplerCoins k)) 0 n xs ht hFits
  have hRes := resolve_compileDraw rows entry serialize RP env w x0 O p st ss 0 0 0 s
  have hp := compileJ_selected_provider rows fallback entry serialize RP hPhase hdistinct hRoute
    env w x0 O hO p st ss 0 0 0 s
  rw [he]
  change DrawTree.resolve (fun k => replayCoin P (w.simSamplerCoins k)) C 0 = _ at hRes
  change _ = test (run F ((compileJ RP env w x0 p () st ss 0 0 0 s).toKQ O),
    qs F ((compileJ RP env w x0 p () st ss 0 0 0 s).toKQ O))
  rw [hRes, hp]

#print axioms driver_common_expectation
end AspisE2E.F2Morning.Probe
