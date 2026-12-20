import F2MorningRandomizedDriver

/-! Join the original counted driver and the bounded selected-row law.
Keep the SHA table, public answers and wallet coin law as supplied. -/
set_option autoImplicit false
set_option maxRecDepth 8192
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

namespace DrawTree
variable {m : Nat} {Coin R : Type} {T : Fin m → Type}

theorem selected_expectation_congr (F : Point → WitnessHardnessN1.Key) (wallet : Law Coin)
    (L M : ∀ j, Law (T j)) (h : ∀ j test, expectation (L j) test = expectation (M j) test)
    (p : DrawTree Coin T R) (test : R × List Point → ℚ) :
    expectation (selected F wallet L p) test = expectation (selected F wallet M p) test := by
  induction p generalizing test with
  | done => rfl
  | skip _ ih => exact ih test
  | call j k ih =>
    simp only [selected, expectation_bind, ih, h]
  | kdf q _ ih =>
    simp only [selected, expectation_push, ih]
end DrawTree

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Row pivot K E) (fallback : Fin m) (entry : Nat → Fin m) (serialize : Serializer8)
private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script (K : Type) := Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
private abbrev Receipt := PRun AspisRR.Public Request Pub Bytes State Unit (Bool × WalletStore × WalletStore)

private abbrev RCoin := ReplayCoin (MultiTable.protocols rows)

/-- Install only the actual eager simulator coordinates used during
the original finite ordinal window. -/
def withReplayCoins (v : WView Bytes State (MultiTable.Seed rows)) (n : Nat)
    (coins : Fin n → RCoin rows) : WView Bytes State (MultiTable.Seed rows) :=
  {v with simSamplerCoins := fun k =>
    if hk : k < n then ⟨(v.simSamplerCoins k).realCoins,(coins ⟨k,hk⟩).1,(coins ⟨k,hk⟩).2⟩
    else v.simSamplerCoins k}

variable (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
  WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
variable (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))

/-- The original normalized driver and the bounded selected-row driver
agree jointly on the full journal, handed statements and KDF trace. -/
theorem driver_selected_expectation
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
    let C := compileDraw rows entry serialize RP env x0 O v.oracle v.ownCoins p st ss 0 0 0 s
    expectation (tapeLaw (replayCoinLaw P wallet) n) (fun coins =>
      let q := (compileJ RP env (withReplayCoins rows v n coins) x0 p () st ss 0 0 0 s).toKQ O
      test (run F q,qs F q)) =
    expectation (DrawTree.selected F wallet (fun j => FiniteDraw.eval (rowDraw (P j))) C) test := by
  intro P C
  have hFits : C.Fits F n :=
    compileDraw_fits rows entry serialize RP env v x0 O F p st ss 0 0 0 n s hCalls
  rw [← DrawTree.selected_expectation_congr F wallet (Multi.rowTapeLaw P)
    (fun j => FiniteDraw.eval (rowDraw (P j))) (fun j t => (rowDraw_expectation P j t).symm)]
  rw [← DrawTree.eager_expectation F (replayCoin P (v.simSamplerCoins 0)) wallet
    (Multi.rowTapeLaw P) C n hFits test]
  change expectation (tapeLaw (replayCoinLaw P wallet) n) _ =
    expectation (tapeLaw (replayCoinLaw P wallet) n) _
  apply congrArg (expectation (tapeLaw (replayCoinLaw P wallet) n))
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
  change test (run F ((compileJ RP env w x0 p () st ss 0 0 0 s).toKQ O),
    qs F ((compileJ RP env w x0 p () st ss 0 0 0 s).toKQ O)) = _
  rw [hRes, hp]

#print axioms driver_selected_expectation
end AspisE2E.F2Morning.Probe
