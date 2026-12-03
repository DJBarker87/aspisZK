import AspisRRRealHiddenFinal
import AspisRRBlitzGlueHidden

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)

/-- `h3`, for every extractor coin and hence averaged. -/
theorem h3_of_patchFresh
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps delta : ℚ) (Qh S I k n : Nat) (heps : 0 ≤ eps) (hd : 0 ≤ delta)
    (hC : CoinResample law slaw) (hPF : Hidden.PatchFresh RP slaw eps delta)
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    (∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta)) ∧
      mean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta) := by
  have hT : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ Qh + S + I ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n := by
    intro d hd
    obtain ⟨b1, b2, b3, _⟩ := hb d hd d.oracle
    have c1 : readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh := b1
    have c2 : readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S := b2
    have c3 : readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I := b3
    refine ⟨?_, hn d hd⟩
    rw [nReads_eq]
    omega
  have hc : ∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
      n * (((Qh + S + I : Nat) : ℚ) * eps + delta) :=
    fun c => Hidden.b3_le RP E ctx V RelS (extF D c) law slaw eps delta heps hd hC hPF C n (Qh + S + I) hT
  refine ⟨hc, ?_⟩
  rw [← cmean_eq_mean]
  calc cmean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)))
      ≤ cmean (fun _ : Coins => (n : ℚ) * (((Qh + S + I : Nat) : ℚ) * eps + delta)) := cmean_mono hc
    _ = n * (((Qh + S + I : Nat) : ℚ) * eps + delta) := cmean_const _

end AspisRR.BlitzGlue
#check @AspisRR.BlitzGlue.h3_of_patchFresh
#print axioms AspisRR.BlitzGlue.h3_of_patchFresh
end
