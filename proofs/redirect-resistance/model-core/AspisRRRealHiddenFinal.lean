import AspisRRRealAssembleFinal
import AspisRRRealHidden

/-! Premise `h3` of `rr_delivered_generic_final` discharged from the generic B3
bound (AspisRRRealHidden.lean), for every extractor coin, with
B3 := n * ((Qh + S + I) * eps): `n` bounds the honest-call requests,
`Qh + S + I` the total read count by the budgets `hb` already in the final
theorem, `eps` the provider constant of `PatchFresh`.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealHiddenFinal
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
    (eps : ℚ) (Qh S I k n : Nat) (heps : 0 ≤ eps)
    (hC : CoinResample law slaw) (hPF : PatchFresh RP slaw eps)
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    (∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps)) ∧
      mean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps) := by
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
      n * (((Qh + S + I : Nat) : ℚ) * eps) :=
    fun c => b3_le RP E ctx V RelS (extF D c) law slaw eps heps hC hPF C n (Qh + S + I) hT
  refine ⟨hc, ?_⟩
  rw [← cmean_eq_mean]
  calc cmean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)))
      ≤ cmean (fun _ : Coins => (n : ℚ) * (((Qh + S + I : Nat) : ℚ) * eps)) := cmean_mono hc
    _ = n * (((Qh + S + I : Nat) : ℚ) * eps) := cmean_const _

/-- `rr_delivered_generic_final` with B3 replaced by `n * ((Qh + S + I) * eps)`.
The premise `h3` is gone; in its place: `heps`, `hC` (law), `hPF` (provider),
`hn` (at most `n` honest-call requests, refused ones included). -/
theorem rr_delivered_generic_final_b3
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 B2 eps : ℚ) (Qh S I k n : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = Input.statement)
    (hT : VisibleTransportFor RP E ctx law C eps0)
    (hA : SimDeliveredAlignedFor RP E V ctx law C)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (h2 : mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B2)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RP slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Kcount (Qh + S + I) k + B2 + n * (((Qh + S + I : Nat) : ℚ) * eps) + eps0 +
        mean (fun c : Coins => witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryC RP E V ctx x0 C (extF D c))) :=
  rr_delivered_generic_final RP E V ctx D x0 law olaw C eps0 B2 _ Qh S I k hver hstmt hT hA hI hG hb h2
    (h3_of_patchFresh RP E V ctx D law slaw C eps Qh S I k n heps hC hPF hb hn).2

end AspisRR.RealHiddenFinal

#check @AspisRR.RealHiddenFinal.h3_of_patchFresh
#check @AspisRR.RealHiddenFinal.rr_delivered_generic_final_b3
#print axioms AspisRR.RealHiddenFinal.h3_of_patchFresh
#print axioms AspisRR.RealHiddenFinal.rr_delivered_generic_final_b3
end
