import MultiRplLaw

/-! Exact projection of the existing wallet draw law onto the in-domain
oracle table and finite simulator wallet coins. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)

theorem expectation_tapeLaw_project {S T : Type} (source : Law S) (target : Law T)
    (f : S → T)
    (h : ∀ test, expectation source (fun x => test (f x)) = expectation target test)
    (n : Nat) (test : (Fin n → T) → ℚ) :
    expectation (tapeLaw source n) (fun tape => test (fun i => f (tape i))) =
      expectation (tapeLaw target n) test := by
  induction n with
  | zero =>
    simp only [tapeLaw, expectation_point]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [tapeLaw, expectation_bind, expectation_push]
    have hc (head : S) (tail : Fin n → S) :
        (fun i => f ((Fin.cons head tail : Fin (n + 1) → S) i)) =
          Fin.cons (f head) (fun i => f (tail i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp_rw [hc]
    calc
      _ = expectation source (fun head => expectation (tapeLaw target n)
          (fun tail => test (Fin.cons (f head) tail))) := by
        apply congrArg (expectation source)
        funext head
        exact ih (fun tail => test (Fin.cons (f head) tail))
      _ = _ := h (fun head => expectation (tapeLaw target n)
        (fun tail => test (Fin.cons head tail)))

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {m : Nat} {pivot : Fin 10 → Bool}
variable (P : Fin m → PublicProtocol pivot K E)

def walletDrawView (dom : Finset Bytes) (n : Nat)
    (d : Draw Unit Bytes State (Multi.TableSeed P)) : (↥dom → State) × (Fin n → PC50) :=
  (fun q => d.oracle q.val, fun k => (d.simSamplerCoins k.val).simCoins)

def walletViewLaw (dom : Finset Bytes) (n : Nat) (wallet : Law PC50) :
    Law ((↥dom → State) × (Fin n → PC50)) :=
  bind (uniformLaw (↥dom → State)) (fun table =>
    push (tapeLaw wallet n) (fun sim => (table, sim)))

theorem lawInd_walletDrawView (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (E' : ((↥dom → State) × (Fin n → PC50)) → Prop) :
    (MultiRpl.lawInd P dom n rest wallet).mass (fun d => E' (walletDrawView P dom n d)) =
      (walletViewLaw dom n wallet).mass E' := by
  rw [mass_expectation, mass_expectation, MultiRpl.lawInd_expectation]
  simp only [walletViewLaw, expectation_bind, expectation_push]
  apply congrArg (expectation (uniformLaw (↥dom → State)))
  funext table
  have hv (real sim : Fin n → Multi.TableSeed P) :
      walletDrawView P dom n (MultiRpl.drawOfInd P dom n rest table real sim) =
        (table, fun i => (sim i).simCoins) := by
    apply Prod.ext
    · funext q
      simp only [walletDrawView, MultiRpl.drawOfInd, MultiCampaign.drawOf, dite_eq_left q.property]
    · funext i
      simp only [walletDrawView, MultiRpl.drawOfInd, MultiCampaign.seedAt, dite_eq_left i.isLt]
  simp only [hv, expectation_const]
  refine expectation_tapeLaw_project (Multi.tableSeedLaw P wallet) wallet
    (fun seed => seed.simCoins) ?_ n (fun sim => PTOP.T1AssemblyPivot.indicator (E' (table, sim)))
  intro test
  simp only [Multi.tableSeedLaw, expectation_bind, expectation_push, expectation_const]

#print axioms lawInd_walletDrawView
end AspisE2E.F2Morning
