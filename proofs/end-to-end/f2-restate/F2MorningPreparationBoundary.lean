import F2MorningErrorTransport
import AbstractCutBound

/-! The source note/preparation stage can fail before it has a compiled
row. Keep that outcome in the outer law instead of manufacturing a
compiled row for the failed attempt. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Classical HonestCall ManySpend.FiniteLaw
open AspisE2E.F2Keyed
open AspisE2E.F2WitnessIdeal (mass_true)
open ManySpend.RrFinalM2 (tableLawExp)

def preparedWeights {E I : Type} : List (Except E I × ℚ) → List (I × ℚ)
  | [] => []
  | (.error _, _) :: tail => preparedWeights tail
  | (.ok i, mass) :: tail => (i, mass) :: preparedWeights tail

private theorem preparedWeights_expectation {E I : Type}
    (ws : List (Except E I × ℚ)) (abort : E → ℚ) (success : I → ℚ) :
    listExpect ws (fun
      | .error e => abort e
      | .ok i => success i) =
      listExpect ws (fun
        | .error e => abort e
        | .ok _ => 0) + listExpect (preparedWeights ws) success := by
  induction ws with
  | nil => simp [listExpect, preparedWeights]
  | cons entry ws ih =>
    obtain ⟨out, q⟩ := entry
    cases out <;> simp only [preparedWeights, listExpect, List.map_cons, List.sum_cons, mul_zero,
      zero_add] at ih ⊢ <;> linarith only [ih]

def preparedCarrier {E I : Type} (D : I → Type) : Except E I → Type
  | .error _ => Unit
  | .ok i => D i

def preparationJointLaw {E I : Type} {D : I → Type}
    (prep : Law (Except E I)) (L : ∀ i, Law (D i)) : Law (Σ out : Except E I, preparedCarrier D out) :=
  Law.sigmaD prep (fun out =>
    match out with
    | .error _ => point ()
    | .ok i => L i)

def preparationTest {E I : Type} {D : I → Type}
    (abort : E → Prop) (win : ∀ i, D i → Prop) :
    (out : Except E I) → preparedCarrier D out → Prop
  | .error e, _ => abort e
  | .ok i, d => win i d

/-- Exact failed-attempt mass plus the original per-tape campaign event
weighted by the ready portion of the preparation law. -/
theorem preparation_event_mass {E I : Type} {D : I → Type}
    (prep : Law (Except E I)) (L : ∀ i, Law (D i))
    (abort : E → Prop) (win : ∀ i, D i → Prop) :
    (preparationJointLaw prep L).mass (fun ω => preparationTest abort win ω.1 ω.2) =
      prep.mass (fun
        | .error err => abort err
        | .ok _ => False) +
        listExpect (preparedWeights prep.weights) (fun i => (L i).mass (win i)) := by
  unfold preparationJointLaw
  rw [sigmaD_mass prep _ (preparationTest abort win)]
  have hx : (fun out : Except E I =>
        ((match out with
          | .error _ => point ()
          | .ok i => L i) : Law (preparedCarrier D out)).mass (preparationTest abort win out)) =
      (fun out => match out with
        | .error err => PTOP.T1AssemblyPivot.indicator (abort err)
        | .ok i => (L i).mass (win i)) := by
    funext out
    cases out with
    | error err =>
      change (point ()).mass (fun _ : Unit => abort err) = _
      rw [mass_expectation, expectation_const]
    | ok i => rfl
  rw [hx]
  exact (preparedWeights_expectation prep.weights
    (fun err => PTOP.T1AssemblyPivot.indicator (abort err))
    (fun i => (L i).mass (win i))).trans (by
      rw [mass_expectation]
      congr 1
      apply congrArg (listExpect prep.weights)
      funext out
      cases out <;> simp [PTOP.T1AssemblyPivot.indicator])

/-- Once the caller supplies the weighted ready-law relation, the actual
per-tape experiment can be reused directly. The hypothesis concerns
weighted events of the admitted inputs and is not inferred from any
property of the inner campaign draw. -/
theorem preparation_ready_campaign_mass {E I : Type} {D : I → Type}
    (prep : Law (Except E I)) (Phi : Law I) (L : ∀ i, Law (D i)) (readyMass : ℚ)
    (win : ∀ i, D i → Prop)
    (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      readyMass * tableLawExp Phi g) :
    (preparationJointLaw prep L).mass (fun ω => preparationTest (fun _ => False) win ω.1 ω.2) =
      readyMass * tableLawExp Phi (fun i => (L i).mass (win i)) := by
  rw [preparation_event_mass, hReady]
  have hNoAbort : prep.mass (fun e : Except E I => match e with
      | .error _ => False
      | .ok _ => False) = 0 :=
    AspisRR.RealHidden.mass_zero prep _ (fun out h => by cases out <;> exact h)
  rw [hNoAbort, zero_add]

open ManySpend ManySpend.Multi AspisRRFastDec
open AspisE2E.F2Law (TapeDraw drawLaw)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

/-- Install the exact existing conditional draw on prepared inputs. The
outer preparation errors carry no compiled schedule or honest proof. -/
theorem preparation_existing_draw_mass {E I : Type} (prep : Law (Except E I)) (Phi : Law I)
    (sched : I → List CompiledPayment)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (readyMass : ℚ) (view : (Σ i, TapeDraw sched i) → WitnessProjection)
    (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      readyMass * tableLawExp Phi g) :
    let L := drawLaw sched rest b dom s coins
    (preparationJointLaw prep L).mass (fun ω => preparationTest (fun _ => False)
      (fun i d => projectedWitnessWin (view ⟨i, d⟩)) ω.1 ω.2) =
      readyMass * (Law.sigmaD Phi L).mass (fun a => projectedWitnessWin (view a)) := by
  intro L
  rw [preparation_ready_campaign_mass prep Phi L readyMass
    (fun i d => projectedWitnessWin (view ⟨i, d⟩)) hReady,
    sigmaD_mass Phi L (fun i d => projectedWitnessWin (view ⟨i, d⟩))]

#print axioms preparation_event_mass
#print axioms preparation_ready_campaign_mass
#print axioms preparation_existing_draw_mass
end AspisE2E.F2Morning
