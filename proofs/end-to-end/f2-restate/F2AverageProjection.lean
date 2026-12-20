import F2AverageAlternative

/-! Erase both reduction-private coordinates. The compiled schedule
and conditional draw must be functions of the untagged tape alone.
Tests may inspect the entire remaining run, including oracle history. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend ManySpend.FiniteLaw AspisRRFastDec
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisE2E.F2Keyed AspisE2E.F2Law
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ

variable {I : Type} (Phi : Law (Record I)) (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)

def untag {D : I → Type} (a : Σ i : Record I, D i.1) : Σ i, D i := ⟨a.1.1,a.2⟩

theorem untag_mass {D : I → Type} (L : ∀ i, Law (D i)) (E : (Σ i, D i) → Prop) :
    (Law.sigmaD Phi (fun i => L i.1)).mass (fun a => E (untag a)) =
      (Law.sigmaD (push Phi Prod.fst) L).mass E := by
  rw [mass_expectation,mass_expectation,tagged_expectation,tagged_expectation,expectation_push]
  rfl

theorem drawLaw_private_mass (n : Nat) (E : (Σ i, TapeDraw sched i) → Prop) :
    let P := Law.sigmaD Phi (fun _ => uniformLaw (Batch n))
    let sch := fun z : (Σ _ : Record I, Batch n) => sched z.1.1
    let L := drawLaw sch (fun z => rest z.1.1) b dom s coins
    (Law.sigmaD P L).mass (fun z => E ⟨z.1.1.1,z.2⟩) =
      (Law.sigmaD (push Phi Prod.fst) (drawLaw sched rest b dom s coins)).mass E := by
  intro P sch L
  let base := drawLaw sched rest b dom s coins
  exact (erase_mass Phi (fun i => base i.1) (uniformLaw (Batch n))
    (fun a => E (untag (D := TapeDraw sched) a))).trans (untag_mass Phi base E)

theorem drawLaw_base_mass (E : (Σ i, TapeDraw sched i) → Prop) :
    (baseLaw Phi (drawLaw (fun i => sched i.1) (fun i => rest i.1) b dom s coins)).mass
        (fun a => E ⟨a.1.1,a.2⟩) =
      (Law.sigmaD (push Phi Prod.fst) (drawLaw sched rest b dom s coins)).mass E :=
  untag_mass Phi (drawLaw sched rest b dom s coins) E

#print axioms untag_mass
#print axioms drawLaw_base_mass
#print axioms drawLaw_private_mass
end AspisE2E.F2Average
