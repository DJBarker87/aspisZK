import ProgramFiniteBind
import PublicSeedCore
import PublicRetrySampler

noncomputable section
namespace ManySpend.PublicSampler
open HonestCall ManySpend.FiniteLaw
set_option autoImplicit false

/-- A normalized list law for dependent finite draws. Each conditional fibre
is sampled uniformly; different fibre sizes do not bias the earlier draw. -/
def dependentLaw {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)] :
    Law (DependentSeed T J R F) :=
  bind (uniformLaw T) (fun t => bind (uniformLaw (R t)) (fun r =>
    bind (uniformLaw J) (fun j => push (uniformLaw (F t)) (fun f => ⟨t,r,j,f⟩))))

theorem expectation_dependentLaw {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)]
    (test : DependentSeed T J R F → ℚ) :
    expectation dependentLaw test = dependentExpect test := by
  simp only [dependentLaw,expectation_bind,expectation_push,expectation_uniform,dependentExpect]

/-- Independent attempts, represented directly as the interface's finite
weighted list law. No Fintype instance for the final observation is needed. -/
def tapeLaw {S : Type} (draw : Law S) : (n : Nat) → Law (Fin n → S)
  | 0 => point Fin.elim0
  | n+1 => bind draw (fun head : S => push (tapeLaw draw n)
      (fun tail : Fin n → S => (Fin.cons head tail : Fin (n+1) → S)))

theorem expectation_tapeLaw {S : Type} (draw : Law S) :
    ∀ (n : Nat) (test : (Fin n → S) → ℚ),
      expectation (tapeLaw draw n) test = tapeExpect (expectation draw) n test := by
  intro n
  induction n with
  | zero =>
    intro test
    simpa only [tapeLaw,tapeExpect] using (expectation_point (Fin.elim0 : Fin 0 → S) test)
  | succ n ih =>
    intro test
    simp only [tapeLaw,expectation_bind,expectation_push,tapeExpect]
    apply congrArg (expectation draw)
    funext head
    exact ih _

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.expectation_dependentLaw
#print axioms ManySpend.PublicSampler.expectation_tapeLaw
