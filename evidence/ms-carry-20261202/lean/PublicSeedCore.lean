import V1FiniteLaw

noncomputable section
namespace ManySpend.PublicSampler
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
set_option autoImplicit false

/-- A generic dependent finite draw. All constructors and projections are
checked before instantiating any concrete protocol support. -/
structure DependentSeed (T J : Type) (R F : T → Type) where
  tc : T
  tr : R tc
  joint : J
  fields : F tc

def dependentExpect {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    (test : DependentSeed T J R F → ℚ) : ℚ :=
  average (fun t => average (fun r => average (fun j => average (fun f => test ⟨t,r,j,f⟩))))

theorem dependentExpect_const {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)] (q : ℚ) :
    dependentExpect (T:=T) (J:=J) (R:=R) (F:=F) (fun _ => q) = q := by
  simp only [dependentExpect,average_const]

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.dependentExpect_const
