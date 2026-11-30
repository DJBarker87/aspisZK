import V1FieldKernel
import V1UniformCoordinates

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Fix the received challenge before rendering. -/
def gatesAt {C : Type} (g : Gates32 C) (c : C) : Gates32 Unit :=
  ⟨fun _ => g.extraMask9 c,fun _ => g.distinctCircles c,fun _ => g.queryAccepted c,
    fun _ => g.traceGuard c,fun _ => g.guard4 c⟩

theorem render32_label {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : C × Y → R → Pi) (pc : PC) (c : C) (r : R) (y : Option Y) :
    render32 e g publish pc c r (some (y.map (fun z => (c,z)))) =
      render32 e (gatesAt g c) (fun z => publish (c,z)) pc () r (some y) := by
  cases y <;> rfl

theorem render32_no_sample {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : C × Y → R → Pi) (pc : PC) (c : C) (r : R) :
    render32 e g publish pc c r none =
      render32 e (gatesAt g c) (fun z => publish (c,z)) pc () r none := rfl

section Attempt
variable {F E A B Ch C : Type} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
  [Fintype A] [Fintype B] [Fintype C] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)


variable {PC TR Pi : Type}

/-- Pointwise attempt kernel: issued public record, sampler failure scalar,
public gates/environment, and a field-record publisher. No challenge carrier. -/
def publicAttemptKernel (record : Public F E Ch n m nq) (failure : ℚ)
    (e : Environment32 PC) (g : Gates32 Unit)
    (publish : (URecord F nq × V F E n m nq) → TR → Pi)
    (pc : PC) (r : TR) (o : Outcome31 Pi) : ℚ :=
  failure * indicator (render32 e g publish pc () r none = o) +
    (1-failure) * publicFieldExpect pivot base aSource bSource terminal bTyped record
      (fun y => indicator (render32 e g publish pc () r (some y) = o))

local instance outputFiniteAttemptKernel : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance


theorem attemptLaw_kernel {TC J : Type} [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
    [Nonempty TC] [Nonempty J] [Nonempty TR]
    (issued : C → Public F E Ch n m nq) (cOf : TC → C) (joint : J → Option (A × B))
    (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (o : Outcome31 Pi) :
    attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc o =
    average (fun tc => average (fun r =>
      publicAttemptKernel pivot base aSource bSource terminal bTyped (issued (cOf tc))
        (push uniform joint none) e (gatesAt g (cOf tc))
        (fun z => publish (cOf tc,z)) pc r o)) := by
  unfold attemptLaw32 publicAttemptKernel
  congr 1
  funext tc
  congr 1
  funext r
  rw [field_expect_delta]
  simp only [render32_no_sample, render32_label]

end Attempt

/-- Independent TC/TR coordinate restrictions preserve any combined kernel.
The output kernel need not be a probability law for this identity. -/
theorem average_two_coordinates {I J K L B : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype B] [Nonempty B]
    (ei : I → J) (hi : Function.Injective ei) (ek : K → L) (hk : Function.Injective ek)
    (f : (I → B) → (K → B) → ℚ) :
    average (fun t : J → B => average (fun r : L → B => f (t ∘ ei) (r ∘ ek))) =
      average (fun t => average (f t)) := by
  simp_rw [average_coordinates ek hk]
  exact average_coordinates ei hi (fun t => average (f t))

#print axioms render32_label
#print axioms render32_no_sample
#print axioms attemptLaw_kernel
#print axioms average_two_coordinates
end V1Close
