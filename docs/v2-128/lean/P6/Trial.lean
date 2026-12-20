import P6.Failure
import P6.Scan
import P6.Circle

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.ZK.Honest.Trial
open PMF V2.Sound V2.Sound.RO

abbrev Triple := Fin 3 → Fin 16 → Digest
abbrev ScanWords := Fin 64 → Line₁
abbrev Words (X : Type) := (Triple × ScanWords) × X
abbrev Attempt := Honest.Tape M F Record.excluded

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

omit [Nonempty X] in
theorem marginal (P : X → Prop) (f : Y → X) {c : ℚ}
    (law : prob (event P) ≤ c)
    (same : prob (event (P ∘ f)) = prob (event P)) :
    chance (uniformOfFintype Y) (P ∘ f) ≤ (c : ℝ) := by
  have h := same.le.trans law
  rw [mass_eq] at h
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_div,Rat.cast_natCast,div_eq_inv_mul,Rat.cast_sum] at cast
  unfold chance avg
  simp only [uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum]
  simp only [apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_one,Rat.cast_zero] at cast
  exact cast

omit [Nonempty X] in
theorem fst (P : X → Prop) :
    prob (event fun z : X × Y => P z.1) = prob (event P) := by
  simpa only [and_true,certain,mul_one] using independent P (fun _ : Y => True)

variable (e : Fin orderF ≃ F) (maps : Words X → Attempt)

def trial (x : Words X) : Attempt :=
  { maps x with circle := circles e x.1.1, scan := chooseSet x.1.2 }

local notation "μ" => uniformOfFintype (Words X)

theorem scan :
    chance μ (fun x => (trial e maps x).scan = none) ≤ (Rate.scan : ℝ) := by
  apply marginal _ (fun x : Words X => x.1.2) scan_abort
  refine (fst (Y := X) (fun z : Triple × ScanWords => chooseSet z.2 = none)).trans ?_
  simpa only [true_and,certain,one_mul] using
    independent (fun _ : Triple => True) (fun x : ScanWords => chooseSet x = none)

set_option maxRecDepth 2048 in
theorem circle :
    chance μ (fun x => (trial e maps x).circle = none) ≤ (Rate.circle : ℝ) :=
  marginal (fun x : Triple => circles e x = none) (fun x : Words X => x.1.1) (circle_abort e)
    ((fst (Y := X) (fun z : Triple × ScanWords => circles e z.1 = none)).trans
      (fst (Y := ScanWords) (fun x : Triple => circles e x = none)))

variable {E : Type}
local notation "run" => trial e maps

/-- Only the algebraic tests remain conditional. A zero specialisation
is a failure in the premise for every minor. -/
theorem publication
    (lines : Screen μ M E 21 128520 (1/(2097152-20)))
    (trace : Screen μ M E 65 15870 ((Rate.density : ℝ)/(base : ℝ)))
    (helper : Screen μ F E 18 47770 (accepted : ℝ))
    (mask : Screen μ F E 18 70386 (accepted : ℝ))
    (hl : Chain lines) (ht : Chain trace) (hh : Chain helper) (hm : Chain mask)
    (vectors : Helpers μ F (V2.Sound.atom : ℝ))
    (minors : ∀ i, (run i).circle ≠ none → (run i).scan ≠ none →
      ¬Chain.fails lines i → ¬Chain.fails trace i → ¬Chain.fails helper i →
      ¬Chain.fails mask i → ¬Helpers.singular μ vectors i → Minors (run i) G) :
    9387089/10000000 < chance μ (fun i => guard run i = .inr (some i)) ∧
    yes (retry μ (guard run) noPublication 8 []) < 1992/10^13 := by
  let c : Certificate μ run E G := ⟨lines,trace,helper,mask,vectors,circle e maps,
    scan e maps,fun i a b l t h m => minors i a b (mt (hl.firstRoot i).mp l)
      (mt (ht.firstRoot i).mp t) (mt (hh.firstRoot i).mp h) (mt (hm.firstRoot i).mp m)⟩
  exact ⟨(Honest.publication μ run c).1,eightErrors μ run (missing μ run c) (scan e maps)⟩

#print axioms marginal
#print axioms fst
#print axioms scan
#print axioms circle
#print axioms publication
end V2.ZK.Honest.Trial
