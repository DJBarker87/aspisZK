import CoverLateSupport

/-! The public A-chart prescribes all early wires at once. Boundary consistency
recovers the missing coefficient of each wire, so changing the helper challenge
can preserve rows14..24 without preserving row25 or any late value. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local irreducible] valueT supportT sE sMT sN

/-- The existing inverse chart recovers every complete early wire under its
running boundary. This works in every characteristic. -/
theorem early_chart_unique {F : Type} [Field F] {n : Nat}
    (alpha : Fin n → F) (p q : F × Rounds F n)
    (hp : boundaries n alpha p.1 p.2 = 0)
    (hq : boundaries n alpha q.1 q.2 = 0)
    (hc : freeChart p = freeChart q) : p = q := by
  have hm := congrArg Prod.fst hc
  change p.1 = q.1 at hm
  have hf := congrArg Prod.snd hc
  refine Prod.ext hm ?_
  calc
    p.2 = decodeRounds n alpha p.1 (freeChart p).2 := (decode_unique n alpha p.1 p.2 hp).symm
    _ = decodeRounds n alpha q.1 (freeChart q).2 := by rw [hm,hf]
    _ = q.2 := decode_unique n alpha q.1 q.2 hq

variable {F E A B Ch : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
variable {n m nq : Nat}

/-- The two triangular surjectivity premises prescribe U and the entire early
free chart simultaneously, without degree or witness validity. -/
theorem u_chart_masks (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (pass : specPassT pivot base aSource bSource c bTyped)
    (u : UT pivot base c) (chart : Chart F n) :
    ∃ masks : A × B,
      (valueT pivot base aSource bSource terminal c bTyped T hT masks).1 = u ∧
      (valueT pivot base aSource bSource terminal c bTyped T hT masks).2.1 = chart := by
  obtain ⟨b,hb⟩ := u_masks_realized pivot base aSource bSource c bTyped T hT pass u
  obtain ⟨a,ha⟩ := affine_surjective (sE pivot aSource c) pass.1
    (sN pivot bSource terminal c T b).1 chart
  refine ⟨(a,b),?_,?_⟩
  · unfold valueT
    exact hb
  · unfold valueT
    exact ha

/-- Project the ideal support equation onto chart and zero early boundaries. -/
theorem supportT_early [Fintype F] [Fintype E]
    (pivot : Fin n → Bool) (base : Subfield F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (y : UT pivot base c × V F E n m nq)
    (hy : y ∈ supportT pivot base terminal c) :
    chartP y.2.2 = y.2.1 ∧ boundaries n c.alpha y.2.2.1.1 y.2.2.1.2.1 = 0 := by
  have eq := congrArg Prod.fst ((mem_supportT pivot base terminal c y).mp hy)
  have chart : y.2.1-chartP y.2.2 = 0 := congrArg Prod.fst eq
  have bound := congrArg (fun z => z.2.1.1.1) eq
  change (earlyV c.alpha c.w y.2.2.1).1 = 0-(earlyV c.alpha c.w (uRecord (n := n) y.1.val.1)).1 at bound
  rw [uRecord_boundary_zero,sub_zero] at bound
  exact ⟨(sub_eq_zero.mp chart).symm,bound⟩

/-- Replacing the terminal challenge preserves the entire mask claim and all
sumcheck polynomials through A-chart surjectivity. U is retained as well;
row25 and late values are intentionally unconstrained in this separate route. -/
theorem early_masks_changed [Fintype F] [Fintype E]
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (challenge : Ch) (eta : F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (degree : terminalDegree terminal {c with challenge := challenge,eta := eta})
    (valid : boundaryValid pivot aSource bSource terminal {c with challenge := challenge,eta := eta} T)
    (pass : specPassT pivot base aSource bSource c bTyped)
    (y : UT pivot base c × V F E n m nq) (hy : y ∈ supportT pivot base terminal c) :
    ∃ masks : A × B,
      let got := valueT pivot base aSource bSource terminal
        {c with challenge := challenge,eta := eta} bTyped T hT masks
      got.1.val = y.1.val ∧ got.2.2.1.1 = y.2.2.1.1 ∧ got.2.2.1.2.1 = y.2.2.1.2.1 := by
  let c' := {c with challenge := challenge,eta := eta}
  have pass' : specPassT pivot base aSource bSource c' bTyped :=
    (specPassT_challenge_invariant pivot base aSource bSource c bTyped challenge eta).mpr pass
  obtain ⟨masks,hu,hchart⟩ := u_chart_masks pivot base aSource bSource terminal c' bTyped T hT pass' y.1 y.2.1
  let got := valueT pivot base aSource bSource terminal c' bTyped T hT masks
  have hs : got ∈ supportT pivot base terminal c' := by
    apply (mem_supportT pivot base terminal c' got).mpr
    exact typed_complete pivot base aSource bSource terminal c' bTyped aTyped degree T hT valid
      pass'.2.2.2.1 pass'.2.2.2.2 masks.1 masks.2
  obtain ⟨oldChart,oldBoundary⟩ := supportT_early pivot base terminal c y hy
  obtain ⟨newChart,newBoundary⟩ := supportT_early pivot base terminal c' got hs
  have fullChart : freeChart (got.2.2.1.1,got.2.2.1.2.1) =
      freeChart (y.2.2.1.1,y.2.2.1.2.1) := newChart.trans (hchart.trans oldChart.symm)
  have equal := early_chart_unique c.alpha (got.2.2.1.1,got.2.2.1.2.1)
    (y.2.2.1.1,y.2.2.1.2.1) newBoundary oldBoundary fullChart
  have huVal := congrArg Subtype.val hu
  have eqMask := congrArg Prod.fst equal
  have eqRounds := congrArg Prod.snd equal
  exact ⟨masks,huVal,eqMask,eqRounds⟩

end ManySpend.Cover
end
#print axioms ManySpend.Cover.early_chart_unique
#print axioms ManySpend.Cover.u_chart_masks
#print axioms ManySpend.Cover.supportT_early
#print axioms ManySpend.Cover.early_masks_changed
