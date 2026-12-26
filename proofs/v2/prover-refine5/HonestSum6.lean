import CommitHelpersRefine
import Priv3.Priv.P14.Causal
import Sound.Reconstruction

namespace V2.ProverRefine4
open AspisV2Prover V2.Sound V2.ProverRefine2 V2.Sound.IOP
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- A partial sum over the Boolean suffix preserves individual degree. -/
theorem round_degree {cols d term wf}
    (hi : Payment.Individual (sumcheckIntegrand cols d term wf)) :
    SumcheckDeg27 cols d term wf := by
  intro r hr pref c he
  have hd : Payment.Degree 27 (sumcheckRoundEval cols d term wf r hr pref) := by
    unfold sumcheckRoundEval
    apply Payment.Degree.sum
    intro a
    let v : Payment.Point := fun j =>
      if h : j.val < r then pref ⟨j.val, h⟩ else if a.testBit (9 - j.val) then 1 else 0
    have hu (x : F) : Function.update v ⟨r, hr⟩ x = fun j : Fin 10 =>
        if h : j.val < r then pref ⟨j.val, h⟩
        else if j.val = r then x else if a.testBit (9 - j.val) then 1 else 0 := by
      funext j
      by_cases h : j = ⟨r,hr⟩
      · subst j; simp
      · have hn : j.val ≠ r := fun h' => h (Fin.ext h')
        simp only [Function.update_of_ne h, v, hn, ite_false]
    simpa only [hu] using hi v ⟨r, hr⟩
  obtain ⟨q,hq⟩ := hd
  let p : Polynomial F := ∑ j : Fin 28, Polynomial.C (c j) * Polynomial.X ^ j.val
  have hp (x : F) : p.eval x = evalPoly28 c x := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, evalPoly28]
  have dp : p.natDegree ≤ 27 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  have inj : Function.Injective (fun t : Fin 28 => (t.val : F)) := by
    intro a b hab
    have hnat : (a.val : M) = (b.val : M) := (algebraMap M F).injective (by simpa using hab)
    have hz := congrArg ZMod.val hnat
    rw [ZMod.val_natCast, ZMod.val_natCast] at hz
    change a.val % 2147483647 = b.val % 2147483647 at hz
    exact Fin.ext (by omega)
  have eq := uniqueOn _ inj (S := Finset.univ) (d := 27) (by simp) dp q.property
    (fun i _ => by rw [hp, he, hq])
  intro x
  rw [← hp, eq, hq]

/-- Row and helper identities on the honest trace suffice for the initial claim.
The two pointwise equations identify the evaluator and the mask on these columns. -/
theorem sumConditions_of_model (arg : SumIn) (term : (Fin 3 → Fin 30 → F) → Payment.Point → (Fin 17 → F) → F)
    (s : Payment.Statement) (tr : IOP.Trace F) (z : Challenges F) (θ : F) (y : Payment.Point) (μ : F)
    (rows : ∀ r j, Payment.Pin3.rows s z tr r j = 0)
    (sums : ∀ j, Payment.Pin3.sums tr j = 0) :
    let df : Fin 1024 → F := fun j => absF (arg.dc.val[j.val]'(by rw [arg.dc.property]; exact j.isLt))
    let wf : Fin 17 → F := fun j => absF (arg.wide.val[j.val]'(by rw [arg.wide.property]; exact j.isLt))
    (∀ x, maskEval df x = Payment.openedAt tr x 3 29) →
    (∀ x, term (fun p l => mleEval (colsEval arg.cols l)
      (if p.val = 0 then x else if p.val = 1 then succPointF x else xor12PointF x)) x wf =
        Payment.Pin3.rowTerm s tr z θ y x + Payment.Pin3.helperTerm tr μ x) →
    SumConditions term arg := by
  intro df wf mask point
  constructor
  · have hrow (i : Fin 1024) : Payment.Pin3.rowTerm s tr z θ y (Payment.cubePt i) = 0 := by
      rw [Payment.Pin3.rowTerm, funext (Payment.Pin3.rowIdentity s tr i z)]
      have hz : Payment.Pin3.rows s z tr (Payment.rowOrder i) = 0 := funext (rows _)
      rw [hz]
      have hp : Polynomial.ofFn 33 (0 : Fin 33 → F) = 0 := by
        rw [Polynomial.ofFn_eq_sum_monomial]; simp
      rw [hp, Polynomial.eval_zero, mul_zero]
    have hh := Payment.Pin3.helperSum tr μ
    rw [← Equiv.sum_comp Payment.bitOrder] at hh
    simp only [sums, zero_mul, add_zero] at hh
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    exact (point (Payment.cubePt i)).trans (by rw [hrow, zero_add]; rfl)
  · apply round_degree
    have he : sumcheckIntegrand arg.cols df term wf = Payment.Pin3.summand s tr z θ y μ (wf 11) := by
      funext x
      rw [sumcheckIntegrand, point, mask]
      rfl
    rw [he]
    exact Payment.Pin3.individual _ _ _ _ _ _ _

open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Concrete V2.Helper3

/-- Use the PIN-5 valid-trace theorem to discharge all row and balance
conditions. The remaining equalities concern this attempt's evaluation map. -/
theorem SumAt.of_valid_trace {run} (arg : SumIn)
    (reached : run = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (E := verifier.Error) arg))
    (term : (Fin 3 → Fin 30 → F) → Payment.Point → (Fin 17 → F) → F)
    (a : Input) (D : Geometry M F G) (v : V2.ZK3.Honest.ValidTrace (Payment.Pin3.relation a.statement D))
    (e : Fin RO.orderF ≃ F) (p : Points) (x : V2.ZK3.V M 8246) (raw : Prefix)
    (u : (blocks p).balanced balance) :
    let t := Attempted.coeffWitness v.1
    let act := V2.Helper3.rustActOf a.statement t
    let fix := realFixed e t x raw (act x (copyCh e raw))
    let tr := fullTrace p fix u
    let df : Fin 1024 → F := fun j => absF (arg.dc.val[j.val]'(by rw [arg.dc.property]; exact j.isLt))
    let wf : Fin 17 → F := fun j => absF (arg.wide.val[j.val]'(by rw [arg.wide.property]; exact j.isLt))
    (∀ q, maskEval df q = Payment.openedAt tr q 3 29) →
    (∀ q, term (fun i l => mleEval (colsEval arg.cols l)
      (if i.val = 0 then q else if i.val = 1 then succPointF q else xor12PointF q)) q wf =
        Payment.Pin3.rowTerm a.statement tr fix.z fix.theta fix.y q + Payment.Pin3.helperTerm tr fix.mu q) →
    SumAt term run := by
  intro t act fix tr df wf mask point
  have valid := validPayment_of_valid_rustSkipOnPole a D v
  exact ⟨arg, reached, sumConditions_of_model arg term a.statement tr fix.z fix.theta fix.y fix.mu
    (fullTrace_rows_zero a t act valid e p x raw u)
    (fullTrace_sums_zero a t act valid e p x raw u) mask point⟩

#print axioms SumAt.of_valid_trace
#print axioms round_degree
#print axioms sumConditions_of_model
end
end V2.ProverRefine4
