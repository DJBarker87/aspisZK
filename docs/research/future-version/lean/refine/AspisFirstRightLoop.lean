import AspisFirstRightBody

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_right_window_bound (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) : (j.val+1)*832 ≤ openings.val.length := by
  have hj := j.isLt
  omega

noncomputable def firstRightTerm (openings : Slice U8) (queries : Array U32 22#usize)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (lp : 22 ≤ coeff.rho.val.length) (j : Nat) : AspisWideTower.WideExact :=
  if hj : j < 22 then
    firstRightValue (Parser.byteSlice openings (j*832) 832)
      ⟨(queries.val[j]'(by simp; omega)).val%4,Nat.mod_lt _ (by decide)⟩ *
      algebraMap QM31Exact AspisWideTower.WideExact
        (absQM31 (coeff.rho.val[j]'(Nat.lt_of_lt_of_le hj lp)))
  else 0

/-- Accepted-run projection of the real second_fold loop onto its right dot.
Earlier rejection branches cannot satisfy the successful-return antecedent. -/
theorem first_right_loop (openings : Slice U8) (queries : Array U32 22#usize)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (second secondOut : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (right rightOut : aspis_r1_cost_probe.fast_pairing.EbyKDot) (i : Usize)
    (hi : i.val ≤ 22) (hlen : 18304 ≤ openings.val.length) (lp : 22 ≤ coeff.rho.val.length)
    (scan : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (cp : ∀ j : Fin 22, CanonQM31 (coeff.rho.val[j.val]'(Nat.lt_of_lt_of_le j.isLt lp)))
    (count : right.count.val = i.val) (bound : FirstEBound right)
    (value : firstEValue right = ∑ j ∈ Finset.range i.val, firstRightTerm openings queries coeff lp j)
    (accepted : aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop
      ⟨i,22#usize⟩ openings queries coeff geometry second right = Result.ok (.Ok (),secondOut,rightOut)) :
    rightOut.count.val = 22 ∧ FirstEBound rightOut ∧
      firstEValue rightOut = ∑ j ∈ Finset.range 22, firstRightTerm openings queries coeff lp j := by
  generalize he : 22-i.val = n
  induction n generalizing i second right with
  | zero =>
    have ei : i.val = 22 := by omega
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop at accepted
    rw [loop] at accepted
    simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body,
      usize_range_next_ge i 22#usize (by change 22 ≤ i.val; omega),bind_ok] at accepted
    have ee := Result.ok_injective accepted
    have er : right = rightOut := congrArg (fun x => x.2.2) ee
    subst rightOut
    exact ⟨by omega,bound,by simpa only [ei] using value⟩
  | succ n ih =>
    have hil : i.val < 22 := by omega
    obtain ⟨next,right1,en,cn,bn,vn,shape⟩ := first_right_body openings queries coeff geometry second right i 22#usize
      hil (by decide) (first_right_window_bound openings hlen ⟨i.val,hil⟩)
      (scan ⟨i.val,hil⟩) (by omega) (cp ⟨i.val,hil⟩) (by omega) bound
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop at accepted
    rw [loop] at accepted
    obtain ⟨flow,hflow,tail⟩ := (first_bind_return _ _ _).mp accepted
    rcases shape flow hflow with ⟨err,s,ef⟩ | ⟨s,ef⟩
    · subst flow
      simp at tail
    · subst flow
      change aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop
        ⟨next,22#usize⟩ openings queries coeff geometry s right1 = Result.ok (.Ok (),secondOut,rightOut) at tail
      have vv : firstEValue right1 = ∑ j ∈ Finset.range next.val, firstRightTerm openings queries coeff lp j := by
        rw [vn,value,en,Finset.sum_range_succ]
        congr 1
        simp only [firstRightTerm,hil,_root_.dite_true]
      exact ih s right1 next (by omega) (by omega) bn vv tail (by omega)

/-- The actual rhs1 projection, initialized by the real new call and finished
by the real finish call. No fact about the second-fold value is assumed. -/
theorem first_rhs1_refines (openings : Slice U8) (queries : Array U32 22#usize)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (second secondOut : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (rightOut : aspis_r1_cost_probe.fast_pairing.EbyKDot)
    (hlen : 18304 ≤ openings.val.length) (lp : 22 ≤ coeff.rho.val.length)
    (scan : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (cp : ∀ j : Fin 22, CanonQM31 (coeff.rho.val[j.val]'(Nat.lt_of_lt_of_le j.isLt lp)))
    (accepted : (do let zero ← aspis_r1_cost_probe.fast_pairing.EbyKDot.new
                    aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold openings queries coeff geometry second zero) =
      Result.ok (.Ok (),secondOut,rightOut)) :
    ∃ rhs, aspis_r1_cost_probe.fast_pairing.EbyKDot.finish rightOut = Result.ok rhs ∧
      CanonE rhs ∧ absE rhs = ∑ j ∈ Finset.range 22, firstRightTerm openings queries coeff lp j := by
  obtain ⟨zero,hnew,nz,bz,vz⟩ := first_e_new
  simp only [hnew,bind_ok] at accepted
  simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold,
    aspis_r1_cost_probe.compact.QUERIES] at accepted
  obtain ⟨_,_,vr⟩ := first_right_loop openings queries coeff geometry second secondOut zero rightOut 0#usize
    (by decide) hlen lp scan cp nz bz (by simpa using vz) accepted
  obtain ⟨rhs,hr,cr,er⟩ := first_e_finish rightOut
  exact ⟨rhs,hr,cr,er.trans vr⟩

#print axioms first_right_window_bound
#print axioms first_right_loop
#print axioms first_rhs1_refines
end AspisRefine
