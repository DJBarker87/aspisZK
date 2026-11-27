import I3BasisStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def BasisState (i : Usize) (b : Array aspis_core.field.M31 28#usize)
    (degree : Usize) (den : aspis_core.field.M31) (j : Usize) : Prop :=
  (∀ x ∈ b.val, CanonM31 x) ∧ CanonM31 den ∧ j.val≤28 ∧
  degree.val=rootCount i.val j.val ∧ mpoly b=rootStage i.val j.val ∧
  absM31 den=denomStage i.val j.val

theorem lagrange_body_cont (i degree j : Usize) (b : Array aspis_core.field.M31 28#usize)
    (den : aspis_core.field.M31) (cf) (hj : j<28#usize)
    (success : host_sumcheck.lagrange_basis_loop.body i b degree den j = ok cf) :
    ∃ s, cf = .cont s := by
  unfold host_sumcheck.lagrange_basis_loop.body at success
  rw [ite_eq_left hj] at success
  obtain ⟨⟨b',d',den'⟩,_,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  exact ⟨_,(Result.ok_injective success).symm⟩

theorem lagrange_loop_refines (platform : I1.PlatformWord64)
    (i degree j : Usize) (b out : Array aspis_core.field.M31 28#usize)
    (den den' : aspis_core.field.M31) (hi : i.val<28)
    (hinv : BasisState i b degree den j)
    (success : host_sumcheck.lagrange_basis_loop b i degree den j = ok (den',out)) :
    (∀ x ∈ out.val, CanonM31 x) ∧ CanonM31 den' ∧
      mpoly out=rootStage i.val 28 ∧ absM31 den'=denomStage i.val 28 := by
  apply I1.loop_return_invariant
    (fun p => host_sumcheck.lagrange_basis_loop.body i p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => BasisState i p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => (∀ x ∈ p.2.val, CanonM31 x) ∧ CanonM31 p.1 ∧
      mpoly p.2=rootStage i.val 28 ∧ absM31 p.1=denomStage i.val 28) ?_
    (b,degree,den,j) hinv (den',out) success
  rintro ⟨b,d,den,j⟩ inv cf hh
  change BasisState i b d den j at inv
  obtain ⟨hb,hden,hj,hd,hpoly,hval⟩ := inv
  by_cases hlt : j<28#usize
  · have hjlt : j.val<28 := hlt
    obtain ⟨⟨b',d',den',j'⟩,rfl⟩ := lagrange_body_cont i d j b den cf hlt hh
    change BasisState i b' d' den' j'
    by_cases he : i=j
    · have hbne : (i != j)=false := by simp [he]
      unfold host_sumcheck.lagrange_basis_loop.body at hh
      simp only [hlt,hbne,Bool.false_eq_true,↓reduceIte,bind_ok,lift] at hh
      cases Result.ok_injective hh
      have hv : (Usize.wrapping_add j 1#usize).val = j.val+1 := by
        simpa only [show (1#usize).val=1 from rfl] using
          I2.wrap_add_small platform j 1#usize (by simp; omega)
      have hev : i.val=j.val := congrArg UScalar.val he
      refine ⟨hb,hden,by rw [hv]; omega,?_,?_,?_⟩
      · rw [hv,rootCount,ite_eq_left hev]
        exact hd
      · rw [hv,rootStage,ite_eq_left hev]
        exact hpoly
      · rw [hv,denomStage,ite_eq_left hev]
        exact hval
    · have hev : i.val≠j.val := by intro heq; exact he (UScalar.eq_of_val_eq heq)
      have hdb : d.val≤26 := by rw [hd]; exact rootCount_before i.val j.val hi hjlt hev
      have hdeg : (mpoly b).natDegree≤d.val := by rw [hpoly,hd]; exact rootStage_degree _ _
      obtain ⟨hb',hden',hd',hj',hp',hv'⟩ := lagrange_take_step platform b b' i d j d' j' den den'
        hi hjlt he hdb hb hden hdeg hh
      refine ⟨hb',hden',by omega,?_,?_,?_⟩
      · rw [hj',rootCount,ite_eq_right hev,hd',hd]
      · rw [hj',rootStage,ite_eq_right hev,hp',hpoly]
      · rw [hj',denomStage,ite_eq_right hev,hv',hval]
  · unfold host_sumcheck.lagrange_basis_loop.body at hh
    rw [ite_eq_right hlt] at hh
    cases Result.ok_injective hh
    dsimp only
    have hnot : ¬j.val<28 := hlt
    have he : j.val=28 := by omega
    exact ⟨hb,hden,by simpa only [he] using hpoly,by simpa only [he] using hval⟩

#print axioms lagrange_body_cont
#print axioms lagrange_loop_refines
end I3
