import I3EqualityPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def preparedHornerBody {n : Usize} (coeff : Array aspis_core.field.QM31 n)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (v : aspis_core.field.QM31) (k : Usize) := do
  if k>0#usize then
    let next ← lift (Usize.wrapping_sub k 1#usize)
    let prod ← aspis_core.field.PreparedQm31Multiplier.mul prepared v
    let c ← Array.index_usize coeff next
    let value ← aspis_core.field.QM31.add prod c
    ok (cont (value,next))
  else ok (done v)

theorem prepared_horner_readback (platform : I1.PlatformWord64) {n : Usize}
    (coeff : Array aspis_core.field.QM31 n) (prepared : aspis_core.field.PreparedQm31Multiplier)
    (theta : QM31Exact) (initial out : aspis_core.field.QM31) (k0 : Usize)
    (hc : ∀ y ∈ coeff.val, CanonQM31 y) (hp : PreparedQ prepared theta)
    (ci : CanonQM31 initial) (hk0 : k0.val≤n.val)
    (success : loop (fun s => preparedHornerBody coeff prepared s.1 s.2) (initial,k0)=ok out) :
    CanonQM31 out ∧ absQM31 out=absQM31 initial*theta^k0.val+
      ∑ i ∈ Finset.range k0.val, absQM31 coeff[i]!*theta^i := by
  let prefixSum : Nat → QM31Exact := fun k => ∑ i ∈ Finset.range k, absQM31 coeff[i]!*theta^i
  apply I1.loop_return_invariant
    (fun s => preparedHornerBody coeff prepared s.1 s.2)
    (fun s => s.2.val≤k0.val ∧ CanonQM31 s.1 ∧
      absQM31 s.1*theta^s.2.val+prefixSum s.2.val=absQM31 initial*theta^k0.val+prefixSum k0.val)
    (fun v => CanonQM31 v ∧ absQM31 v=absQM31 initial*theta^k0.val+prefixSum k0.val) ?_
    (initial,k0) (by exact ⟨Nat.le_refl _,ci,rfl⟩) out success
  rintro ⟨v,k⟩ ⟨hk,cv,ev⟩ cf hh
  dsimp only at hk cv ev
  unfold preparedHornerBody at hh
  by_cases hgt : k>0#usize
  · simp only [hgt,↓reduceIte,Bind.bind,lift,bind_ok] at hh
    obtain ⟨prod,hprod,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨c,hindex,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v1,hv1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    let next := Usize.wrapping_sub k 1#usize
    have hn : next.val+1=k.val := by
      have hpos : 0<k.val := hgt
      have hsub := I2.wrap_sub_small platform k 1#usize (by simp; omega)
      change next.val=k.val-1 at hsub
      omega
    have cc := I1.array_index_preserves CanonQM31 coeff hc next c hindex
    obtain ⟨cp,ep⟩ := returned_total (prepared_qm31_mul prepared theta hp v cv) hprod
    obtain ⟨cv1,ev1⟩ := returned_total (qm31_add_refines prod c cp cc) hv1
    refine ⟨by change next.val≤k0.val; omega,cv1,?_⟩
    rw [ev1,ep,I2.index_read coeff next c hindex]
    have hsplit := Finset.sum_range_succ (fun i => absQM31 coeff[i]!*theta^i) next.val
    change prefixSum (next.val+1)=prefixSum next.val+absQM31 coeff[next.val]!*theta^next.val at hsplit
    calc
      (theta*absQM31 v+absQM31 coeff[next.val]!)*theta^next.val+prefixSum next.val =
        absQM31 v*theta^(next.val+1)+prefixSum (next.val+1) := by rw [hsplit,pow_succ]; ring
      _ = absQM31 initial*theta^k0.val+prefixSum k0.val := by rw [hn]; exact ev
  · simp only [hgt,↓reduceIte] at hh
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val>0 := hgt
    have hz : k.val=0 := by omega
    exact ⟨cv,by simpa [hz,prefixSum] using ev⟩

#print axioms prepared_horner_readback
end I3
