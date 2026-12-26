import Contracts8

namespace V2.Prover8
open V2.ProverRefine2 V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover
open core.iter.traits.iterator core.ops.function
open aspis_statement.pool_v1.fee_conservation
noncomputable section

-- Bounded Range<usize> stepping, as in TraceNoiseFull.
private theorem usize_lt_pow' (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

theorem range_next_lt' (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow' (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

private theorem range_next_ge' (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      Result.ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem range_any {op : AnyOp} (spec : IteratorAnySpec op) {F : Type}
    (p : FnMut F Usize Bool) (f : F) (q : Usize → Bool)
    (hp : ∀ j, p.call_mut f j = Result.ok (q j, f))
    (s e : Usize) (he : e.val ≤ 2048) :
    ∃ b t, op (IteratorRange core.iter.range.StepUsize) p ⟨s,e⟩ f = Result.ok (b,t) ∧
      (b = true ↔ ∃ j : Usize, s.val ≤ j.val ∧ j.val < e.val ∧ q j = true) := by
  rw [spec.any_eq]
  generalize h : e.val - s.val = n
  induction n generalizing s with
  | zero =>
    refine ⟨false,⟨s,e⟩,?_,?_⟩
    · unfold runAny
      rw [loop]
      dsimp only [IteratorRange]
      rw [range_next_ge' s e (by omega),prod_bind_ok]
      exact bind_ok _ _
    · simp only [Bool.false_eq_true, false_iff, not_exists]
      intro j
      omega
  | succ n ih =>
    obtain ⟨u,hu,su⟩ := range_next_lt' s e (by omega) he
    have step :
        runAny (IteratorRange core.iter.range.StepUsize) p ⟨s,e⟩ f =
        if q s then Result.ok (true,⟨u,e⟩)
        else runAny (IteratorRange core.iter.range.StepUsize) p ⟨u,e⟩ f := by
      unfold runAny
      rw [loop]
      dsimp only [IteratorRange]
      rw [hu,prod_bind_ok]
      dsimp only
      rw [hp,prod_bind_ok]
      cases q s <;> exact bind_ok _ _
    rw [step]
    split
    · rename_i hs
      exact ⟨_,_,rfl,iff_of_true rfl ⟨s,le_rfl,by omega,hs⟩⟩
    · rename_i hs
      obtain ⟨b,t,ht,hb⟩ := ih u (by omega)
      refine ⟨b,t,ht,hb.trans ?_⟩
      constructor
      · rintro ⟨j,hj,lt,hq⟩
        exact ⟨j,by omega,lt,hq⟩
      · rintro ⟨j,hj,lt,hq⟩
        have ne : j.val ≠ s.val := fun eq => hs ((congrArg q (UScalar.val_eq_imp j s eq)).symm.trans hq)
        exact ⟨j,by omega,lt,hq⟩

def bitAt (base j : Usize) : Usize × Usize :=
  if j < 10#usize then (Usize.wrapping_add base 6#usize, Usize.wrapping_add 3#usize j)
  else if j < 24#usize then (Usize.wrapping_add base 7#usize, Usize.wrapping_sub (Usize.wrapping_add 2#usize j) 10#usize)
  else (Usize.wrapping_add base 10#usize, Usize.wrapping_sub (Usize.wrapping_add 10#usize j) 24#usize)

theorem partial_bits (h : IteratorAnySpec (@Iterator.any.default)) (base r c : Usize) :
    ∃ b, is_partial_bit_cell base r c = Result.ok b ∧
      (b = true ↔ ∃ j : Usize, j.val < 30 ∧ bitAt base j = (r,c)) := by
  let p := is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
  let q := fun j => decide (bitAt base j = (r,c))
  have hp : ∀ j, p.call_mut (base,r,c) j = Result.ok (q j,(base,r,c)) := by
    intro j
    change (do
      let (u,v) ← partial_bit_cell base j
      if u = r then Result.ok (decide (v = c),(base,r,c))
      else Result.ok (false,(base,r,c))) = Result.ok (decide (bitAt base j = (r,c)),(base,r,c))
    unfold partial_bit_cell bitAt
    split_ifs <;> simp only [bind_lift, prod_bind_ok, Prod.mk.injEq] <;> split <;> rename_i hrow <;> simp [hrow]
  obtain ⟨b,t,he,hs⟩ := range_any h p (base,r,c) q hp 0#usize 30#usize (by decide)
  unfold is_partial_bit_cell
  rw [he,bind_ok]
  exact ⟨b,rfl,by simpa only [q,decide_eq_true_eq,show (0#usize).val = 0 from rfl,
    show (30#usize).val = 30 from rfl,Nat.zero_le,true_and] using hs⟩

#print axioms range_any
#print axioms partial_bits
end
end V2.Prover8
