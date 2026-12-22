import MaskCursor

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 Prover8 ZK3.Hybrid.Lazy.PrivateDraws
open aspis_prover.state_only_hiding
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (d : Digest)
local notation "alg" => (pureDigest32 (block ∘ H))

theorem decodeCandidate (v : Route.Word) (w : U32) (eq : w.val = v.val) :
    Route.sample v = if w < aspis_core.field.P then some (absM31 w) else none := by
  have bd : 2^31 - 2^31 % p = p := by decide
  unfold Route.sample ZK3.draw
  rw [bd]
  have test : w < aspis_core.field.P ↔ v.val < p := by
    change w.val < aspis_core.field.P.val ↔ _
    rw [emitted_P_val,eq]
  by_cases h : v.val < p
  · rw [ite_eq_left h,ite_eq_left (test.mpr h)]
    change some (ZMod.finEquiv p ⟨v.val % p,Nat.mod_lt _ prime_p.pos⟩) = some (w.val : M)
    rw [eq]
    rfl
  · rw [ite_eq_right h,ite_eq_right (mt test.mp h)]

theorem loopRead (n : ℕ) (j : Usize) (s : Expander) (pos : ℕ)
    (rem : j.val+n = 16) (cur : Cursor H d s pos) (bound : pos+n ≤ 16*21345) :
    let r := SeedExpander.m31_loop alg ⟨j,16#usize⟩ s
    match Route.seek n (rest H d pos) with
    | none => ∃ t, r = .ok (.Err .MaskSampleExhausted,t)
    | some (m,x) => ∃ w t k, r = .ok (.Ok w,t) ∧ absM31 w = m ∧
        Cursor H d t k ∧ x = rest H d k ∧ k ≤ pos+n := by
  induction n generalizing j s pos with
  | zero =>
    have e : j = 16#usize := UScalar.val_eq_imp _ _ rem
    subst j
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        ⟨16#usize,16#usize⟩ = Result.ok (none,⟨16#usize,16#usize⟩) := by
      unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
        core.cmp.PartialOrdUsize
      dsimp only
      have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt 16#usize 16#usize = Result.ok false := by
        simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
      rw [hlt,bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Route.seek]
    refine ⟨s,?_⟩
    unfold SeedExpander.m31_loop
    rw [loop]
    dsimp only [SeedExpander.m31_loop.body]
    rw [done,prod_bind_ok]
    simp
  | succ n ih =>
    obtain ⟨j',hj',inc⟩ := range_next_lt' j 16#usize (by change j.val < 16; omega) (by decide)
    obtain ⟨w,t,hw,hv,ct⟩ := step H d s pos cur (by omega)
    have tail : Route.tail (rest H d pos) = rest H d (pos+1) := by
      funext i
      unfold Route.tail rest
      rw [show pos+(i+1) = pos+1+i by omega]
    dsimp only
    unfold SeedExpander.m31_loop
    rw [loop,Route.seek,decodeCandidate _ _ hv]
    dsimp only [SeedExpander.m31_loop.body]
    rw [hj',prod_bind_ok]
    dsimp only
    rw [hw,prod_bind_ok,bind_lift]
    by_cases h : w &&& 2147483647#u32 < aspis_core.field.P
    · rw [ite_eq_left h,ite_eq_left h,bind_ok,tail]
      exact ⟨_,_,_,rfl,rfl,ct,rfl,by omega⟩
    · simp only [ite_eq_right h,bind_ok,tail]
      have r := ih j' t (pos+1) (by omega) ct (by omega)
      rw [show pos+(n+1) = pos+1+n by omega]
      exact r

#print axioms loopRead
end V2.Coupling.Mask
