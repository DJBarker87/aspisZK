import UniversalWord

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange
open V2.Prover8 V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable (O : Bytes → Block)
local notation "alg" => (pureDigest32 O)

def advance (s : Expander) (c : U64) (b : Block) (i : Usize) : Expander :=
  {s with counter := c, block := b, word := i.wrapping_add 1#usize}

def window : ℕ → Expander → Option Expander
  | 0, _ => none
  | n+1, s =>
    let (c,b,i) := stepBlock O s
    if h : i.val < 8 then
      let t := advance s c b i
      if (blockLowWords b ⟨i.val,h⟩).val < p then some t else window n t
    else none

def sufficient : ℕ → Expander → Prop
  | 0, _ => True
  | n+1, s => ∃ t, window O 16 s = some t ∧ sufficient n t

def start (seed : Block) : Expander := ⟨(),seed,0#u64,Array.repeat 32#usize 0#u8,8#usize⟩
def available (seed : Block) := sufficient O 21345 (start seed)

theorem bounded (n : ℕ) (s t : Expander) (h : window O n s = some t) : t.word.val ≤ 8 := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [window] at h
    obtain ⟨c,b,i,st⟩ : ∃ c b i, stepBlock O s = (c,b,i) := by exact ⟨_,_,_,rfl⟩
    rw [st] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
        change (i.wrapping_add 1#usize).val ≤ 8
        rw [Usize.wrapping_add_val_eq,UScalar.size_def,show (1#usize).val = 1 from rfl,
          Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]
        omega
      · exact ih _ h
    · contradiction

theorem readWindow (n : ℕ) (j : Usize) (s t : Expander) (hj : j.val+n = 16)
    (hs : s.word.val ≤ 8) :
    (∃ w, SeedExpander.m31_loop alg ⟨j,16#usize⟩ s = Result.ok (.Ok w,t)) ↔
      window O n s = some t ∧ t.word.val ≤ 8 := by
  induction n generalizing j s with
  | zero =>
    have e : j = 16#usize := UScalar.val_eq_imp _ _ hj
    subst j
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        ⟨16#usize,16#usize⟩ = Result.ok (none,⟨16#usize,16#usize⟩)  := by
      unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
        core.cmp.PartialOrdUsize
      dsimp only
      have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt 16#usize 16#usize = Result.ok false := by
        simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
      rw [hlt,bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold SeedExpander.m31_loop
    rw [loop]
    dsimp only [SeedExpander.m31_loop.body]
    rw [done,prod_bind_ok]
    simp [window]
  | succ n ih =>
    obtain ⟨j',hj',inc⟩ := range_next_lt' j 16#usize (by change j.val < 16; omega) (by decide)
    obtain ⟨c,b,i,st⟩ : ∃ c b i, stepBlock O s = (c,b,i) := by exact ⟨_,_,_,rfl⟩
    have hi : i.val < 8 := by
      unfold stepBlock at st
      split at st
      · cases st; decide
      · rename_i ne
        have ha : s.word.val ≠ 8 := fun e => ne (UScalar.val_eq_imp _ _ e)
        cases st
        omega
    have bound : (advance s c b i).word.val ≤ 8 := by
      change (i.wrapping_add 1#usize).val ≤ 8
      rw [Usize.wrapping_add_val_eq,UScalar.size_def,show (1#usize).val = 1 from rfl,
        Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))]
      omega
    obtain ⟨w,hw,hv⟩ := next O s c b i st hi
    have lt : w &&& 2147483647#u32 < aspis_core.field.P ↔ (blockLowWords b ⟨i.val,hi⟩).val < p := by
      change (w &&& 2147483647#u32).val < aspis_core.field.P.val ↔ _
      rw [hv,emitted_P_val]
    unfold SeedExpander.m31_loop
    rw [loop,window,st]
    dsimp only [SeedExpander.m31_loop.body]
    rw [hj',prod_bind_ok]
    dsimp only
    rw [hw,prod_bind_ok,bind_lift,dite_eq_left hi]
    by_cases h : (blockLowWords b ⟨i.val,hi⟩).val < p
    · rw [ite_eq_left (lt.mpr h),ite_eq_left h,bind_ok]
      simp [advance]
      rintro rfl
      exact bound
    · rw [ite_eq_right (mt lt.mp h),ite_eq_right h,bind_ok]
      exact ih j' _ (by omega) bound

theorem full (n : ℕ) (s : Expander) (hs : s.word.val ≤ 8) :
    (∃ t, Runs alg n s t) ↔ sufficient O n s := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => trivial,fun _ => ⟨s,rfl⟩⟩
  | succ n ih =>
    rw [sufficient]
    constructor
    · rintro ⟨t,h⟩
      rw [Runs] at h
      obtain ⟨w,u,ok,rest⟩ := h
      unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT at ok
      have step := (readWindow O 16 0#usize s u rfl hs).mp ⟨w,ok⟩
      exact ⟨u,step.1,(ih u step.2).mp ⟨t,rest⟩⟩
    · rintro ⟨u,h,rest⟩
      have hu := bounded O 16 s u h
      obtain ⟨w,ok⟩ := (readWindow O 16 0#usize s u rfl hs).mpr ⟨h,hu⟩
      obtain ⟨t,ht⟩ := (ih _ hu).mpr rest
      refine ⟨t,?_⟩
      rw [Runs]
      exact ⟨w,u,by unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT; exact ok,ht⟩

theorem exactSchedule (seed : Block) : Samples alg seed ↔ available O seed := by
  have init : SeedExpander.new alg () seed = .ok (start seed) :=
    seed_expander_new_eq alg () _
  have eq := full O 21345 (start seed) (by change (8#usize).val ≤ 8; decide)
  constructor
  · rintro ⟨s,t,h,run⟩
    rw [init] at h
    cases Result.ok_injective h
    exact eq.mp ⟨t,run⟩
  · intro h
    obtain ⟨t,run⟩ := eq.mpr h
    exact ⟨_,t,init,run⟩

#print axioms full
#print axioms exactSchedule

#print axioms readWindow
end V2.Coupling.Mask
