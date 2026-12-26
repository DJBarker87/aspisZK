import QuinticArith
import LogUpPole
import Priv.P15.FreeDisjoint

namespace V2.ProverRefine3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## A5d part 1: Full 133-link refinement of `build_copy_helper_f5w24` to `rustActOf`

Proves directly against the pinned prover translation `AspisV2Prover/Funs.lean` (`4dced9af`) that:
1. `build_copy_helper_f5w24_loop0` computes `powers[k] = lambda^(k+1)` for `k = 0..23`;
2. `build_copy_helper_f5w24.closure` computes all 13 copy-endpoint patterns matching
   `Payment.pattern`;
3. `link_weight_24` matches `Payment.enabled` and all 133 entries of `COPY_LINKS_24` match
   `Payment.edges`;
4. `build_copy_helper_f5w24_loop1` over all 133 links computes `rustHelperRow` on every logical
   row `r < 1024`, for EVERY challenge `(lambda, chi)` including denominator poles (`pd = 0` or
   `cd = 0`);
5. Calling `build_copy_helper_f5w24` for `(lambda₁, chi₁)` and `(lambda₂, chi₂)` computes
   `rustActOf` (`LogUpPole.lean`) on all 414 active entries, discharging the code-refinement
   gap between `build_copy_helper_f5w24` and `ownerPrivacy130_rustSkipOnPole`.
-/

/-- Specification of the opaque `core::array::IntoIter` standard-library iterator
(`AspisV2Prover/FunsExternal.lean`): `into_iter a` yields the elements of `a.val` in order
and then returns `none`. -/
def ArrayIntoIterSpec (T : Type) (N : Usize) : Prop :=
  ∃ rem : core.array.iter.IntoIter T N → List T,
    (∀ a : Array T N, ∃ it,
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = Result.ok it ∧
      rem it = a.val) ∧
    (∀ it : core.array.iter.IntoIter T N, rem it = [] → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (none, it') ∧ rem it' = []) ∧
    (∀ (it : core.array.iter.IntoIter T N) (x : T) (xs : List T), rem it = x :: xs → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (some x, it') ∧ rem it' = xs)

/-- Logical-row trace state relation: each of the 24 state columns in `trace_state` has length
1024, canonical M31 entries, and embeds to `Payment.cell a row col`. -/
def TraceStateRefines (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (a : Payment.BaseTrace) : Prop :=
  ∀ (col : ℕ) (hc : col < 24),
    let v := trace_state.val[col]'(by rw [trace_state.property]; exact hc)
    ∃ hlen : v.val.length = 1024,
      ∀ (row : ℕ) (hr : row < 1024),
        let m := v.val[row]'(by omega)
        CanonM31 m ∧ algebraMap M F (absM31 m) = Payment.cell a row col

def rustVariantOf (s : Payment.Statement) : Variant24 :=
  if s.transfer then Variant24.PrivateTransfer else Variant24.Withdrawal

/-! ### Helper array / range-iterator / Result lemmas -/

private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem rbind_lift {α β : Type} (x : α) (f : α → Result β) :
    (lift x >>= f) = f x := bind_lift x f

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem range_next_lt (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]
  simp only [↓reduceIte]
  rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

private theorem range_next_ge (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      Result.ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  rw [hlt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem array_index_get {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private theorem array_update_set {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧ a'.val = a.val.set i.val v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Aeneas.Std.Array.set a i v, ?_, by simp⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]

private theorem vec_index_get {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      Result.ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [List.getElem?_eq_getElem hi]

private theorem len_24 {T : Type} (a : Array T 24#usize) : a.val.length = 24 := a.property
private theorem len_133 {T : Type} (a : Array T 133#usize) : a.val.length = 133 := a.property
private theorem len_1024 {T : Type} (a : Array T 1024#usize) : a.val.length = 1024 := a.property

/-! ### Step 1: Power table `build_copy_helper_f5w24_loop0` -/

private theorem powers_loop_refines (lambda : Quintic) (hlam : CanonF lambda)
    (s : Usize) (hs : s.val ≤ 24)
    (powers : Array Quintic 24#usize) (pcur : Quintic)
    (hpcur_c : CanonF pcur) (hpcur_v : absF pcur = (absF lambda) ^ (s.val + 1))
    (hprev : ∀ k : ℕ, (hk : k < s.val) →
      let q := powers.val[k]'(by rw [len_24]; omega)
      CanonF q ∧ absF q = (absF lambda) ^ (k + 1)) :
    ∃ powers1,
      build_copy_helper_f5w24_loop0 { start := s, «end» := 24#usize } lambda powers pcur =
        Result.ok powers1 ∧
      ∀ k : ℕ, (hk : k < 24) →
        let q := powers1.val[k]'(by rw [len_24]; exact hk)
        CanonF q ∧ absF q = (absF lambda) ^ (k + 1) := by
  generalize hrem : 24 - s.val = rem
  induction rem generalizing s powers pcur with
  | zero =>
    have hge : ¬ s.val < (24#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨powers, ?_, fun k hk => hprev k (by omega)⟩
    have hbody : build_copy_helper_f5w24_loop0.body lambda { start := s, «end» := 24#usize }
        powers pcur = Result.ok (ControlFlow.done powers) := by
      unfold build_copy_helper_f5w24_loop0.body
      rw [range_next_ge s 24#usize hge, bind_ok]; rfl
    unfold build_copy_helper_f5w24_loop0
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (24#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 24#usize hlt (by decide)
    obtain ⟨powers', hupd, hval'⟩ := array_update_set powers s pcur hlt
    obtain ⟨pnext, hmul, hpc', hpv'⟩ := f_mul pcur lambda hpcur_c hlam
    have hprev' : ∀ k : ℕ, (hk : k < s1.val) →
        let q := powers'.val[k]'(by rw [len_24]; omega)
        CanonF q ∧ absF q = (absF lambda) ^ (k + 1) := by
      intro k hk
      dsimp only
      have hset : powers'.val[k]'(by rw [len_24]; omega) =
          (powers.val.set s.val pcur)[k]'(by rw [List.length_set, len_24]; omega) := by
        simp [hval']
      rw [hset]
      by_cases heq : k = s.val
      · subst heq; rw [List.getElem_set_self]; exact ⟨hpcur_c, hpcur_v⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hprev k (by omega)
    obtain ⟨powers1, hloop, hout⟩ := ih s1 (by omega) powers' pnext hpc'
      (by rw [hpv', hpcur_v, hs1]; ring) hprev' (by omega)
    refine ⟨powers1, ?_, hout⟩
    unfold build_copy_helper_f5w24_loop0 at hloop ⊢
    rw [loop]
    dsimp only
    have hbody : build_copy_helper_f5w24_loop0.body lambda { start := s, «end» := 24#usize }
        powers pcur = Result.ok (ControlFlow.cont ({ start := s1, «end» := 24#usize }, powers', pnext)) := by
      unfold build_copy_helper_f5w24_loop0.body
      rw [hnext, bind_ok]
      change (do
        let a ← Array.update powers s pcur
        let p1 ← Quintic.mul pcur lambda
        Result.ok (ControlFlow.cont (({ start := s1, «end» := 24#usize } : core.ops.range.Range Usize), a, p1))) = _
      rw [hupd, rbind_ok, hmul, rbind_ok]
    rw [hbody, bind_ok]
    exact hloop

/-! ### Step 2: `slice_sum` and all 13 endpoint patterns -/

private theorem slice_sum_loop_refines
    (trace_state : Array (alloc.vec.Vec M31) 24#usize) (a : Payment.BaseTrace)
    (htr : TraceStateRefines trace_state a)
    (powers : Array Quintic 24#usize) (lam : F)
    (hpow : ∀ k : ℕ, (hk : k < 24) →
      let q := powers.val[k]'(by rw [len_24]; exact hk)
      CanonF q ∧ absF q = lam ^ (k + 1))
    (row start len s : Usize) (hrow : row.val < 1024)
    (hbound : start.val + len.val ≤ 24) (hs : s.val ≤ len.val)
    (acc : Quintic) (hacc_c : CanonF acc)
    (hacc_v : absF acc = ∑ k ∈ Finset.range s.val, Payment.cell a row.val (start.val + k) * lam ^ (k + 1)) :
    ∃ out,
      build_copy_helper_f5w24.closure.slice_sum_loop
        { start := s, «end» := len } trace_state powers row start acc = Result.ok out ∧
      CanonF out ∧
      absF out = ∑ k ∈ Finset.range len.val, Payment.cell a row.val (start.val + k) * lam ^ (k + 1) := by
  generalize hrem : len.val - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hge : ¬ s.val < len.val := by omega
    have hse : s.val = len.val := by omega
    refine ⟨acc, ?_, hacc_c, hse ▸ hacc_v⟩
    have hbody : build_copy_helper_f5w24.closure.slice_sum_loop.body trace_state powers row start
        { start := s, «end» := len } acc = Result.ok (ControlFlow.done acc) := by
      unfold build_copy_helper_f5w24.closure.slice_sum_loop.body
      rw [range_next_ge s len hge, bind_ok]; rfl
    unfold build_copy_helper_f5w24.closure.slice_sum_loop
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < len.val := by omega
    have hs24 : s.val < 24 := by omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s len hlt (by omega)
    have hadd_val : (Usize.wrapping_add start s).val = start.val + s.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow (start.val + s.val) (by omega))
    have hi24 : (Usize.wrapping_add start s).val < 24 := by omega
    have hp_rd := array_index_get powers s hs24
    have hv_rd := array_index_get trace_state (Usize.wrapping_add start s) hi24
    obtain ⟨hlen_tr, htr_row⟩ := htr (start.val + s.val) (by omega)
    have hv_eq : trace_state.val[(Usize.wrapping_add start s).val]'(by rw [len_24]; exact hi24) =
        trace_state.val[start.val + s.val]'(by rw [len_24]; omega) := by
      simp [hadd_val]
    have hlen_v : (trace_state.val[(Usize.wrapping_add start s).val]'(by rw [len_24]; exact hi24)).val.length = 1024 := by
      rw [hv_eq]; exact hlen_tr
    have hm_rd := vec_index_get
      (trace_state.val[(Usize.wrapping_add start s).val]'(by rw [len_24]; exact hi24))
      row (by omega)
    set m := (trace_state.val[(Usize.wrapping_add start s).val]'(by rw [len_24]; exact hi24)).val[row.val]'(by omega)
    have hm_spec : CanonM31 m ∧ algebraMap M F (absM31 m) = Payment.cell a row.val (start.val + s.val) := by
      have hm_eq : m = (trace_state.val[start.val + s.val]'(by rw [len_24]; omega)).val[row.val]'(by omega) := by
        simp only [m, hv_eq]
      rw [hm_eq]; exact htr_row row.val hrow
    obtain ⟨q1, hmul, hq1_c, hq1_v⟩ := f_mul_m31
      (powers.val[s.val]'(by rw [len_24]; exact hs24)) m (hpow s.val hs24).1 hm_spec.1
    obtain ⟨acc1, hadd, hacc1_c, hacc1_v⟩ := f_add acc q1 hacc_c hq1_c
    have hacc1_sum : absF acc1 =
        ∑ k ∈ Finset.range s1.val, Payment.cell a row.val (start.val + k) * lam ^ (k + 1) := by
      rw [hs1, Finset.sum_range_succ, hacc1_v, hacc_v, hq1_v, (hpow s.val hs24).2, hm_spec.2, mul_comm]
    obtain ⟨out, hloop, hout_c, hout_v⟩ := ih s1 (by omega) acc1 hacc1_c hacc1_sum (by omega)
    refine ⟨out, ?_, hout_c, hout_v⟩
    unfold build_copy_helper_f5w24.closure.slice_sum_loop at hloop ⊢
    rw [loop]
    dsimp only
    have hbody : build_copy_helper_f5w24.closure.slice_sum_loop.body trace_state powers row start
        { start := s, «end» := len } acc =
        Result.ok (ControlFlow.cont ({ start := s1, «end» := len }, acc1)) := by
      unfold build_copy_helper_f5w24.closure.slice_sum_loop.body
      rw [hnext, bind_ok]
      change (do
        let q ← Array.index_usize powers s
        let i ← lift (Usize.wrapping_add start s)
        let v ← Array.index_usize trace_state i
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
        let q1 ← Quintic.mul_m31 q m
        let acc' ← Quintic.add acc q1
        Result.ok (ControlFlow.cont (({ start := s1, «end» := len } : core.ops.range.Range Usize), acc'))) = _
      rw [hp_rd, rbind_ok, rbind_lift, hv_rd, rbind_ok, hm_rd, rbind_ok, hmul, rbind_ok, hadd, rbind_ok]
    rw [hbody, bind_ok]
    exact hloop

private def patSpec24 (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0 => (0, 24)
  | 1 => (0, 10)
  | 2 => (1, 10)
  | 3 => (2, 10)
  | 4 => (10, 10)
  | 5 => (10, 4)
  | 6 => (0, 6)
  | 7 => (0, 1)
  | 8 => (1, 1)
  | 9 => (2, 1)
  | 10 => (6, 1)
  | 11 => (10, 1)
  | 12 => (12, 1)
  | _ => (0, 0)

private theorem u8_cases_lt13 (pat : U8) (h : pat.val < 13) :
    pat = 0#u8 ∨ pat = 1#u8 ∨ pat = 2#u8 ∨ pat = 3#u8 ∨ pat = 4#u8 ∨
    pat = 5#u8 ∨ pat = 6#u8 ∨ pat = 7#u8 ∨ pat = 8#u8 ∨ pat = 9#u8 ∨
    pat = 10#u8 ∨ pat = 11#u8 ∨ pat = 12#u8 := by
  have hv : pat.val = 0 ∨ pat.val = 1 ∨ pat.val = 2 ∨ pat.val = 3 ∨ pat.val = 4 ∨
      pat.val = 5 ∨ pat.val = 6 ∨ pat.val = 7 ∨ pat.val = 8 ∨ pat.val = 9 ∨
      pat.val = 10 ∨ pat.val = 11 ∨ pat.val = 12 := by omega
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (UScalar.val_eq_imp _ _ h)
  · exact Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))
  · exact Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp _ _ h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.val_eq_imp _ _ h))))))))))))

private theorem closure_call_refines
    (trace_state : Array (alloc.vec.Vec M31) 24#usize) (a : Payment.BaseTrace)
    (htr : TraceStateRefines trace_state a)
    (powers : Array Quintic 24#usize) (lam : F)
    (hpow : ∀ k : ℕ, (hk : k < 24) →
      let q := powers.val[k]'(by rw [len_24]; exact hk)
      CanonF q ∧ absF q = lam ^ (k + 1))
    (row : Usize) (pat : U8) (hrow : row.val < 1024) (hpat : pat.val < 13) :
    let (st, wd) := patSpec24 pat.val
    ∃ out,
      build_copy_helper_f5w24.closure.Insts.CoreOpsFunctionFnPairUsizeU8Quintic.call
        (trace_state, powers) (row, pat) = Result.ok out ∧
      CanonF out ∧
      absF out = ∑ k ∈ Finset.range wd, Payment.cell a row.val (st + k) * lam ^ (k + 1) := by
  have single_col (col : Usize) (hc : col.val < 24) :
      ∃ out,
        (do
          let q ← Array.index_usize powers 0#usize
          let v ← Array.index_usize trace_state col
          let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
          Quintic.mul_m31 q m) = Result.ok out ∧
        CanonF out ∧
        absF out = ∑ k ∈ Finset.range 1, Payment.cell a row.val (col.val + k) * lam ^ (k + 1) := by
    have hp0 := array_index_get powers 0#usize (by decide)
    have hv := array_index_get trace_state col hc
    obtain ⟨hlen_c, htr_c⟩ := htr col.val hc
    have hm := vec_index_get (trace_state.val[col.val]'(by rw [len_24]; exact hc))
      row (by omega)
    obtain ⟨out, hmul, hout_c, hout_v⟩ := f_mul_m31
      (powers.val[0]'(by rw [len_24]; decide))
      ((trace_state.val[col.val]'(by rw [len_24]; exact hc)).val[row.val]'(by omega))
      (hpow 0 (by decide)).1 (htr_c row.val hrow).1
    refine ⟨out, ?_, hout_c, ?_⟩
    · rw [hp0, bind_ok, hv, bind_ok, hm, bind_ok]; exact hmul
    · rw [hout_v, (hpow 0 (by decide)).2, (htr_c row.val hrow).2]
      simp [mul_comm]
  have slice_case (st wd : Usize) (hb : st.val + wd.val ≤ 24) :
      ∃ out,
        build_copy_helper_f5w24.closure.slice_sum trace_state powers row st wd = Result.ok out ∧
        CanonF out ∧
        absF out = ∑ k ∈ Finset.range wd.val, Payment.cell a row.val (st.val + k) * lam ^ (k + 1) :=
    slice_sum_loop_refines trace_state a htr powers lam hpow row st wd 0#usize hrow hb
      (Nat.zero_le _) Quintic.ZERO quintic_zero_canon (by simp [quintic_zero_abs])
  rcases u8_cases_lt13 pat hpat with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_case 0#usize 24#usize (by decide)
  · exact slice_case 0#usize 10#usize (by decide)
  · exact slice_case 1#usize 10#usize (by decide)
  · exact slice_case 2#usize 10#usize (by decide)
  · exact slice_case 10#usize 10#usize (by decide)
  · exact slice_case 10#usize 4#usize (by decide)
  · exact slice_case 0#usize 6#usize (by decide)
  · exact single_col 0#usize (by decide)
  · exact single_col 1#usize (by decide)
  · exact single_col 2#usize (by decide)
  · exact single_col 6#usize (by decide)
  · exact single_col 10#usize (by decide)
  · exact single_col 12#usize (by decide)

/-! ### Step 3: Static verification of all 133 `COPY_LINKS_24` against `Payment.edges` -/

private def checkCopyLink24 (i : ℕ) : Bool :=
  match COPY_LINKS_24.val[i]?, Payment.edges[i]? with
  | some lk, some ed =>
    lk.tag.val == 1140850688 + i &&
    lk.wk.val == ed.kind && lk.wk.val < 5 &&
    lk.wl.val == ed.level && lk.wl.val < 64 &&
    lk.p_row.val == ed.src.r && lk.p_row.val < 1024 &&
    lk.p_pat.val < 13 && patSpec24 lk.p_pat.val == (ed.src.start, ed.src.width) &&
    ed.src.start + ed.src.width ≤ 24 &&
    lk.c_row.val == ed.dst.r && lk.c_row.val < 1024 &&
    lk.c_pat.val < 13 && patSpec24 lk.c_pat.val == (ed.dst.start, ed.dst.width) &&
    ed.dst.start + ed.dst.width ≤ 24
  | _, _ => false

theorem copy_links_24_all_match_edges : (List.range 133).all checkCopyLink24 = true := by
  unfold checkCopyLink24 patSpec24 COPY_LINKS_24 Payment.edges
  decide

private structure CopyLinkProps (i : Link) : Prop where
  tag : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).tag.val = 1140850688 + i.val
  wk : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).wk.val = (Payment.edge i).kind
  wk_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).wk.val < 5
  wl : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).wl.val = (Payment.edge i).level
  wl_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).wl.val < 64
  p_row : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).p_row.val = (Payment.edge i).src.r
  p_row_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).p_row.val < 1024
  p_pat_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).p_pat.val < 13
  p_pat_spec : patSpec24 (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).p_pat.val =
    ((Payment.edge i).src.start, (Payment.edge i).src.width)
  p_end_le : (Payment.edge i).src.start + (Payment.edge i).src.width ≤ 24
  c_row : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).c_row.val = (Payment.edge i).dst.r
  c_row_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).c_row.val < 1024
  c_pat_lt : (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).c_pat.val < 13
  c_pat_spec : patSpec24 (COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)).c_pat.val =
    ((Payment.edge i).dst.start, (Payment.edge i).dst.width)
  c_end_le : (Payment.edge i).dst.start + (Payment.edge i).dst.width ≤ 24

private theorem copy_link_props (i : Link) : CopyLinkProps i := by
  have hc := List.all_eq_true.mp copy_links_24_all_match_edges i.val (List.mem_range.mpr i.isLt)
  have hl1 : i.val < COPY_LINKS_24.val.length := by rw [len_133]; exact i.isLt
  have hl2 : i.val < Payment.edges.length := by rw [Payment.length_edges]; exact i.isLt
  unfold checkCopyLink24 at hc
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem testBit_eq_shr_and (x : U64) (l : U8) (hl : l.val < 64) :
    ((U64.wrapping_shr x (core.convert.num.FromU32U8.from l)) &&& 1#u64).val =
      if x.val.testBit l.val then 1 else 0 := by
  have hcast : (core.convert.num.FromU32U8.from l).val = l.val :=
    core.convert.num.FromU32U8.from_val_eq l
  have hshr : (U64.wrapping_shr x (core.convert.num.FromU32U8.from l)).val = x.val / 2 ^ l.val := by
    change (x.bv.ushiftRight ((core.convert.num.FromU32U8.from l).val % 64)).toNat = _
    rw [hcast, Nat.mod_eq_of_lt hl, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, U64.bv_toNat]
  rw [UScalar.val_and, hshr]
  change (x.val / 2 ^ l.val) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · exact of_decide_eq_true h
  · have hm : (x.val / 2 ^ l.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : (x.val / 2 ^ l.val) % 2 ≠ 1 := fun heq => h (decide_eq_true heq)
    omega

theorem link_weight_24_refines (s : Payment.Statement) (append_index : U64)
    (happ : s.appendIndex = append_index.val) (i : Link) :
    let lk := COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)
    link_weight_24 lk.wk lk.wl append_index (rustVariantOf s) = Result.ok (Payment.enabled s i) := by
  dsimp only
  have hp := copy_link_props i
  set lk := COPY_LINKS_24.val[i.val]'(by rw [len_133]; exact i.isLt)
  unfold link_weight_24 Payment.enabled rustVariantOf
  dsimp only
  rw [← hp.wk, ← hp.wl, happ]
  have hwk : lk.wk.val < 5 := hp.wk_lt
  interval_cases h : lk.wk.val
  · have hw0 : lk.wk = 0#u8 := UScalar.val_eq_imp _ _ h; rw [hw0]; rfl
  · have hw1 : lk.wk = 1#u8 := UScalar.val_eq_imp _ _ h; rw [hw1]; cases s.transfer <;> rfl
  · have hw2 : lk.wk = 2#u8 := UScalar.val_eq_imp _ _ h; rw [hw2]; cases s.transfer <;> rfl
  · have hw3 : lk.wk = 3#u8 := UScalar.val_eq_imp _ _ h
    rw [hw3]
    change (do
      let i ← lift (core.convert.num.FromU32U8.from lk.wl)
      let i1 ← lift (U64.wrapping_shr append_index i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 0#u64))) = Result.ok (!append_index.val.testBit lk.wl.val)
    simp only [bind_lift]
    have htb := testBit_eq_shr_and append_index lk.wl hp.wl_lt
    have h0v : (0#u64).val = 0 := rfl
    cases hbit : append_index.val.testBit lk.wl.val
    · rw [hbit] at htb
      have h0 : (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) = 0#u64 :=
        UScalar.val_eq_imp _ _ htb
      simp [h0]
    · rw [hbit] at htb; simp only [↓reduceIte] at htb
      have h1 : (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) ≠ 0#u64 :=
        fun heq => by have := congrArg UScalar.val heq; omega
      simp [h1]
  · have hw4 : lk.wk = 4#u8 := UScalar.val_eq_imp _ _ h
    rw [hw4]
    change (do
      let i ← lift (core.convert.num.FromU32U8.from lk.wl)
      let i1 ← lift (U64.wrapping_shr append_index i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 1#u64))) = Result.ok (append_index.val.testBit lk.wl.val)
    simp only [bind_lift]
    have htb := testBit_eq_shr_and append_index lk.wl hp.wl_lt
    have h1v : (1#u64).val = 1 := rfl
    cases hbit : append_index.val.testBit lk.wl.val
    · rw [hbit] at htb; simp only [Bool.false_eq_true, ↓reduceIte] at htb
      have h0 : (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) ≠ 1#u64 :=
        fun heq => by have := congrArg UScalar.val heq; omega
      simp [h0]
    · rw [hbit] at htb
      have h1 : (U64.wrapping_shr append_index (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) = 1#u64 :=
        UScalar.val_eq_imp _ _ htb
      simp [h1]

/-! ### Step 4: Full 133-link loop invariant for `build_copy_helper_f5w24_loop1` -/

private def rustHelperRowPrefix (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (idx : ℕ) (r : ℕ) : F :=
  (∑ i : Link, if i.val < idx ∧ (Payment.Edge.src (Payment.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.src else 0) -
  (∑ i : Link, if i.val < idx ∧ (Payment.Edge.dst (Payment.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.dst else 0)

private theorem rustHelperRowPrefix_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) :
    rustHelperRowPrefix s a z 0 r = 0 := by
  unfold rustHelperRowPrefix; simp

private theorem rustHelperRowPrefix_133 (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) :
    rustHelperRowPrefix s a z 133 r = rustHelperRow s a z r := by
  unfold rustHelperRowPrefix rustHelperRow
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [i.isLt]

private theorem rustHelperRowPrefix_step (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (i0 : Link) (r : ℕ) :
    rustHelperRowPrefix s a z (i0.val + 1) r =
      rustHelperRowPrefix s a z i0.val r +
      (if (Payment.Edge.src (Payment.edge i0)).r = r then
          rustSkipTerm s a z i0 Payment.Edge.src else 0) -
      (if (Payment.Edge.dst (Payment.edge i0)).r = r then
          rustSkipTerm s a z i0 Payment.Edge.dst else 0) := by
  have step_sum (f : Payment.Edge → Payment.Endpoint) :
      (∑ i : Link, if i.val < i0.val + 1 ∧ (f (Payment.edge i)).r = r then
          rustSkipTerm s a z i f else 0) =
      (∑ i : Link, if i.val < i0.val ∧ (f (Payment.edge i)).r = r then
          rustSkipTerm s a z i f else 0) +
      (if (f (Payment.edge i0)).r = r then rustSkipTerm s a z i0 f else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hlt0 : ¬ (i0.val < i0.val) := lt_irrefl _
    have hlt1 : i0.val < i0.val + 1 := Nat.lt_succ_self _
    simp only [hlt0, false_and, ↓reduceIte, zero_add, hlt1, true_and]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.val ≠ i0.val := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
    have hiff : i.val < i0.val + 1 ↔ i.val < i0.val := by omega
    simp only [hiff]
  unfold rustHelperRowPrefix
  rw [step_sum Payment.Edge.src, step_sum Payment.Edge.dst]
  ring

private theorem pattern_eval_eq (a : Payment.BaseTrace) (i : Link) (e : Payment.Endpoint) (lam : F) :
    (Payment.pattern a i e).eval lam =
      Payment.tag i + ∑ k ∈ Finset.range e.width, Payment.cell a e.r (e.start + k) * lam ^ (k + 1) := by
  unfold Payment.pattern
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  congr 1
  change lam * (Polynomial.evalRingHom lam) _ = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_succ']
  ring

private theorem copy_helper_loop1_refines
    (s : Payment.Statement) (a : Payment.BaseTrace)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize) (htr : TraceStateRefines trace_state a)
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lam : F) (chi : Quintic) (hchi : CanonF chi)
    (powers : Array Quintic 24#usize)
    (hpow : ∀ k : ℕ, (hk : k < 24) →
      let q := powers.val[k]'(by rw [len_24]; exact hk)
      CanonF q ∧ absF q = lam ^ (k + 1))
    (rem : core.array.iter.IntoIter CopyLink24 133#usize → List CopyLink24)
    (hnext_nil : ∀ it : core.array.iter.IntoIter CopyLink24 133#usize, rem it = [] → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (none, it') ∧ rem it' = [])
    (hnext_cons : ∀ (it : core.array.iter.IntoIter CopyLink24 133#usize) (x : CopyLink24)
      (xs : List CopyLink24), rem it = x :: xs → ∃ it',
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it =
        Result.ok (some x, it') ∧ rem it' = xs)
    (idx : ℕ) (hidx : idx ≤ 133)
    (iter : core.array.iter.IntoIter CopyLink24 133#usize)
    (hiter : rem iter = COPY_LINKS_24.val.drop idx)
    (helper : Array Quintic 1024#usize)
    (hhelper : ∀ r : ℕ, (hr : r < 1024) →
      let q := helper.val[r]'(by rw [len_1024]; exact hr)
      CanonF q ∧ absF q = rustHelperRowPrefix s a (lam, absF chi) idx r) :
    ∃ helper_out,
      build_copy_helper_f5w24_loop1 iter trace_state append_index (rustVariantOf s) chi powers helper =
        Result.ok helper_out ∧
      ∀ r : ℕ, (hr : r < 1024) →
        let q := helper_out.val[r]'(by rw [len_1024]; exact hr)
        CanonF q ∧ absF q = rustHelperRow s a (lam, absF chi) r := by
  generalize hrem_n : 133 - idx = rem_n
  induction rem_n generalizing idx iter helper with
  | zero =>
    have h133 : idx = 133 := by omega
    have hdrop : COPY_LINKS_24.val.drop idx = [] := by
      rw [List.drop_eq_nil_iff, len_133]; omega
    obtain ⟨iter1, hnext, _⟩ := hnext_nil iter (hiter.trans hdrop)
    refine ⟨helper, ?_, fun r hr => ?_⟩
    · have hbody : build_copy_helper_f5w24_loop1.body trace_state append_index
          (rustVariantOf s) chi powers iter helper = Result.ok (ControlFlow.done helper) := by
        unfold build_copy_helper_f5w24_loop1.body
        rw [hnext, bind_ok]; rfl
      unfold build_copy_helper_f5w24_loop1
      rw [loop]; dsimp only; rw [hbody, bind_ok]
    · have hh := hhelper r hr
      rw [h133, rustHelperRowPrefix_133] at hh
      exact hh
  | succ rem_n ih =>
    have hilt : idx < 133 := by omega
    let i0 : Link := ⟨idx, hilt⟩
    have hlen : idx < COPY_LINKS_24.val.length := by rw [len_133]; exact hilt
    let lk : CopyLink24 := COPY_LINKS_24.val[idx]'hlen
    have hdrop : COPY_LINKS_24.val.drop idx = lk :: COPY_LINKS_24.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlen
    obtain ⟨iter1, hnext, hrem1⟩ := hnext_cons iter lk (COPY_LINKS_24.val.drop (idx + 1)) (hiter.trans hdrop)
    have hwt := link_weight_24_refines s append_index happ i0
    change link_weight_24 lk.wk lk.wl append_index (rustVariantOf s) = Result.ok (Payment.enabled s i0) at hwt
    by_cases hen : Payment.enabled s i0 = true
    · rw [hen] at hwt
      have hp := copy_link_props i0
      have htag_c : CanonM31 lk.tag := by
        unfold CanonM31; rw [hp.tag]; unfold p; omega
      obtain ⟨tag, htag_eq, htag_cf, htag_v⟩ := f_from_m31 lk.tag htag_c
      have htag_model : absF tag = Payment.tag i0 := by
        rw [htag_v]; unfold absM31 Payment.tag; rw [hp.tag]
      set prow : Usize := core.convert.num.FromUsizeU16.from lk.p_row
      set crow : Usize := core.convert.num.FromUsizeU16.from lk.c_row
      have hprow_val : prow.val = (Payment.edge i0).src.r := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hp.p_row
      have hcrow_val : crow.val = (Payment.edge i0).dst.r := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hp.c_row
      have hprow_lt : prow.val < 1024 := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hp.p_row_lt
      have hcrow_lt : crow.val < 1024 := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hp.c_row_lt
      have hqp := closure_call_refines trace_state a htr powers lam hpow prow lk.p_pat hprow_lt hp.p_pat_lt
      rw [hp.p_pat_spec] at hqp
      obtain ⟨q, hq_eq, hq_c, hq_v⟩ := hqp
      obtain ⟨p_ep, hp_ep_eq, hp_ep_c, hp_ep_v⟩ := f_add tag q htag_cf hq_c
      have hp_ep_model : absF p_ep = (Payment.pattern a i0 (Payment.edge i0).src).eval lam := by
        rw [hp_ep_v, htag_model, hq_v, hprow_val, pattern_eval_eq]
      have hqc := closure_call_refines trace_state a htr powers lam hpow crow lk.c_pat hcrow_lt hp.c_pat_lt
      rw [hp.c_pat_spec] at hqc
      obtain ⟨q1, hq1_eq, hq1_c, hq1_v⟩ := hqc
      obtain ⟨c_ep, hc_ep_eq, hc_ep_c, hc_ep_v⟩ := f_add tag q1 htag_cf hq1_c
      have hc_ep_model : absF c_ep = (Payment.pattern a i0 (Payment.edge i0).dst).eval lam := by
        rw [hc_ep_v, htag_model, hq1_v, hcrow_val, pattern_eval_eq]
      obtain ⟨pd, hpd_eq, hpd_c, hpd_v⟩ := f_sub chi p_ep hchi hp_ep_c
      obtain ⟨cd, hcd_eq, hcd_c, hcd_v⟩ := f_sub chi c_ep hchi hc_ep_c
      have hpd_model : absF pd = absF chi - (Payment.pattern a i0 (Payment.edge i0).src).eval lam := by
        rw [hpd_v, hp_ep_model]
      have hcd_model : absF cd = absF chi - (Payment.pattern a i0 (Payment.edge i0).dst).eval lam := by
        rw [hcd_v, hc_ep_model]
      -- Step 4a: producer update (skip if pd = 0, else add pd⁻¹ to helper[prow])
      have hstep1 : ∃ helper1 : Array Quintic 1024#usize,
          (if decide (absF pd ≠ 0) then do
             let q2 ← Array.index_usize helper prow
             let o1 ← Quintic.try_inv pd
             let q3 ← core.option.Option.unwrap o1
             let q4 ← Quintic.add q2 q3
             Array.update helper prow q4
           else Result.ok helper) = Result.ok helper1 ∧
          ∀ r : ℕ, (hr : r < 1024) →
            let q := helper1.val[r]'(by rw [len_1024]; exact hr)
            CanonF q ∧ absF q =
              rustHelperRowPrefix s a (lam, absF chi) idx r +
              (if (Payment.Edge.src (Payment.edge i0)).r = r then
                rustSkipTerm s a (lam, absF chi) i0 Payment.Edge.src else 0) := by
        by_cases hpdz : absF pd = 0
        · refine ⟨helper, by simp [hpdz], fun r hr => ?_⟩
          have hh := hhelper r hr
          refine ⟨hh.1, ?_⟩
          rw [hh.2]
          have hskip : rustSkipTerm s a (lam, absF chi) i0 Payment.Edge.src = 0 :=
            rustSkipTerm_pole_zero s a (lam, absF chi) i0 Payment.Edge.src (hpd_model ▸ hpdz)
          simp [hskip]
        · have hidx_p := array_index_get helper prow hprow_lt
          obtain ⟨opt_p, hinv_p, hmap_p, hcan_p⟩ := f_try_inv pd hpd_c
          rw [ite_eq_right hpdz] at hmap_p
          cases hopt : opt_p with
          | none => rw [hopt] at hmap_p; simp at hmap_p
          | some q3 =>
            rw [hopt, Option.map_some, Option.some.injEq] at hmap_p
            have hq3_c : CanonF q3 := hcan_p q3 hopt
            have hh_p := hhelper prow.val hprow_lt
            obtain ⟨q4, hadd_p, hq4_c, hq4_v⟩ := f_add
              (helper.val[prow.val]'(by rw [len_1024]; exact hprow_lt)) q3 hh_p.1 hq3_c
            obtain ⟨helper1, hupd_p, hval1⟩ := array_update_set helper prow q4 hprow_lt
            refine ⟨helper1, ?_, fun r hr => ?_⟩
            · rw [show decide (absF pd ≠ 0) = true from decide_eq_true hpdz]
              simp only [↓reduceIte]
              rw [hidx_p, bind_ok, hinv_p, bind_ok, hopt]
              change (do
                let q3 ← Result.ok q3
                let q4 ← (helper.val[prow.val]'(by rw [len_1024]; exact hprow_lt)).add q3
                helper.update prow q4) = Result.ok helper1
              rw [bind_ok, hadd_p, bind_ok, hupd_p]
            · dsimp only
              have hset : helper1.val[r]'(by rw [len_1024]; exact hr) =
                  (helper.val.set prow.val q4)[r]'(by rw [List.length_set, len_1024]; exact hr) := by
                simp [hval1]
              rw [hset]
              by_cases hreq : prow.val = r
              · subst hreq
                rw [List.getElem_set_self]
                refine ⟨hq4_c, ?_⟩
                rw [hq4_v, hh_p.2, hmap_p, hprow_val]
                simp only [↓reduceIte]
                unfold rustSkipTerm rustSkipInv
                have hnz : absF chi - (Payment.pattern a i0 (Payment.edge i0).src).eval lam ≠ 0 := by
                  rwa [← hpd_model]
                simp [hen, hnz, hpd_model]
              · rw [List.getElem_set_ne hreq]
                have hneq_r : (Payment.Edge.src (Payment.edge i0)).r ≠ r := by
                  rw [← hprow_val]; exact hreq
                simp [hneq_r, (hhelper r hr).1, (hhelper r hr).2]
      obtain ⟨helper1, hstep1_eq, hhelper1⟩ := hstep1
      -- Step 4b: consumer update (skip if cd = 0, else subtract cd⁻¹ from helper1[crow])
      have hstep2 : ∃ helper2 : Array Quintic 1024#usize,
          ((if decide (absF cd ≠ 0) then do
             let q2 ← Array.index_usize helper1 crow
             let o1 ← Quintic.try_inv cd
             let q3 ← core.option.Option.unwrap o1
             let q4 ← Quintic.sub q2 q3
             let a ← Array.update helper1 crow q4
             Result.ok (ControlFlow.cont (iter1, a))
           else Result.ok (ControlFlow.cont (iter1, helper1))) :
            Result (ControlFlow (core.array.iter.IntoIter CopyLink24 133#usize × Array Quintic 1024#usize)
              (Array Quintic 1024#usize))) =
            Result.ok (ControlFlow.cont (iter1, helper2)) ∧
          ∀ r : ℕ, (hr : r < 1024) →
            let q := helper2.val[r]'(by rw [len_1024]; exact hr)
            CanonF q ∧ absF q = rustHelperRowPrefix s a (lam, absF chi) (idx + 1) r := by
        by_cases hcdz : absF cd = 0
        · refine ⟨helper1, by simp [hcdz], fun r hr => ?_⟩
          have hh1 := hhelper1 r hr
          refine ⟨hh1.1, ?_⟩
          have hskip : rustSkipTerm s a (lam, absF chi) i0 Payment.Edge.dst = 0 :=
            rustSkipTerm_pole_zero s a (lam, absF chi) i0 Payment.Edge.dst (hcd_model ▸ hcdz)
          rw [hh1.2, rustHelperRowPrefix_step s a (lam, absF chi) i0 r]
          simp [i0, hskip]
        · have hidx_c := array_index_get helper1 crow hcrow_lt
          obtain ⟨opt_c, hinv_c, hmap_c, hcan_c⟩ := f_try_inv cd hcd_c
          rw [ite_eq_right hcdz] at hmap_c
          cases hopt : opt_c with
          | none => rw [hopt] at hmap_c; simp at hmap_c
          | some q3 =>
            rw [hopt, Option.map_some, Option.some.injEq] at hmap_c
            have hq3_c : CanonF q3 := hcan_c q3 hopt
            have hh1_c := hhelper1 crow.val hcrow_lt
            obtain ⟨q4, hsub_c, hq4_c, hq4_v⟩ := f_sub
              (helper1.val[crow.val]'(by rw [len_1024]; exact hcrow_lt)) q3 hh1_c.1 hq3_c
            obtain ⟨helper2, hupd_c, hval2⟩ := array_update_set helper1 crow q4 hcrow_lt
            refine ⟨helper2, ?_, fun r hr => ?_⟩
            · rw [show decide (absF cd ≠ 0) = true from decide_eq_true hcdz]
              simp only [↓reduceIte]
              rw [hidx_c, bind_ok, hinv_c, bind_ok, hopt]
              change ((do
                let q3 ← Result.ok q3
                let q4 ← (helper1.val[crow.val]'(by rw [len_1024]; exact hcrow_lt)).sub q3
                let a ← helper1.update crow q4
                Result.ok (ControlFlow.cont (iter1, a))) :
                Result (ControlFlow (core.array.iter.IntoIter CopyLink24 133#usize × Array Quintic 1024#usize)
                  (Array Quintic 1024#usize))) = Result.ok (ControlFlow.cont (iter1, helper2))
              rw [bind_ok, hsub_c, bind_ok, hupd_c, bind_ok]
            · dsimp only
              have hset : helper2.val[r]'(by rw [len_1024]; exact hr) =
                  (helper1.val.set crow.val q4)[r]'(by rw [List.length_set, len_1024]; exact hr) := by
                simp [hval2]
              rw [hset]
              by_cases hreq : crow.val = r
              · subst hreq
                rw [List.getElem_set_self]
                refine ⟨hq4_c, ?_⟩
                rw [hq4_v, hh1_c.2, hmap_c, rustHelperRowPrefix_step s a (lam, absF chi) i0 crow.val, hcrow_val]
                have hi0val : i0.val = idx := rfl
                rw [hi0val]
                simp only [↓reduceIte]
                unfold rustSkipTerm rustSkipInv
                have hnz : absF chi - (Payment.pattern a i0 (Payment.edge i0).dst).eval lam ≠ 0 := by
                  rwa [← hcd_model]
                simp [hen, hnz, hcd_model]
              · rw [List.getElem_set_ne hreq]
                have hneq_r : (Payment.Edge.dst (Payment.edge i0)).r ≠ r := by
                  rw [← hcrow_val]; exact hreq
                have hh1 := hhelper1 r hr
                refine ⟨hh1.1, ?_⟩
                rw [hh1.2, rustHelperRowPrefix_step s a (lam, absF chi) i0 r]
                simp [i0, hneq_r]
      obtain ⟨helper2, hstep2_eq, hhelper2⟩ := hstep2
      obtain ⟨helper_out, hloop, hout⟩ := ih (idx + 1) (by omega) iter1 hrem1 helper2 hhelper2 (by omega)
      refine ⟨helper_out, ?_, hout⟩
      unfold build_copy_helper_f5w24_loop1 at hloop ⊢
      rw [loop]
      dsimp only
      have hbody : build_copy_helper_f5w24_loop1.body trace_state append_index
          (rustVariantOf s) chi powers iter helper = Result.ok (ControlFlow.cont (iter1, helper2)) := by
        unfold build_copy_helper_f5w24_loop1.body
        rw [hnext, bind_ok]
        change (do
          let b ← link_weight_24 lk.wk lk.wl append_index (rustVariantOf s)
          if b then do
            let tag1 ← Quintic.from_m31 lk.tag
            let prow1 ← lift (core.convert.num.FromUsizeU16.from lk.p_row)
            let crow1 ← lift (core.convert.num.FromUsizeU16.from lk.c_row)
            let q' ← build_copy_helper_f5w24.closure.Insts.CoreOpsFunctionFnPairUsizeU8Quintic.call
              (trace_state, powers) (prow1, lk.p_pat)
            let p_ep1 ← Quintic.add tag1 q'
            let q1' ← build_copy_helper_f5w24.closure.Insts.CoreOpsFunctionFnPairUsizeU8Quintic.call
              (trace_state, powers) (crow1, lk.c_pat)
            let c_ep1 ← Quintic.add tag1 q1'
            let pd1 ← Quintic.sub chi p_ep1
            let cd1 ← Quintic.sub chi c_ep1
            let b1 ← core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic pd1 Quintic.ZERO
            let h1 ← (if b1 then do
              let q2 ← Array.index_usize helper prow1
              let o1 ← Quintic.try_inv pd1
              let q3 ← core.option.Option.unwrap o1
              let q4 ← Quintic.add q2 q3
              Array.update helper prow1 q4
            else Result.ok helper)
            let b2 ← core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic cd1 Quintic.ZERO
            if b2 then do
              let q2 ← Array.index_usize h1 crow1
              let o1 ← Quintic.try_inv cd1
              let q3 ← core.option.Option.unwrap o1
              let q4 ← Quintic.sub q2 q3
              let a ← Array.update h1 crow1 q4
              Result.ok (ControlFlow.cont (iter1, a))
            else Result.ok (ControlFlow.cont (iter1, h1))
          else Result.ok (ControlFlow.cont (iter1, helper))) = _
        rw [hwt, rbind_ok]
        simp only [↓reduceIte]
        rw [htag_eq, rbind_ok, rbind_lift, rbind_lift,
            hq_eq, rbind_ok, hp_ep_eq, rbind_ok, hq1_eq, rbind_ok, hc_ep_eq, rbind_ok,
            hpd_eq, rbind_ok, hcd_eq, rbind_ok, f_ne_zero pd hpd_c, rbind_ok,
            hstep1_eq, rbind_ok, f_ne_zero cd hcd_c, rbind_ok]
        exact hstep2_eq
      rw [hbody, bind_ok]
      exact hloop
    · have hfalse : Payment.enabled s i0 = false := by
        cases hb : Payment.enabled s i0
        · rfl
        · exact absurd hb hen
      rw [hfalse] at hwt
      have hhelper' : ∀ r : ℕ, (hr : r < 1024) →
          let q := helper.val[r]'(by rw [len_1024]; exact hr)
          CanonF q ∧ absF q = rustHelperRowPrefix s a (lam, absF chi) (idx + 1) r := by
        intro r hr
        have hh := hhelper r hr
        refine ⟨hh.1, ?_⟩
        rw [hh.2, rustHelperRowPrefix_step s a (lam, absF chi) i0 r]
        have hs0 : rustSkipTerm s a (lam, absF chi) i0 Payment.Edge.src = 0 := by
          unfold rustSkipTerm; simp [hfalse]
        have hd0 : rustSkipTerm s a (lam, absF chi) i0 Payment.Edge.dst = 0 := by
          unfold rustSkipTerm; simp [hfalse]
        simp [i0, hs0, hd0]
      obtain ⟨helper_out, hloop, hout⟩ := ih (idx + 1) (by omega) iter1 hrem1 helper hhelper' (by omega)
      refine ⟨helper_out, ?_, hout⟩
      unfold build_copy_helper_f5w24_loop1 at hloop ⊢
      rw [loop]
      dsimp only
      have hbody : build_copy_helper_f5w24_loop1.body trace_state append_index
          (rustVariantOf s) chi powers iter helper = Result.ok (ControlFlow.cont (iter1, helper)) := by
        unfold build_copy_helper_f5w24_loop1.body
        rw [hnext, bind_ok]
        change (do
          let b ← link_weight_24 lk.wk lk.wl append_index (rustVariantOf s)
          if b then _ else Result.ok (ControlFlow.cont (iter1, helper))) = _
        rw [hwt, rbind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbody, bind_ok]
      exact hloop

/-! ### Headline A5d part 1 theorems: `build_copy_helper_f5w24` computes `rustHelperRow` and `rustActOf` -/

/-- Full 133-link refinement of `build_copy_helper_f5w24` (`AspisV2Prover/Funs.lean`, `4dced9af`):
for EVERY canonical `(lambda, chi)` (including all denominator poles `chi = p_ep`, `chi = c_ep`,
and `chi = 0`) and EVERY logical row `r < 1024`, `build_copy_helper_f5w24` succeeds without
panicking, produces canonical `Quintic` entries, and equals `rustHelperRow`. -/
theorem build_copy_helper_f5w24_refines
    (hiter : ArrayIntoIterSpec CopyLink24 133#usize)
    (s : Payment.Statement) (a : Payment.BaseTrace)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize) (htr : TraceStateRefines trace_state a)
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lambda chi : Quintic) (hlam : CanonF lambda) (hchi : CanonF chi) :
    ∃ helper : Array Quintic 1024#usize,
      build_copy_helper_f5w24 trace_state append_index (rustVariantOf s) lambda chi =
        Result.ok helper ∧
      ∀ r : ℕ, (hr : r < 1024) →
        let q := helper.val[r]'(by rw [len_1024]; exact hr)
        CanonF q ∧ absF q = rustHelperRow s a (absF lambda, absF chi) r := by
  obtain ⟨powers1, hpow_eq, hpow_spec⟩ :=
    powers_loop_refines lambda hlam 0#usize (by decide)
      (Array.repeat 24#usize Quintic.ZERO) lambda hlam (by simp)
      (fun k hk => by simp at hk)
  obtain ⟨rem, hinto, hnext_nil, hnext_cons⟩ := hiter
  obtain ⟨it0, hit0, hrem0⟩ := hinto COPY_LINKS_24
  have hinit : ∀ r : ℕ, (hr : r < 1024) →
      let q := (Array.repeat 1024#usize Quintic.ZERO).val[r]'(by rw [len_1024]; exact hr)
      CanonF q ∧ absF q = rustHelperRowPrefix s a (absF lambda, absF chi) 0 r := by
    intro r hr
    dsimp only
    have hq : (Array.repeat 1024#usize Quintic.ZERO).val[r]'(by rw [len_1024]; exact hr) = Quintic.ZERO := by
      simp only [Array.repeat_val, List.getElem_replicate]
    rw [hq]
    exact ⟨quintic_zero_canon, quintic_zero_abs.trans (rustHelperRowPrefix_zero s a _ r).symm⟩
  obtain ⟨helper, hloop, hspec⟩ :=
    copy_helper_loop1_refines s a trace_state htr append_index happ (absF lambda) chi hchi
      powers1 hpow_spec rem hnext_nil hnext_cons 0 (by decide) it0 (by simpa using hrem0)
      (Array.repeat 1024#usize Quintic.ZERO) hinit
  refine ⟨helper, ?_, hspec⟩
  unfold build_copy_helper_f5w24
  simp only [hpow_eq, bind_ok, hit0, hloop]

private theorem all_copy_edges_constrained :
    Payment.edges.all (fun e =>
      (decide (e.src.r < 1023) &&
        (List.range e.src.width).all fun k =>
          decide (e.src.start + k < 27 ∧
            e.src.start + k < 27 - V2.ZK.Concrete.width (e.src.r / 16) (e.src.r % 16))) &&
      (decide (e.dst.r < 1023) &&
        (List.range e.dst.width).all fun k =>
          decide (e.dst.start + k < 27 ∧
            e.dst.start + k < 27 - V2.ZK.Concrete.width (e.dst.r / 16) (e.dst.r % 16)))) = true := by
  decide

/-- Direct bridge to `rustActOf` (`LogUpPole.lean`) and `ownerPrivacy130_rustSkipOnPole`:
on any trace state refining `Payment.base (realTrace t x 0)` (including after `TRACE-NOISE`
is added to the 8,250 free cells, since `P15.FreeDisjoint.realTrace_cell_eq` makes every copy
endpoint independent of `x`), calling `build_copy_helper_f5w24` twice at `(lambda₁, chi₁)` and
`(lambda₂, chi₂)` computes `rustActOf s t x ((absF lambda₁, absF chi₁), (absF lambda₂, absF chi₂))`
on all 414 active entries, for every challenge including denominator poles. -/
theorem build_copy_helper_f5w24_computes_rustActOf
    (hiter : ArrayIntoIterSpec CopyLink24 133#usize)
    (s : Payment.Statement) (t : IOP.Witness M) (x : V2.ZK.V M 8250)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (htr : TraceStateRefines trace_state (Payment.base (realTrace t x 0)))
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lam1 chi1 lam2 chi2 : Quintic)
    (hlam1 : CanonF lam1) (hchi1 : CanonF chi1) (hlam2 : CanonF lam2) (hchi2 : CanonF chi2) :
    ∃ h1 h2 : Array Quintic 1024#usize,
      build_copy_helper_f5w24 trace_state append_index (rustVariantOf s) lam1 chi1 = Result.ok h1 ∧
      build_copy_helper_f5w24 trace_state append_index (rustVariantOf s) lam2 chi2 = Result.ok h2 ∧
      (∀ r : ℕ, (hr : r < 1024) →
        CanonF (h1.val[r]'(by rw [len_1024]; exact hr)) ∧
        CanonF (h2.val[r]'(by rw [len_1024]; exact hr))) ∧
      (∀ k : Fin 414,
        let z : IOP.Challenges F := ((absF lam1, absF chi1), (absF lam2, absF chi2))
        if h : k.val < 207 then
          let r := Payment.readRow (rustActiveRow ⟨k.val, h⟩)
          absF (h1.val[r]'(by rw [len_1024]; exact (Payment.number _).isLt)) =
            rustActOf s t x z k
        else
          let r := Payment.readRow (rustActiveRow ⟨k.val - 207, by omega⟩)
          absF (h2.val[r]'(by rw [len_1024]; exact (Payment.number _).isLt)) =
            rustActOf s t x z k) := by
  obtain ⟨h1, eh1, sh1⟩ :=
    build_copy_helper_f5w24_refines hiter s _ trace_state htr append_index happ lam1 chi1 hlam1 hchi1
  obtain ⟨h2, eh2, sh2⟩ :=
    build_copy_helper_f5w24_refines hiter s _ trace_state htr append_index happ lam2 chi2 hlam2 hchi2
  have hrow_indep : ∀ (z : F × F) (r : ℕ),
      rustHelperRow s (Payment.base (realTrace t x 0)) z r =
      rustHelperRow s (Payment.base (realTrace t 0 0)) z r := by
    intro z r
    have hterm_indep : ∀ (i : Link) (side : Payment.Edge → Payment.Endpoint)
        (hs : side = Payment.Edge.src ∨ side = Payment.Edge.dst),
        rustSkipTerm s (Payment.base (realTrace t x 0)) z i side =
        rustSkipTerm s (Payment.base (realTrace t 0 0)) z i side := by
      intro i side hs
      unfold rustSkipTerm
      have hpat : Payment.pattern (Payment.base (realTrace t x 0)) i (side (Payment.edge i)) =
          Payment.pattern (Payment.base (realTrace t 0 0)) i (side (Payment.edge i)) := by
        have hm := List.all_eq_true.mp all_copy_edges_constrained (Payment.edge i) (List.getElem_mem _)
        have hside : (decide ((side (Payment.edge i)).r < 1023) &&
            (List.range (side (Payment.edge i)).width).all fun k =>
              decide ((side (Payment.edge i)).start + k < 27 ∧
                (side (Payment.edge i)).start + k <
                  27 - V2.ZK.Concrete.width ((side (Payment.edge i)).r / 16)
                    ((side (Payment.edge i)).r % 16))) = true := by
          rcases hs with rfl | rfl
          · exact (Bool.and_eq_true_iff.mp hm).1
          · exact (Bool.and_eq_true_iff.mp hm).2
        obtain ⟨hr, hk⟩ := Bool.and_eq_true_iff.mp hside
        unfold Payment.pattern
        apply congrArg (_ + Polynomial.X * ·)
        apply Finset.sum_congr rfl
        intro k hkm
        have hmk := of_decide_eq_true (List.all_eq_true.mp hk k (List.mem_range.mpr (Finset.mem_range.mp hkm)))
        rw [V2.ZK.P15.realTrace_cell_eq t x 0 0 _ _ (of_decide_eq_true hr) hmk.1 hmk.2]
      rw [hpat]
    unfold rustHelperRow
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun i _ => by rw [hterm_indep i Payment.Edge.src (.inl rfl)])
      (Finset.sum_congr rfl fun i _ => by rw [hterm_indep i Payment.Edge.dst (.inr rfl)])
  refine ⟨h1, h2, eh1, eh2, fun r hr => ⟨(sh1 r hr).1, (sh2 r hr).1⟩, fun k => ?_⟩
  dsimp only
  split_ifs with hk
  · have hr : Payment.readRow (rustActiveRow ⟨k.val, hk⟩) < 1024 := (Payment.number _).isLt
    rw [(sh1 _ hr).2, hrow_indep]
    unfold rustActOf rustHelperOne
    simp only [hk, ↓reduceDIte]
  · have hr : Payment.readRow (rustActiveRow ⟨k.val - 207, by omega⟩) < 1024 := (Payment.number _).isLt
    rw [(sh2 _ hr).2, hrow_indep]
    unfold rustActOf rustHelperOne
    simp only [hk, ↓reduceDIte]

/-! ### Step 5: `add_padding` refinement -/

private theorem add_padding_loop_refines
    (active padding : Array Quintic 1024#usize)
    (hact : ∀ r : ℕ, (hr : r < 1024) → CanonF (active.val[r]'(by rw [len_1024]; exact hr)))
    (hpad : ∀ r : ℕ, (hr : r < 1024) → CanonF (padding.val[r]'(by rw [len_1024]; exact hr)))
    (s : Usize) (hs : s.val ≤ 1024)
    (out : Array Quintic 1024#usize)
    (hprev : ∀ r : ℕ, (hr : r < s.val) →
      let q := out.val[r]'(by rw [len_1024]; omega)
      CanonF q ∧ absF q =
        absF (active.val[r]'(by rw [len_1024]; omega)) +
        absF (padding.val[r]'(by rw [len_1024]; omega))) :
    ∃ res : Array Quintic 1024#usize,
      f5w24_prover.add_padding_loop { start := s, «end» := 1024#usize } active padding out =
        Result.ok res ∧
      ∀ r : ℕ, (hr : r < 1024) →
        let q := res.val[r]'(by rw [len_1024]; exact hr)
        CanonF q ∧ absF q =
          absF (active.val[r]'(by rw [len_1024]; exact hr)) +
          absF (padding.val[r]'(by rw [len_1024]; exact hr)) := by
  generalize hrem : 1024 - s.val = rem
  induction rem generalizing s out with
  | zero =>
    have hge : ¬ s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨out, ?_, fun r hr => hprev r (by omega)⟩
    have hbody : f5w24_prover.add_padding_loop.body active padding { start := s, «end» := 1024#usize } out =
        Result.ok (ControlFlow.done out) := by
      unfold f5w24_prover.add_padding_loop.body
      rw [range_next_ge s 1024#usize hge, bind_ok]; rfl
    unfold f5w24_prover.add_padding_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < (1024#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    obtain ⟨s1, hnext, hs1⟩ := range_next_lt s 1024#usize hlt (by decide)
    have ha := array_index_get active s hlt
    have hp := array_index_get padding s hlt
    obtain ⟨q2, hadd, hq2_c, hq2_v⟩ := f_add
      (active.val[s.val]'(by rw [len_1024]; exact hlt))
      (padding.val[s.val]'(by rw [len_1024]; exact hlt))
      (hact s.val hlt) (hpad s.val hlt)
    obtain ⟨out1, hupd, hval1⟩ := array_update_set out s q2 hlt
    have hprev1 : ∀ r : ℕ, (hr : r < s1.val) →
        let q := out1.val[r]'(by rw [len_1024]; omega)
        CanonF q ∧ absF q =
          absF (active.val[r]'(by rw [len_1024]; omega)) +
          absF (padding.val[r]'(by rw [len_1024]; omega)) := by
      intro r hr
      dsimp only
      have hset : out1.val[r]'(by rw [len_1024]; omega) =
          (out.val.set s.val q2)[r]'(by rw [List.length_set, len_1024]; omega) := by
        simp [hval1]
      rw [hset]
      by_cases heq : r = s.val
      · subst heq; rw [List.getElem_set_self]; exact ⟨hq2_c, hq2_v⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hprev r (by omega)
    obtain ⟨res, hloop, hres⟩ := ih s1 (by omega) out1 hprev1 (by omega)
    refine ⟨res, ?_, hres⟩
    unfold f5w24_prover.add_padding_loop at hloop ⊢; rw [loop]
    dsimp only
    have hbody : f5w24_prover.add_padding_loop.body active padding { start := s, «end» := 1024#usize } out =
        Result.ok (ControlFlow.cont ({ start := s1, «end» := 1024#usize }, out1)) := by
      unfold f5w24_prover.add_padding_loop.body
      rw [hnext, bind_ok]
      change (do
        let q ← Array.index_usize active s
        let q1 ← Array.index_usize padding s
        let q2 ← Quintic.add q q1
        let a ← Array.update out s q2
        Result.ok (ControlFlow.cont (({ start := s1, «end» := 1024#usize } : core.ops.range.Range Usize), a))) = _
      rw [ha, rbind_ok, hp, rbind_ok, hadd, rbind_ok, hupd, rbind_ok]
    rw [hbody, bind_ok]
    exact hloop

theorem add_padding_refines
    (active padding : Array Quintic 1024#usize)
    (hact : ∀ r : ℕ, (hr : r < 1024) → CanonF (active.val[r]'(by rw [len_1024]; exact hr)))
    (hpad : ∀ r : ℕ, (hr : r < 1024) → CanonF (padding.val[r]'(by rw [len_1024]; exact hr))) :
    ∃ res : Array Quintic 1024#usize,
      f5w24_prover.add_padding active padding = Result.ok res ∧
      ∀ r : ℕ, (hr : r < 1024) →
        let q := res.val[r]'(by rw [len_1024]; exact hr)
        CanonF q ∧ absF q =
          absF (active.val[r]'(by rw [len_1024]; exact hr)) +
          absF (padding.val[r]'(by rw [len_1024]; exact hr)) :=
  add_padding_loop_refines active padding hact hpad 0#usize (by decide)
    (Array.repeat 1024#usize Quintic.ZERO) (fun r hr => by simp at hr)

#print axioms copy_links_24_all_match_edges
#print axioms link_weight_24_refines
#print axioms build_copy_helper_f5w24_refines
#print axioms build_copy_helper_f5w24_computes_rustActOf
#print axioms add_padding_refines

end
end V2.ProverRefine3
