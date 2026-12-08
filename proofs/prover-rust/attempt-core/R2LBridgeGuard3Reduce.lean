import R2LAttemptGuard3CoverageLoop
import R2LAttemptGuard3ReducePost
import R2LAttemptGuard3TailPost
import R2LAttemptCGuardInsert
import R2LAttemptGuardField
import R2LAttemptCCoverageMinor
import R2LAttemptCCoverageCoordinates
import GuardModelDefs

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem canon_absM31_eq_zero_iff (x : aspis_core.field.M31) (hx : CanonM31 x) :
    absM31 x = 0 ↔ x = aspis_core.field.M31.ZERO := by
  have hz : CanonM31 aspis_core.field.M31.ZERO := by
    unfold CanonM31 aspis_core.field.M31.ZERO; decide
  have hzabs : absM31 aspis_core.field.M31.ZERO = 0 := by
    unfold absM31 aspis_core.field.M31.ZERO; rfl
  constructor
  · intro h
    exact absM31_injective_on x aspis_core.field.M31.ZERO hx hz (h.trans hzabs.symm)
  · intro h; rw [h]; exact hzabs

def scheduledStep (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (v : Fin 1272 → FieldInstance54.M31) (p : Nat) (hp : p < 1272) :
    Fin 1272 → FieldInstance54.M31 :=
  fun i => if p ≤ i.val then v i - v ⟨p, hp⟩ * pivots ⟨p, hp⟩ i else v i

def scheduledPrefix (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (v : Fin 1272 → FieldInstance54.M31) (start len : Nat) (h : start + len ≤ 1272) :
    Fin 1272 → FieldInstance54.M31 :=
  match len with
  | 0 => v
  | len + 1 =>
    scheduledPrefix pivots (scheduledStep pivots v start (by omega)) (start + 1) len (by omega)

theorem foldl_congr_eq {α β : Type*} (l : List β) (init : α) (f g : α → β → α)
    (h : ∀ a b, b ∈ l → f a b = g a b) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih (g init x) (fun a b hb => h a b (List.mem_cons_of_mem x hb))

theorem scheduledPrefix_eq_foldl (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (v : Fin 1272 → FieldInstance54.M31) (n : Nat) (hn : n ≤ 1272) :
    scheduledPrefix pivots v 0 n (by omega) =
      (List.finRange n).foldl (fun w (p : Fin n) =>
        fun i => if p.val ≤ i.val then w i - w ⟨p.val, by omega⟩ * pivots ⟨p.val, by omega⟩ i else w i) v := by
  suffices ∀ (start len : Nat) (h : start + len ≤ 1272) (w : Fin 1272 → FieldInstance54.M31),
      scheduledPrefix pivots w start len h =
        ((List.finRange len).map (fun q : Fin len => start + q.val)).foldl
          (fun acc p => if hp : p < 1272 then scheduledStep pivots acc p hp else acc) w by
    have h0 := this 0 n (by omega) v
    rw [h0, List.foldl_map]
    apply foldl_congr_eq
    intro acc p _
    simp only [Nat.zero_add, show p.val < 1272 by omega, dif_pos]
    unfold scheduledStep
    simp only [Nat.zero_add]
  intro start len
  induction len generalizing start with
  | zero => intro _ w; rfl
  | succ len ih =>
    intro h w
    unfold scheduledPrefix
    rw [ih (start + 1) (by omega) _]
    rw [List.finRange_succ, List.map_cons, List.foldl_cons]
    simp only [Fin.val_zero, Nat.add_zero, show start < 1272 by omega, dif_pos]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply, Fin.val_succ]
    omega

theorem coverage_reduce_loop_field (platform : I1.PlatformWord64)
    (matrix : CoverageMatrix) (limit : Usize) (hlimit : limit.val ≤ 1272)
    (cmat : ∀ p, p < limit.val → ∀ k, k < 1344 → CanonM31 (coverageRead matrix[p]! k))
    (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (hpiv : ∀ (p : Fin 1272), p.val < limit.val → ∀ j : Fin 1272,
      absM31 (coverageRead matrix[p.val]! j.val) = pivots p j)
    (fuel : Nat) (column : CoverageColumn) (p : Usize)
    (hp : p.val ≤ limit.val) (hfuel : 1344 ≤ p.val + fuel)
    (ccol : ∀ k, k < 1344 → CanonM31 (coverageRead column k)) :
    ∃ out, guard3CoverageModel matrix limit fuel column p = ok out ∧
      (∀ k, k < 1344 → CanonM31 (coverageRead out k)) ∧
      (∀ j : Fin 1272, absM31 (coverageRead out j.val) =
        scheduledPrefix pivots (fun i => absM31 (coverageRead column i.val))
          p.val (limit.val - p.val) (by omega) j) := by
  induction fuel generalizing column p with
  | zero =>
    have hge : ¬ p < limit := by change ¬ p.val < limit.val; omega
    have heq : limit.val - p.val = 0 := by omega
    refine ⟨column, by simp only [guard3CoverageModel, hge, ite_false], ccol, ?_⟩
    intro j
    simp only [heq, scheduledPrefix]
  | succ fuel ih =>
    by_cases hrun : p < limit
    · have hplt : p.val < limit.val := hrun
      have hp1272 : p.val < 1272 := by omega
      have hp1344 : p.val < 1344 := by omega
      have hblk : (guardBlock p).val = p.val / 112 := (guard_block_spec p).2
      have hoff : (guardOffset p).val = p.val % 112 := by
        have h1 := guard_block_offset p
        have h2 := guard_offset_bound p
        omega
      let factor := (column[(guardBlock p).val]!)[(guardOffset p).val]!
      have hfac_eq : factor = coverageRead column p.val := by
        simp only [factor, coverageRead, hblk, hoff]
      have cfac : CanonM31 factor := by rw [hfac_eq]; exact ccol p.val hp1344
      obtain ⟨col1, hstep, ccol1, ecol1⟩ : ∃ col1,
          guard3CoverageStep column matrix p = ok col1 ∧
          (∀ k, k < 1344 → CanonM31 (coverageRead col1 k)) ∧
          (∀ j : Fin 1272, absM31 (coverageRead col1 j.val) =
            scheduledStep pivots (fun i => absM31 (coverageRead column i.val)) p.val hp1272 j) := by
        unfold guard3CoverageStep
        rw [if_pos hp1344]
        by_cases hnz : factor ≠ aspis_core.field.M31.ZERO
        · have hcc : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (column[r]!)[k]! := by
            intro r k hr hk
            have := ccol (112 * r + k) (by omega)
            simpa only [coverageRead, show (112 * r + k) / 112 = r by omega,
              show (112 * r + k) % 112 = k by omega] using this
          have hcp : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 ((matrix[p.val]!)[r]!)[k]! := by
            intro r k hr hk
            have := cmat p.val hplt (112 * r + k) (by omega)
            simpa only [coverageRead, show (112 * r + k) / 112 = r by omega,
              show (112 * r + k) % 112 = k by omega] using this
          obtain ⟨col1, hred, post⟩ := guard3_reduce_pivot_field platform column matrix[p.val]! factor p hcc hcp cfac
          refine ⟨col1, ?_, ?_, ?_⟩
          · dsimp only
            rw [if_neg hnz, if_pos hp1272, ← guard3_reduce_pivot_spec platform]
            exact hred
          · intro k hk
            exact (post (k / 112) (k % 112) (by omega) (Nat.mod_lt k (by decide))).1
          · intro j
            have hpost := (post (j.val / 112) (j.val % 112) (by omega) (Nat.mod_lt j.val (by decide))).2
            have hdiv : 112 * (j.val / 112) + j.val % 112 = j.val := by omega
            unfold scheduledStep coverageRead
            rw [hpost, hdiv, hfac_eq, ← hpiv ⟨p.val, hp1272⟩ hplt j]
            rfl
        · have hfz : factor = aspis_core.field.M31.ZERO := by
            by_contra h; exact hnz h
          have hfabs : absM31 factor = 0 := (canon_absM31_eq_zero_iff factor cfac).mpr hfz
          refine ⟨column, ?_, ccol, ?_⟩
          · dsimp only
            rw [if_pos hfz]
          · intro j
            unfold scheduledStep
            dsimp only
            rw [← hfac_eq, hfabs, zero_mul, sub_zero]
            split <;> rfl
      have hnext : (Usize.wrapping_add p 1#usize).val = p.val + 1 := by
        rw [I2.wrap_add_small platform p 1#usize (by change p.val + 1 < 65536; omega)]; rfl
      obtain ⟨out, hout, cout, eout⟩ := ih col1 (Usize.wrapping_add p 1#usize)
        (by omega) (by omega) ccol1
      refine ⟨out, ?_, cout, ?_⟩
      · simp only [guard3CoverageModel, hrun, ite_true, hstep, bind_ok, hout]
      · intro j
        have hlen : limit.val - p.val = (limit.val - (p.val + 1)) + 1 := by omega
        have hsub : ∀ a b : Nat, (h : a = b) → (ha : p.val + a ≤ 1272) → (hb : p.val + b ≤ 1272) →
            scheduledPrefix pivots (fun i => absM31 (coverageRead column i.val)) p.val a ha j =
            scheduledPrefix pivots (fun i => absM31 (coverageRead column i.val)) p.val b hb j := by
          intro a b hab _ _; subst hab; rfl
        rw [hsub (limit.val - p.val) ((limit.val - (p.val + 1)) + 1) hlen (by omega) (by omega)]
        unfold scheduledPrefix
        have heq_fn : (fun i => absM31 (coverageRead col1 i.val)) =
            scheduledStep pivots (fun i => absM31 (coverageRead column i.val)) p.val hp1272 :=
          funext ecol1
        rw [eout j, heq_fn]
        have hidx : (Usize.wrapping_add p 1#usize).val = p.val + 1 := hnext
        generalize hw : scheduledStep pivots (fun i => absM31 (coverageRead column i.val)) p.val hp1272 = w
        have hcongr : ∀ x y : Nat, x = y → ∀ (hx : x + (limit.val - x) ≤ 1272) (hy : y + (limit.val - y) ≤ 1272),
            scheduledPrefix pivots w x (limit.val - x) hx j =
            scheduledPrefix pivots w y (limit.val - y) hy j := by
          intro x y hxy _ _; subst hxy; rfl
        exact hcongr (Usize.wrapping_add p 1#usize).val (p.val + 1) hidx (by omega) (by omega)
    · have hge : p.val = limit.val := by
        have : ¬ p.val < limit.val := hrun; omega
      have hzero : limit.val - p.val = 0 := by omega
      refine ⟨column, by simp only [guard3CoverageModel, hrun, ite_false], ccol, ?_⟩
      intro j
      have hsub : ∀ a : Nat, a = 0 → ∀ (ha : p.val + a ≤ 1272),
          scheduledPrefix pivots (fun i => absM31 (coverageRead column i.val)) p.val a ha j =
          absM31 (coverageRead column j.val) := by
        intro a ha _; subst ha; rfl
      exact (hsub _ hzero _).symm

theorem coverage_reduce_field (platform : I1.PlatformWord64)
    (column : CoverageColumn) (matrix : CoverageMatrix) (limit : Usize)
    (hlimit : limit.val ≤ 1272)
    (ccol : ∀ k, k < 1344 → CanonM31 (coverageRead column k))
    (cmat : ∀ p, p < limit.val → ∀ k, k < 1344 → CanonM31 (coverageRead matrix[p]! k))
    (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (hpiv : ∀ (p : Fin 1272), p.val < limit.val → ∀ j : Fin 1272,
      absM31 (coverageRead matrix[p.val]! j.val) = pivots p j) :
    ∃ out, prover.guard3.coverage_reduce column matrix limit = ok out ∧
      (∀ k, k < 1344 → CanonM31 (coverageRead out k)) ∧
      (∀ j : Fin 1272, absM31 (coverageRead out j.val) =
        (List.finRange limit.val).foldl (fun v (p : Fin limit.val) =>
          fun i => if p.val ≤ i.val then v i - v ⟨p.val, by omega⟩ * pivots ⟨p.val, by omega⟩ i else v i)
          (fun i => absM31 (coverageRead column i.val)) j) := by
  obtain ⟨out, ho, co, eo⟩ := coverage_reduce_loop_field platform matrix limit hlimit cmat pivots hpiv
    1344 column 0#usize (by change 0 ≤ limit.val; omega) (by change 1344 ≤ 0 + 1344; omega) ccol
  refine ⟨out, ?_, co, ?_⟩
  · rw [guard3_coverage_reduce_spec platform]; exact ho
  · intro j
    rw [eo j, ← scheduledPrefix_eq_foldl pivots (fun i => absM31 (coverageRead column i.val)) limit.val hlimit]
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero]

theorem guard_insert_skip_zeros (platform : I1.PlatformWord64)
    (n : Usize) (hn : n.val ≤ 112) (basis : prover.GuardBasis) (column : GuardColumn)
    (fuel : Nat) (p stop : Usize) (hstop : stop.val ≤ n.val) (hp : p.val ≤ stop.val)
    (hfuel : n.val ≤ p.val + fuel)
    (hzeros : ∀ k, p.val ≤ k → k < stop.val → column[k]! = aspis_core.field.M31.ZERO) :
    guardInsertModel n fuel basis column p false =
      guardInsertModel n (fuel - (stop.val - p.val)) basis column stop false := by
  generalize hd : stop.val - p.val = diff
  induction diff generalizing fuel p with
  | zero =>
    have hpeq : p = stop := UScalar.eq_of_val_eq (by omega)
    subst hpeq
    simp only [Nat.sub_zero]
  | succ diff ih =>
    have hplt : p.val < stop.val := by omega
    have hpn : p < n := by change p.val < n.val; omega
    have hfpos : 0 < fuel := by omega
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hact : guardInsertAction n basis column p = ok (basis, column, false) := by
      unfold guardInsertAction
      rw [if_pos (by omega : p.val < 112), if_pos (hzeros p.val (le_refl _) hplt)]
    have hnext : (Usize.wrapping_add p 1#usize).val = p.val + 1 := by
      rw [I2.wrap_add_small platform p 1#usize (by change p.val + 1 < 65536; omega)]; rfl
    simp only [guardInsertModel, hpn, and_self, ite_true, hact, bind_ok]
    dsimp! only
    have hrec := ih f' (Usize.wrapping_add p 1#usize) (by omega) (by omega)
      (fun k h1 h2 => hzeros k (by omega) h2) (by omega)
    rw [hrec]
    congr 1
    omega

theorem guard_insert_at_slot_nonzero (platform : I1.PlatformWord64)
    (n localIndex : Usize) (hn : n.val ≤ 112) (hloc : localIndex.val < n.val)
    (basis : prover.GuardBasis) (column : GuardColumn)
    (ccol : ∀ k, k < 112 → CanonM31 column[k]!)
    (hzeros : ∀ k, k < localIndex.val → column[k]! = aspis_core.field.M31.ZERO)
    (hunused : basis.used[localIndex.val]! = false)
    (hnz : column[localIndex.val]! ≠ aspis_core.field.M31.ZERO) :
    ∃ norm, prover.guard_insert_column basis column n =
      ok ({ columns := basis.columns.set localIndex norm,
            used := basis.used.set localIndex true,
            rank := Usize.wrapping_add basis.rank 1#usize }, norm) ∧
      (∀ k, k < 112 → CanonM31 norm[k]! ∧
        absM31 norm[k]! =
          if localIndex.val ≤ k ∧ k < n.val then
            (absM31 column[localIndex.val]!)⁻¹ * absM31 column[k]!
          else absM31 column[k]!) := by
  have hskip := guard_insert_skip_zeros platform n hn basis column n.val 0#usize localIndex
    (by omega) (by change 0 ≤ localIndex.val; omega) (by change n.val ≤ 0 + n.val; omega)
    (fun k _ hk => hzeros k hk)
  obtain ⟨inv, hinv, cinv, einv⟩ := guard_pivot_inverse_nonzero column localIndex (by omega)
    (ccol localIndex.val (by omega)) hnz
  obtain ⟨norm, hnorm, post⟩ := guard_normalize_column_field platform column inv localIndex n hn ccol cinv
  refine ⟨norm, ?_, ?_⟩
  · rw [guard_insert_column_spec, hskip]
    have hrem : n.val - (localIndex.val - (0#usize).val) = (n.val - localIndex.val - 1) + 1 := by
      change n.val - (localIndex.val - 0) = _; omega
    rw [hrem]
    have hlt : localIndex < n := hloc
    have hact : guardInsertAction n basis column localIndex =
        ok ({ columns := basis.columns.set localIndex norm,
              used := basis.used.set localIndex true,
              rank := Usize.wrapping_add basis.rank 1#usize }, norm, true) := by
      unfold guardInsertAction
      rw [if_pos (by omega : localIndex.val < 112), if_neg hnz,
        if_neg (by rw [hunused]; exact Bool.false_ne_true), hinv, bind_ok, hnorm, bind_ok]
    simp only [guardInsertModel, hlt, and_self, ite_true, hact, bind_ok]
    dsimp! only
    cases hrem2 : n.val - localIndex.val - 1 <;> simp only [guardInsertModel, Bool.true_eq_false, and_false, ite_false]
  · intro k hk
    obtain ⟨ck, ek⟩ := post k hk
    refine ⟨ck, ?_⟩
    rw [ek, einv]
    split
    · rw [mul_comm]
    · rfl

theorem guard_insert_tail_total (platform : I1.PlatformWord64)
    (n : Usize) (hn : n.val ≤ 112) (basis : prover.GuardBasis) (column : GuardColumn)
    (ccol : ∀ k, k < 112 → CanonM31 column[k]!)
    (fuel : Nat) (p : Usize) (hfuel : n.val ≤ p.val + fuel)
    (hunused : ∀ k, p.val ≤ k → k < n.val → basis.used[k]! = false) :
    ∃ out, guardInsertModel n fuel basis column p false = ok out := by
  induction fuel generalizing p with
  | zero =>
    have hge : ¬ p < n := by change ¬ p.val < n.val; omega
    exact ⟨(basis, column), by simp only [guardInsertModel, hge, false_and, ite_false]⟩
  | succ fuel ih =>
    by_cases hlt : p < n
    · have hplt : p.val < n.val := hlt
      by_cases hz : column[p.val]! = aspis_core.field.M31.ZERO
      · have hact : guardInsertAction n basis column p = ok (basis, column, false) := by
          unfold guardInsertAction
          rw [if_pos (by omega : p.val < 112), if_pos hz]
        have hnext : (Usize.wrapping_add p 1#usize).val = p.val + 1 := by
          rw [I2.wrap_add_small platform p 1#usize (by change p.val + 1 < 65536; omega)]; rfl
        obtain ⟨out, ho⟩ := ih (Usize.wrapping_add p 1#usize) (by omega)
          (fun k h1 h2 => hunused k (by omega) h2)
        refine ⟨out, ?_⟩
        simp only [guardInsertModel, hlt, and_self, ite_true, hact, bind_ok]
        dsimp! only
        exact ho
      · obtain ⟨inv, hinv, cinv, _⟩ := guard_pivot_inverse_nonzero column p (by omega)
          (ccol p.val (by omega)) hz
        obtain ⟨norm, hnorm, _⟩ := guard_normalize_column_field platform column inv p n hn ccol cinv
        let basis1 : prover.GuardBasis :=
          { columns := basis.columns.set p norm,
            used := basis.used.set p true,
            rank := Usize.wrapping_add basis.rank 1#usize }
        have hact : guardInsertAction n basis column p = ok (basis1, norm, true) := by
          unfold guardInsertAction
          rw [if_pos (by omega : p.val < 112), if_neg hz,
            if_neg (by rw [hunused p.val (le_refl _) hplt]; exact Bool.false_ne_true),
            hinv, bind_ok, hnorm, bind_ok]
        refine ⟨(basis1, norm), ?_⟩
        simp only [guardInsertModel, hlt, and_self, ite_true, hact, bind_ok]
        dsimp! only
        cases fuel <;> simp only [guardInsertModel, Bool.true_eq_false, and_false, ite_false]
    · exact ⟨(basis, column), by simp only [guardInsertModel, hlt, false_and, ite_false]⟩

theorem guard_insert_at_slot_zero (platform : I1.PlatformWord64)
    (n localIndex : Usize) (hn : n.val ≤ 112) (hloc : localIndex.val < n.val)
    (basis : prover.GuardBasis) (column : GuardColumn)
    (ccol : ∀ k, k < 112 → CanonM31 column[k]!)
    (hzeros : ∀ k, k < localIndex.val → column[k]! = aspis_core.field.M31.ZERO)
    (hunused : ∀ k, localIndex.val ≤ k → k < n.val → basis.used[k]! = false) :
    ∃ out, prover.guard_insert_column basis column n = ok out := by
  have hskip := guard_insert_skip_zeros platform n hn basis column n.val 0#usize localIndex
    (by omega) (by change 0 ≤ localIndex.val; omega) (by change n.val ≤ 0 + n.val; omega)
    (fun k _ hk => hzeros k hk)
  rw [guard_insert_column_spec, hskip]
  exact guard_insert_tail_total platform n hn basis column ccol
    (n.val - (localIndex.val - (0#usize).val)) localIndex
    (by change n.val ≤ localIndex.val + (n.val - (localIndex.val - 0)); omega)
    hunused

#print axioms coverage_reduce_field
#print axioms guard_insert_at_slot_nonzero
#print axioms guard_insert_at_slot_zero
end PTOP.R2L.C
end
