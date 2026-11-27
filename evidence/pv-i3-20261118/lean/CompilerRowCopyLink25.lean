import CompilerRowCopyTerminal25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- The compiler's trace variant and the terminal's compiled variant name the same case. -/
def VariantEq25 (tv : PoolV1PairTraceVariantV1) (cv : CopyVariant) : Prop :=
  (tv = .PrivateTransfer ∧ cv = aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer) ∨
  (tv = .Withdrawal ∧ cv = aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal)

/-- The terminal's `link_weight` of a constant matching a registry link equals the compiler's `copy_weight`. -/
theorem weight_corr25 (e : CopyLink) (l : PoolV1PairCopyLinkV1) (append : U64)
    (tv : PoolV1PairTraceVariantV1) (cv : CopyVariant)
    (hw : WeightCode25 l.weight = (e.weight_kind.val,e.weight_level.val)) (hvar : VariantEq25 tv cv) :
    aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight e append cv = copy_weight l.weight append tv := by
  cases hl : l.weight with
  | One =>
    rw [hl] at hw
    simp only [WeightCode25,Prod.mk.injEq] at hw
    have hk : e.weight_kind = 0#u8 := UScalar.eq_of_val_eq (by rw [← hw.1]; rfl)
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
    rw [hk]
    simp [copy_weight]
    try rfl
  | PrivateTransferOnly =>
    rw [hl] at hw
    simp only [WeightCode25,Prod.mk.injEq] at hw
    have hk : e.weight_kind = 1#u8 := UScalar.eq_of_val_eq (by rw [← hw.1]; rfl)
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
    rw [hk]
    rcases hvar with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> subst h1 <;> subst h2 <;>
      simp [copy_weight,PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
        PoolV1PairTraceVariantV1.read_discriminant,
        aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
        aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.read_discriminant,
        lift,bind_ok,core.convert.num.FromU32Bool.from] <;> try rfl
  | WithdrawalOnly =>
    rw [hl] at hw
    simp only [WeightCode25,Prod.mk.injEq] at hw
    have hk : e.weight_kind = 2#u8 := UScalar.eq_of_val_eq (by rw [← hw.1]; rfl)
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
    rw [hk]
    rcases hvar with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> subst h1 <;> subst h2 <;>
      simp [copy_weight,PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
        PoolV1PairTraceVariantV1.read_discriminant,
        aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
        aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.read_discriminant,
        lift,bind_ok,core.convert.num.FromU32Bool.from] <;> try rfl
  | AppendCurrentLeft level =>
    rw [hl] at hw
    simp only [WeightCode25,Prod.mk.injEq] at hw
    have hk : e.weight_kind = 3#u8 := UScalar.eq_of_val_eq (by rw [← hw.1]; rfl)
    have hv : e.weight_level = level := UScalar.eq_of_val_eq hw.2.symm
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
    rw [hk,hv]
    simp [copy_weight]
    try rfl
  | AppendCurrentRight level =>
    rw [hl] at hw
    simp only [WeightCode25,Prod.mk.injEq] at hw
    have hk : e.weight_kind = 4#u8 := UScalar.eq_of_val_eq (by rw [← hw.1]; rfl)
    have hv : e.weight_level = level := UScalar.eq_of_val_eq hw.2.symm
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
    rw [hk,hv]
    simp [copy_weight]
    try rfl

/-- Pattern value of a `COPY_PATTERNS` entry at a Boolean row (model): the sum over used lanes of
`lambda^(k+1) * (opening(start+k) + offset_k)`. -/
theorem pattern_eval25 (lambda : aspis_core.field.QM31) (z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (p : Nat) (hp : p < 14) (s c : Nat) (t : Bool) (hpar : patParams25 p = (s,c,t))
    (hpat : PatternIs25 copyPatterns[p]! s c t = true) :
    (compressedPatternPolynomial lambda z p).eval x = ∑ k ∈ Finset.range 16, if k < c then
      (absQM31 lambda)^(k+1) * ((z (s+k)).eval x + baseToQ (absM31 (tupleOffset9 t k))) else 0 := by
  unfold compressedPatternPolynomial
  rw [if_pos hp]
  unfold patternPrefixPolynomial
  have hsum : ∀ (n : Nat) (f : Nat → Polynomial QM31Exact),
      (∑ i ∈ Finset.range n, f i).eval x = ∑ i ∈ Finset.range n, (f i).eval x := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,Polynomial.eval_add,ih]
  rw [hsum]
  simp only [PatternIs25,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hpat
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  obtain ⟨⟨h1,h2⟩,h3⟩ := hpat k hk'
  unfold patternCellPolynomial
  by_cases hkc : k < c
  · simp only [hkc,↓reduceIte] at h1 h2 h3 ⊢
    have hkind : copyPatterns[p]!.kinds[k]! = 1#u8 := (u8_1_25 _).mpr h1
    rw [if_pos hkind,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_C,
      core.convert.num.FromUsizeU8.from_val_eq,hpow k hk',h2]
    congr 3
    have : absM31 copyPatterns[p]!.offsets[k]! = absM31 (tupleOffset9 t k) := by
      unfold absM31
      congr 1
      rw [h3]
      unfold tupleOffset9
      split_ifs <;> simp [aspis_core.field.M31.ZERO]
    rw [this]
  · simp only [hkc,↓reduceIte] at h1 h2 h3 ⊢
    have hkind : ¬ (copyPatterns[p]!.kinds[k]! = 1#u8) := fun h => by
      have := (u8_1_25 _).mp h
      omega
    rw [if_neg hkind,Polynomial.eval_zero]

#print axioms weight_corr25
#print axioms pattern_eval25
end I3
