import ComposeInstance43P
/- Pass 36 pivot port of lean/ComposeStop45.lean (sha256 1cd207a9b636b3f9): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! StopBound43, job stop1 (suffix 45).  NEW file; imports ComposeInstance43P only; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStop45P
variable (pivot : Fin 10 → Bool)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

/-! ### the sampler: little-endian rank of the 32 state bytes and its four base-P digits -/
section Sampler

/-- little-endian base-256 fold of the byte function `b` over positions start, ..., start+m-1 -/
def fold45 (b : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => b start + 256 * fold45 b (start+1) m

theorem fold45_lt (b : ℕ → ℕ) (hb : ∀ i, b i < 256) (m start : ℕ) : fold45 b start m < 256^m := by
  induction m generalizing start with
  | zero => simp [fold45]
  | succ m ih =>
    have := ih (start+1)
    have h0 := hb start
    simp only [fold45, pow_succ]
    nlinarith

theorem fold45_inj (b b' : ℕ → ℕ) (hb : ∀ i, b i < 256) (hb' : ∀ i, b' i < 256) (m start : ℕ)
    (h : fold45 b start m = fold45 b' start m) : ∀ i, start ≤ i → i < start + m → b i = b' i := by
  induction m generalizing start with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    simp only [fold45] at h
    have e1 : b start = b' start := by
      have := hb start; have := hb' start; omega
    have e2 : fold45 b (start+1) m = fold45 b' (start+1) m := by
      rw [e1] at h; omega
    intro i h1 h2
    by_cases hi : i = start
    · subst hi; exact e1
    · exact ih (start+1) e2 i (by omega) (by omega)

theorem foldr_fold45 (f : ℕ → ℕ) (m start : ℕ) :
    (List.range' start m).foldr (fun i n => f i + 256 * n) 0 = fold45 f start m := by
  induction m generalizing start with
  | zero => simp [fold45]
  | succ m ih => simp only [List.range'_succ, List.foldr_cons, fold45, ih]

abbrev State45 := AspisV8R19.SourceDuplexStep.State

def byte45 (s : State45) (i : ℕ) : ℕ := (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩ : Fin 256).val

theorem rank_fold45 (s : State45) : PVSim.Semantic.rank s = fold45 (byte45 s) 0 32 := by
  unfold PVSim.Semantic.rank
  rw [List.range_eq_range']
  exact foldr_fold45 (byte45 s) 32 0

theorem byte45_lt (s : State45) (i : ℕ) : byte45 s i < 256 := by
  unfold byte45; exact Fin.isLt _

theorem rank_lt45 (s : State45) : PVSim.Semantic.rank s < 256^32 := by
  rw [rank_fold45]; exact fold45_lt _ (byte45_lt s) 32 0

theorem rank_inj45 : Function.Injective PVSim.Semantic.rank := by
  intro s s' h
  rw [rank_fold45, rank_fold45] at h
  have := fold45_inj _ _ (byte45_lt s) (byte45_lt s') 32 0 h
  funext ⟨i, hi⟩
  have hh := this i (by omega) (by omega)
  unfold byte45 at hh
  simp only [Nat.mod_eq_of_lt hi] at hh
  exact Fin.ext hh

end Sampler

section Fibre

/-- the sampler base P = 2^31 - 1 -/
def p45 : ℕ := 2147483647

theorem p45_pos : 0 < p45 := by unfold p45; norm_num

/-- the four base-p digits of n determine n mod p^4 -/
theorem mod_pow4_45 (p n : ℕ) :
    n % p^4 = n % p + p * ((n / p) % p + p * ((n / p^2) % p + p * ((n / p^3) % p))) := by
  have e4 : p^4 = p * (p * (p * p)) := by ring
  have e1 : n % (p * (p * (p * p))) = n % p + p * ((n / p) % (p * (p * p))) := Nat.mod_mul
  have e2 : (n / p) % (p * (p * p)) = (n / p) % p + p * ((n / p / p) % (p * p)) := Nat.mod_mul
  have e3 : (n / p / p) % (p * p) = (n / p / p) % p + p * ((n / p / p / p) % p) := Nat.mod_mul
  have d2 : n / p / p = n / p^2 := by rw [Nat.div_div_eq_div_mul, sq]
  have d3 : n / p / p / p = n / p^3 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
  rw [e4, e1, e2, e3, d3, d2]

theorem digit45 (s : State45) (i : Fin 4) :
    (PVSim.Semantic.sample s i).val = (PVSim.Semantic.rank s / 2147483647 ^ i.val) % 2147483647 := rfl

theorem digits45 (s : State45) :
    PVSim.Semantic.rank s % 2147483647^4 =
      (PVSim.Semantic.sample s 0).val + 2147483647 * ((PVSim.Semantic.sample s 1).val + 2147483647 *
        ((PVSim.Semantic.sample s 2).val + 2147483647 * (PVSim.Semantic.sample s 3).val)) := by
  rw [mod_pow4_45 2147483647]
  have d0 : (PVSim.Semantic.sample s 0).val = PVSim.Semantic.rank s % 2147483647 := by simp [digit45]
  have d1 : (PVSim.Semantic.sample s 1).val = PVSim.Semantic.rank s / 2147483647 % 2147483647 := by simp [digit45]
  have d2 : (PVSim.Semantic.sample s 2).val = PVSim.Semantic.rank s / 2147483647^2 % 2147483647 := by
    rw [digit45]; rfl
  have d3 : (PVSim.Semantic.sample s 3).val = PVSim.Semantic.rank s / 2147483647^3 % 2147483647 := by
    rw [digit45]; rfl
  rw [d0, d1, d2, d3]

/-- the largest number of states with one given sample value -/
def fibre45 : ℕ := (256^32 - 1) / 2147483647^4 + 1

theorem sample_fibre45 (v : PVSim.Semantic.Q) :
    (Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s = v)).card ≤ fibre45 := by
  have key : Set.InjOn (fun s : State45 => PVSim.Semantic.rank s / 2147483647^4)
      ((Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s = v) : Finset State45) : Set State45) := by
    intro s hs s' hs' h
    have hs : PVSim.Semantic.sample s = v := by simpa using hs
    have hs' : PVSim.Semantic.sample s' = v := by simpa using hs'
    have hd : PVSim.Semantic.rank s % 2147483647^4 = PVSim.Semantic.rank s' % 2147483647^4 := by
      rw [digits45, digits45, hs, hs']
    apply rank_inj45
    have := Nat.mod_add_div (PVSim.Semantic.rank s) (2147483647^4)
    have := Nat.mod_add_div (PVSim.Semantic.rank s') (2147483647^4)
    simp only at h
    rw [← Nat.mod_add_div (PVSim.Semantic.rank s) (2147483647^4), ← Nat.mod_add_div (PVSim.Semantic.rank s') (2147483647^4), hd, h]
  have hmap : ∀ s ∈ (Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s = v)),
      (fun s : State45 => PVSim.Semantic.rank s / 2147483647^4) s ∈ Finset.range fibre45 := by
    intro s _
    simp only [Finset.mem_range, fibre45]
    have := rank_lt45 s
    have : PVSim.Semantic.rank s / 2147483647^4 ≤ (256^32 - 1) / 2147483647^4 :=
      Nat.div_le_div_right (by omega)
    omega
  have := Finset.card_le_card_of_injOn _ hmap key
  simpa using this

theorem sample_mem_fibre45 (B : Finset PVSim.Semantic.Q) :
    (Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s ∈ B)).card ≤ B.card * fibre45 := by
  have : (Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s ∈ B)) =
      B.biUnion (fun v => Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s = v)) := by
    ext s; simp
  rw [this]
  calc _ ≤ ∑ v ∈ B, (Finset.univ.filter (fun s : State45 => PVSim.Semantic.sample s = v)).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ B, fibre45 := Finset.sum_le_sum (fun v _ => sample_fibre45 v)
    _ = B.card * fibre45 := by simp

theorem card_state45 : Fintype.card State45 = 256^32 := by
  simp [State45, AspisV8R19.SourceDuplexStep.State]

end Fibre

section Mass
open PTOP.PrivacyGame

theorem mass_card45 {X : Type} [Fintype X] [Nonempty X] (E : X → Prop) :
    mass (uniform : X → ℚ) E = ((Finset.univ.filter E).card : ℚ) / Fintype.card X := by
  unfold mass uniform
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

theorem mass_fst45 {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (P : A → Prop) :
    mass (uniform : A × B → ℚ) (fun t => P t.1) = mass (uniform : A → ℚ) P := by
  rw [mass_card45, mass_card45]
  have h : (Finset.univ.filter (fun t : A × B => P t.1)) = (Finset.univ.filter P) ×ˢ (Finset.univ : Finset B) := by
    ext t; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  have hA : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  simp only [Finset.card_univ]
  field_simp

theorem card_pair45 {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] (a b : ι) (hab : a ≠ b)
    (R : S → S → Prop) (M : ℕ) (hM : ∀ x, (Finset.univ.filter (fun y => R x y)).card ≤ M) :
    (Finset.univ.filter (fun f : ι → S => R (f a) (f b))).card ≤ M * Fintype.card ({j // j ≠ b} → S) := by
  let e := Equiv.piSplitAt b (fun _ : ι => S)
  have ka : ∀ (y : S) (g : {j // j ≠ b} → S), e.symm (y, g) a = g ⟨a, hab⟩ := by
    intro y g; simp [e, Equiv.piSplitAt_symm_apply, hab]
  have kb : ∀ (y : S) (g : {j // j ≠ b} → S), e.symm (y, g) b = y := by
    intro y g; simp [e, Equiv.piSplitAt_symm_apply]
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type_right]
  calc _ ≤ ∑ g : ({j // j ≠ b} → S), M := by
        apply Finset.sum_le_sum
        intro g _
        simp only [ka, kb]
        rw [← Finset.card_filter]
        exact hM _
    _ = M * Fintype.card ({j // j ≠ b} → S) := by simp [mul_comm]

theorem mass_pair45 {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (R : State45 → State45 → Prop) (M : ℕ)
    (hM : ∀ x, (Finset.univ.filter (fun y => R x y)).card ≤ M) :
    mass (uniform : (ι → State45) → ℚ) (fun f => R (f a) (f b)) ≤ (M : ℚ) / (Fintype.card State45 : ℕ) := by
  haveI : Nonempty State45 := ⟨fun _ => 0⟩
  rw [mass_card45]
  have h1 := card_pair45 a b hab R M hM
  have h2 : Fintype.card (ι → State45) = Fintype.card State45 * Fintype.card ({j // j ≠ b} → State45) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.piSplitAt b (fun _ : ι => State45))
  have hG : (0 : ℚ) < Fintype.card ({j // j ≠ b} → State45) := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℚ) < (Fintype.card State45 : ℕ) := by exact_mod_cast Fintype.card_pos
  have h1' : ((Finset.univ.filter (fun f : ι → State45 => R (f a) (f b))).card : ℚ) ≤ M * Fintype.card ({j // j ≠ b} → State45) := by
    exact_mod_cast h1
  rw [h2, Nat.cast_mul]
  generalize ((Fintype.card State45 : ℕ) : ℚ) = S at hS ⊢
  generalize (Fintype.card ({j // j ≠ b} → State45) : ℚ) = G at hG h1' ⊢
  generalize ((Finset.univ.filter (fun f : ι → State45 => R (f a) (f b))).card : ℚ) = c at h1' ⊢
  rw [div_le_div_iff₀ (by positivity) hS]
  calc c * S ≤ (M * G) * S := mul_le_mul_of_nonneg_right h1' hS.le
    _ = M * (S * G) := by ring

theorem mass_pole45 {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (Bad : PVSim.Semantic.Q → PVSim.Semantic.Q → Prop) (N : ℕ)
    (hN : ∀ lam, (Finset.univ.filter (fun chi => Bad lam chi)).card ≤ N) :
    mass (uniform : (ι → State45) → ℚ)
      (fun f => Bad (PVSim.Semantic.sample (f a)) (PVSim.Semantic.sample (f b))) ≤
      ((N * fibre45 : ℕ) : ℚ) / (Fintype.card State45 : ℕ) := by
  apply mass_pair45 a b hab (fun x y => Bad (PVSim.Semantic.sample x) (PVSim.Semantic.sample y)) (N * fibre45)
  intro x
  have := sample_mem_fibre45 (Finset.univ.filter (fun chi => Bad (PVSim.Semantic.sample x) chi))
  have h3 : (Finset.univ.filter (fun y : State45 => Bad (PVSim.Semantic.sample x) (PVSim.Semantic.sample y))) =
      Finset.univ.filter (fun y : State45 => PVSim.Semantic.sample y ∈ Finset.univ.filter (fun chi => Bad (PVSim.Semantic.sample x) chi)) := by
    ext y; simp
  rw [h3]
  exact this.trans (Nat.mul_le_mul_right _ (hN _))

end Mass

section Pole
open PTOP.PrivacyGame
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot LinkModel LinkModelPivot
open ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot

variable {F : Type} [Field F] [Fintype F]

/-- the accumulated copy row of physical row r at the early challenge lambda (same expression as helperClear23) -/
def row45 (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lam : F) (r : TraceRows) :
    R0P.CopyRowExtension F :=
  TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
    (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lam index variant

/-- at most four pole values per physical row: the four accumulated endpoint values -/
def poleValue45 (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lam : F)
    (z : TraceRows × Fin 2 × Bool) : F :=
  if z.2.2 then (row45 pre index variant lam z.1).producerValues z.2.1
  else (row45 pre index variant lam z.1).consumerValues z.2.1

theorem clear_bad_card45 (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lam : F) :
    (Finset.univ.filter (fun chi : F => ¬ helperClear23 pre index variant lam chi)).card ≤ 4096 := by
  have hsub : (Finset.univ.filter (fun chi : F => ¬ helperClear23 pre index variant lam chi)) ⊆
      Finset.univ.image (poleValue45 pre index variant lam) := by
    intro chi hchi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hchi
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hno
    apply hchi
    intro r _
    refine ⟨?_, ?_⟩
    · intro k hk heq
      exact hno ⟨(r, k, true), by simp [poleValue45, row45, heq]⟩
    · intro k hk heq
      exact hno ⟨(r, k, false), by simp [poleValue45, row45, heq]⟩
  calc _ ≤ (Finset.univ.image (poleValue45 pre index variant lam)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (TraceRows × Fin 2 × Bool)).card := Finset.card_image_le
    _ = 4096 := by simp [TraceRows]

theorem bad_Q_card45 (rep : _root_.Equiv PVSim.Causal.Q4 F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (lam : PVSim.Semantic.Q) :
    (Finset.univ.filter (fun chi : PVSim.Semantic.Q => ¬ helperClear23 pre index variant (rep lam) (rep chi))).card ≤ 4096 := by
  refine le_trans (Finset.card_le_card_of_injOn rep ?_ (fun a _ b _ h => rep.injective h))
    (clear_bad_card45 pre index variant (rep lam))
  intro chi hchi
  rw [Finset.mem_coe, Finset.mem_filter] at hchi ⊢
  exact ⟨Finset.mem_univ _, hchi.2⟩

end Pole

section Numeric

/-- numeric content of the pole constant: 2^-112 <= 4096 * fibre45 / 2^256 <= 2^-112 + 2^-140 (about 1.926e-34;
log2 = -112 + 2.7e-9). -/
theorem fibre45_bounds : 2^132 ≤ fibre45 ∧ fibre45 ≤ 2^132 + 2^104 := by
  unfold fibre45
  constructor <;> norm_num

theorem pole_const_numeric45 :
    (1 : ℚ) / 2^112 ≤ ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) ∧
    ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) ≤ 1 / 2^112 + 1 / 2^140 := by
  obtain ⟨h1, h2⟩ := fibre45_bounds
  have e : (256^32 : ℕ) = 2^256 := by norm_num
  rw [e]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2^132 : ℚ) ≤ fibre45 := by exact_mod_cast h1
    push_cast
    nlinarith
  · have : (fibre45 : ℚ) ≤ 2^132 + 2^104 := by exact_mod_cast h2
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end Numeric

/-! ### the helper-pole event on the TC slice and the assembly -/
section Assembly
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
local infix:25 " ≃ₑ " => _root_.Equiv
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

variable {F : Type} [Field F] [Fintype F]
  {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)

/-- the pole event of the native helper, read at the decoded early challenges (lambda, chi) of the TC slice -/
def poleTC45 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) : Prop :=
  ¬ helperClear23 pre index variant (rep (lambda40 (tcReader40 (guarded33 s store) x)))
    (rep (chi40 (tcReader40 (guarded33 s store) x)))

theorem sqPrefix_ne45 : sqPrefix40 0 ≠ sqPrefix40 1 := by
  have := A40_eq
  unfold sqPrefix40
  rw [if_pos (by omega : (0:ℕ) < 2), if_pos (by omega : (1:ℕ) < 2)]
  omega

/-- (helper pole) the mass, over the TC slice, of the pole event is at most 4096 * fibre45 / 2^256, whatever the
witness `pre`: at most 4 * 1024 values of chi are poles for any lambda, and a sampled chi lands on a given value
with probability at most fibre45 / 2^256. -/
theorem pole_mass45 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)) :
    mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ)
      (fun t => poleTC45 s store rep pre index variant t.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by
  rw [mass_fst45 (A := TCs42 s store) (B := (JIndex33 (guarded33 s store) → State) × (TRIndex33 (guarded33 s store) → State))
    (fun x => poleTC45 s store rep pre index variant x)]
  let a : TCIndex33 (guarded33 s store) := ⟨⟨(Block33.prefixTranscript, sqPrefix40 0), h0⟩, tc_prefix_pos40 0 (by omega)⟩
  let b : TCIndex33 (guarded33 s store) := ⟨⟨(Block33.prefixTranscript, sqPrefix40 1), h1⟩, tc_prefix_pos40 1 (by omega)⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun z : TCIndex33 (guarded33 s store) => z.val.val.2) h
    exact sqPrefix_ne45 this
  have hev : ∀ x : TCs42 s store, poleTC45 s store rep pre index variant x ↔
      (¬ helperClear23 pre index variant (rep (PVSim.Semantic.sample (x a))) (rep (PVSim.Semantic.sample (x b)))) := by
    intro x
    unfold poleTC45 lambda40 chi40
    rw [tcReader40_eq _ _ _ _ h0 (tc_prefix_pos40 0 (by omega)), tcReader40_eq _ _ _ _ h1 (tc_prefix_pos40 1 (by omega))]
  have := mass_pole45 (ι := TCIndex33 (guarded33 s store)) a b hab
    (fun lam chi => ¬ helperClear23 pre index variant (rep lam) (rep chi)) 4096
    (fun lam => by convert bad_Q_card45 rep pre index variant lam)
  have hc : (Fintype.card State45 : ℕ) = 256^32 := card_state45
  rw [hc] at this
  have e : (fun x : TCs42 s store => poleTC45 s store rep pre index variant x) =
      (fun x : TCIndex33 (guarded33 s store) → State45 => ¬ helperClear23 pre index variant (rep (PVSim.Semantic.sample (x a))) (rep (PVSim.Semantic.sample (x b)))) := by
    funext x; exact propext (hev x)
  rw [e]; exact this


abbrev JT45 : Type := JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
  (TRIndex33 (guarded33 s store) → State)

/-- attempt j ends at the helper pole (native outcome `refused helperPole`) -/
def PoleCut45 (j : ℕ) (x : Slice38 s store) : Prop :=
  (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) j (stAt38 s store (dig38 s store sigma) j)).outcome =
    .refused .helperPole

/-- attempt j ends at one of the checked arithmetic terminals (helperPublic, padding, helperLength, helperSum,
boundary 0..9, terminal, weightsAllocation, evaluationAllocation) -/
def CheckedCut45 (j : ℕ) (x : Slice38 s store) : Prop :=
  ∃ tag, arithmeticClass31 tag ∧
    (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) j (stAt38 s store (dig38 s store sigma) j)).outcome =
      .terminal tag

theorem cut_split45 (r : AttemptResult21) (h : ∃ site, cutOf42 r site ≠ none) :
    r.outcome = .refused .helperPole ∨ ∃ tag, arithmeticClass31 tag ∧ r.outcome = .terminal tag := by
  obtain ⟨site, h⟩ := h
  rcases hr : r.outcome with w | w | pub
  · cases w <;> cases site <;> simp [cutOf42, hr] at h ⊢
  · cases w <;> cases site <;> simp [cutOf42, hr, arithmeticClass31] at h ⊢
  · cases site <;> simp [cutOf42, hr] at h

theorem stop_split45 (j : ℕ) (x : Slice38 s store) (h : StopCut43 s store sigma j x) :
    PoleCut45 s store sigma j x ∨ CheckedCut45 s store sigma j x := by
  obtain ⟨site, hs⟩ := h
  exact cut_split45 _ ⟨site, hs⟩

/-- StopBound43 with explicit constants.  ADDED premises, named (none of them is discharged in this file):
  `link`   (L1) every helper-pole attempt is, off the exception set `Coll`, an attempt whose decoded early
           challenges (lambda, chi) are a pole of the instance helper (poleTC45);
  `hColl`  (L2) the mass of the exception set `Coll j` is at most epsColl;
  `hChk`   (L3) the mass of the checked terminals is at most epsChk;
  `h0 h1`  (L4) the two TC coordinates read by lambda / chi are indices of the call.
Conclusion: StopBound43 with eps = 4096 * fibre45 / 2^256 + epsColl + epsChk; the first term is
within [2^-112, 2^-112 + 2^-140] (pole_const_numeric45). -/
theorem stop_bound45 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store))
    (k fuel : ℕ) (Coll : ℕ → Slice38 s store → Prop) (epsColl epsChk : ℚ)
    (link : ∀ j, k ≤ j → j < k + fuel → ∀ x : Slice38 s store, PoleCut45 s store sigma j x →
      poleTC45 s store rep pre index variant x.1 ∨ Coll j x)
    (hColl : ∀ j, k ≤ j → j < k + fuel →
      mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => Coll j x) ≤ epsColl)
    (hChk : ∀ j, k ≤ j → j < k + fuel →
      mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j x) ≤ epsChk) :
    StopBound43 s store sigma (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsColl + epsChk) k fuel := by
  intro j hj1 hj2
  let W : JT45 s store → ℚ := uniform
  have wnn : ∀ x, 0 ≤ W x := fun x => uniform_nonneg x
  have hp := pole_mass45 s store rep pre index variant h0 h1
  have s1 : mass W (fun x : JT45 s store => StopCut43 s store sigma j x) ≤
      mass W (fun x : JT45 s store => (poleTC45 s store rep pre index variant x.1 ∨ Coll j x) ∨ CheckedCut45 s store sigma j x) := by
    apply mass_mono W wnn
    intro x hx
    rcases stop_split45 s store sigma j x hx with hp | hc
    · exact Or.inl (link j hj1 hj2 x hp)
    · exact Or.inr hc
  have s2 := mass_union W wnn (fun x : JT45 s store => poleTC45 s store rep pre index variant x.1 ∨ Coll j x)
    (fun x : JT45 s store => CheckedCut45 s store sigma j x)
  have s3 := mass_union W wnn (fun x : JT45 s store => poleTC45 s store rep pre index variant x.1)
    (fun x : JT45 s store => Coll j x)
  have h4 := hColl j hj1 hj2
  have h5 := hChk j hj1 hj2
  change mass W (fun x : JT45 s store => StopCut43 s store sigma j x) ≤ _
  linarith

end Assembly

end PTOP.ComposeStop45P

#print axioms PTOP.ComposeStop45P.rank_inj45
#print axioms PTOP.ComposeStop45P.sample_fibre45
#print axioms PTOP.ComposeStop45P.sample_mem_fibre45
#print axioms PTOP.ComposeStop45P.mass_fst45
#print axioms PTOP.ComposeStop45P.card_pair45
#print axioms PTOP.ComposeStop45P.mass_pair45
#print axioms PTOP.ComposeStop45P.mass_pole45
#print axioms PTOP.ComposeStop45P.clear_bad_card45
#print axioms PTOP.ComposeStop45P.bad_Q_card45
#print axioms PTOP.ComposeStop45P.fibre45_bounds
#print axioms PTOP.ComposeStop45P.pole_const_numeric45
#print axioms PTOP.ComposeStop45P.pole_mass45
#print axioms PTOP.ComposeStop45P.cut_split45
#print axioms PTOP.ComposeStop45P.stop_split45
#print axioms PTOP.ComposeStop45P.stop_bound45
