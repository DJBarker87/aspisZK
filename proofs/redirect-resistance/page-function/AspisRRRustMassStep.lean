import AspisBlitzRustBadCircle
import AspisRRRealReuseKS

/-! Step 1 of job rg4: `CircleStepHit` and its lazy-sampling bound
`circleStepHit_lazy ≤ N * (2 * circleCeiling)`.

Handles BOTH squeeze orders (`q_sq25` before `q_sq26`, and `q_sq26` before `q_sq25`,
including arbitrarily many row-26 messages sharing one row-25 state `a25`) with a
potential function `2 * N + pending.length` so there is no `Q^2` blowup and the
coefficient stays `2 * circleCeiling`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustMass

open FS (emptyTable)
open FS2.Duplex (stateOfBytes stateOfBytes_bytes)
open AspisV8R19.DuplexFrames (Bytes squeeze advance)
open AspisV8R19.SourceDuplexStep (State bytes bytes_length)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisV8PairedCommitment (Table put)
open AspisR1
open AspisBlitzRustBad (circleCeiling circleCeiling_nonneg circleCeiling_eq)
open AspisRR.RealKSBridge (LProgram LView)
open AspisRR.RealReuseKS (TblConsistent indicator_le_one lazyMean_le_one)

attribute [local instance] Classical.propDecidable

abbrev CirclePoint := AspisR0.ChordGeometry.Point AspisWideTower.WideExact

/-! ### 1. Atom bounds for `qm31Sample` and `circleSampleParameterWith` -/

private def residueEquiv (B n : Nat) (hn : 0 < n) (r : Fin n) (hr : r.val < B) :
    Fin ((B - 1 - r.val) / n + 1) ≃ {x : Fin B // x.val % n = r.val} where
  toFun k := ⟨⟨r.val + n * k.val, by
    have hk : k.val ≤ (B - 1 - r.val) / n := by omega
    have hb := (Nat.mul_le_mul_left n hk).trans (Nat.mul_div_le (B - 1 - r.val) n)
    omega⟩, by simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]⟩
  invFun x := ⟨(x.val.val - r.val) / n, by
    have hx : x.val.val ≤ B - 1 := by omega
    have hb := Nat.div_le_div_right (c := n) (Nat.sub_le_sub_right hx r.val)
    omega⟩
  left_inv k := by
    apply Fin.ext
    simp only
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left k.val hn
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    have hh := Nat.mod_add_div x.val.val n
    rw [x.property] at hh
    have hs : x.val.val - r.val = n * (x.val.val / n) := by omega
    rw [hs, Nat.mul_div_cancel_left _ hn]
    omega

private theorem encoded_atom_exact {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ E)
    (y : E) (hr : (output.symm y).val < B) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) =
      (((B - 1 - (output.symm y).val) / n + 1 : Nat) : ℚ) / B := by
  rw [R0C.Counting.mean_indicator_card]
  have hcard : Fintype.card A = B := (Fintype.card_congr input).trans (Fintype.card_fin B)
  rw [hcard]
  congr 1
  have he : {a : A // output (R0C.ModuloCounting.reduce hn (input a)) = y} ≃
      {x : Fin B // x.val % n = (output.symm y).val} :=
    input.subtypeEquiv (fun a => by
      rw [← output.eq_symm_apply]
      exact Fin.ext_iff)
  rw [Fintype.card_congr he,
    ← Fintype.card_congr (residueEquiv B n hn (output.symm y) hr), Fintype.card_fin]

private theorem encoded_atom_le {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (hnB : n ≤ B)
    (input : A ≃ Fin B) (output : Fin n ≃ E) (y : E) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) ≤
      (((B - 1) / n + 1 : Nat) : ℚ) / B := by
  rw [encoded_atom_exact hn input output y ((output.symm y).isLt.trans_le hnB)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg B)
  exact_mod_cast Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le (B - 1) (output.symm y).val)) 1

theorem qm31_atom_le (y : AspisV8R15.ExactTowerBase.QM31Exact) :
    mean (fun s : State => indicator (R0P.SemSource.qm31Sample s = y)) ≤ circleCeiling := by
  unfold R0P.SemSource.qm31Sample circleCeiling
  exact encoded_atom_le (by norm_num [AspisV8R15.ExactTowerBase.P])
    (by norm_num [AspisV8R15.ExactTowerBase.P])
    R0C.ModuloField.blockRank R0P.SemSource.qm31Rank y

private theorem indicator_iff {P Q : Prop} (h : P ↔ Q) : indicator P = indicator Q := by
  unfold indicator
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private def circleSampleWithEq (fb z : CirclePoint)
    (t : AspisV8R15.ExactTowerBase.QM31Exact) : Prop :=
  R0P.SemSource.circleSampleParameterWith fb t = z

theorem circleSampleWith_atom_le (fb z : CirclePoint) (hz : z ≠ fb) :
    mean (fun s : State =>
      indicator (R0P.SemSource.circleSampleParameterWith fb (R0P.SemSource.qm31Sample s) = z)) ≤
      circleCeiling := by
  let bad := Finset.univ.filter (circleSampleWithEq fb z)
  have hm := R0C.ModuloCounting.event_mass_le R0P.SemSource.qm31Sample
    circleCeiling qm31_atom_le bad
  have he (s : State) : R0P.SemSource.qm31Sample s ∈ bad ↔
      R0P.SemSource.circleSampleParameterWith fb (R0P.SemSource.qm31Sample s) = z := by
    simp [bad, circleSampleWithEq]
  rw [mean_congr (fun s => indicator_iff (he s))] at hm
  have hcard : bad.card ≤ 1 := by
    refine R0P.SemSource.card_filter_le_one_of_inj (circleSampleWithEq fb z) ?_
    intro t u ht hu
    have hti : t.im ≠ 0 := by
      intro h0
      rw [circleSampleWithEq, R0P.SemSource.circleSampleParameterWith_rejected fb t h0] at ht
      exact hz ht.symm
    have hui : u.im ≠ 0 := by
      intro h0
      rw [circleSampleWithEq, R0P.SemSource.circleSampleParameterWith_rejected fb u h0] at hu
      exact hz hu.symm
    exact R0P.SemSource.circleSampleParameterWith_inj fb t u hti hui (ht.trans hu.symm)
  have hc : (bad.card : ℚ) ≤ 1 := by exact_mod_cast hcard
  have hmul : (bad.card : ℚ) * circleCeiling ≤ 1 * circleCeiling :=
    mul_le_mul_of_nonneg_right hc circleCeiling_nonneg
  rw [one_mul] at hmul
  exact hm.trans hmul

theorem circleSample0_atom_le (z : CirclePoint) (hz : z ≠ R0P.SemSource.circleFallback0) :
    mean (fun s : State => indicator (R0P.SemSource.circleSample0 s = z)) ≤ circleCeiling :=
  circleSampleWith_atom_le R0P.SemSource.circleFallback0 z hz

theorem circleSample1_atom_le (z : CirclePoint) (hz : z ≠ R0P.SemSource.circleFallback1) :
    mean (fun s : State => indicator (R0P.SemSource.circleSample1 s = z)) ≤ circleCeiling :=
  circleSampleWith_atom_le R0P.SemSource.circleFallback1 z hz

/-! ### 2. `mean` helpers -/

private theorem mean_add (f g : State → ℚ) :
    mean (fun s => f s + g s) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_mono {f g : State → ℚ} (h : ∀ s, f s ≤ g s) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (Nat.cast_nonneg _)

private theorem mean_const (c : ℚ) : mean (fun _ : State => c) = c := by
  unfold mean
  simp

private theorem mean_le_indicator_add (P : State → Prop) (c : ℚ) (hc : 0 ≤ c) (g : State → ℚ)
    (hg : ∀ a, g a ≤ if P a then 1 else c) :
    mean g ≤ mean (fun a => indicator (P a)) + c := by
  have h1 : mean g ≤ mean (fun a => indicator (P a) + c) := by
    apply mean_mono
    intro a
    have ha := hg a
    unfold indicator
    split_ifs at ha ⊢ <;> linarith
  rw [mean_add, mean_const] at h1
  exact h1

private theorem indicator_or_le (P Q : Prop) :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  unfold indicator
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem circleSample0_list_le (zs : List CirclePoint)
    (hzs : ∀ z ∈ zs, z ≠ R0P.SemSource.circleFallback0) :
    mean (fun s : State => indicator (∃ z ∈ zs, R0P.SemSource.circleSample0 s = z)) ≤
      (zs.length : ℚ) * circleCeiling := by
  induction zs with
  | nil =>
    have h0 : (fun s : State => indicator (∃ z ∈ ([] : List CirclePoint),
        R0P.SemSource.circleSample0 s = z)) = fun _ => 0 := by
      funext s; unfold indicator; simp
    rw [h0, mean_const]
    simp
  | cons z rest ih =>
    have hstep : ∀ s : State,
        indicator (∃ w ∈ z :: rest, R0P.SemSource.circleSample0 s = w) ≤
          indicator (R0P.SemSource.circleSample0 s = z) +
          indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w) := by
      intro s
      have heq : (∃ w ∈ z :: rest, R0P.SemSource.circleSample0 s = w) ↔
          (R0P.SemSource.circleSample0 s = z ∨ ∃ w ∈ rest, R0P.SemSource.circleSample0 s = w) := by
        simp
      rw [indicator_iff heq]
      exact indicator_or_le _ _
    calc mean (fun s => indicator (∃ w ∈ z :: rest, R0P.SemSource.circleSample0 s = w))
        ≤ mean (fun s => indicator (R0P.SemSource.circleSample0 s = z) +
            indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w)) := mean_mono hstep
      _ = mean (fun s => indicator (R0P.SemSource.circleSample0 s = z)) +
          mean (fun s => indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w)) := mean_add _ _
      _ ≤ circleCeiling + (rest.length : ℚ) * circleCeiling :=
          add_le_add (circleSample0_atom_le z (hzs z (List.mem_cons_self ..)))
            (ih (fun w hw => hzs w (List.mem_cons_of_mem z hw)))
      _ = ((z :: rest).length : ℚ) * circleCeiling := by
          simp [List.length_cons]
          ring

/-! ### 3. Read classification and `CircleStepHit` -/

def isSqueezeQuery (q : Bytes) : Prop :=
  q.length = 33 ∧ q[32]? = some 1

def isAdvanceQuery (q : Bytes) : Prop :=
  q.length = 33 ∧ q[32]? = some 2

def isRowAbsorbQuery (row : Nat) (q : Bytes) : Prop :=
  34 ≤ q.length ∧ q[32]? = some 0 ∧ q[33]? = some (RawTranscriptFrameBytes.label row)

inductive ReadRole
  | role25 (a25 : State)
  | role26 (a25 : State)
  | other

def classify (t : Table Bytes State) (q : Bytes) : ReadRole :=
  if isSqueezeQuery q then
    let st := stateOfBytes q
    if h : ∃! p : Bytes, t p = some st then
      let p := Classical.choose h
      if isRowAbsorbQuery 25 p then
        .role25 st
      else if isRowAbsorbQuery 26 p then
        let s26 := stateOfBytes p
        if ha : ∃! pa : Bytes, t pa = some s26 then
          let pa := Classical.choose ha
          if isAdvanceQuery pa then
            .role26 (stateOfBytes pa)
          else .other
        else .other
      else .other
    else .other
  else .other

def stepHit (t : Table Bytes State) (pending : List (State × CirclePoint))
    (q : Bytes) (a : State) : Prop :=
  match classify t q with
  | .role25 a25 =>
      R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
      ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2
  | .role26 a25 =>
      match t (squeeze (bytes a25)) with
      | some b25 =>
          R0P.SemSource.circleSample0 b25 ≠ R0P.SemSource.circleFallback1 ∧
          R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25
      | none =>
          R0P.SemSource.circleSample1 a = R0P.SemSource.circleFallback0
  | .other => False

def stepNextPending (t : Table Bytes State) (pending : List (State × CirclePoint))
    (q : Bytes) (a : State) : List (State × CirclePoint) :=
  match classify t q with
  | .role25 a25 => pending.filter (fun u => decide (u.1 ≠ a25))
  | .role26 a25 =>
      match t (squeeze (bytes a25)) with
      | some _ => pending
      | none => (a25, R0P.SemSource.circleSample1 a) :: pending
  | .other => pending

def CircleStepHitFrom (t : Table Bytes State) (pending : List (State × CirclePoint)) :
    List (Bytes × State) → Prop
  | [] => False
  | (q, a) :: rest =>
      match t q with
      | some _ => CircleStepHitFrom t pending rest
      | none =>
          stepHit t pending q a ∨
          CircleStepHitFrom (put t q a) (stepNextPending t pending q a) rest

def CircleStepHit (tr : List (Bytes × State)) : Prop :=
  CircleStepHitFrom emptyTable [] tr

/-! ### 4. Lazy-sampling bound `circleStepHit_lazy` -/

private theorem filter_length_eq_ne (l : List (State × CirclePoint)) (x : State) :
    (l.filter (fun u => decide (u.1 ≠ x))).length +
    (l.filter (fun u => decide (u.1 = x))).length = l.length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases h : u.1 = x
    · have h1 : decide (u.1 ≠ x) = false := decide_eq_false (not_not.mpr h)
      have h2 : decide (u.1 = x) = true := decide_eq_true h
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have h1 : decide (u.1 ≠ x) = true := decide_eq_true h
      have h2 : decide (u.1 = x) = false := decide_eq_false h
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem stepHit_role25_mass (pending : List (State × CirclePoint))
    (hpend : ∀ u ∈ pending, u.2 ≠ R0P.SemSource.circleFallback0) (a25 : State) :
    mean (fun a : State => indicator (
      R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
      ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2)) ≤
      (1 + ((pending.filter (fun u => decide (u.1 = a25))).length : ℚ)) * circleCeiling := by
  let matched := (pending.filter (fun u => decide (u.1 = a25))).map Prod.snd
  have hmatch_ne : ∀ z ∈ matched, z ≠ R0P.SemSource.circleFallback0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
    exact hpend u (List.mem_filter.mp hu).1
  have hiff : ∀ a : State,
      (∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2) ↔
      (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z) := by
    intro a
    constructor
    · rintro ⟨u, hu, heq1, heq2⟩
      exact ⟨u.2, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [heq1]⟩, rfl⟩, heq2⟩
    · rintro ⟨z, hz, heq⟩
      rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
      have huf := List.mem_filter.mp hu
      exact ⟨u, huf.1, of_decide_eq_true huf.2, heq⟩
  have h1 : mean (fun a : State => indicator (
      R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
      ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2)) ≤
      mean (fun a : State =>
        indicator (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1) +
        indicator (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z)) := by
    apply mean_mono
    intro a
    have hle := indicator_or_le
      (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1)
      (∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2)
    rw [indicator_iff (hiff a)] at hle
    exact hle
  rw [mean_add] at h1
  have hfb : R0P.SemSource.circleFallback1 ≠ R0P.SemSource.circleFallback0 :=
    Ne.symm R0P.SemSource.circleFallback_ne
  have h2 := circleSample0_atom_le R0P.SemSource.circleFallback1 hfb
  have h3 := circleSample0_list_le matched hmatch_ne
  have hlen : (matched.length : ℚ) = ((pending.filter (fun u => decide (u.1 = a25))).length : ℚ) := by
    simp [matched]
  rw [hlen] at h3
  nlinarith

theorem circleStepHitFrom_lazy {O : Type} (p : LProgram Bytes State O) :
    ∀ (N : Nat) (t : Table Bytes State) (pending : List (State × CirclePoint))
      (f : LView Bytes State O → ℚ),
      (∀ H : Bytes → State, TblConsistent t H → (eval H p).1.length ≤ N) →
      (∀ u ∈ pending, u.2 ≠ R0P.SemSource.circleFallback0) →
      (∀ v, f v ≤ indicator (CircleStepHitFrom t pending v.1)) →
      lazyMean p t f ≤ ((2 * N + pending.length : Nat) : ℚ) * circleCeiling := by
  induction p with
  | done o =>
    intro N t pending f _ _ hf
    have h0 : indicator (CircleStepHitFrom t pending []) = 0 := by
      unfold CircleStepHitFrom indicator; simp
    have h1 : f ([], o) ≤ 0 := h0 ▸ hf ([], o)
    have h2 : (0 : ℚ) ≤ ((2 * N + pending.length : Nat) : ℚ) * circleCeiling :=
      mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
    show f ([], o) ≤ _
    linarith
  | ask q next ih =>
    intro N t pending f hc hpend hf
    have hN : 1 ≤ N := by
      have := hc (fun j => (t j).getD (Classical.arbitrary State))
        (fun j a h => by simp [h])
      simp only [eval, List.length_cons] at this
      omega
    have stepLen : ∀ a (H : Bytes → State), TblConsistent t H → H q = a →
        (eval H (next a)).1.length ≤ N - 1 := by
      intro a H hH hq
      have := hc H hH
      simp only [eval, List.length_cons, hq] at this
      omega
    cases ht : t q with
    | some a =>
      simp only [lazyMean, ht]
      have hih := ih a (N - 1) t pending (fun r => f ((q, a) :: r.1, r.2))
        (fun H hH => stepLen a H hH (hH q a ht)) hpend
        (fun r => by
          have hr := hf ((q, a) :: r.1, r.2)
          simpa only [CircleStepHitFrom, ht] using hr)
      have hmono : ((2 * (N - 1) + pending.length : Nat) : ℚ) ≤
          ((2 * N + pending.length : Nat) : ℚ) := by
        exact_mod_cast (show 2 * (N - 1) + pending.length ≤ 2 * N + pending.length by omega)
      exact hih.trans (mul_le_mul_of_nonneg_right hmono circleCeiling_nonneg)
    | none =>
      simp only [lazyMean, ht]
      have hconsPut : ∀ a (H : Bytes → State),
          TblConsistent (put t q a) H → TblConsistent t H ∧ H q = a := by
        intro a H hH
        refine ⟨fun j b hj => hH j b ?_, hH q a (by simp [put])⟩
        have hjne : j ≠ q := fun h => by subst h; rw [ht] at hj; cases hj
        simp [put, hjne, hj]
      have hnext_pend : ∀ a, ¬ stepHit t pending q a →
          ∀ u ∈ stepNextPending t pending q a, u.2 ≠ R0P.SemSource.circleFallback0 := by
        intro a hnot u hu
        unfold stepNextPending at hu
        unfold stepHit at hnot
        cases hcls : classify t q with
        | role25 a25 =>
          simp only [hcls] at hu
          exact hpend u (List.mem_filter.mp hu).1
        | role26 a25 =>
          simp only [hcls] at hu hnot
          cases hsq : t (squeeze (bytes a25)) with
          | some b25 =>
            simp only [hsq] at hu
            exact hpend u hu
          | none =>
            simp only [hsq] at hu hnot
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hnot
            · exact hpend u hu'
        | other =>
          simp only [hcls] at hu
          exact hpend u hu
      have hih_nohit : ∀ a, ¬ stepHit t pending q a →
          lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤
            ((2 * (N - 1) + (stepNextPending t pending q a).length : Nat) : ℚ) * circleCeiling := by
        intro a hnot
        refine ih a (N - 1) (put t q a) (stepNextPending t pending q a)
          (fun r => f ((q, a) :: r.1, r.2)) ?_ (hnext_pend a hnot) ?_
        · intro H hH
          have ⟨hHt, hHq⟩ := hconsPut a H hH
          exact stepLen a H hHt hHq
        · intro r
          have hr := hf ((q, a) :: r.1, r.2)
          simp only [CircleStepHitFrom, ht, hnot, false_or] at hr
          exact hr
      have hle_one : ∀ a, lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤ 1 := by
        intro a
        exact lazyMean_le_one (next a) _ _ (fun r => (hf _).trans (indicator_le_one _))
      cases hcls : classify t q with
      | role25 a25 =>
        let M := (pending.filter (fun u => decide (u.1 = a25))).length
        let R := (pending.filter (fun u => decide (u.1 ≠ a25))).length
        have hMR : R + M = pending.length := filter_length_eq_ne pending a25
        let c : ℚ := ((2 * (N - 1) + R : Nat) : ℚ) * circleCeiling
        have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
        have hbound : mean (fun a => lazyMean (next a) (put t q a)
            (fun r => f ((q, a) :: r.1, r.2))) ≤
            mean (fun a => indicator (stepHit t pending q a)) + c := by
          apply mean_le_indicator_add (stepHit t pending q) c hc0
          intro a
          split_ifs with hhit
          · exact hle_one a
          · have h1 := hih_nohit a hhit
            simpa only [stepNextPending, hcls, c, R] using h1
        have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤
            (1 + (M : ℚ)) * circleCeiling := by
          have heq : ∀ a : State, indicator (stepHit t pending q a) = indicator (
              R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
              ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2) := by
            intro a; exact indicator_iff (by simp only [stepHit, hcls])
          rw [mean_congr heq]
          exact stepHit_role25_mass pending hpend a25
        have harith : (1 + (M : ℚ)) * circleCeiling + c ≤
            ((2 * N + pending.length : Nat) : ℚ) * circleCeiling := by
          have hnat : 1 + M + (2 * (N - 1) + R) ≤ 2 * N + pending.length := by omega
          have hq : (1 : ℚ) + (M : ℚ) + ((2 * (N - 1) + R : Nat) : ℚ) ≤
              ((2 * N + pending.length : Nat) : ℚ) := by
            exact_mod_cast hnat
          have hadd : (1 + (M : ℚ)) * circleCeiling + ((2 * (N - 1) + R : Nat) : ℚ) * circleCeiling =
              ((1 : ℚ) + (M : ℚ) + ((2 * (N - 1) + R : Nat) : ℚ)) * circleCeiling := by ring
          change (1 + (M : ℚ)) * circleCeiling + ((2 * (N - 1) + R : Nat) : ℚ) * circleCeiling ≤ _
          rw [hadd]
          exact mul_le_mul_of_nonneg_right hq circleCeiling_nonneg
        exact le_trans hbound (le_trans (add_le_add hmass (le_refl c)) harith)
      | role26 a25 =>
        cases hsq : t (squeeze (bytes a25)) with
        | some b25 =>
          let c : ℚ := ((2 * (N - 1) + pending.length : Nat) : ℚ) * circleCeiling
          have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
          have hbound : mean (fun a => lazyMean (next a) (put t q a)
              (fun r => f ((q, a) :: r.1, r.2))) ≤
              mean (fun a => indicator (stepHit t pending q a)) + c := by
            apply mean_le_indicator_add (stepHit t pending q) c hc0
            intro a
            split_ifs with hhit
            · exact hle_one a
            · have h1 := hih_nohit a hhit
              simpa only [stepNextPending, hcls, hsq, c] using h1
          have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤ circleCeiling := by
            simp only [stepHit, hcls, hsq]
            by_cases hne : R0P.SemSource.circleSample0 b25 = R0P.SemSource.circleFallback1
            · have h0 : (fun a : State => indicator (
                  R0P.SemSource.circleSample0 b25 ≠ R0P.SemSource.circleFallback1 ∧
                  R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25)) = fun _ => 0 := by
                funext a; unfold indicator; simp [hne]
              rw [h0, mean_const]
              exact circleCeiling_nonneg
            · have heq : ∀ a : State, indicator (
                  R0P.SemSource.circleSample0 b25 ≠ R0P.SemSource.circleFallback1 ∧
                  R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25) =
                  indicator (R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25) := by
                intro a; exact indicator_iff (by simp [hne])
              rw [mean_congr heq]
              exact circleSample1_atom_le _ hne
          have harith : circleCeiling + c ≤ ((2 * N + pending.length : Nat) : ℚ) * circleCeiling := by
            have hnat : 1 + (2 * (N - 1) + pending.length) ≤ 2 * N + pending.length := by omega
            have hq : (1 : ℚ) + ((2 * (N - 1) + pending.length : Nat) : ℚ) ≤
                ((2 * N + pending.length : Nat) : ℚ) := by
              exact_mod_cast hnat
            dsimp only [c]
            nlinarith [circleCeiling_nonneg]
          linarith
        | none =>
          let c : ℚ := ((2 * (N - 1) + (pending.length + 1) : Nat) : ℚ) * circleCeiling
          have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
          have hbound : mean (fun a => lazyMean (next a) (put t q a)
              (fun r => f ((q, a) :: r.1, r.2))) ≤
              mean (fun a => indicator (stepHit t pending q a)) + c := by
            apply mean_le_indicator_add (stepHit t pending q) c hc0
            intro a
            split_ifs with hhit
            · exact hle_one a
            · have h1 := hih_nohit a hhit
              simpa only [stepNextPending, hcls, hsq, List.length_cons, c] using h1
          have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤ circleCeiling := by
            simp only [stepHit, hcls, hsq]
            exact circleSample1_atom_le R0P.SemSource.circleFallback0 R0P.SemSource.circleFallback_ne
          have harith : circleCeiling + c ≤ ((2 * N + pending.length : Nat) : ℚ) * circleCeiling := by
            have hnat : 1 + (2 * (N - 1) + (pending.length + 1)) = 2 * N + pending.length := by omega
            have hq : (1 : ℚ) + ((2 * (N - 1) + (pending.length + 1) : Nat) : ℚ) =
                ((2 * N + pending.length : Nat) : ℚ) := by
              exact_mod_cast hnat
            dsimp only [c]
            nlinarith [circleCeiling_nonneg]
          linarith
      | other =>
        let c : ℚ := ((2 * (N - 1) + pending.length : Nat) : ℚ) * circleCeiling
        have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
        have hbound : mean (fun a => lazyMean (next a) (put t q a)
            (fun r => f ((q, a) :: r.1, r.2))) ≤
            mean (fun a => indicator (stepHit t pending q a)) + c := by
          apply mean_le_indicator_add (stepHit t pending q) c hc0
          intro a
          split_ifs with hhit
          · exact hle_one a
          · have h1 := hih_nohit a hhit
            simpa only [stepNextPending, hcls, c] using h1
        have hmass : mean (fun a => indicator (stepHit t pending q a)) = 0 := by
          simp only [stepHit, hcls]
          have h0 : (fun _ : State => indicator False) = fun _ => 0 := by
            funext _; unfold indicator; simp
          rw [h0, mean_const]
        have harith : c ≤ ((2 * N + pending.length : Nat) : ℚ) * circleCeiling := by
          have hnat : 2 * (N - 1) + pending.length ≤ 2 * N + pending.length := by omega
          have hq : ((2 * (N - 1) + pending.length : Nat) : ℚ) ≤
              ((2 * N + pending.length : Nat) : ℚ) := by
            exact_mod_cast hnat
          dsimp only [c]
          nlinarith [circleCeiling_nonneg]
        linarith

theorem circleStepHit_lazy {O : Type} (p : LProgram Bytes State O) (N : Nat)
    (hN : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p emptyTable (fun v => indicator (CircleStepHit v.1)) ≤
      (N : ℚ) * (2 * circleCeiling) := by
  have h := circleStepHitFrom_lazy p N emptyTable [] (fun v => indicator (CircleStepHit v.1))
    (fun H _ => hN H) (by simp) (fun _ => le_rfl)
  simp only [List.length_nil, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

#check @circleStepHit_lazy
#print axioms circleStepHit_lazy

end AspisRRRustMass
end
