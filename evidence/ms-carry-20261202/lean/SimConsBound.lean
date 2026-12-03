import SimConsReplay
import SimFreshBound

/-! simConsistent, part 3: the probability bound.

One attempt seed has at most 164 transcript coordinates and 2513 tree coordinates
(`card_replayTC`, `card_publicTR`), each uniform on State, the tree coordinates
drawn after (and depending only on) the transcript coordinates. The bad event of
`draw_incons` (two distinct coordinates with one value, or a coordinate equal to a
fixed word) has probability at most

  (164*163/2 + 164*2513 + 2513*2512/2 + 164 + 2513) / |State| = 3584503 / 2^256,

and a union over the 8 attempts gives

  epsCProved = 8 * 3584503 / 2^256 = 28676024 / 2^256 <= 2^-231.

No hypothesis on the wallet law is used. -/
noncomputable section
open Classical
namespace ManySpend.SimCons
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate55fP
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.FiniteLaw HonestCall ManySpend.SimFresh
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Generic finite averages -/

theorem average_mul_left {X : Type} [Fintype X] (k : ℚ) (g : X → ℚ) :
    average (fun x => k * g x) = k * average g := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

theorem ind_exists_sum {X : Type} [Fintype X] (p : X → Prop) :
    indicator (∃ c, p c) ≤ ∑ c, indicator (p c) := by
  by_cases h : ∃ c, p c
  · obtain ⟨c, hc⟩ := h
    rw [ind_true ⟨c, hc⟩]
    calc (1 : ℚ) = indicator (p c) := (ind_true hc).symm
      _ ≤ ∑ c, indicator (p c) :=
        Finset.single_le_sum (fun i _ => ind_nonneg (p i)) (Finset.mem_univ c)
  · have : indicator (∃ c, p c) = 0 := by unfold indicator; rw [if_neg h]
    rw [this]
    exact Finset.sum_nonneg (fun i _ => ind_nonneg _)

/-- Two distinct coordinates of a uniform function agree with probability 1/|S|. -/
theorem average_pair {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    [iF : Fintype (X → S)] (c c' : X) (hne : c' ≠ c) :
    average (fun f : X → S => indicator (f c = f c')) = 1 / Fintype.card S := by
  let e : _root_.Equiv (X → S) (S × ({x // x ≠ c} → S)) := _root_.Equiv.piSplitAt c (fun _ => S)
  rw [← average_equiv e.symm (fun f : X → S => indicator (f c = f c')), average_prod]
  have inner : ∀ a : S, average (fun r : {x // x ≠ c} → S =>
      indicator ((e.symm (a, r)) c = (e.symm (a, r)) c')) = 1 / Fintype.card S := by
    intro a
    have h1 : ∀ r : {x // x ≠ c} → S, (e.symm (a, r)) c = a := by
      intro r; simp [e, _root_.Equiv.piSplitAt_symm_apply]
    have h2 : ∀ r : {x // x ≠ c} → S, (e.symm (a, r)) c' = r ⟨c', hne⟩ := by
      intro r; simp [e, _root_.Equiv.piSplitAt_symm_apply, hne]
    simp only [h1, h2]
    rw [← average_coord (X := {x // x ≠ c}) (S := S) ⟨c', hne⟩ a]
    congr 1
    funext r
    unfold indicator
    by_cases h : a = r ⟨c', hne⟩
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  simp only [inner]
  exact average_const _

/-- Ordered-pair indicator. -/
def pairInd {X S : Type} (f : X → S) (x y : X) : ℚ := if y ≠ x then indicator (f x = f y) else 0

theorem pairInd_nonneg {X S : Type} (f : X → S) (x y : X) : 0 ≤ pairInd f x y := by
  unfold pairInd; split_ifs
  · exact ind_nonneg _
  · exact le_refl 0

theorem coll_le {X S : Type} [Fintype X] (f : X → S) :
    indicator (∃ c c', c ≠ c' ∧ f c = f c') ≤ (1/2) * ∑ x, ∑ y, pairInd f x y := by
  have hs : 0 ≤ ∑ x, ∑ y, pairInd f x y :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => pairInd_nonneg f x y))
  by_cases h : ∃ c c', c ≠ c' ∧ f c = f c'
  · obtain ⟨c, c', hne, heq⟩ := h
    rw [ind_true ⟨c, c', hne, heq⟩]
    have h1 : pairInd f c c' = 1 := by unfold pairInd; rw [if_pos (Ne.symm hne), ind_true heq]
    have h2 : pairInd f c' c = 1 := by unfold pairInd; rw [if_pos hne, ind_true heq.symm]
    have hc : pairInd f c c' ≤ ∑ y, pairInd f c y :=
      Finset.single_le_sum (fun y _ => pairInd_nonneg f c y) (Finset.mem_univ c')
    have hc' : pairInd f c' c ≤ ∑ y, pairInd f c' y :=
      Finset.single_le_sum (fun y _ => pairInd_nonneg f c' y) (Finset.mem_univ c)
    have hsum : (∑ y, pairInd f c y) + (∑ y, pairInd f c' y) ≤ ∑ x, ∑ y, pairInd f x y :=
      Finset.add_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => pairInd_nonneg f x y))
        (Finset.mem_univ c) (Finset.mem_univ c') hne
    linarith
  · have : indicator (∃ c c', c ≠ c' ∧ f c = f c') = 0 := by unfold indicator; rw [if_neg h]
    rw [this]
    linarith

theorem average_pairInd {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    [iF : Fintype (X → S)] (x y : X) :
    average (fun f : X → S => pairInd f x y) = if y ≠ x then 1 / (Fintype.card S : ℚ) else 0 := by
  by_cases h : y ≠ x
  · rw [if_pos h]
    simp only [pairInd, if_pos h]
    exact average_pair x y h
  · rw [if_neg h]
    simp only [pairInd, if_neg h]
    exact average_const _

theorem sum_ne (X : Type) [Fintype X] [DecidableEq X] (a : ℚ) (x : X) :
    ∑ y : X, (if y ≠ x then a else 0) = (Fintype.card X : ℚ) * a - a := by
  have e : ∀ y : X, (if y ≠ x then a else 0) = a - (if y = x then a else 0) := by
    intro y; by_cases h : y = x <;> simp [h]
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Finset.sum_ite_eq' Finset.univ x (fun _ => a)]
  simp [nsmul_eq_mul]

/-- A uniform function on X has two distinct equal coordinates with probability
at most |X|(|X|-1)/2 / |S|. -/
theorem average_coll {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    [iF : Fintype (X → S)] :
    average (fun f : X → S => indicator (∃ c c', c ≠ c' ∧ f c = f c')) ≤
      (Fintype.card X : ℚ) * ((Fintype.card X : ℚ) - 1) / 2 / Fintype.card S := by
  calc average (fun f : X → S => indicator (∃ c c', c ≠ c' ∧ f c = f c'))
      ≤ average (fun f : X → S => (1/2) * ∑ x, ∑ y, pairInd f x y) :=
        average_mono' _ _ (fun f => coll_le f)
    _ = (1/2) * ∑ x : X, ∑ y : X, average (fun f : X → S => pairInd f x y) := by
        rw [average_mul_left, average_sum']
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        exact average_sum' (fun y (f : X → S) => pairInd f x y)
    _ = (1/2) * ∑ x : X, ∑ y : X, (if y ≠ x then 1 / (Fintype.card S : ℚ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        exact average_pairInd x y
    _ = (Fintype.card X : ℚ) * ((Fintype.card X : ℚ) - 1) / 2 / Fintype.card S := by
        simp only [sum_ne X]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- A uniform function on Y hits one of the |X| values of a fixed function. -/
theorem average_cross {X Y S : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype S]
    [Nonempty S] [iF : Fintype (Y → S)] (t : X → S) :
    average (fun r : Y → S => indicator (∃ c d, r d = t c)) ≤
      (Fintype.card X : ℚ) * Fintype.card Y / Fintype.card S := by
  calc average (fun r : Y → S => indicator (∃ c d, r d = t c))
      ≤ average (fun r : Y → S => ∑ c, indicator (∃ d, r d = t c)) :=
        average_mono' _ _ (fun r => ind_exists_sum (fun c => ∃ d, r d = t c))
    _ = ∑ c, average (fun r : Y → S => indicator (∃ d, r d = t c)) := average_sum' _
    _ ≤ ∑ _c : X, (Fintype.card Y : ℚ) / Fintype.card S :=
        Finset.sum_le_sum (fun c _ => average_exists_le (t c))
    _ = (Fintype.card X : ℚ) * Fintype.card Y / Fintype.card S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem tri_mono (y M : ℕ) (h : y ≤ M) : (y : ℚ) * ((y : ℚ) - 1) ≤ (M : ℚ) * ((M : ℚ) - 1) := by
  have h2 : (y : ℚ) ≤ M := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · have : (1 : ℚ) ≤ M := by exact_mod_cast hM
      simp only [Nat.cast_zero, zero_mul]
      nlinarith
  · have h1 : (1 : ℚ) ≤ y := by exact_mod_cast hy
    nlinarith

theorem coll_sum {X Y S : Type} (t : X → S) (r : Y → S)
    (h : ∃ c c' : X ⊕ Y, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') :
    (∃ c c' : X, c ≠ c' ∧ t c = t c') ∨ (∃ c d, r d = t c) ∨ (∃ d d' : Y, d ≠ d' ∧ r d = r d') := by
  obtain ⟨c, c', hne, heq⟩ := h
  rcases c with a | b <;> rcases c' with a' | b'
  · left; exact ⟨a, a', fun e => hne (by rw [e]), heq⟩
  · right; left; exact ⟨a, b', heq.symm⟩
  · right; left; exact ⟨a', b, heq⟩
  · right; right; exact ⟨b, b', fun e => hne (by rw [e]), heq⟩

/-- Dependent seed: the bad event (two distinct coordinates with one value, or a
coordinate equal to `w`) has probability at most
(N(N-1)/2 + N*M + M(M-1)/2 + N + M)/|State|. -/
theorem dep_bad_bound {X J : Type} {Y Fs : (X → State) → Type}
    [Fintype X] [DecidableEq X] {_ : Fintype J} [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)]
    {_ : ∀ t, Fintype (Fs t)} {iT : Fintype (X → State)} {iR : ∀ t, Fintype (Y t → State)}
    (N M : Nat) (hN : Fintype.card X ≤ N) (hM : ∀ t, Fintype.card (Y t) ≤ M) (w : State) :
    dependentExpect (T := X → State) (J := J) (R := fun t => Y t → State) (F := Fs)
      (fun s => indicator ((∃ c c' : X ⊕ Y s.tc, c ≠ c' ∧ Sum.elim s.tc s.tr c = Sum.elim s.tc s.tr c') ∨
        ((∃ c, s.tc c = w) ∨ (∃ c, s.tr c = w)))) ≤
      ((N : ℚ) * ((N : ℚ) - 1) / 2 + (N : ℚ) * M + (M : ℚ) * ((M : ℚ) - 1) / 2 + N + M) /
        Fintype.card State := by
  unfold dependentExpect
  have hS : (0 : ℚ) < Fintype.card State := by exact_mod_cast Fintype.card_pos
  let A := fun t : X → State =>
    indicator (∃ c c' : X, c ≠ c' ∧ t c = t c') + indicator (∃ c, t c = w)
  let B := fun (t : X → State) (r : Y t → State) =>
    indicator (∃ c d, r d = t c) + indicator (∃ d d' : Y t, d ≠ d' ∧ r d = r d') +
      indicator (∃ c, r c = w)
  have pt : ∀ (t : X → State) (r : Y t → State),
      indicator ((∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') ∨
        ((∃ c, t c = w) ∨ (∃ c, r c = w))) ≤ A t + B t r := by
    intro t r
    simp only [A, B]
    have i1 := ind_or (∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c')
      ((∃ c, t c = w) ∨ (∃ c, r c = w))
    have i2 := ind_or (∃ c, t c = w) (∃ c, r c = w)
    have i3 : indicator (∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') ≤
        indicator (∃ c c' : X, c ≠ c' ∧ t c = t c') + indicator (∃ c d, r d = t c) +
          indicator (∃ d d' : Y t, d ≠ d' ∧ r d = r d') := by
      by_cases hc : ∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c'
      · rw [ind_true hc]
        rcases coll_sum t r hc with h | h | h
        · rw [ind_true h]
          linarith [ind_nonneg (∃ c d, r d = t c), ind_nonneg (∃ d d' : Y t, d ≠ d' ∧ r d = r d')]
        · rw [ind_true h]
          linarith [ind_nonneg (∃ c c' : X, c ≠ c' ∧ t c = t c'),
            ind_nonneg (∃ d d' : Y t, d ≠ d' ∧ r d = r d')]
        · rw [ind_true h]
          linarith [ind_nonneg (∃ c c' : X, c ≠ c' ∧ t c = t c'), ind_nonneg (∃ c d, r d = t c)]
      · have : indicator (∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') = 0 := by
          unfold indicator; rw [if_neg hc]
        rw [this]
        linarith [ind_nonneg (∃ c c' : X, c ≠ c' ∧ t c = t c'), ind_nonneg (∃ c d, r d = t c),
          ind_nonneg (∃ d d' : Y t, d ≠ d' ∧ r d = r d')]
    linarith
  have hA0 : ∀ t, 0 ≤ A t := fun t => add_nonneg (ind_nonneg _) (ind_nonneg _)
  have hB0 : ∀ t r, 0 ≤ B t r := fun t r =>
    add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  let CB : ℚ := ((N : ℚ) * M + (M : ℚ) * ((M : ℚ) - 1) / 2 + M) / Fintype.card State
  have step1 : ∀ (t : X → State) (r : Y t → State),
      average (fun j : J => average (fun f : Fs t =>
        indicator ((∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') ∨
          ((∃ c, t c = w) ∨ (∃ c, r c = w))))) ≤ A t + B t r := by
    intro t r
    apply average_le_of_le _ _ (add_nonneg (hA0 t) (hB0 t r))
    intro j
    apply average_le_of_le _ _ (add_nonneg (hA0 t) (hB0 t r))
    intro f
    exact pt t r
  have hYt : ∀ t, (Fintype.card (Y t) : ℚ) ≤ M := fun t => by exact_mod_cast hM t
  have hXN : (Fintype.card X : ℚ) ≤ N := by exact_mod_cast hN
  have step2 : ∀ t : X → State,
      average (fun r : Y t → State => average (fun j : J => average (fun f : Fs t =>
        indicator ((∃ c c' : X ⊕ Y t, c ≠ c' ∧ Sum.elim t r c = Sum.elim t r c') ∨
          ((∃ c, t c = w) ∨ (∃ c, r c = w)))))) ≤ A t + CB := by
    intro t
    have e1 := average_cross (X := X) (Y := Y t) (S := State) t
    have e2 := average_coll (X := Y t) (S := State)
    have e3 := average_exists_le (X := Y t) (S := State) w
    have hB : average (fun r : Y t → State => B t r) ≤ CB := by
      simp only [B]
      rw [average_add', average_add']
      have m1 : (Fintype.card X : ℚ) * Fintype.card (Y t) ≤ (N : ℚ) * M :=
        mul_le_mul hXN (hYt t) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have m2 := tri_mono (Fintype.card (Y t)) M (hM t)
      have d1 : (Fintype.card X : ℚ) * Fintype.card (Y t) / Fintype.card State ≤
          (N : ℚ) * M / Fintype.card State := div_le_div_of_nonneg_right m1 hS.le
      have d2 : (Fintype.card (Y t) : ℚ) * ((Fintype.card (Y t) : ℚ) - 1) / 2 / Fintype.card State ≤
          (M : ℚ) * ((M : ℚ) - 1) / 2 / Fintype.card State := by
        apply div_le_div_of_nonneg_right _ hS.le; linarith
      have d3 : (Fintype.card (Y t) : ℚ) / Fintype.card State ≤ (M : ℚ) / Fintype.card State :=
        div_le_div_of_nonneg_right (hYt t) hS.le
      have eCB : CB = (N : ℚ) * M / Fintype.card State +
          (M : ℚ) * ((M : ℚ) - 1) / 2 / Fintype.card State + (M : ℚ) / Fintype.card State := by
        simp only [CB]; ring
      rw [eCB]
      linarith
    calc _ ≤ average (fun r : Y t → State => A t + B t r) := average_mono' _ _ (step1 t)
      _ = A t + average (fun r : Y t → State => B t r) := by rw [average_add', average_const]
      _ ≤ A t + CB := by linarith
  have hAavg : average (fun t : X → State => A t) ≤
      ((N : ℚ) * ((N : ℚ) - 1) / 2 + N) / Fintype.card State := by
    simp only [A]
    rw [average_add']
    have e1 := average_coll (X := X) (S := State)
    have e2 := average_exists_le (X := X) (S := State) w
    have m := tri_mono (Fintype.card X) N hN
    have d1 : (Fintype.card X : ℚ) * ((Fintype.card X : ℚ) - 1) / 2 / Fintype.card State ≤
        (N : ℚ) * ((N : ℚ) - 1) / 2 / Fintype.card State := by
      apply div_le_div_of_nonneg_right _ hS.le; linarith
    have d2 : (Fintype.card X : ℚ) / Fintype.card State ≤ (N : ℚ) / Fintype.card State :=
      div_le_div_of_nonneg_right hXN hS.le
    rw [add_div]
    linarith
  calc _ ≤ average (fun t : X → State => A t + CB) := average_mono' _ _ step2
    _ = average (fun t : X → State => A t) + CB := by rw [average_add', average_const]
    _ ≤ ((N : ℚ) * ((N : ℚ) - 1) / 2 + N) / Fintype.card State + CB := by linarith
    _ = _ := by simp only [CB]; ring

/-! ### The Aspis public draw -/

/-- Per-attempt constant: 164*163/2 + 164*2513 + 2513*2512/2 + 164 + 2513. -/
def attemptNumer : ℚ := 3584503

/-- The proved constant of simConsistent. -/
def epsCProved : ℚ := 8 * (attemptNumer / (Fintype.card State : ℚ))

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem attempt_bad_bound (w : State) :
    seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      (fun s => indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint s w)) ≤
      attemptNumer / (Fintype.card State : ℚ) := by
  unfold seedExpect AttemptBad SeedBad SeedVals
  refine le_trans (dep_bad_bound (X := ReplayTC)
    (Y := fun t => PublicTR (decodePublic40 (publicTCReader t)).queries)
    (J := JointSeed pivot g base words layout tower)
    (Fs := FieldSeed pivot g base words tower ext terminal queryPoint foldPoint)
    164 2513 card_replayTC (fun t => card_publicTR _) w) ?_
  apply le_of_eq
  unfold attemptNumer
  norm_num

theorem incons_le_sum (v : PublicView) (pc : PC50) (dig : State)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    indicator (Incons (outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint
      foldPoint earlyGuard traceGuard guard4 v pc dig id tape))) ≤
    ∑ k : Fin PTOP.CallLawPivot.K, indicator (AttemptBad pivot g base words layout tower ext terminal
      queryPoint foldPoint (tape k) (preWord v dig (publicCoins pc k.val).1)) := by
  by_cases h : Incons (outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint
      foldPoint earlyGuard traceGuard guard4 v pc dig id tape))
  · obtain ⟨k, hk⟩ := draw_incons pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape h
    rw [ind_true h]
    calc (1 : ℚ) = indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (tape k) (preWord v dig (publicCoins pc k.val).1)) := (ind_true hk).symm
      _ ≤ _ := Finset.single_le_sum
          (f := fun i : Fin PTOP.CallLawPivot.K => indicator (AttemptBad pivot g base words layout tower
            ext terminal queryPoint foldPoint (tape i) (preWord v dig (publicCoins pc i.val).1)))
          (fun i _ => ind_nonneg _) (Finset.mem_univ k)
  · have : indicator (Incons (outputReads62 (callDraw pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig id tape))) = 0 := by
      unfold indicator; rw [if_neg h]
    rw [this]
    exact Finset.sum_nonneg (fun i _ => ind_nonneg _)

/-- simConsistent, raw form (the body of `SimPatchConsistent`, `drawPatches`
unfolded), for EVERY wallet law. -/
theorem simConsistent_raw (wallet : Law PC50) (v : PublicView) (dig : State) :
    expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint
      foldPoint wallet)
      (fun seed => indicator (Incons (outputReads62 (callDraw pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape)))) ≤
      epsCProved := by
  let SL := ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint
    foldPoint wallet
  have hk : ∀ k : Fin PTOP.CallLawPivot.K,
      expectation SL (fun seed => indicator (AttemptBad pivot g base words layout tower ext terminal
        queryPoint foldPoint (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) ≤
        attemptNumer / (Fintype.card State : ℚ) := by
    intro k
    rw [ManySpend.PublicCampaign.seedLaw_expectation]
    calc _ ≤ expectation wallet (fun _ => expectation wallet (fun _ =>
          attemptNumer / (Fintype.card State : ℚ))) := by
          apply ManySpend.FiniteLaw.expectation_mono
          intro real
          apply ManySpend.FiniteLaw.expectation_mono
          intro sim
          simp only [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal
            queryPoint foldPoint) _ k (fun s => indicator (AttemptBad pivot g base words layout tower ext
              terminal queryPoint foldPoint s (preWord v dig (publicCoins sim k.val).1)))]
          exact attempt_bad_bound pivot g base words layout tower ext terminal queryPoint foldPoint _
      _ = attemptNumer / (Fintype.card State : ℚ) := by simp only [expectation_const]
  calc _ ≤ expectation SL (fun seed => ∑ k : Fin PTOP.CallLawPivot.K,
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        ManySpend.FiniteLaw.expectation_mono SL _ _ (fun seed => incons_le_sum pivot g base words layout
          tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4 v seed.simCoins dig
          seed.publicTape)
    _ = ∑ k : Fin PTOP.CallLawPivot.K, expectation SL (fun seed =>
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        expectation_fin_sum SL _ _
    _ ≤ ∑ _k : Fin PTOP.CallLawPivot.K, attemptNumer / (Fintype.card State : ℚ) :=
        Finset.sum_le_sum (fun k _ => hk k)
    _ = epsCProved := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold epsCProved
        have hK : (PTOP.CallLawPivot.K : ℚ) = 8 := by norm_num [PTOP.CallLawPivot.K]
        rw [hK]

end Simulator

theorem epsCProved_eq : epsCProved = 28676024 / (2 : ℚ)^256 := by
  unfold epsCProved attemptNumer
  rw [card_State]
  push_cast
  ring

theorem epsCProved_le : epsCProved ≤ 1 / (2 : ℚ)^231 := by
  rw [epsCProved_eq]
  norm_num

theorem epsCProved_nonneg : 0 ≤ epsCProved := by
  rw [epsCProved_eq]; positivity

end ManySpend.SimCons
end

#print axioms ManySpend.SimCons.average_pair
#print axioms ManySpend.SimCons.average_coll
#print axioms ManySpend.SimCons.average_cross
#print axioms ManySpend.SimCons.dep_bad_bound
#print axioms ManySpend.SimCons.attempt_bad_bound
#print axioms ManySpend.SimCons.incons_le_sum
#print axioms ManySpend.SimCons.simConsistent_raw
#print axioms ManySpend.SimCons.epsCProved_eq
#print axioms ManySpend.SimCons.epsCProved_le
