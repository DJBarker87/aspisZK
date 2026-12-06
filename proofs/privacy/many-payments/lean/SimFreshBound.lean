import SimFreshCover
import AspisPublicCampaignLaw
import AbstractCutBound

/-! simFresh as a theorem (item 1): a fixed address list `R` is hit by the replay
patches of one fresh public draw with probability at most |R| * epsP, where

  epsP = 8 * (2 / 2^190 + 5 * (2677 / |State|)),   |State| = 2^256,

i.e. about 2^-186. Derivation, all in Lean below: a replay entry at address `a`
exists only if, for some attempt k < 8, one of the two nonce windows of `a`
equals attempt k's nonce (wallet key coordinate, atom <= 2^-190 by
KeysProduct55) or one of the five coordinate windows of `a` is a coordinate
of attempt k's seed (at most 164 transcript coordinates and 2513 tree
coordinates, each uniform on State). The cover is `SimFreshCover.draw_cover`;
the union bound is over the 8 attempts, the 7 windows and the coordinates.
The only hypothesis is the nonce atom bound of the wallet law (`NonceAtom`),
proved for `walletLaw mu nu keys` in `nonceAtom_walletLaw`. -/
noncomputable section
open Classical
namespace ManySpend.SimFresh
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
open ManySpend.PublicSampler ManySpend.FiniteLaw HonestCall
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Generic finite averages -/

theorem ind_nonneg (p : Prop) : 0 ≤ indicator p := by
  unfold indicator; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) : indicator p ≤ 1 := by
  unfold indicator; split_ifs <;> norm_num

theorem ind_true {p : Prop} (h : p) : indicator p = 1 := by
  unfold indicator; rw [if_pos h]

theorem ind_or (p q : Prop) : indicator (p ∨ q) ≤ indicator p + indicator q := by
  by_cases hp : p
  · rw [ind_true (Or.inl hp), ind_true hp]; linarith [ind_nonneg q]
  · by_cases hq : q
    · rw [ind_true (Or.inr hq), ind_true hq]; linarith [ind_nonneg p]
    · have : indicator (p ∨ q) = 0 := by unfold indicator; rw [if_neg (by tauto)]
      rw [this]; linarith [ind_nonneg p, ind_nonneg q]

theorem average_mono' {X : Type} [Fintype X] (f g : X → ℚ) (h : ∀ x, f x ≤ g x) :
    average f ≤ average g := by
  unfold average
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem average_le_of_le {X : Type} [Fintype X] (f : X → ℚ) (b : ℚ) (hb : 0 ≤ b)
    (h : ∀ x, f x ≤ b) : average f ≤ b := by
  unfold average
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; exact hb
  · have hc : (0 : ℚ) < Fintype.card X := by exact_mod_cast hpos
    rw [div_le_iff₀ hc]
    calc ∑ x, f x ≤ ∑ _x : X, b := Finset.sum_le_sum (fun x _ => h x)
      _ = b * Fintype.card X := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem average_add' {X : Type} [Fintype X] (f g : X → ℚ) :
    average (fun x => f x + g x) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

theorem average_sum' {X I : Type} [Fintype X] [Fintype I] (h : I → X → ℚ) :
    average (fun x => ∑ i, h i x) = ∑ i, average (h i) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_coord {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S] [iF : Fintype (X → S)]
    (c : X) (w : S) : average (fun f : X → S => indicator (f c = w)) = 1 / Fintype.card S := by
  let e : _root_.Equiv (X → S) (S × ({x // x ≠ c} → S)) := _root_.Equiv.piSplitAt c (fun _ => S)
  rw [← average_equiv e.symm (fun f : X → S => indicator (f c = w)), average_prod]
  have inner : ∀ a : S, average (fun r : {x // x ≠ c} → S => indicator ((e.symm (a, r)) c = w)) =
      indicator (a = w) := by
    intro a
    have h : ∀ r : {x // x ≠ c} → S, (e.symm (a, r)) c = a := by
      intro r; simp [e, _root_.Equiv.piSplitAt_symm_apply]
    simp only [h]
    exact average_const _
  simp only [inner]
  unfold average indicator
  rw [Finset.sum_ite_eq' Finset.univ w (fun _ => (1 : ℚ))]
  simp

theorem ind_exists_le {X S : Type} [Fintype X] (f : X → S) (w : S) :
    indicator (∃ c, f c = w) ≤ ∑ c, indicator (f c = w) := by
  by_cases h : ∃ c, f c = w
  · obtain ⟨c, hc⟩ := h
    rw [ind_true ⟨c, hc⟩]
    calc (1 : ℚ) = indicator (f c = w) := (ind_true hc).symm
      _ ≤ ∑ c, indicator (f c = w) :=
        Finset.single_le_sum (fun i _ => ind_nonneg (f i = w)) (Finset.mem_univ c)
  · have : indicator (∃ c, f c = w) = 0 := by unfold indicator; rw [if_neg h]
    rw [this]
    exact Finset.sum_nonneg (fun i _ => ind_nonneg _)

theorem average_exists_le {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S] [iF : Fintype (X → S)]
    (w : S) : average (fun f : X → S => indicator (∃ c, f c = w)) ≤
      (Fintype.card X : ℚ) / Fintype.card S := by
  calc average (fun f : X → S => indicator (∃ c, f c = w))
      ≤ average (fun f : X → S => ∑ c, indicator (f c = w)) :=
        average_mono' _ _ (fun f => ind_exists_le f w)
    _ = ∑ c : X, average (fun f : X → S => indicator (f c = w)) := average_sum' _
    _ = ∑ _c : X, (1 : ℚ) / Fintype.card S := by
        apply Finset.sum_congr rfl; intro c _; exact average_coord c w
    _ = (Fintype.card X : ℚ) / Fintype.card S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- One dependent public seed hits a fixed value with its transcript coordinates
or its tree coordinates with probability at most (|X| + M)/|State|. -/
theorem dep_coord_bound {X J : Type} {Y Fs : (X → State) → Type}
    [Fintype X] [DecidableEq X] {_ : Fintype J} [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)]
    {_ : ∀ t, Fintype (Fs t)} {iT : Fintype (X → State)} {iR : ∀ t, Fintype (Y t → State)}
    (M : Nat) (hM : ∀ t, Fintype.card (Y t) ≤ M) (w : State) :
    dependentExpect (T := X → State) (J := J) (R := fun t => Y t → State) (F := Fs)
      (fun s => indicator ((∃ c, s.tc c = w) ∨ (∃ c, s.tr c = w))) ≤
      ((Fintype.card X : ℚ) + M) / Fintype.card State := by
  unfold dependentExpect
  have hS : (0 : ℚ) ≤ 1 / Fintype.card State := by positivity
  have step1 : ∀ (t : X → State) (r : Y t → State),
      average (fun j : J => average (fun f : Fs t =>
        indicator ((∃ c, t c = w) ∨ (∃ c, r c = w)))) ≤
      indicator (∃ c, t c = w) + indicator (∃ c, r c = w) := by
    intro t r
    have hb : 0 ≤ indicator (∃ c, t c = w) + indicator (∃ c, r c = w) := by
      linarith [ind_nonneg (∃ c, t c = w), ind_nonneg (∃ c, r c = w)]
    apply average_le_of_le _ _ hb
    intro j
    apply average_le_of_le _ _ hb
    intro f
    exact ind_or _ _
  have step2 : ∀ t : X → State,
      average (fun r : Y t → State => average (fun j : J => average (fun f : Fs t =>
        indicator ((∃ c, t c = w) ∨ (∃ c, r c = w))))) ≤
      indicator (∃ c, t c = w) + (M : ℚ) / Fintype.card State := by
    intro t
    calc _ ≤ average (fun r : Y t → State => indicator (∃ c, t c = w) + indicator (∃ c, r c = w)) :=
          average_mono' _ _ (step1 t)
      _ = indicator (∃ c, t c = w) + average (fun r : Y t → State => indicator (∃ c, r c = w)) := by
          rw [average_add', average_const]
      _ ≤ indicator (∃ c, t c = w) + (Fintype.card (Y t) : ℚ) / Fintype.card State := by
          linarith [average_exists_le (X := Y t) (S := State) w]
      _ ≤ indicator (∃ c, t c = w) + (M : ℚ) / Fintype.card State := by
          have hm : (Fintype.card (Y t) : ℚ) ≤ M := by exact_mod_cast hM t
          have := div_le_div_of_nonneg_right hm (Nat.cast_nonneg (Fintype.card State))
          linarith
  calc _ ≤ average (fun t : X → State => indicator (∃ c, t c = w) + (M : ℚ) / Fintype.card State) :=
        average_mono' _ _ step2
    _ = average (fun t : X → State => indicator (∃ c, t c = w)) + (M : ℚ) / Fintype.card State := by
        rw [average_add', average_const]
    _ ≤ (Fintype.card X : ℚ) / Fintype.card State + (M : ℚ) / Fintype.card State := by
        linarith [average_exists_le (X := X) (S := State) w]
    _ = ((Fintype.card X : ℚ) + M) / Fintype.card State := by rw [add_div]

/-! ### Coordinate counts -/

theorem card_replayTC {_ : Fintype ReplayTC} : Fintype.card ReplayTC ≤ 164 := by
  rw [Fintype.card_coe]
  calc replayTCPositions.card ≤ replayTCReads.card := Finset.card_filter_le _ _
    _ ≤ reads40.toFinset.card + ((Finset.range 115).image transcriptCoordinateX).card :=
        Finset.card_union_le _ _
    _ ≤ reads40.length + (Finset.range 115).card :=
        Nat.add_le_add (List.toFinset_card_le _) Finset.card_image_le
    _ = 164 := by simp [reads40]

theorem parentSlots_length (b : Block33) (base : Nat) :
    ∀ (n level pos : Nat), (parentSlots b base level pos n).length = n := by
  intro n
  induction n with
  | zero => intro level pos; rfl
  | succ n ih => intro level pos; simp only [parentSlots, List.length_cons, ih]

theorem flatten_ofFn_length {α : Type} (f : Fin 22 → List α) (c : Nat) (h : ∀ i, (f i).length = c) :
    (List.ofFn f).flatten.length = 22 * c := by
  rw [List.length_flatten, List.map_ofFn]
  have : (List.length ∘ f) = fun _ => c := by funext i; exact h i
  rw [this, List.ofFn_const, List.sum_replicate, smul_eq_mul]

theorem fullSlots_length (qs : List Nat) : (fullPublicationSlots qs).length = 2513 := by
  unfold fullPublicationSlots publicationSlots publicReplaySlots
  rw [List.length_append, List.length_append, List.length_append,
    flatten_ofFn_length _ 60 (fun i => by
      simp [queryValueSlots, pathValueSlots]),
    flatten_ofFn_length _ 54 (fun i => by
      simp [parentSlots_length])]
  simp [rootValueSlots, headSlots]

theorem card_publicTR (qs : List Nat) {_ : Fintype (PublicTR qs)} : Fintype.card (PublicTR qs) ≤ 2513 := by
  rw [Fintype.card_coe]
  unfold publicTRPositions
  calc (fullPublicationSlots qs).toFinset.card ≤ (fullPublicationSlots qs).length := List.toFinset_card_le _
    _ = 2513 := fullSlots_length qs

/-! ### Expectation sums -/

theorem expectation_list_sum {T α : Type} (L : Law T) (l : List α) (f : α → T → ℚ) :
    expectation L (fun t => (l.map (fun a => f a t)).sum) = (l.map (fun a => expectation L (f a))).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact expectation_const L 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ManySpend.FiniteLaw.expectation_add L (f a) (fun t => (l.map (fun a => f a t)).sum), ih]

theorem expectation_fin_sum {T : Type} (L : Law T) (n : Nat) (f : Fin n → T → ℚ) :
    expectation L (fun t => ∑ k, f k t) = ∑ k, expectation L (f k) := by
  have gen : ∀ s : Finset (Fin n), expectation L (fun t => ∑ k ∈ s, f k t) = ∑ k ∈ s, expectation L (f k) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]; exact expectation_const L 0
    · intro a s ha ih
      simp only [Finset.sum_insert ha]
      rw [ManySpend.FiniteLaw.expectation_add L (f a) (fun t => ∑ k ∈ s, f k t), ih]
  exact gen Finset.univ

theorem list_sum_le {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    linarith

theorem mem_le_sum {α : Type} (l : List α) (f : α → ℚ) (hf : ∀ a ∈ l, 0 ≤ f a) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hf y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp ha with rfl | ha
    · linarith
    · have := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) ha
      linarith [hf b List.mem_cons_self]

theorem sum_ind_nonneg {α : Type} (l : List α) (p : α → Prop) : 0 ≤ (l.map (fun a => indicator (p a))).sum :=
  List.sum_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _)

theorem tapeExpect_coord {S : Type} (draw : (S → ℚ) → ℚ) (normalized : ∀ q, draw (fun _ => q) = q) :
    ∀ (n : Nat) (k : Fin n) (f : S → ℚ), tapeExpect draw n (fun tape => f (tape k)) = draw f := by
  intro n
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ n ih =>
    intro k f
    cases k using Fin.cases with
    | zero => simp only [tapeExpect, Fin.cons_zero, tapeExpect_const draw normalized]
    | succ k' => simp only [tapeExpect, Fin.cons_succ, ih k' f, normalized]

/-! ### The nonce atom of the wallet law -/

/-- Every attempt's nonce coordinate has atoms at most 2^-190 under the wallet law. -/
def NonceAtom (wallet : Law PC50) : Prop :=
  ∀ (a : Fin 8) (w : State), expectation wallet (fun pc => indicator (w = pc (a, .nonce))) ≤ 1 / (2 : ℚ)^190

theorem nonceAtom_walletLaw (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    NonceAtom (ManySpend.PublicCampaign.walletLaw mu nu keys) := by
  intro a w
  rw [← mass_expectation]
  unfold ManySpend.PublicCampaign.walletLaw
  rw [mass_ofWeights]
  have hm := keysProduct_marginal55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu keys (a, .nonce) w
  unfold mass at hm
  calc _ = nu (a, .nonce) w := by
        rw [← hm]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : c (a, .nonce) = w
        · simp [h]
        · simp [h, Ne.symm h]
    _ ≤ 1 / (2 : ℚ)^190 := keys.keyBound (a, .nonce) rfl w

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- The proved per-point constant. -/
def epsPProved : ℚ := 8 * (2 / (2 : ℚ)^190 + 5 * (2677 / (Fintype.card State : ℚ)))

theorem seed_vals_bound (w : State) :
    seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      (fun s => indicator (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint s w)) ≤
      2677 / (Fintype.card State : ℚ) := by
  unfold seedExpect AttemptVals SeedVals
  have hX : (Fintype.card ReplayTC : ℚ) ≤ 164 := by exact_mod_cast card_replayTC
  refine le_trans (dep_coord_bound (X := ReplayTC)
    (Y := fun t => PublicTR (decodePublic40 (publicTCReader t)).queries)
    (J := JointSeed pivot g base words layout tower)
    (Fs := FieldSeed pivot g base words tower ext terminal queryPoint foldPoint)
    2513 (fun t => card_publicTR _) w) ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  linarith

/-- Hit function of one address against one draw. -/
def hitSum (P : Nat) (a : Bytes) (pc : PC50)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) : ℚ :=
  ∑ k : Fin PTOP.CallLawPivot.K,
    (((nonceWin P a).map (fun w => indicator (w = (publicCoins pc k.val).1))).sum +
     ((coordWin P a).map (fun w =>
        indicator (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape k) w))).sum)

theorem hitSum_nonneg (P : Nat) (a : Bytes) (pc : PC50)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    0 ≤ hitSum pivot g base words layout tower ext terminal queryPoint foldPoint P a pc tape := by
  unfold hitSum
  exact Finset.sum_nonneg (fun k _ => add_nonneg (sum_ind_nonneg _ _) (sum_ind_nonneg _ _))

theorem covered_hit (P : Nat) (a : Bytes) (pc : PC50)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin PTOP.CallLawPivot.K)
    (h : Covered P (publicCoins pc k.val).1
      (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape k)) a) :
    1 ≤ hitSum pivot g base words layout tower ext terminal queryPoint foldPoint P a pc tape := by
  unfold hitSum
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => add_nonneg (sum_ind_nonneg _ _) (sum_ind_nonneg _ _))
    (Finset.mem_univ k))
  rcases h with ⟨w, hw, he⟩ | ⟨w, hw, hv⟩
  · have := mem_le_sum _ (fun w => indicator (w = (publicCoins pc k.val).1)) (fun _ _ => ind_nonneg _) w hw
    rw [ind_true he] at this
    linarith [sum_ind_nonneg (coordWin P a)
      (fun w => AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape k) w)]
  · have := mem_le_sum _ (fun w => indicator
      (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape k) w))
      (fun _ _ => ind_nonneg _) w hw
    rw [ind_true hv] at this
    linarith [sum_ind_nonneg (nonceWin P a) (fun w => w = (publicCoins pc k.val).1)]

theorem event_le_hits (v : PublicView) (dig : State) (R : List Bytes) (pc : PC50)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape), z.1 ∈ R) ≤
      (R.map (fun a => hitSum pivot g base words layout tower ext terminal queryPoint foldPoint
        v.publicInput.pubBytes.length a pc tape)).sum := by
  have hnn : ∀ a ∈ R, 0 ≤ hitSum pivot g base words layout tower ext terminal queryPoint foldPoint
      v.publicInput.pubBytes.length a pc tape := fun a _ => hitSum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _
  by_cases hE : ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape), z.1 ∈ R
  · obtain ⟨z, hz, hzR⟩ := hE
    rw [ind_true ⟨z, hz, hzR⟩]
    obtain ⟨k, hk⟩ := draw_cover pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape z hz
    have h1 := covered_hit pivot g base words layout tower ext terminal queryPoint foldPoint _ _ pc tape k hk
    have h2 := mem_le_sum R (fun a => hitSum pivot g base words layout tower ext terminal queryPoint foldPoint
      v.publicInput.pubBytes.length a pc tape) hnn z.1 hzR
    linarith
  · have : indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape), z.1 ∈ R) = 0 := by
      unfold indicator; rw [if_neg hE]
    rw [this]
    exact List.sum_nonneg (by intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hnn a ha)

/-- simFresh, raw form (the body of `SimPatchFresh` with `drawPatches` unfolded). -/
theorem simFresh_raw (wallet : Law PC50) (hN : NonceAtom wallet)
    (v : PublicView) (dig : State) (R : List Bytes) :
    expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint
        foldPoint earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R)) ≤
      R.length * epsPProved := by
  let SL := ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let P := v.publicInput.pubBytes.length
  let H := fun a (seed : ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) =>
    hitSum pivot g base words layout tower ext terminal queryPoint foldPoint P a seed.simCoins seed.publicTape
  have hnonce : ∀ (k : Fin PTOP.CallLawPivot.K) (w : State),
      expectation SL (fun seed => indicator (w = (publicCoins seed.simCoins k.val).1)) ≤ 1 / (2 : ℚ)^190 := by
    intro k w
    rw [ManySpend.PublicCampaign.seedLaw_sim pivot g base words layout tower ext terminal queryPoint foldPoint
      wallet (fun pc => indicator (w = (publicCoins pc k.val).1))]
    exact hN ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ w
  have hcoord : ∀ (k : Fin PTOP.CallLawPivot.K) (w : State),
      expectation SL (fun seed => indicator
        (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)) ≤
        2677 / (Fintype.card State : ℚ) := by
    intro k w
    rw [ManySpend.PublicCampaign.seedLaw_expectation]
    simp only [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal queryPoint
      foldPoint) _ k (fun s => indicator
        (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint s w)),
      expectation_const]
    exact seed_vals_bound pivot g base words layout tower ext terminal queryPoint foldPoint w
  have hH : ∀ a, expectation SL (H a) ≤ epsPProved := by
    intro a
    have e : expectation SL (H a) = ∑ k : Fin PTOP.CallLawPivot.K,
        (((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum +
         ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum) := by
      simp only [H, hitSum]
      rw [expectation_fin_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [ManySpend.FiniteLaw.expectation_add, expectation_list_sum, expectation_list_sum]
    rw [e]
    have hk : ∀ k : Fin PTOP.CallLawPivot.K,
        (((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum +
         ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum) ≤
        2 * (1 / (2 : ℚ)^190) + 5 * (2677 / (Fintype.card State : ℚ)) := by
      intro k
      have h1 := list_sum_le (nonceWin P a) _ _ (fun w _ => hnonce k w)
      have h2 := list_sum_le (coordWin P a) _ _ (fun w _ => hcoord k w)
      rw [nonceWin_length] at h1
      rw [coordWin_length] at h2
      push_cast at h1 h2
      linarith
    calc _ ≤ ∑ _k : Fin PTOP.CallLawPivot.K, (2 * (1 / (2 : ℚ)^190) + 5 * (2677 / (Fintype.card State : ℚ))) :=
          Finset.sum_le_sum (fun k _ => hk k)
      _ = epsPProved := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold epsPProved
          have hK : (PTOP.CallLawPivot.K : ℚ) = 8 := by norm_num [PTOP.CallLawPivot.K]
          rw [hK]
          ring
  calc expectation SL (fun seed => indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext
        terminal queryPoint foldPoint earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R))
      ≤ expectation SL (fun seed => (R.map (fun a => H a seed)).sum) :=
        ManySpend.FiniteLaw.expectation_mono SL _ _ (fun seed => event_le_hits pivot g base words layout tower ext terminal queryPoint
          foldPoint earlyGuard traceGuard guard4 v dig R seed.simCoins seed.publicTape)
    _ = (R.map (fun a => expectation SL (H a))).sum := expectation_list_sum SL R H
    _ ≤ R.length * epsPProved := list_sum_le R _ _ (fun a _ => hH a)

end Simulator

/-- |State| = 2^256, so epsPProved = 2^-186 + 40 * 2677 / 2^256 (about 2^-186). -/
theorem card_State : Fintype.card State = 2^256 := by
  simp [State, Fintype.card_fun]

theorem epsPProved_eq : epsPProved = 1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256 := by
  unfold epsPProved
  rw [card_State]
  push_cast
  ring

theorem epsPProved_le : epsPProved ≤ 1 / (2 : ℚ)^185 := by
  rw [epsPProved_eq]
  norm_num

end ManySpend.SimFresh
end

#print axioms ManySpend.SimFresh.average_coord
#print axioms ManySpend.SimFresh.dep_coord_bound
#print axioms ManySpend.SimFresh.card_replayTC
#print axioms ManySpend.SimFresh.card_publicTR
#print axioms ManySpend.SimFresh.nonceAtom_walletLaw
#print axioms ManySpend.SimFresh.seed_vals_bound
#print axioms ManySpend.SimFresh.simFresh_raw
#print axioms ManySpend.SimFresh.epsPProved_eq
#print axioms ManySpend.SimFresh.epsPProved_le
