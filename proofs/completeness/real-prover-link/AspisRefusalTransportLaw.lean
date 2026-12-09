import AspisRefusalTransportSamplers

/-! # Staged Adaptive Random-Oracle Transport Law for One Honest Attempt

Establishes the core adaptive random-oracle transport theorem for one honest attempt
(fixed payment, fixed masks `ready : Ready`):
1. `FreshPrefix` invariant and universal `lazyMean` row/query transport lemmas
   (`lazyMean_row_transport`, `lazyMean_row_skip`, `lazyMean_pairsCode5_transport`,
   `lazyMean_queryCode5_transport`).
2. Exact Fubini decomposition of `failFrac` on `AttemptChallenge` matching the chronological
   challenge order `lam, chi, alpha[0..9], t0, t1, gamma, kappa, alpha0, alpha1, queries`.
3. **General Event Transport (`postPrelude_event_transport_le`)**: for ANY event
   `B : AttemptChallenge → Prop` (fixed payment, fixed masks), over a uniformly random oracle,
   the probability that the attempt draws a challenge tuple `x` with `x ∈ B` is at most
   `transportC_pin3 * failFrac B + deltaColl_transcript M`,
   where `transportC_pin3 = cQ_pin3^14 * cE_pin3^4 ≤ 127/125`.
4. **Post-Prelude Refusal Transport (`postPrelude_refusal_transport_le`)**: including early
   refusal cuts (`.helperPole`, `.extraMask9`, `.equalCirclePoints`), `.queryExhausted`
   (`≤ 1 / 2^454`), and the real circle map (`circleSample4`, coupled to `Refused` via
   `Circle.failFrac_refusedReal_le_exact`).
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000

noncomputable section
open scoped BigOperators
open Finset

namespace AspisCPT.Law

local infix:25 " ≃ₑ " => _root_.Equiv

open FieldInstance54
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps AspisV8R19.OracleFiniteSupport
open AspisV8PairedCommitment
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open ManySpend.Quick
open AspisG34.Pin3
open AspisG34.Generic (failFrac)
open AspisCPT.Generic AspisCPT.Circle AspisCPT.Samplers

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. `FreshPrefix` and Universal Adaptive Row / Query Transport Lemmas -/

def FreshPrefix (s : State) (S : Finset Bytes) : Prop :=
  ∀ addr ∈ S, addr.take 32 ≠ bytes s ∧ addr.drop (addr.length - 32) ≠ bytes s

theorem freshPrefix_empty (s : State) : FreshPrefix s ∅ := by
  intro addr h; exact absurd h (Finset.notMem_empty _)

theorem freshPrefix_of_subset {s : State} {S₁ S₂ : Finset Bytes}
    (h : FreshPrefix s S₂) (hsub : S₁ ⊆ S₂) : FreshPrefix s S₁ :=
  fun addr ha => h addr (hsub ha)

theorem bytes_append_take32 (s : State) (rest : Bytes) :
    (bytes s ++ rest).take 32 = bytes s := by
  rw [List.take_append_of_le_length (by rw [bytes_length]), List.take_of_length_le (by rw [bytes_length])]

theorem bytes_append_suffix (p : Bytes) (s : State) :
    (p ++ bytes s).drop ((p ++ bytes s).length - 32) = bytes s := by
  rw [List.length_append, bytes_length, Nat.add_sub_cancel, List.drop_left]

theorem freshPrefix_table_none {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) {s : State} (hf : FreshPrefix s S)
    {addr : Bytes} (htake : addr.take 32 = bytes s) :
    t addr = none := by
  by_contra hne
  exact (hf addr (ht addr hne)).1 htake

theorem freshPrefix_table_none_suffix {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) {s : State} (hf : FreshPrefix s S)
    {addr : Bytes} (hsuf : addr.drop (addr.length - 32) = bytes s) :
    t addr = none := by
  by_contra hne
  exact (hf addr (ht addr hne)).2 hsuf

theorem openingStart_suffix (v : Fin 256) (s : State) :
    (OpeningFrame5.start v s).address.drop ((OpeningFrame5.start v s).address.length - 32) = bytes s := by
  change ((ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v]) ++ bytes s).drop _ = bytes s
  exact bytes_append_suffix _ s

private theorem filter_card_le_irrel {α : Type*} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {K : ℕ}
    (h : (@Finset.filter α p d₁ s).card ≤ K) :
    (@Finset.filter α p d₂ s).card ≤ K := by
  have heq : @Finset.filter α p d₂ s = @Finset.filter α p d₁ s :=
    @Finset.filter_congr_decidable α s p d₂ d₁
  rwa [heq]

private theorem suffix_collision_prob_le (S : Finset Bytes) :
    uMean (fun s : State => ind (∃ addr ∈ S, addr.drop (addr.length - 32) = bytes s)) ≤
      (S.card : ℚ) / (2 : ℚ) ^ 256 := by
  rw [uMean_ind_eq_card_div, state_card]
  have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [hpow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.drop (addr.length - 32) = bytes s)).image bytes ⊆
      S.image (fun addr => addr.drop (addr.length - 32)) := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨addr, had, heq⟩ := hs
    exact Finset.mem_image.mpr ⟨addr, had, heq⟩
  have hc : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.drop (addr.length - 32) = bytes s)).card ≤ S.card :=
    calc _ = ((Finset.univ.filter (fun s : State => ∃ addr ∈ S, addr.drop (addr.length - 32) = bytes s)).image bytes).card :=
            (Finset.card_image_of_injective _ bytes_injective).symm
      _ ≤ (S.image (fun addr => addr.drop (addr.length - 32))).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  exact_mod_cast filter_card_le_irrel Finset.univ _ hc

theorem semanticAbsorb_take32 (x : AspisRR.Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (AspisRR.Repaired.frameAddress x (.semantic s row tag p)).take 32 = bytes s := by
  change (bytes s ++ _).take 32 = bytes s
  exact bytes_append_take32 s _

theorem semanticAbsorb_len_ne_33 (x : AspisRR.Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (AspisRR.Repaired.frameAddress x (.semantic s row tag p)).length ≠ 33 := by
  change (bytes s ++ [0, AspisR1.RawTranscriptFrameBytes.label row] ++
    ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes p.length ++ p)).length ≠ 33
  simp only [List.length_append, bytes_length, List.length_cons, List.length_nil]
  omega

theorem openingAbsorb_take32 (s : State) (row : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s row p).address.take 32 = bytes s := by
  change ((bytes s ++ [0, _]) ++ _).take 32 = bytes s
  rw [List.append_assoc]
  exact bytes_append_take32 s _

theorem openingAbsorb_len_ne_33 (s : State) (row : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s row p).address.length ≠ 33 := by
  change ((bytes s ++ [0, _]) ++ le p.length 4 ++ p).length ≠ 33
  simp only [List.length_append, bytes_length, List.length_cons, List.length_nil]
  omega

theorem challengeInput_eq (s : State) :
    AspisRR.Fixed.challengeInput s = bytes s ++ [1] := rfl

theorem advanceInput_eq (s : State) :
    AspisRR.Fixed.advanceInput s = bytes s ++ [2] := rfl

theorem challengeInput_ne_advanceInput (a : State) :
    bytes a ++ [1] ≠ bytes a ++ [2] := by
  intro h
  have h1 := List.append_cancel_left h
  have h2 : (1 : Fin 256) = 2 := by simpa using h1
  exact absurd (congrArg Fin.val h2) (by decide)

theorem bytes_tag_len (a : State) (tag : Fin 256) : (bytes a ++ [tag]).length = 33 := by
  simp [bytes_length]

theorem bytes_tag_ne_of_len_ne_33 (a : State) (tag : Fin 256) {addr : Bytes} (h : addr.length ≠ 33) :
    bytes a ++ [tag] ≠ addr := by
  intro heq; exact h (heq ▸ bytes_tag_len a tag)

theorem lazyMean_ask_none {Q A O : Type} [Fintype A] [DecidableEq Q]
    (q : Q) (k : A → Program Q A O) (t : Table Q A) (obs : View Q A O → ℚ)
    (h : t q = none) :
    lazyMean (.ask q k) t obs =
      uMean (fun a => lazyMean (k a) (put t q a) (fun r => obs ((q, a) :: r.1, r.2))) := by
  simp only [lazyMean, h, uMean_eq_oracleMean]

/-- Generic fresh-ask bound: if querying a fresh address `addr` yields a continuation bounded
by `B` whenever the returned `State` has `FreshPrefix a (insert addr S)`, then the overall
`lazyMean` is at most `B + 2 * (|S| + 1) / 2^256`. -/
theorem lazyMean_fresh_ask_le {O : Type} (addr : Bytes) (k : State → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (ht : TableBounded t S) (hfresh : t addr = none)
    (obs : View Bytes State O → ℚ) (hobs1 : ∀ r, obs r ≤ 1)
    (B : ℚ) (hB0 : 0 ≤ B)
    (hk : ∀ a : State, FreshPrefix a (insert addr S) →
      lazyMean (k a) (put t addr a) (fun r => obs ((addr, a) :: r.1, r.2)) ≤ B) :
    lazyMean (.ask addr k) t obs ≤ B + ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
  rw [lazyMean_ask_none _ _ _ _ hfresh]
  have hpt : ∀ a : State,
      lazyMean (k a) (put t addr a) (fun r => obs ((addr, a) :: r.1, r.2)) ≤
        B + ind (¬ FreshPrefix a (insert addr S)) := by
    intro a
    by_cases hf : FreshPrefix a (insert addr S)
    · simp only [hf, not_true_eq_false, ind, ite_false, add_zero]
      exact hk a hf
    · simp only [hf, not_false_eq_true, ind, ite_true]
      have hle1 : lazyMean (k a) (put t addr a) (fun r => obs ((addr, a) :: r.1, r.2)) ≤ 1 := by
        calc _ ≤ lazyMean (k a) (put t addr a) (fun _ => 1) := lazyMean_mono _ _ (fun _ => hobs1 _)
          _ = 1 := lazyMean_const _ _ 1
      linarith
  have hcoll : uMean (fun a : State => ind (¬ FreshPrefix a (insert addr S))) ≤
      ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
    have himp : ∀ a : State, (¬ FreshPrefix a (insert addr S)) →
        (∃ x ∈ insert addr S, x.take 32 = bytes a) ∨
        (∃ x ∈ insert addr S, x.drop (x.length - 32) = bytes a) := by
      intro a hnf
      unfold FreshPrefix at hnf; push_neg at hnf
      obtain ⟨x, hx, h1⟩ := hnf
      by_cases ht1 : x.take 32 = bytes a
      · exact Or.inl ⟨x, hx, ht1⟩
      · exact Or.inr ⟨x, hx, h1 ht1⟩
    have hle_or : ∀ a : State, ind (¬ FreshPrefix a (insert addr S)) ≤
        ind (∃ x ∈ insert addr S, x.take 32 = bytes a) +
        ind (∃ x ∈ insert addr S, x.drop (x.length - 32) = bytes a) :=
      fun a => (ind_mono (himp a)).trans (ind_or_le _ _)
    have hcard_ins : ((insert addr S).card : ℚ) ≤ ((S.card + 1 : ℕ) : ℚ) := by
      exact_mod_cast Finset.card_insert_le addr S
    calc uMean (fun a : State => ind (¬ FreshPrefix a (insert addr S)))
        ≤ uMean (fun a => ind (∃ x ∈ insert addr S, x.take 32 = bytes a) +
            ind (∃ x ∈ insert addr S, x.drop (x.length - 32) = bytes a)) := uMean_mono hle_or
      _ = uMean (fun a => ind (∃ x ∈ insert addr S, x.take 32 = bytes a)) +
          uMean (fun a => ind (∃ x ∈ insert addr S, x.drop (x.length - 32) = bytes a)) := uMean_add _ _
      _ ≤ ((insert addr S).card : ℚ) / (2 : ℚ) ^ 256 + ((insert addr S).card : ℚ) / (2 : ℚ) ^ 256 :=
          add_le_add (prefix_collision_prob_le _) (suffix_collision_prob_le _)
      _ ≤ ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          push_cast at hcard_ins ⊢; linarith
  calc uMean (fun a : State => lazyMean (k a) (put t addr a) (fun r => obs ((addr, a) :: r.1, r.2)))
      ≤ uMean (fun a : State => B + ind (¬ FreshPrefix a (insert addr S))) := uMean_mono hpt
    _ = B + uMean (fun a : State => ind (¬ FreshPrefix a (insert addr S))) := by
          rw [uMean_add, uMean_const]
    _ ≤ B + ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := add_le_add le_rfl hcoll

/-- Count of `a : State` with `(bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S` is at most `S.card`. -/
private theorem card_bad_squeeze_advance_le (S : Finset Bytes) :
    (Finset.univ.filter (fun a : State => (bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S)).card ≤ S.card := by
  let S1 := Finset.univ.filter (fun a : State => (bytes a ++ [1]) ∈ S)
  let S2 := Finset.univ.filter (fun a : State => (bytes a ++ [2]) ∈ S)
  let T1 := S1.image (fun a => bytes a ++ [1])
  let T2 := S2.image (fun a => bytes a ++ [2])
  have hinj1 : Function.Injective (fun a : State => bytes a ++ [1]) :=
    fun a b h => bytes_injective (List.append_cancel_right h)
  have hinj2 : Function.Injective (fun a : State => bytes a ++ [2]) :=
    fun a b h => bytes_injective (List.append_cancel_right h)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨a, _, rfl⟩ := hx1
    obtain ⟨b, _, hb⟩ := hx2
    have hlena : (bytes a).length = 32 := bytes_length a
    have hlenb : (bytes b).length = 32 := bytes_length b
    have h32 := congrArg (fun l : Bytes => l[32]?) hb
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlena, hlenb] at h32
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h32
    exact absurd (congrArg Fin.val h32) (by decide)
  have hsub : T1 ∪ T2 ⊆ S := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · rw [Finset.mem_image] at h1
      obtain ⟨a, ha, rfl⟩ := h1
      rw [Finset.mem_filter] at ha
      exact ha.2
    · rw [Finset.mem_image] at h2
      obtain ⟨a, ha, rfl⟩ := h2
      rw [Finset.mem_filter] at ha
      exact ha.2
  have hunion : Finset.univ.filter (fun a : State => (bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S) =
      S1 ∪ S2 := by
    ext a; simp [S1, S2]
  calc (Finset.univ.filter (fun a : State => (bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S)).card
      = (S1 ∪ S2).card := by rw [hunion]
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ = T1.card + T2.card := by
          rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
    _ = (T1 ∪ T2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Universal One-Row Adaptive Transport Lemma**:
bounds a 3-ask transcript row (`absorb`, `squeeze`, `advance`) with decoder `dec : State → X`
having density ratio `cDec`, propagating `FreshPrefix` to the next state `c`. -/
theorem lazyMean_row_transport {X O : Type} [Fintype X] [Nonempty X]
    (absorbAddr : Bytes) (hlen : absorbAddr.length ≠ 33)
    (dec : State → X) (cDec : ℚ)
    (hdec : ∀ g : X → ℚ, (∀ y, 0 ≤ g y) → uMean (fun s : State => g (dec s)) ≤ cDec * uMean g)
    (cont : State → State → State → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (ht : TableBounded t S) (hfresh : t absorbAddr = none)
    (obs : View Bytes State O → ℚ) (hobs1 : ∀ r, obs r ≤ 1)
    (F : X → ℚ) (hF0 : ∀ y, 0 ≤ F y) (δ : ℚ) (hδ0 : 0 ≤ δ)
    (hcont : ∀ a b c : State,
      let t' := put (put (put t absorbAddr a) (bytes a ++ [1]) b) (bytes a ++ [2]) c
      let S' := insert (bytes a ++ [2]) (insert (bytes a ++ [1]) (insert absorbAddr S))
      FreshPrefix c S' →
        lazyMean (cont a b c) t'
          (fun r => obs ((absorbAddr, a) :: (bytes a ++ [1], b) :: (bytes a ++ [2], c) :: r.1, r.2)) ≤
          F (dec b) + δ) :
    lazyMean (.ask absorbAddr fun a =>
      .ask (bytes a ++ [1]) fun b =>
      .ask (bytes a ++ [2]) fun c => cont a b c) t obs ≤
      cDec * uMean F + δ + ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
  rw [lazyMean_ask_none _ _ _ _ hfresh]
  have hcDec0 : 0 ≤ cDec := by
    have h1 := hdec (fun _ => 1) (fun _ => zero_le_one)
    rw [@uMean_const State _ _ 1, @uMean_const X _ _ 1, mul_one] at h1
    linarith
  have hmeanF0 : 0 ≤ cDec * uMean F := mul_nonneg hcDec0 (uMean_nonneg hF0)
  have hpt : ∀ a : State,
      lazyMean (.ask (bytes a ++ [1]) fun b => .ask (bytes a ++ [2]) fun c => cont a b c)
        (put t absorbAddr a) (fun r => obs ((absorbAddr, a) :: r.1, r.2)) ≤
      (cDec * uMean F + δ + ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
        ind ((bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S) := by
    intro a
    by_cases hbad : (bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S
    · simp only [hbad, ind, ite_true]
      have hle1 : lazyMean (.ask (bytes a ++ [1]) fun b => .ask (bytes a ++ [2]) fun c => cont a b c)
          (put t absorbAddr a) (fun r => obs ((absorbAddr, a) :: r.1, r.2)) ≤ 1 :=
        (lazyMean_mono _ _ (fun _ => hobs1 _)).trans (le_of_eq (lazyMean_const _ _ 1))
      have hpos : (0 : ℚ) ≤ ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by positivity
      linarith
    · simp only [hbad, ind, ite_false, add_zero]
      push_neg at hbad
      have hne1 : bytes a ++ [1] ≠ absorbAddr := bytes_tag_ne_of_len_ne_33 a 1 hlen
      have hne2 : bytes a ++ [2] ≠ absorbAddr := bytes_tag_ne_of_len_ne_33 a 2 hlen
      have hne21 : bytes a ++ [2] ≠ bytes a ++ [1] := (challengeInput_ne_advanceInput a).symm
      have ht1 : put t absorbAddr a (bytes a ++ [1]) = none := by
        simp only [put, hne1, ite_false]
        by_contra hne; exact hbad.1 (ht _ hne)
      rw [lazyMean_ask_none _ _ _ _ ht1]
      have hb_le : ∀ b : State,
          lazyMean (.ask (bytes a ++ [2]) fun c => cont a b c)
            (put (put t absorbAddr a) (bytes a ++ [1]) b)
            (fun r => obs ((absorbAddr, a) :: (bytes a ++ [1], b) :: r.1, r.2)) ≤
          F (dec b) + δ + ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        intro b
        let t2 := put (put t absorbAddr a) (bytes a ++ [1]) b
        let S2 := insert (bytes a ++ [1]) (insert absorbAddr S)
        have ht2_bdd : TableBounded t2 S2 :=
          tableBounded_put (tableBounded_put ht absorbAddr a) (bytes a ++ [1]) b
        have ht2_fresh : t2 (bytes a ++ [2]) = none := by
          simp only [t2, put, hne21, hne2, ite_false]
          by_contra hne; exact hbad.2 (ht _ hne)
        have hstep := lazyMean_fresh_ask_le (bytes a ++ [2]) (cont a b) t2 S2 ht2_bdd ht2_fresh
          (fun r => obs ((absorbAddr, a) :: (bytes a ++ [1], b) :: r.1, r.2))
          (fun r => hobs1 _) (F (dec b) + δ) (add_nonneg (hF0 (dec b)) hδ0)
          (fun c hc => hcont a b c hc)
        refine hstep.trans ?_
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hc2 : S2.card ≤ S.card + 2 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        exact_mod_cast (show 2 * (S2.card + 1) ≤ 2 * (S.card + 3) by omega)
      have hm_b := uMean_mono (fun b : State =>
        (hb_le b).trans (le_of_eq (show F (dec b) + δ + ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256 =
          F (dec b) + (δ + ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256) by ring)))
      rw [uMean_add, uMean_const] at hm_b
      refine hm_b.trans ?_
      linarith [hdec F hF0]
  have hbad_prob : uMean (fun a : State => ind ((bytes a ++ [1]) ∈ S ∨ (bytes a ++ [2]) ∈ S)) ≤
      (S.card : ℚ) / (2 : ℚ) ^ 256 := by
    rw [uMean_ind_eq_card_div, state_card]
    have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
    rw [hpow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast filter_card_le_irrel Finset.univ _ (card_bad_squeeze_advance_le S)) (by positivity)
  have hm_a := uMean_mono hpt
  rw [uMean_add, uMean_const] at hm_a
  refine hm_a.trans ?_
  have heq : (cDec * uMean F + δ + ((2 * (S.card + 3) : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
      (S.card : ℚ) / (2 : ℚ) ^ 256 =
      cDec * uMean F + δ + ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
    push_cast; ring
  linarith

private theorem program_bind_assoc {Q A X Y Z : Type} (p : Program Q A X)
    (f : X → Program Q A Y) (g : Y → Program Q A Z) :
    AspisV8R19.OracleProgramOps.bind (AspisV8R19.OracleProgramOps.bind p f) g =
      AspisV8R19.OracleProgramOps.bind p (fun x => AspisV8R19.OracleProgramOps.bind (f x) g) := by
  induction p with
  | done x => rfl
  | ask q k ih => simp only [AspisV8R19.OracleProgramOps.bind]; congr; funext a; exact ih a

/-- Constant-bound special case of `lazyMean_row_transport` (used for rows `2..14`, `later`). -/
theorem lazyMean_row_skip {O : Type}
    (absorbAddr : Bytes) (hlen : absorbAddr.length ≠ 33)
    (cont : State → State → State → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (ht : TableBounded t S) (hfresh : t absorbAddr = none)
    (obs : View Bytes State O → ℚ) (hobs1 : ∀ r, obs r ≤ 1)
    (B : ℚ) (hB0 : 0 ≤ B)
    (hcont : ∀ a b c : State,
      let t' := put (put (put t absorbAddr a) (bytes a ++ [1]) b) (bytes a ++ [2]) c
      let S' := insert (bytes a ++ [2]) (insert (bytes a ++ [1]) (insert absorbAddr S))
      FreshPrefix c S' →
        lazyMean (cont a b c) t'
          (fun r => obs ((absorbAddr, a) :: (bytes a ++ [1], b) :: (bytes a ++ [2], c) :: r.1, r.2)) ≤ B) :
    lazyMean (.ask absorbAddr fun a =>
      .ask (bytes a ++ [1]) fun b =>
      .ask (bytes a ++ [2]) fun c => cont a b c) t obs ≤
      B + ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
  have h := lazyMean_row_transport (X := Unit) absorbAddr hlen (fun _ => ()) 1
    (fun g _ => by
      have hg : ∀ u : Unit, g u = g () := fun u => congrArg g (Subsingleton.elim _ _)
      rw [uMean_congr hg, uMean_const, uMean_const, one_mul])
    cont t S ht hfresh obs hobs1 (fun _ => B) (fun _ => hB0) 0 le_rfl
    (fun a b c hf => by simpa using hcont a b c hf)
  simpa [uMean_const] using h

/-- Inductive transport for `pairsCode5 n q0` (8 squeeze/advance pairs of Row 31):
if `q0` has `FreshPrefix q0 S`, then the `n` squeeze blocks are independent uniform `State`s
except with collision probability `≤ (n * (2 * S.card + 4 * n)) / 2^256`. -/
theorem lazyMean_pairsCode5_transport {O : Type} :
    ∀ (n : ℕ) (q0 : State) (cont : List Pair5 → Program Bytes State O)
      (t : Table Bytes State) (S : Finset Bytes)
      (ht : TableBounded t S) (hf0 : FreshPrefix q0 S)
      (obs : View Bytes State O → ℚ) (hobs1 : ∀ r, obs r ≤ 1)
      (G : (Fin n → State) → ℚ) (hG0 : ∀ bs, 0 ≤ G bs) (δ : ℚ) (hδ0 : 0 ≤ δ),
      (∀ (ps : List Pair5) (hps : ps.length = n) (bs : Fin n → State)
         (_hbs : ∀ j : Fin n, (ps[j.val]'(by omega)).squeezed = bs j)
         (t' : Table Bytes State) (S' : Finset Bytes),
         TableBounded t' S' → S'.card ≤ S.card + 2 * n →
           lazyMean (cont ps) t' (fun r => obs (ps.flatMap Pair5.reads ++ r.1, r.2)) ≤
             G bs + δ) →
      lazyMean (bind (pairsCode5 n q0) cont) t obs ≤
        uMean G + δ + ((n * (2 * S.card + 4 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  | 0, q0, cont, t, S, ht, _, obs, _, G, _, δ, _, hcont => by
    simp only [pairsCode5, AspisV8R19.OracleProgramOps.bind, lazyMean]
    haveI : Unique (Fin 0 → State) := inferInstance
    let b0 : Fin 0 → State := fun i => Fin.elim0 i
    have hGeq : uMean G = G b0 := by
      have : ∀ bs : Fin 0 → State, G bs = G b0 := fun bs => congrArg G (Subsingleton.elim _ _)
      rw [uMean_congr this, uMean_const]
    have h0 := hcont [] rfl b0 (fun j => Fin.elim0 j) t S ht (by simp)
    simpa [hGeq] using h0
  | n + 1, q0, cont, t, S, ht, hf0, obs, hobs1, G, hG0, δ, hδ0, hcont => by
    simp only [pairsCode5, program_bind_assoc, AspisV8R19.OracleProgramOps.bind]
    have hsq_fresh : t (OpeningFrame5.squeeze q0).address = none :=
      freshPrefix_table_none ht hf0 (bytes_append_take32 q0 [1])
    have hadv_fresh : ∀ u : State, put t (OpeningFrame5.squeeze q0).address u
        (OpeningFrame5.advance q0).address = none := by
      intro u
      have hne : (OpeningFrame5.advance q0).address ≠ (OpeningFrame5.squeeze q0).address :=
        (challengeInput_ne_advanceInput q0).symm
      simp only [put, hne, ite_false]
      exact freshPrefix_table_none ht hf0 (bytes_append_take32 q0 [2])
    let eS : (State × (Fin n → State)) ≃ₑ (Fin (n + 1) → State) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, b⟩ => by apply Prod.ext; simp; funext i; simp
        right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← uMean_equiv eS G, uMean_prod (fun u rest => G (eS (u, rest)))]
    rw [lazyMean_ask_none _ _ _ _ hsq_fresh]
    have hstep_u : ∀ u : State,
        lazyMean (.ask (OpeningFrame5.advance q0).address fun v =>
          bind (pairsCode5 n v) fun ps => cont (⟨q0, u, v⟩ :: ps))
          (put t (OpeningFrame5.squeeze q0).address u)
          (fun r => obs (((OpeningFrame5.squeeze q0).address, u) :: r.1, r.2)) ≤
        uMean (fun rest : Fin n → State => G (eS (u, rest))) + δ +
          (((n + 1) * (2 * S.card + 4 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
      intro u
      let t1 := put t (OpeningFrame5.squeeze q0).address u
      let S1 := insert (OpeningFrame5.squeeze q0).address S
      have ht1 : TableBounded t1 S1 := tableBounded_put ht _ u
      let B_inner : ℚ := uMean (fun rest : Fin n → State => G (eS (u, rest))) + δ +
        ((n * (2 * (S.card + 2) + 4 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
      have hB0 : 0 ≤ B_inner := by
        have h1 : 0 ≤ uMean (fun rest => G (eS (u, rest))) := uMean_nonneg (fun rest => hG0 _)
        positivity
      have hfask := lazyMean_fresh_ask_le (OpeningFrame5.advance q0).address
        (fun v => bind (pairsCode5 n v) fun ps => cont (⟨q0, u, v⟩ :: ps))
        t1 S1 ht1 (hadv_fresh u)
        (fun r => obs (((OpeningFrame5.squeeze q0).address, u) :: r.1, r.2))
        (fun r => hobs1 _) B_inner hB0
        (fun v hfv => by
          let t2 := put t1 (OpeningFrame5.advance q0).address v
          let S2 := insert (OpeningFrame5.advance q0).address S1
          have ht2 : TableBounded t2 S2 := tableBounded_put ht1 _ v
          have hS2_card : S2.card ≤ S.card + 2 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          have hind := lazyMean_pairsCode5_transport n v (fun ps => cont (⟨q0, u, v⟩ :: ps))
            t2 S2 ht2 hfv
            (fun r => obs (((OpeningFrame5.squeeze q0).address, u) ::
                           ((OpeningFrame5.advance q0).address, v) :: r.1, r.2))
            (fun r => hobs1 _)
            (fun rest => G (eS (u, rest))) (fun rest => hG0 _) δ hδ0
            (fun ps hps rest hrest t' S' ht' hS' => by
              have hlen' : (⟨q0, u, v⟩ :: ps).length = n + 1 := by simp [hps]
              have hbs' : ∀ j : Fin (n + 1),
                  ((⟨q0, u, v⟩ :: ps)[j.val]'(by omega)).squeezed = eS (u, rest) j := by
                intro j
                refine Fin.cases ?_ ?_ j
                · simp [eS]
                · intro j'; simp only [List.getElem_cons_succ, eS, Equiv.coe_fn_mk, Fin.cases_succ]
                  exact hrest j'
              have hS'_le : S'.card ≤ S.card + 2 * (n + 1) := by omega
              have hc := hcont (⟨q0, u, v⟩ :: ps) hlen' (eS (u, rest)) hbs' t' S' ht' hS'_le
              simpa [Pair5.reads, List.flatMap_cons] using hc)
          refine hind.trans ?_
          apply add_le_add le_rfl
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : n * (2 * S2.card + 4 * n) ≤ n * (2 * (S.card + 2) + 4 * n) :=
            Nat.mul_le_mul_left n (by omega)
          exact_mod_cast this)
      refine hfask.trans ?_
      have hS1_card : S1.card ≤ S.card + 1 := Finset.card_insert_le _ _
      have hnum : (n * (2 * (S.card + 2) + 4 * n) + 2 * (S1.card + 1) : ℕ) ≤
          (n + 1) * (2 * S.card + 4 * (n + 1)) := by
        have h1 : n * (2 * (S.card + 2) + 4 * n) + 2 * (S.card + 2) =
            (n + 1) * (2 * S.card + 4) + 4 * n * n := by ring
        have h2 : (n + 1) * (2 * S.card + 4 * (n + 1)) =
            (n + 1) * (2 * S.card + 4) + 4 * n * (n + 1) := by ring
        have h3 : 4 * n * n ≤ 4 * n * (n + 1) := Nat.mul_le_mul_left (4 * n) (Nat.le_succ n)
        omega
      have hnumQ : ((n * (2 * (S.card + 2) + 4 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
          ((2 * (S1.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
          (((n + 1) * (2 * S.card + 4 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        rw [← add_div, ← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      dsimp only [B_inner] at hfask ⊢
      linarith
    refine (uMean_mono (fun u : State =>
      (hstep_u u).trans (le_of_eq (show uMean (fun rest : Fin n → State => G (eS (u, rest))) + δ +
        (((n + 1) * (2 * S.card + 4 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 =
        uMean (fun rest : Fin n → State => G (eS (u, rest))) +
        (δ + (((n + 1) * (2 * S.card + 4 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256) by ring)))).trans ?_
    rw [uMean_add, uMean_const]
    exact le_of_eq (by ring)

/-- **Row 31 Query-Scan Transport Lemma (`queryCode5`)**:
combining `absorb 31`, `lazyMean_pairsCode5_transport`, `queryScan_exhaustion_bound_blocks`
(`≤ 1 / 2^454`), and `queryScan_transport_blocks` (`c = 1`).
When `countExhaust = true`, `.exhausted` contributes `1` (adding `+ 1 / 2^454`);
when `countExhaust = false`, `.exhausted` contributes `0` (pure `AttemptChallenge` event bound). -/
theorem lazyMean_queryCode5_transport {O : Type}
    (s : State) (p : Bytes) (cont : QueryReceipt5 → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes)
    (ht : TableBounded t S) (hfs : FreshPrefix s S)
    (obs : View Bytes State O → ℚ) (hobs1 : ∀ r, obs r ≤ 1)
    (F : (Fin 22 ↪ Fin (4 * 65536)) → ℚ) (hF0 : ∀ q, 0 ≤ F q)
    (countExhaust : Bool) (δ : ℚ) (hδ0 : 0 ≤ δ)
    (hcont : ∀ (q : QueryReceipt5) (t' : Table Bytes State) (S' : Finset Bytes),
      TableBounded t' S' → S'.card ≤ S.card + 17 →
      q.pairs.length = 8 →
      match q.outcome with
      | .exhausted _ =>
          lazyMean (cont q) t' (fun r => obs (q.reads ++ r.1, r.2)) ≤
            if countExhaust then 1 else 0
      | .accepted pos _ =>
          ∀ (qEmb : Fin 22 ↪ Fin (4 * 65536)),
            pos = List.ofFn (fun i : Fin 22 => (qEmb i).val) →
            lazyMean (cont q) t' (fun r => obs (q.reads ++ r.1, r.2)) ≤ F qEmb + δ) :
    lazyMean (bind (queryCode5 s p) cont) t obs ≤
      uMean F + δ + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
        ((18 * S.card + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
  simp only [queryCode5, program_bind_assoc, AspisV8R19.OracleProgramOps.bind]
  have habs_fresh : t (OpeningFrame5.absorb s 31 p).address = none :=
    freshPrefix_table_none ht hfs (openingAbsorb_take32 s 31 p)
  let B_after : ℚ := uMean F + δ + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
    ((8 * (2 * (S.card + 1) + 32) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  have hB0 : 0 ≤ B_after := by
    have h1 : 0 ≤ uMean F := uMean_nonneg hF0
    have h2 : (0 : ℚ) ≤ if countExhaust then 1 / (2 : ℚ) ^ 454 else 0 := by
      cases countExhaust <;> positivity
    positivity
  have h1 := lazyMean_fresh_ask_le (OpeningFrame5.absorb s 31 p).address
    (fun u => bind (pairsCode5 8 u) fun ps => cont ⟨s, p, u, ps⟩)
    t S ht habs_fresh obs hobs1 B_after hB0 (fun u hfu => by
      let t1 := put t (OpeningFrame5.absorb s 31 p).address u
      let S1 := insert (OpeningFrame5.absorb s 31 p).address S
      have ht1 : TableBounded t1 S1 := tableBounded_put ht _ u
      let G : (Fin 8 → State) → ℚ := fun bs =>
        match scanEmbed (m := 22) (words64OfBlocks bs) with
        | none => if countExhaust then 1 else 0
        | some qEmb => F qEmb
      have hG0 : ∀ bs, 0 ≤ G bs := by
        intro bs; dsimp only [G]
        cases scanEmbed (m := 22) (words64OfBlocks bs) with
        | none => cases countExhaust <;> norm_num
        | some qEmb => exact hF0 qEmb
      have hpairs := lazyMean_pairsCode5_transport 8 u (fun ps => cont ⟨s, p, u, ps⟩)
        t1 S1 ht1 hfu
        (fun r => obs (((OpeningFrame5.absorb s 31 p).address, u) :: r.1, r.2))
        (fun r => hobs1 _) G hG0 δ hδ0
        (fun ps hps bs hbs t' S' ht' hS' => by
          have hS1c : S1.card ≤ S.card + 1 := Finset.card_insert_le _ _
          have hS'17 : S'.card ≤ S.card + 17 := by omega
          have hc := hcont ⟨s, p, u, ps⟩ t' S' ht' hS'17 hps
          have hflat := flatMap_queryWords5_eq ps hps bs hbs
          have hsp := scanPairs5_positions_eq ps [] u
          have hmap_scan : scanDistinct 22 (ps.flatMap (fun p => queryWords5 p.squeezed)) [] =
              (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) []).map Fin.val := by
            rw [hflat]
            simpa using scanDistinct_map_inj 22 Fin.val Fin.val_injective
              (List.ofFn (words64OfBlocks bs)) []
          have hlen_scan : (scanDistinct 22 (ps.flatMap (fun p => queryWords5 p.squeezed)) []).length =
              (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) []).length := by
            rw [hmap_scan, List.length_map]
          change lazyMean (cont ⟨s, p, u, ps⟩) t'
              (fun r => obs ((⟨s, p, u, ps⟩ : QueryReceipt5).reads ++ r.1, r.2)) ≤ G bs + δ
          dsimp only [QueryReceipt5.outcome] at hc
          cases hout : scanPairs5 ps [] u with
          | exhausted pos =>
            rw [hout] at hc hsp
            simp only at hsp
            have hne22 : (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) []).length ≠ 22 := by
              rw [← hlen_scan]
              intro h22
              have := hsp.2.mpr h22
              simp at this
            have hnone : scanEmbed (m := 22) (words64OfBlocks bs) = none := by
              unfold scanEmbed; rw [dif_neg hne22]
            dsimp only [G]; rw [hnone]
            exact hc.trans (le_add_of_nonneg_right hδ0)
          | accepted pos sel =>
            rw [hout] at hc hsp
            simp only at hsp
            have h22 : (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) []).length = 22 := by
              rw [← hlen_scan]; exact hsp.2.mp trivial
            let qEmb : Fin 22 ↪ Fin (4 * 65536) :=
              { toFun := fun i => (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) [])[i.val]'(by omega)
                inj' := fun i j hij => by
                  apply Fin.ext
                  exact (List.Nodup.getElem_inj_iff
                    (scanDistinct_nodup 22 (List.ofFn (words64OfBlocks bs)) [] List.nodup_nil)).mp hij }
            have hsome : scanEmbed (m := 22) (words64OfBlocks bs) = some qEmb := by
              unfold scanEmbed; rw [dif_pos h22]
            have hpos_eq : pos = List.ofFn (fun i : Fin 22 => (qEmb i).val) := by
              rw [hsp.1, hmap_scan]
              apply List.ext_getElem
              · rw [List.length_map, h22, List.length_ofFn]
              · intro i h1 h2
                rw [List.getElem_map, List.getElem_ofFn]
                rfl
            dsimp only [G]; rw [hsome]
            exact hc qEmb hpos_eq)
      have hG_bound : uMean G ≤ uMean F + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) := by
        have hsplit : ∀ bs : Fin 8 → State,
            G bs = (match scanEmbed (m := 22) (words64OfBlocks bs) with
                    | none => 0
                    | some qEmb => F qEmb) +
                   (if countExhaust then ind (scanEmbed (m := 22) (words64OfBlocks bs) = none) else 0) := by
          intro bs; dsimp only [G]
          cases scanEmbed (m := 22) (words64OfBlocks bs) with
          | none => cases countExhaust <;> simp [ind]
          | some qEmb => cases countExhaust <;> simp [ind]
        rw [uMean_congr hsplit, uMean_add]
        refine add_le_add ?_ ?_
        · refine le_trans (le_of_eq (uMean_congr (fun bs => ?_))) (queryScan_transport_blocks F hF0)
          cases scanEmbed (m := 22) (words64OfBlocks bs) <;> rfl
        · cases countExhaust
          · simp only [Bool.false_eq_true, ↓reduceIte, uMean_const]; exact le_rfl
          · simp only [↓reduceIte]; exact queryScan_exhaustion_bound_blocks
      have hS1c : S1.card ≤ S.card + 1 := Finset.card_insert_le _ _
      have hcoll : ((8 * (2 * S1.card + 4 * 8) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
          ((8 * (2 * (S.card + 1) + 32) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.mul_le_mul_left 8 (by omega)
      calc lazyMean (bind (pairsCode5 8 u) fun ps => cont ⟨s, p, u, ps⟩) t1
              (fun r => obs (((OpeningFrame5.absorb s 31 p).address, u) :: r.1, r.2))
          ≤ uMean G + δ + ((8 * (2 * S1.card + 4 * 8) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := hpairs
        _ ≤ (uMean F + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0)) + δ +
              ((8 * (2 * (S.card + 1) + 32) : ℕ) : ℚ) / (2 : ℚ) ^ 256 :=
            add_le_add (add_le_add hG_bound le_rfl) hcoll
        _ = B_after := by dsimp only [B_after]; ring)
  refine h1.trans ?_
  have hnum : (8 * (2 * (S.card + 1) + 32) + 2 * (S.card + 1) : ℕ) = 18 * S.card + 274 := by ring
  have hsum : ((8 * (2 * (S.card + 1) + 32) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
      ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 = ((18 * S.card + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
    rw [← add_div, ← Nat.cast_add, hnum]
  dsimp only [B_after]
  rw [add_assoc (uMean F + δ + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0)), hsum]

/-! ## 2. Exact Fubini Decomposition of `failFrac` on `AttemptChallenge` -/

theorem uMean_ind_eq_failFrac {α : Type*} [Fintype α] (P : α → Prop) :
    uMean (fun x : α => ind (P x)) = (failFrac P : ℚ) := by
  rw [uMean_ind_eq_card_div, failFrac_eq_filter_card]
  push_cast
  rfl

/-- Peeling `uMean` over `Fin n → QM31` one coordinate at a time (for the 10 sumcheck rounds). -/
def snocFin {n : ℕ} (v : Fin n → QM31) (a : QM31) : Fin (n + 1) → QM31 :=
  Fin.snoc v a

theorem uMean_fin_succ_snoc {n : ℕ} (f : (Fin (n + 1) → QM31) → ℚ) :
    uMean f = uMean (fun v : Fin n → QM31 => uMean (fun a : QM31 => f (Fin.snoc v a))) := by
  let e : ((Fin n → QM31) × QM31) ≃ₑ (Fin (n + 1) → QM31) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨v, a⟩ => by
        apply Prod.ext
        · funext i; simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
      right_inv := fun w => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc, Fin.init] }
  rw [← uMean_equiv e f]
  dsimp only [e, Equiv.coe_fn_mk]
  exact uMean_prod (fun v a => f (Fin.snoc v a))

theorem uMean_fin_succ_cons {n : ℕ} (f : (Fin (n + 1) → QM31) → ℚ) :
    uMean f = uMean (fun a : QM31 => uMean (fun v : Fin n → QM31 => f (Fin.cons a v))) := by
  let e : (QM31 × (Fin n → QM31)) ≃ₑ (Fin (n + 1) → QM31) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, Fin.tail w)
      left_inv := fun ⟨a, v⟩ => by
        apply Prod.ext
        · simp
        · funext i; simp [Fin.tail]
      right_inv := fun w => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
  rw [← uMean_equiv e f]
  dsimp only [e, Equiv.coe_fn_mk]
  exact uMean_prod (fun a v => f (Fin.cons a v))

/-- Right-associated flat equivalence for `AttemptChallenge` matching chronological order. -/
private def attemptRightEquiv :
    AttemptChallenge ≃ₑ
      (QM31 × QM31 × (Fin 10 → QM31) × QM31 × QM31 × WideE × WideE × WideE × WideE ×
        (Fin 22 ↪ Fin (4 * 65536))) where
  toFun x := (x.lam, x.chi, x.alpha, x.t0, x.t1, x.gamma, x.kappa, x.alpha0, x.alpha1, x.queries)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _, _, _, _⟩; rfl

private theorem uMean_prod_eq {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    uMean f = uMean (fun a => uMean (fun b => f (a, b))) :=
  uMean_prod (fun a b => f (a, b))

/-- Full chronological Fubini identity on `AttemptChallenge`:
`lam → chi → alpha → t0 → t1 → gamma → kappa → alpha0 → alpha1 → queries`. -/
theorem uMean_attemptChallenge_fubini (f : AttemptChallenge → ℚ) :
    uMean f =
      uMean fun lam : QM31 =>
      uMean fun chi : QM31 =>
      uMean fun alpha : Fin 10 → QM31 =>
      uMean fun t0 : QM31 =>
      uMean fun t1 : QM31 =>
      uMean fun gamma : WideE =>
      uMean fun kappa : WideE =>
      uMean fun alpha0 : WideE =>
      uMean fun alpha1 : WideE =>
      uMean fun queries : Fin 22 ↪ Fin (4 * 65536) =>
        f ⟨lam, chi, alpha, t0, t1, gamma, kappa, alpha0, alpha1, queries⟩ := by
  rw [← uMean_equiv attemptRightEquiv.symm f]
  simp only [uMean_prod_eq]
  rfl

/-! ## 3. General Staged Post-Prelude Adaptive Transport Theorem (Fixed Masks, Any Set `B`) -/

/-- The post-prelude transcript stages of one honest attempt (fixed payment, fixed masks `ready`),
with `c2Code3` and `foldedTreeCode6` already placed before the `advance` reads they do not use
(which is exact under `eval H` by `lazyMean_outcome_eq_of_eval_eq`).
Parameter `onDone` observes the drawn `AttemptChallenge` tuple when the attempt reaches row 31
without `.queryExhausted`, and `onEarly` classifies early cuts (`.helperPole`, `.extraMask9`,
`.equalCirclePoints`, `.queryExhausted`, or terminal cuts). -/
def sumcheckStaged {C O : Type} (a : Arith4 C) (columns : C) (sem : PVSim.Semantic.Success)
    (x : AspisRR.Public)
    (onCut : SumCut4 → List Q4 → State → Program Bytes State O)
    (onDone : Cursor4 → Program Bytes State O) :
    ∀ (n r : ℕ), Cursor4 → Program Bytes State O
  | 0, _, c =>
      if a.terminalOk columns sem c.alpha c.running then onDone c
      else onCut .terminal c.alpha c.state
  | n + 1, r, c =>
      let v := roundPolynomial4 a columns c r
      if a.boundaryOk v c.running then
        .ask (AspisRR.Repaired.frameAddress x (.semantic c.state (15 + r) 2 (a.encodeRound v).1)) fun a0 =>
        .ask (bytes a0 ++ [1]) fun b0 =>
        .ask (bytes a0 ++ [2]) fun c0 =>
        let z : Row4 := ⟨c.state, 15 + r, 2, (a.encodeRound v).1, a0, b0, c0⟩
        if a.extraMaskOk r (c.alpha ++ [z.challenge]) then
          sumcheckStaged a columns sem x onCut onDone n (r + 1) (acceptedRound4 a c v z)
        else
          onCut (.extraMask r) (c.alpha ++ [z.challenge]) c0
      else onCut (.boundary r) c.alpha c.state

/-- Inductive adaptive transport across `n` remaining sumcheck rounds (`cQ_pin3 ^ n`),
for outcome-only observable `obs : O → ℚ`.
Handles BOTH early refusal cuts (`.extraMask`) and terminal cuts (`.boundary`, `.terminal`). -/
theorem lazyMean_sumcheckStaged_transport {C O : Type}
    (a : Arith4 C) (columns : C) (sem : PVSim.Semantic.Success) (x : AspisRR.Public)
    (onCut : SumCut4 → List Q4 → State → Program Bytes State O)
    (onDone : Cursor4 → Program Bytes State O)
    (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1) :
    ∀ (n r : ℕ) (c : Cursor4)
      (t : Table Bytes State) (S : Finset Bytes)
      (ht : TableBounded t S) (hfc : FreshPrefix c.state S)
      (F : (Fin n → QM31) → ℚ) (hF0 : ∀ v, 0 ≤ F v) (δ : ℚ) (hδ0 : 0 ≤ δ),
      (∀ (r' : ℕ) (al : List Q4) (st : State) (t' : Table Bytes State),
        lazyMean (onCut (.boundary r') al st) t' (fun v => obs v.2) ≤ 0) →
      (∀ (al : List Q4) (st : State) (t' : Table Bytes State),
        lazyMean (onCut .terminal al st) t' (fun v => obs v.2) ≤ 0) →
      (∀ (j : ℕ) (hj : j < n) (pfx : Fin (j + 1) → QM31) (st : State)
         (t' : Table Bytes State),
         a.extraMaskOk (r + j) (c.alpha ++ List.ofFn (fun i : Fin (j + 1) => realRep.symm (pfx i))) = false →
         lazyMean (onCut (.extraMask (r + j))
           (c.alpha ++ List.ofFn (fun i : Fin (j + 1) => realRep.symm (pfx i))) st) t' (fun v => obs v.2) ≤
           uMean (fun rest : Fin (n - (j + 1)) → QM31 =>
             F (fun idx : Fin n =>
               if h : idx.val < j + 1 then pfx ⟨idx.val, h⟩
               else rest ⟨idx.val - (j + 1), by omega⟩))) →
      (∀ (c_end : Cursor4) (w : Fin n → QM31)
         (t' : Table Bytes State) (S' : Finset Bytes),
         TableBounded t' S' → S'.card ≤ S.card + 3 * n → FreshPrefix c_end.state S' →
         c_end.alpha = c.alpha ++ List.ofFn (fun i : Fin n => realRep.symm (w i)) →
         lazyMean (onDone c_end) t' (fun v => obs v.2) ≤ F w + δ) →
      lazyMean (sumcheckStaged a columns sem x onCut onDone n r c) t (fun v => obs v.2) ≤
        cQ_pin3 ^ n * uMean F + δ +
          ((n * (3 * S.card + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  | 0, r, c, t, S, ht, hfc, F, hF0, δ, hδ0, _hbnd, hterm, _hcut, hdone => by
    simp only [sumcheckStaged, pow_zero, one_mul, zero_mul, Nat.cast_zero, zero_div, add_zero]
    haveI : Unique (Fin 0 → QM31) := inferInstance
    let w0 : Fin 0 → QM31 := fun i => Fin.elim0 i
    have hFeq : uMean F = F w0 := by
      have : ∀ w : Fin 0 → QM31, F w = F w0 := fun w => congrArg F (Subsingleton.elim _ _)
      rw [uMean_congr this, uMean_const]
    split_ifs
    · rw [hFeq]
      exact hdone c w0 t S ht (by simp) hfc (by simp)
    · have h0 := hterm c.alpha c.state t
      have hnn : 0 ≤ uMean F + δ := add_nonneg (uMean_nonneg hF0) hδ0
      linarith
  | n + 1, r, c, t, S, ht, hfc, F, hF0, δ, hδ0, hbnd, hterm, hcut, hdone => by
    simp only [sumcheckStaged]
    split_ifs with hok
    · let absorbAddr := AspisRR.Repaired.frameAddress x
        (.semantic c.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a columns c r)).1)
      have habs_fresh : t absorbAddr = none :=
        freshPrefix_table_none ht hfc (semanticAbsorb_take32 x c.state (15 + r) 2 _)
      have habs_len : absorbAddr.length ≠ 33 := semanticAbsorb_len_ne_33 x c.state (15 + r) 2 _
      let F_head : QM31 → ℚ := fun q0 =>
        cQ_pin3 ^ n * uMean (fun rest : Fin n → QM31 => F (Fin.cons (α := fun _ => QM31) q0 rest))
      have hF_head0 : ∀ q0, 0 ≤ F_head q0 := fun q0 =>
        mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) n) (uMean_nonneg (fun _ => hF0 _))
      let δ_tail : ℚ := δ + ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
      have hδ_tail0 : 0 ≤ δ_tail := by positivity
      have hrow := lazyMean_row_transport absorbAddr habs_len
        (fun s => realRep (PVSim.Semantic.sample s)) cQ_pin3 qm31_sample_transport
        (fun a0 b0 c0 =>
          let z : Row4 := ⟨c.state, 15 + r, 2, (a.encodeRound (roundPolynomial4 a columns c r)).1, a0, b0, c0⟩
          if a.extraMaskOk r (c.alpha ++ [z.challenge]) then
            sumcheckStaged a columns sem x onCut onDone n (r + 1)
              (acceptedRound4 a c (roundPolynomial4 a columns c r) z)
          else onCut (.extraMask r) (c.alpha ++ [z.challenge]) c0)
        t S ht habs_fresh (fun v => obs v.2) (fun v => hobs1 v.2) F_head hF_head0 δ_tail hδ_tail0
        (fun a0 b0 c0 hfc0 => by
          let z : Row4 := ⟨c.state, 15 + r, 2, (a.encodeRound (roundPolynomial4 a columns c r)).1, a0, b0, c0⟩
          let t' := put (put (put t absorbAddr a0) (bytes a0 ++ [1]) b0) (bytes a0 ++ [2]) c0
          let S' := insert (bytes a0 ++ [2]) (insert (bytes a0 ++ [1]) (insert absorbAddr S))
          have ht' : TableBounded t' S' :=
            tableBounded_put (tableBounded_put (tableBounded_put ht absorbAddr a0) _ b0) _ c0
          have hS'card : S'.card ≤ S.card + 3 :=
            (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
          let q0 : QM31 := realRep (PVSim.Semantic.sample b0)
          have hz_chal : z.challenge = realRep.symm q0 := by
            change PVSim.Semantic.sample b0 = realRep.symm (realRep (PVSim.Semantic.sample b0))
            exact (realRep.symm_apply_apply _).symm
          dsimp only
          split_ifs with hem
          · have hind := lazyMean_sumcheckStaged_transport a columns sem x onCut onDone obs hobs1 n (r + 1)
              (acceptedRound4 a c (roundPolynomial4 a columns c r) z)
              t' S' ht' hfc0
              (fun rest => F (Fin.cons (α := fun _ => QM31) q0 rest)) (fun _ => hF0 _) δ hδ0
              hbnd hterm
              (fun j hj pfx st t'' hem'' => by
                have hj' : j + 1 < n + 1 := by omega
                let pfx' : Fin (j + 2) → QM31 := Fin.cons (α := fun _ => QM31) q0 pfx
                have hlist : (acceptedRound4 a c (roundPolynomial4 a columns c r) z).alpha ++
                    List.ofFn (fun i : Fin (j + 1) => realRep.symm (pfx i)) =
                    c.alpha ++ List.ofFn (fun i : Fin (j + 2) => realRep.symm (pfx' i)) := by
                  simp only [acceptedRound4, challenged4, List.append_assoc, hz_chal,
                    List.ofFn_succ, List.cons_append, List.nil_append, pfx', Fin.cons_zero, Fin.cons_succ]
                have hr_eq : r + 1 + j = r + (j + 1) := by omega
                rw [hr_eq, hlist] at hem'' ⊢
                have hc := hcut (j + 1) hj' pfx' st t'' hem''
                refine hc.trans (le_of_eq ?_)
                let eRest : (Fin (n + 1 - (j + 1 + 1)) → QM31) ≃ₑ (Fin (n - (j + 1)) → QM31) :=
                  Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
                rw [← uMean_equiv eRest]
                apply uMean_congr
                intro rest
                congr 1; funext idx
                refine Fin.cases ?_ ?_ idx
                · simp [pfx']
                · intro idx'
                  simp only [Fin.cons_succ, Fin.val_succ]
                  by_cases hlt : idx'.val < j + 1
                  · have hlt2 : idx'.val + 1 < j + 1 + 1 := by omega
                    simp only [hlt, hlt2, ↓reduceDIte, pfx']
                    have hsucc : (⟨idx'.val + 1, hlt2⟩ : Fin (j + 2)) = (⟨idx'.val, hlt⟩ : Fin (j + 1)).succ := rfl
                    rw [hsucc, Fin.cons_succ]
                  · have hlt2 : ¬ idx'.val + 1 < j + 1 + 1 := by omega
                    simp only [hlt, hlt2, ↓reduceDIte]
                    congr 1; simp [eRest])
              (fun c_end w t'' S'' ht'' hS'' hfc'' hal => by
                have hlist : c_end.alpha = c.alpha ++
                    List.ofFn (fun i : Fin (n + 1) => realRep.symm (Fin.cons (α := fun _ => QM31) q0 w i)) := by
                  rw [hal]
                  simp only [acceptedRound4, challenged4, List.append_assoc, hz_chal,
                    List.ofFn_succ, List.cons_append, List.nil_append, Fin.cons_zero, Fin.cons_succ]
                exact hdone c_end (Fin.cons (α := fun _ => QM31) q0 w) t'' S'' ht'' (by omega) hfc'' hlist)
            refine hind.trans ?_
            have hcoll : ((n * (3 * S'.card + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact_mod_cast Nat.mul_le_mul_left n (by omega)
            dsimp only [F_head, δ_tail]
            linarith
          · let pfx0 : Fin 1 → QM31 := fun _ => q0
            have hlist : c.alpha ++ [z.challenge] =
                c.alpha ++ List.ofFn (fun i : Fin 1 => realRep.symm (pfx0 i)) := by
              simp [hz_chal, pfx0]
            have hem' : a.extraMaskOk (r + 0)
                (c.alpha ++ List.ofFn (fun i : Fin 1 => realRep.symm (pfx0 i))) = false := by
              rw [Nat.add_zero, ← hlist]; exact Bool.eq_false_iff.mpr hem
            have hc := hcut 0 (by omega) pfx0 c0 t' hem'
            rw [Nat.add_zero, ← hlist] at hc
            have heq_mean : uMean (fun rest : Fin (n + 1 - 1) → QM31 =>
                F (fun idx : Fin (n + 1) =>
                  if h : idx.val < 1 then pfx0 ⟨idx.val, h⟩
                  else rest ⟨idx.val - 1, by omega⟩)) =
                uMean (fun rest : Fin n → QM31 => F (Fin.cons (α := fun _ => QM31) q0 rest)) := by
              apply uMean_congr; intro rest; congr 1; funext idx
              refine Fin.cases ?_ ?_ idx
              · simp [pfx0]
              · intro j; simp
            have h1le : (1 : ℚ) ≤ cQ_pin3 ^ n := one_le_pow₀ one_le_cQ_pin3
            have hmn0 : 0 ≤ uMean (fun rest : Fin n → QM31 => F (Fin.cons (α := fun _ => QM31) q0 rest)) :=
              uMean_nonneg (fun _ => hF0 _)
            have hmul : uMean (fun rest : Fin n → QM31 => F (Fin.cons (α := fun _ => QM31) q0 rest)) ≤
                cQ_pin3 ^ n * uMean (fun rest : Fin n → QM31 => F (Fin.cons (α := fun _ => QM31) q0 rest)) := by
              nlinarith
            have hpos_tail : 0 ≤ ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by positivity
            rw [heq_mean] at hc
            dsimp only [F_head, δ_tail]
            linarith)
      refine hrow.trans ?_
      have hFub : cQ_pin3 * uMean F_head = cQ_pin3 ^ (n + 1) * uMean F := by
        dsimp only [F_head]
        rw [uMean_const_mul, ← uMean_fin_succ_cons F, pow_succ']
        ring
      have hnum : (n * (3 * (S.card + 3) + 9 * n) + (3 * S.card + 6) : ℕ) ≤
          (n + 1) * (3 * S.card + 9 * (n + 1)) := by
        have h1 : n * (3 * (S.card + 3) + 9 * n) + (3 * S.card + 6) =
            (n + 1) * (3 * S.card) + 9 * n * n + 9 * n + 6 := by ring
        have h2 : (n + 1) * (3 * S.card + 9 * (n + 1)) =
            (n + 1) * (3 * S.card) + 9 * n * n + 18 * n + 9 := by ring
        omega
      have hcoll : ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
          ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
          (((n + 1) * (3 * S.card + 9 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        rw [← add_div, ← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      dsimp only [δ_tail] at hrow ⊢
      linarith
    · have h0 := hbnd r c.alpha c.state t
      have hnn : 0 ≤ cQ_pin3 ^ (n + 1) * uMean F + δ +
          (((n + 1) * (3 * S.card + 9 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        have h1 : 0 ≤ cQ_pin3 ^ (n + 1) := pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) (n + 1)
        have h2 : 0 ≤ uMean F := uMean_nonneg hF0
        positivity
      linarith

/-! ## 4. Skip-Rows (`rowsCode3` rows 2..14), Circle (`rows 25..26`), and Opening (`rows 27..32`) -/

/-- Adaptive collision propagation across `n` non-challenge transcript rows (`rowsCode3`, rows 2..14). -/
theorem lazyMean_rowsCode3_skip {O : Type} (x : AspisRR.Public)
    (payload : Nat → Fin 256 × Bytes) (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1) :
    ∀ (n row : ℕ) (s : State) (cont : PVSim.Semantic.Rows → Program Bytes State O)
      (t : Table Bytes State) (S : Finset Bytes)
      (ht : TableBounded t S) (hfs : FreshPrefix s S)
      (B : ℚ) (hB0 : 0 ≤ B),
      (∀ (rs : PVSim.Semantic.Rows) (t' : Table Bytes State) (S' : Finset Bytes),
         TableBounded t' S' → S'.card ≤ S.card + 3 * n → FreshPrefix rs.state S' →
         lazyMean (cont rs) t' (fun v => obs v.2) ≤ B) →
      lazyMean (AspisV8R19.OracleProgramOps.bind (rowsCode3 x payload row n s) cont) t (fun v => obs v.2) ≤
        B + ((n * (3 * S.card + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  | 0, row, s, cont, t, S, ht, hfs, B, _, hcont => by
    simp only [rowsCode3, AspisV8R19.OracleProgramOps.bind, zero_mul, Nat.cast_zero, zero_div, add_zero]
    exact hcont ⟨s, [], [], row⟩ t S ht (by simp) hfs
  | n + 1, row, s, cont, t, S, ht, hfs, B, hB0, hcont => by
    simp only [rowsCode3, stepCode3, program_bind_assoc, AspisV8R19.OracleProgramOps.bind]
    let absorbAddr := AspisRR.Repaired.frameAddress x (.semantic s row (payload row).1 (payload row).2)
    have habs_fresh : t absorbAddr = none :=
      freshPrefix_table_none ht hfs (semanticAbsorb_take32 x s row _ _)
    have habs_len : absorbAddr.length ≠ 33 := semanticAbsorb_len_ne_33 x s row _ _
    let B_next : ℚ := B + ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256
    have hB_next0 : 0 ≤ B_next := by positivity
    have hrow := lazyMean_row_skip absorbAddr habs_len
      (fun a0 b0 c0 =>
        AspisV8R19.OracleProgramOps.bind (rowsCode3 x payload (row + 1) n c0) fun tail =>
          cont ⟨tail.state, PVSim.Semantic.sample b0 :: tail.values,
            [answeredQuery (.semantic s row (payload row).1 (payload row).2) a0,
             answeredQuery (.challenge a0) b0, answeredQuery (.advance a0) c0] ++ tail.events,
            tail.nextRow⟩)
      t S ht habs_fresh (fun v => obs v.2) (fun v => hobs1 v.2) B_next hB_next0
      (fun a0 b0 c0 hfc0 => by
        let t' := put (put (put t absorbAddr a0) (bytes a0 ++ [1]) b0) (bytes a0 ++ [2]) c0
        let S' := insert (bytes a0 ++ [2]) (insert (bytes a0 ++ [1]) (insert absorbAddr S))
        have ht' : TableBounded t' S' :=
          tableBounded_put (tableBounded_put (tableBounded_put ht absorbAddr a0) _ b0) _ c0
        have hS'card : S'.card ≤ S.card + 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
        have hind := lazyMean_rowsCode3_skip x payload obs hobs1 n (row + 1) c0
          (fun tail => cont ⟨tail.state, PVSim.Semantic.sample b0 :: tail.values,
            [answeredQuery (.semantic s row (payload row).1 (payload row).2) a0,
             answeredQuery (.challenge a0) b0, answeredQuery (.advance a0) c0] ++ tail.events,
            tail.nextRow⟩)
          t' S' ht' hfc0 B hB0
          (fun rs t'' S'' ht'' hS'' hfrs'' =>
            hcont _ t'' S'' ht'' (by omega) hfrs'')
        refine hind.trans ?_
        dsimp only [B_next]
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.mul_le_mul_left n (by omega))
    refine hrow.trans ?_
    dsimp only [B_next]
    have hnum : (n * (3 * (S.card + 3) + 9 * n) + (3 * S.card + 6) : ℕ) ≤
        (n + 1) * (3 * S.card + 9 * (n + 1)) := by
      have h1 : n * (3 * (S.card + 3) + 9 * n) + (3 * S.card + 6) =
          (n + 1) * (3 * S.card) + 9 * n * n + 9 * n + 6 := by ring
      have h2 : (n + 1) * (3 * S.card + 9 * (n + 1)) =
          (n + 1) * (3 * S.card) + 9 * n * n + 18 * n + 9 := by ring
      omega
    have hcoll : ((n * (3 * (S.card + 3) + 9 * n) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
        ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
        (((n + 1) * (3 * S.card + 9 * (n + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
    linarith

/-- Flat opening stage (rows 27..31, with `saltsCode` + `foldedTreeCode6` run BEFORE
`OpeningFrame5.advance u_29` since neither reads `b0.advanced`, which has identical `eval H`
outcome for every oracle `H`). -/
def openingStaged {D O : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (onTerminal : Program Bytes State O)
    (onQueryExhaust : Program Bytes State O)
    (onDone : WideE → WideE → WideE → WideE → List Nat → Program Bytes State O) :
    Program Bytes State O :=
  if variant ≠ 2 then onTerminal else
  let m := restrictMaterial5 m
  let columns := a.columns m
  .ask (OpeningFrame5.start variant semanticState).address fun s =>
  .ask (OpeningFrame5.absorb s 27 (a.encode (a.y1 columns m.z1)).1).address fun u27 =>
  .ask (bytes u27 ++ [1]) fun v27 =>
  .ask (bytes u27 ++ [2]) fun w27 =>
  let gVal := gammaSample5 v27
  let q := a.batch columns gVal
  let inactive := a.inactive q m
  .ask (OpeningFrame5.absorb w27 28 (a.encode (fun _ : Fin 1 => inactive)).1).address fun u28 =>
  .ask (bytes u28 ++ [1]) fun v28 =>
  .ask (bytes u28 ++ [2]) fun w28 =>
  let kVal := ordinarySample5 v28
  match a.weights m kVal with
  | none => onTerminal
  | some w =>
    .ask (OpeningFrame5.absorb w28 29 (a.encode (a.round q w)).1).address fun u29 =>
    .ask (bytes u29 ++ [1]) fun v29 =>
    let a0Val := ordinarySample5 v29
    let q1 : Vector5 256 := a.fold q a0Val false
    let w1 : Vector5 256 := a.fold w a0Val true
    match a.evaluate q1 with
    | none => onTerminal
    | some word =>
      AspisV8R19.OracleProgramOps.bind (saltsCode ctx seed 0x72 (List.range (2 ^ 18))) fun salts =>
      let d : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1, answerAt salts.1⟩
      AspisV8R19.OracleProgramOps.bind (foldedTreeCode6 x d 18) fun tree =>
      .ask (bytes u29 ++ [2]) fun w29 =>
      let c1 := a.round q1 w1
      .ask (OpeningFrame5.absorb w29 30 (bytes tree.1 ++ (a.encode c1).1)).address fun u30 =>
      .ask (bytes u30 ++ [1]) fun v30 =>
      .ask (bytes u30 ++ [2]) fun w30 =>
      let a1Val := ordinarySample5 v30
      let fm := a.fold (n := 64) q1 a1Val false
      AspisV8R19.OracleProgramOps.bind (queryCode5 w30 (a.encode fm).1) fun qr =>
      match qr.outcome with
      | .exhausted _ => onQueryExhaust
      | .accepted pos _ =>
          onDone (PTOP.Satisfier.ext gVal) (PTOP.Satisfier.ext kVal)
                 (PTOP.Satisfier.ext a0Val) (PTOP.Satisfier.ext a1Val) pos

/-- Explicit query-count upper bound for `saltsCode (2^18)` + `foldedTreeCode6 (height 18)`:
at most `1048576` reads (`524288` salt/binding reads + `524287` Merkle leaf/node reads). -/
def Q_fold : ℕ := 1048576

/-- Generic collision bound for any subprogram `p` whose trace length is `≤ Q_sub` followed by
`.ask (bytes u ++ [2])` (used for both `c2Code3` and `saltsCode ++ foldedTreeCode6`):
since `bytes u ++ [2]` has length `33`, and we check freshness against `S'`, if `bytes u ++ [2]`
is not queried by `p` (all its asks have length `≠ 33`), then `putReads t r.1 (bytes u ++ [2]) = none`! -/
theorem putReads_none_of_forall_ne {t : Table Bytes State} {addr : Bytes}
    (ht : t addr = none) (rs : List (Bytes × State))
    (hne : ∀ av ∈ rs, av.1 ≠ addr) :
    putReads t rs addr = none := by
  induction rs generalizing t with
  | nil => exact ht
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    have hi : i ≠ addr := hne (i, a) (List.mem_cons_self ..)
    have htl : ∀ av ∈ tl, av.1 ≠ addr := fun av hav => hne av (List.mem_cons_of_mem _ hav)
    unfold putReads
    cases t i with
    | some _ => exact ih ht htl
    | none =>
      apply ih _ htl
      simp [put, Ne.symm hi, ht]

/-- Helper: every read of `saltsCode` has length `≠ 33` (`attemptBinding` has length `≥ 47`, `salt` has length `≥ 37`). -/
theorem saltsCode_reads_len_ne_33 (c : Context) (seed : State) (tag : Fin 256) :
    ∀ (is : List ℕ) (H : Hash) (av : Bytes × State),
      av ∈ (eval H (saltsCode c seed tag is)).1 → av.1.length ≠ 33
  | [], _, _, h => by simp [saltsCode, eval] at h
  | i :: rest, H, av, h => by
    simp only [saltsCode, eval_bind, askAll_eval, eval, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | hrest
    · simp only [bindingFrame, ExtraFrame.address, AspisRR.Fixed.contextBytes, List.length_append, bytes_length]
      omega
    · simp only [ExtraFrame.address, List.length_append, bytes_length, List.length_cons, List.length_nil]
      omega
    · exact saltsCode_reads_len_ne_33 c seed tag rest H av hrest

/-- Helper: every read of `saltsCode` has trace length `2 * is.length`. -/
theorem saltsCode_reads_length (c : Context) (seed : State) (tag : Fin 256) :
    ∀ (is : List ℕ) (H : Hash),
      (eval H (saltsCode c seed tag is)).1.length = 2 * is.length
  | [], _ => by simp [saltsCode, eval]
  | i :: rest, H => by
    simp only [saltsCode, eval_bind, askAll_eval, eval, List.length_append, List.length_map,
      List.length_cons, List.length_nil, saltsCode_reads_length c seed tag rest H]
    omega

/-- Helper: every read of `sreads` (leaves and nodes of a Merkle tree) has length `≠ 33`
(leaf has length `≥ 34`, node has length `66`). -/
theorem leafInput_len_ne_33 (tag : Fin 256) (p : Bytes) (s : State) :
    (AspisRR.Fixed.saltedLeafAddress tag p s).length ≠ 33 := by
  change (AspisR1.BinMerkle32Leaf.leafInput tag p (bytes s)).length ≠ 33
  rw [AspisR1.BinMerkle32Leaf.leaf_input_length tag p (bytes s) (bytes_length s)]
  omega

theorem nodeAddress_len_ne_33 (l r : State) :
    (AspisRR.Fixed.nodeAddress l r).length ≠ 33 := by
  simp [AspisRR.Fixed.nodeAddress, bytes_length]

/-- Exact finite-support `mean` formula for `lazyMean p t obs` at ANY initial table `t`. -/
theorem lazyMean_eq_finite_mean {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (obs : View Bytes State O → ℚ) :
    lazyMean p t obs =
      mean (fun H : {i // i ∈ support p} → State =>
        obs (eval (complete t (extend (support p) H PVSim.Causal.zero)) p)) := by
  let s : Finset Bytes := support p
  have hp : support p ⊆ s := Finset.Subset.refl s
  let tS : Table {i // i ∈ s} State := fun i => t i.val
  have hpre : ∀ (q : Program {i // i ∈ s} State O) (tq : Table {i // i ∈ s} State)
      (obs' : View Bytes State O → ℚ),
      lazyMean q tq (fun v => obs' (mapView Subtype.val v)) =
        lazyMean (rename Subtype.val q) (fun b => if hb : b ∈ s then tq ⟨b, hb⟩ else none) obs' := by
    intro q
    induction q with
    | done o => intro _ _; rfl
    | ask i next ih =>
      intro tq obs'
      simp only [rename, lazyMean, i.property, ↓reduceDIte]
      cases htq : tq i with
      | some a => exact ih a tq (fun r => obs' ((i.val, a) :: r.1, r.2))
      | none =>
        apply mean_congr; intro a
        have hput : (fun b => if hb : b ∈ s then put tq i a ⟨b, hb⟩ else none) =
            put (fun b => if hb : b ∈ s then tq ⟨b, hb⟩ else none) i.val a := by
          funext b
          by_cases hbi : b = i.val
          · subst hbi; simp [i.property, put]
          · by_cases hbs : b ∈ s
            · have hne : (⟨b, hbs⟩ : {x // x ∈ s}) ≠ i := fun h => hbi (congrArg Subtype.val h)
              simp [hbs, hbi, hne, put]
            · simp [hbs, hbi, put]
        rw [← hput]
        exact ih a (put tq i a) (fun r => obs' ((i.val, a) :: r.1, r.2))
  have hts : ∀ (q : Program Bytes State O) (hq : support q ⊆ s)
      (t₁ t₂ : Table Bytes State) (hagree : ∀ x ∈ s, t₁ x = t₂ x)
      (obs' : View Bytes State O → ℚ),
      lazyMean q t₁ obs' = lazyMean q t₂ obs' := by
    intro q
    induction q with
    | done o => intro _ _ _ _ _; rfl
    | ask i next ih =>
      intro hq t₁ t₂ hagree obs'
      have hi : i ∈ s := hq (by simp [support])
      simp only [lazyMean, hagree i hi]
      cases t₂ i with
      | some a => exact ih a (fun j hj => hq (by simp [support]; exact Or.inr ⟨a, hj⟩)) t₁ t₂ hagree _
      | none =>
        apply mean_congr; intro a
        apply ih a (fun j hj => hq (by simp [support]; exact Or.inr ⟨a, hj⟩)) (put t₁ i a) (put t₂ i a)
        intro x hx
        by_cases hxi : x = i
        · subst hxi; simp [put]
        · simp [put, hxi, hagree x hx]
  have hren : lazyMean p t obs =
      lazyMean (restrict p s hp) tS (fun v => obs (mapView Subtype.val v)) := by
    rw [hts p hp t (fun b => if hb : b ∈ s then tS ⟨b, hb⟩ else none)
        (fun x hx => by simp [hx, tS])]
    conv_lhs => rw [← rename_restrict p s hp]
    exact (hpre (restrict p s hp) tS obs).symm
  rw [hren, ← exact_oracle_law (restrict p s hp) tS (fun v => obs (mapView Subtype.val v))]
  apply mean_congr; intro H
  have hcomp : eval (complete t (extend s H PVSim.Causal.zero)) p =
      mapView Subtype.val (eval (complete tS H) (restrict p s hp)) := by
    conv_lhs => rw [← rename_restrict p s hp]
    rw [eval_rename]
    congr 1
    apply congrArg (fun fn => eval fn (restrict p s hp))
    funext i; simp [complete, extend, tS, i.property]
  rw [hcomp]

/-- `lazyMean` preserves any trace-length / address-property invariant that holds for every
oracle `H : Bytes → State` (`eval H p`). -/
theorem lazyMean_bind_invariant {O₁ O₂ : Type} (p : Program Bytes State O₁)
    (k : O₁ → Program Bytes State O₂) (t : Table Bytes State) (S : Finset Bytes)
    (ht : TableBounded t S) (Q_p : ℕ)
    (hlen_p : ∀ H : Hash, (eval H p).1.length ≤ Q_p)
    (hreads_p : ∀ (H : Hash) (av : Bytes × State), av ∈ (eval H p).1 → av.1.length ≠ 33)
    (obs : View Bytes State O₂ → ℚ) (B : ℚ)
    (hk : ∀ (r₁ : View Bytes State O₁) (S' : Finset Bytes),
      TableBounded (putReads t r₁.1) S' →
      S'.card ≤ S.card + Q_p →
      (∀ av ∈ r₁.1, av.1.length ≠ 33) →
      lazyMean (k r₁.2) (putReads t r₁.1) (fun r₂ => obs (r₁.1 ++ r₂.1, r₂.2)) ≤ B) :
    lazyMean (bind p k) t obs ≤ B := by
  rw [lazyMean_bind, lazyMean_eq_finite_mean]
  change uMean _ ≤ B
  have hpt : ∀ H : {i // i ∈ support p} → State,
      let H' := complete t (extend (support p) H PVSim.Causal.zero)
      let r₁ := eval H' p
      lazyMean (k r₁.2) (putReads t r₁.1) (fun r₂ => obs (r₁.1 ++ r₂.1, r₂.2)) ≤ B := by
    intro H
    let H' := complete t (extend (support p) H PVSim.Causal.zero)
    obtain ⟨S', hS', _, hcard⟩ := tableBounded_putReads ht (eval H' p).1
    have hlen := hlen_p H'
    exact hk (eval H' p) S' hS' (by omega) (hreads_p H')
  calc uMean _ ≤ uMean (fun _ : {i // i ∈ support p} → State => B) := uMean_mono hpt
    _ = B := uMean_const B

private theorem offset_18_19 : PModel.offset 18 19 = 524287 := by decide

/-- Helper: every read of `foldedTreeCode6` has length `≠ 33` and total count `≤ 524288`. -/
theorem foldedTreeCode6_reads_bound (x : AspisRR.Public) (d : PModel.Input) (H : Hash) :
    (eval H (foldedTreeCode6 x d 18)).1.length ≤ 524288 ∧
    (∀ av ∈ (eval H (foldedTreeCode6 x d 18)).1, av.1.length ≠ 33) := by
  have hlen := foldedTreeCode6_slots x H d 18
  rw [offset_18_19] at hlen
  refine ⟨by omega, ?_⟩
  rw [foldedTreeCode6_eval]
  intro av hav
  unfold sreads at hav
  rw [List.mem_flatMap] at hav
  obtain ⟨e, he, hav'⟩ := hav
  unfold foldedEvents6 at he
  simp only [List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  unfold bodyEvents3 PModel.closed at he'
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he'
  rcases he' with (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩) | rfl
  · simp only [foldedEvent6, foldedLeaf6, PModel.leafEvent, PModel.leaf, SEvent.erase,
      PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hav'
    rw [hav']
    exact leafInput_len_ne_33 _ _ _
  · simp only [foldedEvent6, PModel.nodeEvent, SEvent.erase, PVSim.Round23.eventReads,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hav'
    rw [hav']
    exact nodeAddress_len_ne_33 _ _
  · simp [foldedEvent6, SEvent.erase, PVSim.Round23.eventReads] at hav'

/-- Helper: every read of `c2Code3` has length `≠ 33` and total count `≤ 524288`. -/
theorem c2Code3_reads_bound (x : AspisRR.Public) (d : PModel.Input) (H : Hash) :
    (eval H (c2Code3 x d 18)).1.length ≤ 524288 ∧
    (∀ av ∈ (eval H (c2Code3 x d 18)).1, av.1.length ≠ 33) := by
  have hlen : (eval H (c2Code3 x d 18)).1.length = 524287 := by
    simp only [c2Code3, eval_bind, readdress3_eval, treeCode_eval3, eval,
      List.append_nil, List.length_map]
    rw [body_reads_length6, offset_18_19]
  refine ⟨by omega, ?_⟩
  rw [c2Code3_eval]
  intro av hav
  unfold sreads at hav
  rw [List.mem_flatMap] at hav
  obtain ⟨e, he, hav'⟩ := hav
  rw [PVSim.Semantic.tree_exact] at he
  unfold PVSim.Semantic.treeClosed at he
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e', he', rfl⟩ | rfl
  · unfold PModel.closed at he'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he'
    rcases he' with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp only [PVSim.Semantic.c2Event, PVSim.Semantic.c2Leaf, PModel.leafEvent, PModel.leaf, SEvent.erase,
        PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']
      exact leafInput_len_ne_33 _ _ _
    · simp only [PVSim.Semantic.c2Event, PModel.nodeEvent, SEvent.erase,
        PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']
      exact nodeAddress_len_ne_33 _ _
  · simp [SEvent.erase, PVSim.Round23.eventReads] at hav'

/-- **Opening Stage Adaptive Transport (`openingStaged`, rows 27..31)**:
bounds the four `WideE` draws (`gamma, kappa, alpha0, alpha1`, factor `cE_pin3 ^ 4`) and
the 22-query draw (`c = 1`, exhaustion `≤ 1 / 2^454`) with explicit collision term. -/
theorem lazyMean_openingStaged_transport {D O : Type}
    (a : Arith5 D) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (onTerminal onQueryExhaust : Program Bytes State O)
    (onDone : WideE → WideE → WideE → WideE → List Nat → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes)
    (ht : TableBounded t S)
    (hstart_fresh : t (OpeningFrame5.start variant semanticState).address = none)
    (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1)
    (F : WideE → WideE → WideE → WideE → (Fin 22 ↪ Fin (4 * 65536)) → ℚ)
    (hF0 : ∀ g k a0 a1 q, 0 ≤ F g k a0 a1 q)
    (countExhaust : Bool)
    (hterm : ∀ t', lazyMean onTerminal t' (fun v => obs v.2) ≤ 0)
    (hexh : ∀ t', lazyMean onQueryExhaust t' (fun v => obs v.2) ≤ if countExhaust then 1 else 0)
    (hdone : ∀ g k a0 a1 (qEmb : Fin 22 ↪ Fin (4 * 65536)) t',
      lazyMean (onDone g k a0 a1 (List.ofFn (fun i : Fin 22 => (qEmb i).val))) t' (fun v => obs v.2) ≤
        F g k a0 a1 qEmb) :
    lazyMean (openingStaged a m x variant semanticState attempt ctx seed onTerminal onQueryExhaust onDone)
      t (fun v => obs v.2) ≤
      cE_pin3 ^ 4 *
        (uMean fun g : WideE => uMean fun k : WideE => uMean fun a0 : WideE =>
          uMean fun a1 : WideE => uMean fun q : Fin 22 ↪ Fin (4 * 65536) => F g k a0 a1 q) +
      (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
      ((32 * (S.card + Q_fold + 20) + 300 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
  have hcE0 : 0 ≤ cE_pin3 := le_trans zero_le_one one_le_cE_pin3
  have hexh0 : (0 : ℚ) ≤ if countExhaust then 1 / (2 : ℚ) ^ 454 else 0 := by
    cases countExhaust <;> positivity
  unfold openingStaged
  by_cases hvar : variant ≠ 2
  · rw [if_pos hvar]
    have h0 := hterm t
    have hmean0 : 0 ≤ uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q => F g k a0 a1 q :=
      uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => hF0 _ _ _ _ _)))))
    have hpos : 0 ≤ cE_pin3 ^ 4 *
        (uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q => F g k a0 a1 q) +
        (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
        ((32 * (S.card + Q_fold + 20) + 300 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by positivity
    exact h0.trans hpos
  · rw [if_neg hvar]
    let B0 : ℚ :=
      cE_pin3 ^ 4 *
        (uMean fun g : WideE => uMean fun k : WideE => uMean fun a0 : WideE =>
          uMean fun a1 : WideE => uMean fun q : Fin 22 ↪ Fin (4 * 65536) => F g k a0 a1 q) +
      (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
      ((30 * (S.card + Q_fold + 20) + 294 : ℕ) : ℚ) / (2 : ℚ) ^ 256
    have hB0 : 0 ≤ B0 := by
      have hmean0 : 0 ≤ uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q => F g k a0 a1 q :=
        uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => hF0 _ _ _ _ _)))))
      positivity
    refine (lazyMean_fresh_ask_le (OpeningFrame5.start variant semanticState).address _ t S ht hstart_fresh
      (fun v => obs v.2) (fun v => hobs1 v.2) B0 hB0 (fun s hfs => by
        let t0 := put t (OpeningFrame5.start variant semanticState).address s
        let S0 := insert (OpeningFrame5.start variant semanticState).address S
        have ht0 : TableBounded t0 S0 := tableBounded_put ht (OpeningFrame5.start variant semanticState).address s
        have hS0c : S0.card ≤ S.card + 1 := Finset.card_insert_le _ _
        let F27 : WideE → ℚ := fun g =>
          cE_pin3 ^ 3 * (uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q => F g k a0 a1 q)
        have hF27_0 : ∀ g, 0 ≤ F27 g := fun g =>
          mul_nonneg (pow_nonneg hcE0 3)
            (uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => hF0 _ _ _ _ _)))))
        let δ27 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
          ((27 * (S.card + Q_fold + 20) + 288 : ℕ) : ℚ) / (2 : ℚ) ^ 256
        let p27 := (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1
        refine (lazyMean_row_transport
          (OpeningFrame5.absorb s 27 p27).address (openingAbsorb_len_ne_33 s 27 p27)
          (fun b => PTOP.Satisfier.ext (gammaSample5 b)) cE_pin3 gamma_sample_transport _
          t0 S0 ht0 (freshPrefix_table_none ht0 hfs (openingAbsorb_take32 s 27 p27))
          (fun v => obs v.2) (fun v => hobs1 v.2) F27 hF27_0 δ27 (by positivity)
          (fun u27 v27 w27 hfw27 => by
            let t27 := put (put (put t0 (OpeningFrame5.absorb s 27 p27).address u27) (bytes u27 ++ [1]) v27) (bytes u27 ++ [2]) w27
            let S27 := insert (bytes u27 ++ [2]) (insert (bytes u27 ++ [1]) (insert (OpeningFrame5.absorb s 27 p27).address S0))
            have ht27 : TableBounded t27 S27 :=
              tableBounded_put (tableBounded_put (tableBounded_put ht0 (OpeningFrame5.absorb s 27 p27).address u27) (bytes u27 ++ [1]) v27) (bytes u27 ++ [2]) w27
            have hS27c : S27.card ≤ S.card + 4 := by
              dsimp only [S27]
              have h1 := Finset.card_insert_le (bytes u27 ++ [2]) (insert (bytes u27 ++ [1]) (insert (OpeningFrame5.absorb s 27 p27).address S0))
              have h2 := Finset.card_insert_le (bytes u27 ++ [1]) (insert (OpeningFrame5.absorb s 27 p27).address S0)
              have h3 := Finset.card_insert_le (OpeningFrame5.absorb s 27 p27).address S0
              omega
            let gE := PTOP.Satisfier.ext (gammaSample5 v27)
            let F28 : WideE → ℚ := fun k =>
              cE_pin3 ^ 2 * (uMean fun a0 => uMean fun a1 => uMean fun q => F gE k a0 a1 q)
            have hF28_0 : ∀ k, 0 ≤ F28 k := fun k =>
              mul_nonneg (pow_nonneg hcE0 2)
                (uMean_nonneg (fun _ => uMean_nonneg (fun _ => uMean_nonneg (fun _ => hF0 _ _ _ _ _))))
            let δ28 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
              ((24 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256
            let m5 := restrictMaterial5 m
            let cols5 := a.columns m5
            let qVec := a.batch cols5 (gammaSample5 v27)
            let p28 := (a.encode (fun _ : Fin 1 => a.inactive qVec m5)).1
            refine (lazyMean_row_transport
              (OpeningFrame5.absorb w27 28 p28).address (openingAbsorb_len_ne_33 w27 28 p28)
              (fun b => PTOP.Satisfier.ext (ordinarySample5 b)) cE_pin3 ordinary_sample_transport _
              t27 S27 ht27 (freshPrefix_table_none ht27 hfw27 (openingAbsorb_take32 w27 28 p28))
              (fun v => obs v.2) (fun v => hobs1 v.2) F28 hF28_0 δ28 (by positivity)
              (fun u28 v28 w28 hfw28 => by
                let t28 := put (put (put t27 (OpeningFrame5.absorb w27 28 p28).address u28) (bytes u28 ++ [1]) v28) (bytes u28 ++ [2]) w28
                let S28 := insert (bytes u28 ++ [2]) (insert (bytes u28 ++ [1]) (insert (OpeningFrame5.absorb w27 28 p28).address S27))
                have ht28 : TableBounded t28 S28 :=
                  tableBounded_put (tableBounded_put (tableBounded_put ht27 (OpeningFrame5.absorb w27 28 p28).address u28) (bytes u28 ++ [1]) v28) (bytes u28 ++ [2]) w28
                have hS28c : S28.card ≤ S.card + 7 := by
                  dsimp only [S28]
                  have h1 := Finset.card_insert_le (bytes u28 ++ [2]) (insert (bytes u28 ++ [1]) (insert (OpeningFrame5.absorb w27 28 p28).address S27))
                  have h2 := Finset.card_insert_le (bytes u28 ++ [1]) (insert (OpeningFrame5.absorb w27 28 p28).address S27)
                  have h3 := Finset.card_insert_le (OpeningFrame5.absorb w27 28 p28).address S27
                  omega
                dsimp only
                cases hweights : a.weights m5 (ordinarySample5 v28) with
                | none =>
                  dsimp only
                  have h0 := hterm t28
                  have hnn : 0 ≤ F28 (PTOP.Satisfier.ext (ordinarySample5 v28)) + δ28 :=
                    add_nonneg (hF28_0 _) (by positivity)
                  exact h0.trans hnn
                | some w =>
                  dsimp only
                  let kE := PTOP.Satisfier.ext (ordinarySample5 v28)
                  let abs29 := (OpeningFrame5.absorb w28 29 (a.encode (a.round qVec w)).1).address
                  have habs29_fresh : t28 abs29 = none :=
                    freshPrefix_table_none ht28 hfw28 (openingAbsorb_take32 w28 29 _)
                  have habs29_len : abs29.length ≠ 33 := openingAbsorb_len_ne_33 w28 29 _
                  rw [lazyMean_ask_none _ _ _ _ habs29_fresh]
                  have hbad29 : uMean (fun u29 : State => ind ((bytes u29 ++ [1]) ∈ S28 ∨ (bytes u29 ++ [2]) ∈ S28)) ≤
                      (S28.card : ℚ) / (2 : ℚ) ^ 256 := by
                    rw [uMean_ind_eq_card_div, state_card]
                    have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
                    rw [hpow]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast filter_card_le_irrel Finset.univ _ (card_bad_squeeze_advance_le S28)) (by positivity)
                  have hnum29 : (23 * (S.card + Q_fold + 20) + 282 + S28.card : ℕ) ≤
                      24 * (S.card + Q_fold + 20) + 282 := by omega
                  have hcoll29 : ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                      (S28.card : ℚ) / (2 : ℚ) ^ 256 ≤
                      ((24 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                    rw [← add_div, ← Nat.cast_add]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum29) (by positivity)
                  refine (uMean_mono (g := fun u29 : State =>
                    (F28 kE + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                      ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
                    ind ((bytes u29 ++ [1]) ∈ S28 ∨ (bytes u29 ++ [2]) ∈ S28)) (fun u29 : State => ?_)).trans (by
                    rw [uMean_add, uMean_const]
                    dsimp only [δ28]
                    linarith)
                  by_cases hbad : (bytes u29 ++ [1]) ∈ S28 ∨ (bytes u29 ++ [2]) ∈ S28
                  · simp only [hbad, ind, ite_true]
                    refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
                    have hnn : 0 ≤ F28 kE + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                        ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256 :=
                      add_nonneg (add_nonneg (hF28_0 _) hexh0) (by positivity)
                    linarith
                  · simp only [hbad, ind, ite_false, add_zero]
                    push_neg at hbad
                    have hne1 : bytes u29 ++ [1] ≠ abs29 := bytes_tag_ne_of_len_ne_33 u29 1 habs29_len
                    have hne2 : bytes u29 ++ [2] ≠ abs29 := bytes_tag_ne_of_len_ne_33 u29 2 habs29_len
                    have hne21 : bytes u29 ++ [2] ≠ bytes u29 ++ [1] := (challengeInput_ne_advanceInput u29).symm
                    have ht29_1 : put t28 abs29 u29 (bytes u29 ++ [1]) = none := by
                      simp only [put, hne1, ite_false]
                      by_contra hne; exact hbad.1 (ht28 _ hne)
                    rw [lazyMean_ask_none _ _ _ _ ht29_1]
                    let F29 : WideE → ℚ := fun a0 =>
                      cE_pin3 * (uMean fun a1 => uMean fun q => F gE kE a0 a1 q)
                    have hF29_0 : ∀ a0, 0 ≤ F29 a0 := fun a0 =>
                      mul_nonneg hcE0 (uMean_nonneg (fun _ => uMean_nonneg (fun _ => hF0 _ _ _ _ _)))
                    refine (uMean_mono (g := fun v29 : State =>
                      F29 (PTOP.Satisfier.ext (ordinarySample5 v29)) +
                      ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                       ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256)) (fun v29 : State => ?_)).trans (by
                      rw [uMean_add, uMean_const]
                      have hF28_eq : cE_pin3 * uMean F29 = F28 kE := by
                        dsimp only [F28, F29]; rw [uMean_const_mul]; ring
                      linarith [ordinary_sample_transport F29 hF29_0])
                    let t29 := put (put t28 abs29 u29) (bytes u29 ++ [1]) v29
                    let S29 := insert (bytes u29 ++ [1]) (insert abs29 S28)
                    have ht29 : TableBounded t29 S29 := tableBounded_put (tableBounded_put ht28 abs29 u29) _ v29
                    have hS29c : S29.card ≤ S.card + 9 := by
                      dsimp only [S29]
                      have h1 := Finset.card_insert_le (bytes u29 ++ [1]) (insert abs29 S28)
                      have h2 := Finset.card_insert_le abs29 S28
                      omega
                    have ht29_adv : t29 (bytes u29 ++ [2]) = none := by
                      simp only [t29, put, hne21, hne2, ite_false]
                      by_contra hne; exact hbad.2 (ht28 _ hne)
                    dsimp only
                    cases heval : a.evaluate (a.fold (n := 256) qVec (ordinarySample5 v29) false) with
                    | none =>
                      dsimp only
                      have h0 := hterm t29
                      have hnn : 0 ≤ F29 (PTOP.Satisfier.ext (ordinarySample5 v29)) +
                          ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                           ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256) :=
                        add_nonneg (hF29_0 _) (add_nonneg hexh0 (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256)))
                      exact h0.trans hnn
                    | some word =>
                      dsimp only
                      let a0E := PTOP.Satisfier.ext (ordinarySample5 v29)
                      let B_after_tree : ℚ := F29 a0E + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                        ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256)
                      refine lazyMean_bind_invariant (saltsCode ctx seed 0x72 (List.range (2 ^ 18))) _
                        t29 S29 ht29 524288
                        (fun H => by rw [saltsCode_reads_length, List.length_range]; norm_num)
                        (fun H av hav => saltsCode_reads_len_ne_33 ctx seed 0x72 _ H av hav)
                        (fun v => obs v.2) B_after_tree (fun rSalts S_s ht_s hS_s hlen_s => by
                          let dFold : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1, answerAt rSalts.2.1⟩
                          have ht_s_adv : putReads t29 rSalts.1 (bytes u29 ++ [2]) = none :=
                            putReads_none_of_forall_ne ht29_adv rSalts.1 (fun av hav heq =>
                              hlen_s av hav (heq ▸ bytes_tag_len u29 2))
                          refine lazyMean_bind_invariant (foldedTreeCode6 x dFold 18) _
                            (putReads t29 rSalts.1) S_s ht_s 524288
                            (fun H => (foldedTreeCode6_reads_bound x dFold H).1)
                            (fun H av hav => (foldedTreeCode6_reads_bound x dFold H).2 av hav)
                            (fun v => obs v.2) B_after_tree (fun rTree S_t ht_t hS_t hlen_t => by
                              have ht_t_adv : putReads (putReads t29 rSalts.1) rTree.1 (bytes u29 ++ [2]) = none :=
                                putReads_none_of_forall_ne ht_s_adv rTree.1 (fun av hav heq =>
                                  hlen_t av hav (heq ▸ bytes_tag_len u29 2))
                              have hSt_le : S_t.card ≤ S.card + Q_fold + 9 := by
                                unfold Q_fold; omega
                              let B_row30 : ℚ := F29 a0E + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                ((21 * (S.card + Q_fold + 20) + 280 : ℕ) : ℚ) / (2 : ℚ) ^ 256
                              have hB30_0 : 0 ≤ B_row30 :=
                                add_nonneg (add_nonneg (hF29_0 a0E) hexh0) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                              refine (lazyMean_fresh_ask_le (bytes u29 ++ [2]) _
                                (putReads (putReads t29 rSalts.1) rTree.1) S_t ht_t ht_t_adv
                                (fun v => obs v.2) (fun v => hobs1 v.2) B_row30 hB30_0 (fun w29 hfw29 => by
                                  let t30 := put (putReads (putReads t29 rSalts.1) rTree.1) (bytes u29 ++ [2]) w29
                                  let S30 := insert (bytes u29 ++ [2]) S_t
                                  have ht30 : TableBounded t30 S30 := tableBounded_put ht_t _ w29
                                  have hS30c : S30.card ≤ S.card + Q_fold + 10 := by
                                    dsimp only [S30]
                                    have := Finset.card_insert_le (bytes u29 ++ [2]) S_t; omega
                                  let F30 : WideE → ℚ := fun a1 => uMean (fun q => F gE kE a0E a1 q)
                                  have hF30_0 : ∀ a1, 0 ≤ F30 a1 := fun a1 => uMean_nonneg (fun _ => hF0 _ _ _ _ _)
                                  let δ30 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                    ((18 * (S.card + Q_fold + 13) + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                  let p30 := bytes rTree.2.1 ++ (a.encode (a.round (a.fold (n := 256) qVec (ordinarySample5 v29) false) (a.fold (n := 256) w (ordinarySample5 v29) true))).1
                                  refine (lazyMean_row_transport
                                    (OpeningFrame5.absorb w29 30 p30).address (openingAbsorb_len_ne_33 w29 30 p30)
                                    (fun b => PTOP.Satisfier.ext (ordinarySample5 b)) cE_pin3 ordinary_sample_transport _
                                    t30 S30 ht30 (freshPrefix_table_none ht30 hfw29 (openingAbsorb_take32 w29 30 p30))
                                    (fun v => obs v.2) (fun v => hobs1 v.2) F30 hF30_0 δ30 (add_nonneg hexh0 (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256)))
                                    (fun u30 v30 w30 hfw30 => by
                                      let t31 := put (put (put t30 (OpeningFrame5.absorb w29 30 p30).address u30) (bytes u30 ++ [1]) v30) (bytes u30 ++ [2]) w30
                                      let S31 := insert (bytes u30 ++ [2]) (insert (bytes u30 ++ [1]) (insert (OpeningFrame5.absorb w29 30 p30).address S30))
                                      have ht31 : TableBounded t31 S31 :=
                                        tableBounded_put (tableBounded_put (tableBounded_put ht30 (OpeningFrame5.absorb w29 30 p30).address u30) (bytes u30 ++ [1]) v30) (bytes u30 ++ [2]) w30
                                      have hS31c : S31.card ≤ S.card + Q_fold + 13 := by
                                        dsimp only [S31]
                                        have h1 := Finset.card_insert_le (bytes u30 ++ [2]) (insert (bytes u30 ++ [1]) (insert (OpeningFrame5.absorb w29 30 p30).address S30))
                                        have h2 := Finset.card_insert_le (bytes u30 ++ [1]) (insert (OpeningFrame5.absorb w29 30 p30).address S30)
                                        have h3 := Finset.card_insert_le (OpeningFrame5.absorb w29 30 p30).address S30
                                        omega
                                      let a1E := PTOP.Satisfier.ext (ordinarySample5 v30)
                                      refine (lazyMean_queryCode5_transport w30 _ _ t31 S31 ht31 hfw30
                                        (fun v => obs v.2) (fun v => hobs1 v.2)
                                        (fun q => F gE kE a0E a1E q) (fun _ => hF0 _ _ _ _ _)
                                        countExhaust 0 le_rfl (fun qr tq Sq _ _ _ => by
                                          cases hqo : qr.outcome with
                                          | exhausted pos => exact hexh tq
                                          | accepted pos sel =>
                                            intro qEmb hpos
                                            rw [hpos, add_zero]
                                            exact hdone gE kE a0E a1E qEmb tq)).trans ?_
                                      dsimp only [F30, δ30]
                                      have hcoll31 : ((18 * S31.card + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                          ((18 * (S.card + Q_fold + 13) + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                        apply div_le_div_of_nonneg_right _ (by positivity)
                                        exact_mod_cast (show 18 * S31.card + 274 ≤ 18 * (S.card + Q_fold + 13) + 274 by omega)
                                      linarith)).trans ?_
                                  dsimp only [F29, F30, δ30, B_row30]
                                  have hnum : (18 * (S.card + Q_fold + 13) + 274 + (3 * S30.card + 6) : ℕ) ≤
                                      21 * (S.card + Q_fold + 20) + 280 := by omega
                                  have hcoll30 : ((18 * (S.card + Q_fold + 13) + 274 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                      ((3 * S30.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                      ((21 * (S.card + Q_fold + 20) + 280 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                    rw [← add_div, ← Nat.cast_add]
                                    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                  linarith)).trans ?_
                              dsimp only [B_row30, B_after_tree]
                              have hnum : (21 * (S.card + Q_fold + 20) + 280 + 2 * (S_t.card + 1) : ℕ) ≤
                                  23 * (S.card + Q_fold + 20) + 282 := by omega
                              have hcoll : ((21 * (S.card + Q_fold + 20) + 280 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                  ((2 * (S_t.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                  ((23 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                rw [← add_div, ← Nat.cast_add]
                                exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                              linarith)))).trans ?_
            have hF28_eq : cE_pin3 * uMean F28 = F27 gE := by
              dsimp only [F27, F28]; rw [uMean_const_mul]; ring
            have hnum : (24 * (S.card + Q_fold + 20) + 282 + (3 * S27.card + 6) : ℕ) ≤
                27 * (S.card + Q_fold + 20) + 288 := by omega
            have hcoll28 : ((24 * (S.card + Q_fold + 20) + 282 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                ((3 * S27.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                ((27 * (S.card + Q_fold + 20) + 288 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
              rw [← add_div, ← Nat.cast_add]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
            dsimp only [δ27, δ28] at *
            linarith)).trans ?_
        have hF27_eq : cE_pin3 * uMean F27 =
            cE_pin3 ^ 4 * (uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q => F g k a0 a1 q) := by
          dsimp only [F27]; rw [uMean_const_mul]; ring
        have hnum : (27 * (S.card + Q_fold + 20) + 288 + (3 * S0.card + 6) : ℕ) ≤
            30 * (S.card + Q_fold + 20) + 294 := by omega
        have hcoll27 : ((27 * (S.card + Q_fold + 20) + 288 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
            ((3 * S0.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
            ((30 * (S.card + Q_fold + 20) + 294 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
          rw [← add_div, ← Nat.cast_add]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
        dsimp only [B0, δ27] at *
        linarith)).trans ?_
    dsimp only [B0]
    have hnum : (30 * (S.card + Q_fold + 20) + 294 + 2 * (S.card + 1) : ℕ) ≤
        32 * (S.card + Q_fold + 20) + 300 := by omega
    have hcoll : ((30 * (S.card + Q_fold + 20) + 294 : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
        ((2 * (S.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
        ((32 * (S.card + Q_fold + 20) + 300 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
    linarith

/-! ## 5. Complete Post-Prelude Staged Attempt & General Event Transport Theorem -/

/-- Explicit transcript collision budget starting from an initial table of size `≤ M`:
at most `120 * (M + 2 * Q_fold + 200) / 2^256` (covering all 32 transcript rows, `openingStart`,
`c2Code3`, `saltsCode` + `foldedTreeCode6`, and the 8 query-scan blocks). -/
def deltaColl_transcript (M : ℕ) : ℚ :=
  ((120 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256

/-- Complete post-prelude causal program for one honest attempt (fixed payment, fixed masks `ready`),
commuting `c2Code3` before `advance_1` and `saltsCode` + `foldedTreeCode6` before `advance_29`.
Classifies every exit:
- `.helperPole` (`onPole`),
- `.extraMask9` (`onExtraMask`),
- `.equalCirclePoints` (`onEqCircle`),
- `.queryExhausted` (`onQueryExhaust`),
- terminal cuts (`onTerminal`),
- full drawn `AttemptChallenge` (`onChallenge x`, when reaching row 31 without `.queryExhausted`). -/
def postPreludeStaged {C D O : Type}
    (s : CallInputs21 C D) (witness : Witness) (ready : Ready) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (s0 : State) (pad : PVSim.Semantic.Padding)
    (onTerminal : Program Bytes State O)
    (onPole : QM31 → QM31 → Program Bytes State O)
    (onExtraMask : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEqCircle : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQueryExhaust : Program Bytes State O)
    (onChallenge : AttemptChallenge → Program Bytes State O) :
    Program Bytes State O :=
  let x := s.publicInput
  let b := backbone21 s
  -- Row 0 (`lambda`):
  .ask (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) fun a0 =>
  .ask (bytes a0 ++ [1]) fun b0 =>
  .ask (bytes a0 ++ [2]) fun c0 =>
  let lamQ := PVSim.Semantic.sample b0
  let lam := realRep lamQ
  -- Row 1 (`chi`), with `c2Code3` run BEFORE `advance_1` (`c1`):
  .ask (AspisRR.Repaired.frameAddress x (.semantic c0 1 0 [])) fun a1 =>
  .ask (bytes a1 ++ [1]) fun b1 =>
  let chiQ := PVSim.Semantic.sample b1
  let chi := realRep chiQ
  match s.helper lamQ chiQ with
  | .error .activePole => onPole lam chi
  | .error .publicError => onTerminal
  | .ok raw =>
    match PVSim.Semantic.applyPadding pad raw with
    | .error _ => onTerminal
    | .ok hs =>
      if hs.length ≠ 1024 then onTerminal else
      if PVSim.Semantic.sum hs ≠ PVSim.Semantic.zero then onTerminal else
      let rr := restrictReady ready
      AspisV8R19.OracleProgramOps.bind (c2Code3 x (PVSim.Semantic.c2Input attempt ready hs (fun _ => b.encodeC2 rr)) 18) fun c2 =>
      .ask (bytes a1 ++ [2]) fun c1 =>
      AspisV8R19.OracleProgramOps.bind (rowsCode3 x (PVSim.Semantic.payloads c2.1 (b.maskSum rr hs)) 2 13 c1) fun laterRows =>
      let sem : PVSim.Semantic.Success := ⟨lamQ, chiQ, laterRows.values, hs, c2.1, laterRows.state, laterRows.nextRow⟩
      let mat4 : Material4 := restrictMaterial4 ⟨x, s.variant, witness, ready, sem⟩
      let cols4 := b.arith4.columns mat4
      let cur0 : Cursor4 := initialCursor4 b.arith4 cols4 sem
      sumcheckStaged b.arith4 cols4 sem x
        (fun why al _ => match why with
          | .extraMask _ => onExtraMask lam chi al
          | _ => onTerminal)
        (fun curSc =>
          let alphaVec : Fin 10 → QM31 := fun i => realRep (curSc.alpha.getD i.val PVSim.Semantic.zero)
          -- Row 25 (`t0`):
          let p25 := (b.arith4.encodeClaims (b.arith4.claimsRecord cols4 curSc.alpha)).1
          .ask (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) fun a25 =>
          .ask (bytes a25 ++ [1]) fun b25 =>
          .ask (bytes a25 ++ [2]) fun c25 =>
          let t0 := realRep (PVSim.Semantic.sample b25)
          let z0 := circleSample4 false b25
          -- Row 26 (`t1`):
          let p26 := (b.arith4.encodeEndpoint (b.arith4.endpointRecord cols4 z0)).1
          .ask (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) fun a26 =>
          .ask (bytes a26 ++ [1]) fun b26 =>
          .ask (bytes a26 ++ [2]) fun c26 =>
          let t1 := realRep (PVSim.Semantic.sample b26)
          let z1 := circleSample4 true b26
          if decide (z0 = z1) then onEqCircle lam chi alphaVec t0 t1
          else
            let mat5 : Material5 := restrictMaterial5 ⟨mat4, curSc.alpha, z0, z1⟩
            openingStaged b.arith5 mat5 x s.variant c26 attempt ctx saltSeed
              onTerminal onQueryExhaust
              (fun g k al0 al1 pos =>
                let qEmb : Fin 22 ↪ Fin (4 * 65536) :=
                  if h : pos.length = 22 ∧ pos.Nodup ∧ (∀ v ∈ pos, v < 4 * 65536) then
                    { toFun := fun i => ⟨pos[i.val]'(by omega), h.2.2 _ (List.getElem_mem _)⟩
                      inj' := fun i j hij => by
                        apply Fin.ext
                        exact (List.Nodup.getElem_inj_iff h.2.1).mp (congrArg Fin.val hij) }
                  else defaultQueries
                onChallenge ⟨lam, chi, alphaVec, t0, t1, g, k, al0, al1, qEmb⟩))
        10 0 cur0

/-- **MASTER POST-PRELUDE ADAPTIVE RANDOM-ORACLE TRANSPORT THEOREM**:
For one honest attempt with fixed payment `s` and fixed masks `ready`, starting from ANY table
`t` bounded by `S` (`S.card ≤ M`) and `FreshPrefix s0 S`, and ANY target predicate
`B : AttemptChallenge → Prop` (with outcome-only observable `obs : O → ℚ`, `obs o ≤ 1`):
- When `countExhaust = false` and early exits contribute `0`, the probability that the attempt
  draws a challenge tuple `x` with `x ∈ B` is at most
  `transportC_pin3 * (failFrac B : ℚ) + deltaColl_transcript M`.
- When `countExhaust = true` and every early refusal cut implies `B` on all completions of its
  drawn prefix, the probability of ANY post-prelude refusal (including `.queryExhausted`) is at most
  `transportC_pin3 * (failFrac B : ℚ) + 1 / 2^454 + deltaColl_transcript M`. -/
theorem postPrelude_master_transport_le {C D O : Type}
    (s : CallInputs21 C D) (witness : Witness) (ready : Ready) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (s0 : State) (pad : PVSim.Semantic.Padding)
    (onTerminal : Program Bytes State O)
    (onPole : QM31 → QM31 → Program Bytes State O)
    (onExtraMask : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEqCircle : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQueryExhaust : Program Bytes State O)
    (onChallenge : AttemptChallenge → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M) (hfs0 : FreshPrefix s0 S)
    (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1)
    (B : AttemptChallenge → Prop) (countExhaust : Bool)
    (hterm : ∀ t', lazyMean onTerminal t' (fun v => obs v.2) ≤ 0)
    (hpole : ∀ lam chi t',
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole →
      lazyMean (onPole lam chi) t' (fun v => obs v.2) ≤
        uMean (fun alpha : Fin 10 → QM31 => uMean fun t0 => uMean fun t1 =>
          uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
            ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (hextra : ∀ lam chi (alpha : Fin 10 → QM31) t',
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (alpha i))) = false →
      lazyMean (onExtraMask lam chi (List.ofFn (fun i : Fin 10 => realRep.symm (alpha i)))) t' (fun v => obs v.2) ≤
        uMean (fun t0 => uMean fun t1 =>
          uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
            ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (heqcirc : ∀ lam chi alpha t0 t1 t',
      realCircle false t0 = realCircle true t1 →
      lazyMean (onEqCircle lam chi alpha t0 t1) t' (fun v => obs v.2) ≤
        uMean (fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
          ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (hexh : ∀ t', lazyMean onQueryExhaust t' (fun v => obs v.2) ≤ if countExhaust then 1 else 0)
    (hchal : ∀ x t', lazyMean (onChallenge x) t' (fun v => obs v.2) ≤ ind (B x)) :
    lazyMean (postPreludeStaged s witness ready attempt ctx saltSeed s0 pad
      onTerminal onPole onExtraMask onEqCircle onQueryExhaust onChallenge) t (fun v => obs v.2) ≤
      transportC_pin3 * (failFrac B : ℚ) +
        (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
        deltaColl_transcript M := by
  have hcQ0 : 0 ≤ cQ_pin3 := le_trans zero_le_one one_le_cQ_pin3
  have hcE0 : 0 ≤ cE_pin3 := le_trans zero_le_one one_le_cE_pin3
  have hexh0 : (0 : ℚ) ≤ if countExhaust then 1 / (2 : ℚ) ^ 454 else 0 := by
    cases countExhaust <;> positivity
  let E_op : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → ℚ :=
    fun lam chi alpha t0 t1 =>
      cE_pin3 ^ 4 * (uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 =>
        uMean fun q => ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩))
  let E_circ : QM31 → QM31 → (Fin 10 → QM31) → ℚ :=
    fun lam chi alpha => cQ_pin3 ^ 2 * (uMean fun t0 => uMean fun t1 => E_op lam chi alpha t0 t1)
  let E_sc : QM31 → QM31 → ℚ :=
    fun lam chi => cQ_pin3 ^ 10 * (uMean fun alpha : Fin 10 → QM31 => E_circ lam chi alpha)
  let E_chi : QM31 → ℚ := fun lam => cQ_pin3 * (uMean fun chi : QM31 => E_sc lam chi)
  have hEop0 : ∀ lam chi alpha t0 t1, 0 ≤ E_op lam chi alpha t0 t1 := fun _ _ _ _ _ =>
    mul_nonneg (pow_nonneg hcE0 4) (uMean_nonneg fun _ => uMean_nonneg fun _ =>
      uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
  have hEcirc0 : ∀ lam chi alpha, 0 ≤ E_circ lam chi alpha := fun _ _ _ =>
    mul_nonneg (pow_nonneg hcQ0 2) (uMean_nonneg fun _ => uMean_nonneg fun _ => hEop0 _ _ _ _ _)
  have hEsc0 : ∀ lam chi, 0 ≤ E_sc lam chi := fun _ _ =>
    mul_nonneg (pow_nonneg hcQ0 10) (uMean_nonneg fun _ => hEcirc0 _ _ _)
  have hEchi0 : ∀ lam, 0 ≤ E_chi lam := fun _ =>
    mul_nonneg hcQ0 (uMean_nonneg fun _ => hEsc0 _ _)
  have htop_eq : cQ_pin3 * uMean E_chi = transportC_pin3 * (failFrac B : ℚ) := by
    rw [← uMean_ind_eq_failFrac B, uMean_attemptChallenge_fubini]
    dsimp only [E_chi, E_sc, E_circ, E_op]
    simp_rw [uMean_const_mul]
    unfold transportC_pin3
    ring
  unfold postPreludeStaged
  dsimp only
  -- Row 0 (`lambda`):
  let x := s.publicInput
  let b := backbone21 s
  let δ0 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
    ((111 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  refine (lazyMean_row_transport
    (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) (semanticAbsorb_len_ne_33 x s0 0 0 [])
    (fun st => realRep (PVSim.Semantic.sample st)) cQ_pin3 qm31_sample_transport _
    t S ht (freshPrefix_table_none ht hfs0 (semanticAbsorb_take32 x s0 0 0 []))
    (fun v => obs v.2) (fun v => hobs1 v.2) E_chi hEchi0 δ0 (by positivity)
    (fun a0 b0 c0 hfc0 => by
      let t0 := put (put (put t (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) a0) (bytes a0 ++ [1]) b0) (bytes a0 ++ [2]) c0
      let S0 := insert (bytes a0 ++ [2]) (insert (bytes a0 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) S))
      have ht0 : TableBounded t0 S0 :=
        tableBounded_put (tableBounded_put (tableBounded_put ht (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) a0) (bytes a0 ++ [1]) b0) (bytes a0 ++ [2]) c0
      have hS0c : S0.card ≤ M + 3 := by
        dsimp only [S0]
        have h1 := Finset.card_insert_le (bytes a0 ++ [2]) (insert (bytes a0 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) S))
        have h2 := Finset.card_insert_le (bytes a0 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) S)
        have h3 := Finset.card_insert_le (AspisRR.Repaired.frameAddress x (.semantic s0 0 0 [])) S
        omega
      let lamQ := PVSim.Semantic.sample b0
      let lam := realRep lamQ
      -- Row 1 (`chi`): ask `absorb_1`, then `squeeze_1`, then check `helper`, then `c2Code3`, then `advance_1`!
      let abs1 := AspisRR.Repaired.frameAddress x (.semantic c0 1 0 [])
      have habs1_fresh : t0 abs1 = none := freshPrefix_table_none ht0 hfc0 (semanticAbsorb_take32 x c0 1 0 [])
      have habs1_len : abs1.length ≠ 33 := semanticAbsorb_len_ne_33 x c0 1 0 []
      rw [lazyMean_ask_none _ _ _ _ habs1_fresh]
      have hbad1 : uMean (fun a1 : State => ind ((bytes a1 ++ [1]) ∈ S0 ∨ (bytes a1 ++ [2]) ∈ S0)) ≤
          (S0.card : ℚ) / (2 : ℚ) ^ 256 := by
        rw [uMean_ind_eq_card_div, state_card]
        have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
        rw [hpow]
        exact div_le_div_of_nonneg_right (by exact_mod_cast filter_card_le_irrel Finset.univ _ (card_bad_squeeze_advance_le S0)) (by positivity)
      have hnum1 : (110 * (M + 2 * Q_fold + 200) + S0.card : ℕ) ≤
          111 * (M + 2 * Q_fold + 200) := by unfold Q_fold; omega
      have hcoll1 : ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
          (S0.card : ℚ) / (2 : ℚ) ^ 256 ≤
          ((111 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
        rw [← add_div, ← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnum1) (by positivity)
      refine (uMean_mono (g := fun a1 : State =>
        (E_chi lam + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
          ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
        ind ((bytes a1 ++ [1]) ∈ S0 ∨ (bytes a1 ++ [2]) ∈ S0)) (fun a1 : State => ?_)).trans (by
        rw [uMean_add, uMean_const]
        dsimp only [δ0]
        linarith)
      by_cases hbad : (bytes a1 ++ [1]) ∈ S0 ∨ (bytes a1 ++ [2]) ∈ S0
      · simp only [hbad, ind, ite_true]
        refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
        have hnn : 0 ≤ E_chi lam + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
            ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 :=
          add_nonneg (add_nonneg (hEchi0 lam) hexh0) (by positivity)
        linarith
      · simp only [hbad, ind, ite_false, add_zero]
        push_neg at hbad
        have hne1 : bytes a1 ++ [1] ≠ abs1 := bytes_tag_ne_of_len_ne_33 a1 1 habs1_len
        have hne2 : bytes a1 ++ [2] ≠ abs1 := bytes_tag_ne_of_len_ne_33 a1 2 habs1_len
        have hne21 : bytes a1 ++ [2] ≠ bytes a1 ++ [1] := (challengeInput_ne_advanceInput a1).symm
        have ht1_1 : put t0 abs1 a1 (bytes a1 ++ [1]) = none := by
          simp only [put, hne1, ite_false]
          by_contra hne; exact hbad.1 (ht0 _ hne)
        rw [lazyMean_ask_none _ _ _ _ ht1_1]
        refine (uMean_mono (g := fun b1 : State =>
          E_sc lam (realRep (PVSim.Semantic.sample b1)) +
          ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
           ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256)) (fun b1 : State => ?_)).trans (by
          rw [uMean_add, uMean_const]
          dsimp only [E_chi]
          linarith [qm31_sample_transport (E_sc lam) (hEsc0 lam)])
        let t1 := put (put t0 abs1 a1) (bytes a1 ++ [1]) b1
        let S1 := insert (bytes a1 ++ [1]) (insert abs1 S0)
        have ht1 : TableBounded t1 S1 := tableBounded_put (tableBounded_put ht0 abs1 a1) _ b1
        have hS1c : S1.card ≤ M + 5 := by
          dsimp only [S1]
          have h1 := Finset.card_insert_le (bytes a1 ++ [1]) (insert abs1 S0)
          have h2 := Finset.card_insert_le abs1 S0
          omega
        have ht1_adv : t1 (bytes a1 ++ [2]) = none := by
          simp only [t1, put, hne21, hne2, ite_false]
          by_contra hne; exact hbad.2 (ht0 _ hne)
        let chiQ := PVSim.Semantic.sample b1
        let chi := realRep chiQ
        dsimp only
        cases hh : s.helper lamQ chiQ with
        | error err =>
          cases err with
          | activePole =>
            dsimp only
            have hh' : s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole := by
              simpa [lam, chi] using hh
            have hp := hpole lam chi t1 hh'
            have hc1 : (1 : ℚ) ≤ cQ_pin3 ^ 10 * cQ_pin3 ^ 2 * cE_pin3 ^ 4 := by
              have h1 : (1 : ℚ) ≤ cQ_pin3 ^ 10 := one_le_pow₀ one_le_cQ_pin3
              have h2 : (1 : ℚ) ≤ cQ_pin3 ^ 2 := one_le_pow₀ one_le_cQ_pin3
              have h3 : (1 : ℚ) ≤ cE_pin3 ^ 4 := one_le_pow₀ one_le_cE_pin3
              exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
            have hEeq : E_sc lam chi =
                (cQ_pin3 ^ 10 * cQ_pin3 ^ 2 * cE_pin3 ^ 4) *
                (uMean fun alpha : Fin 10 → QM31 => uMean fun t0 => uMean fun t1 =>
                  uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
                    ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)) := by
              dsimp only [E_sc, E_circ, E_op]; simp_rw [uMean_const_mul]; ring
            have hmn0 : 0 ≤ uMean (fun alpha : Fin 10 → QM31 => uMean fun t0 => uMean fun t1 =>
                  uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
                    ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)) :=
              uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
                uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
                uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _
            have hpos : 0 ≤ (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by positivity
            nlinarith
          | publicError =>
            dsimp only
            have h0 := hterm t1
            have hnn : 0 ≤ E_sc lam chi + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256) :=
              add_nonneg (hEsc0 lam chi) (by positivity)
            exact h0.trans hnn
        | ok raw =>
          dsimp only
          cases hpad : PVSim.Semantic.applyPadding pad raw with
          | error _ =>
            dsimp only
            have h0 := hterm t1
            have hnn : 0 ≤ E_sc lam chi + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256) :=
              add_nonneg (hEsc0 lam chi) (by positivity)
            exact h0.trans hnn
          | ok hs =>
            dsimp only
            by_cases hlen : hs.length ≠ 1024
            · rw [if_pos hlen]
              have h0 := hterm t1
              have hnn : 0 ≤ E_sc lam chi + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                  ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256) :=
                add_nonneg (hEsc0 lam chi) (by positivity)
              exact h0.trans hnn
            · rw [if_neg hlen]
              by_cases hsum : PVSim.Semantic.sum hs ≠ PVSim.Semantic.zero
              · rw [if_pos hsum]
                have h0 := hterm t1
                have hnn : 0 ≤ E_sc lam chi + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                    ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256) :=
                  add_nonneg (hEsc0 lam chi) (by positivity)
                exact h0.trans hnn
              · rw [if_neg hsum]
                let dC2 := PVSim.Semantic.c2Input attempt ready hs (fun _ => b.encodeC2 (restrictReady ready))
                let B_after_c2 : ℚ := E_sc lam chi + ((if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                  ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256)
                refine lazyMean_bind_invariant (c2Code3 x dC2 18) _ t1 S1 ht1 524288
                  (fun H => (c2Code3_reads_bound x dC2 H).1)
                  (fun H av hav => (c2Code3_reads_bound x dC2 H).2 av hav)
                  (fun v => obs v.2) B_after_c2 (fun rC2 S_c2 ht_c2 hS_c2 hlen_c2 => by
                    have ht_c2_adv : putReads t1 rC2.1 (bytes a1 ++ [2]) = none :=
                      putReads_none_of_forall_ne ht1_adv rC2.1 (fun av hav heq =>
                        hlen_c2 av hav (heq ▸ bytes_tag_len a1 2))
                    have hSc2_le : S_c2.card ≤ M + Q_fold + 5 := by unfold Q_fold; omega
                    let B_rows : ℚ := E_sc lam chi + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                      ((108 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                    have hBrows0 : 0 ≤ B_rows := add_nonneg (add_nonneg (hEsc0 lam chi) hexh0) (by positivity)
                    refine (lazyMean_fresh_ask_le (bytes a1 ++ [2]) _
                      (putReads t1 rC2.1) S_c2 ht_c2 ht_c2_adv
                      (fun v => obs v.2) (fun v => hobs1 v.2) B_rows hBrows0 (fun c1 hfc1 => by
                        let t_r := put (putReads t1 rC2.1) (bytes a1 ++ [2]) c1
                        let S_r := insert (bytes a1 ++ [2]) S_c2
                        have ht_r : TableBounded t_r S_r := tableBounded_put ht_c2 _ c1
                        have hSr_le : S_r.card ≤ M + Q_fold + 6 := by
                          dsimp only [S_r]
                          have := Finset.card_insert_le (bytes a1 ++ [2]) S_c2; omega
                        let B_sc : ℚ := E_sc lam chi + (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                          ((69 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                        have hBsc0 : 0 ≤ B_sc := add_nonneg (add_nonneg (hEsc0 lam chi) hexh0) (by positivity)
                        refine (lazyMean_rowsCode3_skip x _ obs hobs1 13 2 c1 _ t_r S_r ht_r hfc1
                          B_sc hBsc0 (fun laterRows t_sc S_sc ht_sc hS_sc hfc_sc => by
                            have hSsc_le : S_sc.card ≤ M + Q_fold + 45 := by omega
                            let δ_sc : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                              ((39 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                            let sem : PVSim.Semantic.Success := ⟨lamQ, chiQ, laterRows.values, hs, rC2.2.1, laterRows.state, laterRows.nextRow⟩
                            let mat4 : Material4 := restrictMaterial4 ⟨x, s.variant, witness, ready, sem⟩
                            let cols4 := b.arith4.columns mat4
                            let cur0 : Cursor4 := initialCursor4 b.arith4 cols4 sem
                            refine (lazyMean_sumcheckStaged_transport b.arith4 cols4 sem x _ _ obs hobs1 10 0 cur0
                              t_sc S_sc ht_sc hfc_sc
                              (fun alpha => E_circ lam chi alpha) (fun alpha => hEcirc0 lam chi alpha)
                              δ_sc (by positivity)
                              (fun _ _ _ t' => hterm t')
                              (fun _ _ t' => hterm t')
                              (fun j hj pfx _ t' hem => by
                                have hj9 : j = 9 := by
                                  by_contra hne
                                  have htr : b.arith4.extraMaskOk (0 + j)
                                      (cur0.alpha ++ List.ofFn (fun i : Fin (j + 1) => realRep.symm (pfx i))) = true := by
                                    simp [b, backbone21, liftArith421, hne]
                                  rw [htr] at hem; exact Bool.noConfusion hem
                                subst hj9
                                simp only [cur0, initialCursor4, Nat.zero_add, List.nil_append] at hem ⊢
                                have hem' : s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (pfx i))) = false := by
                                  simpa [b, backbone21, liftArith421] using hem
                                have hcut9 := hextra lam chi pfx t' hem'
                                have h1le : (1 : ℚ) ≤ cQ_pin3 ^ 2 * cE_pin3 ^ 4 := by
                                  have h1 : (1 : ℚ) ≤ cQ_pin3 ^ 2 := one_le_pow₀ one_le_cQ_pin3
                                  have h2 : (1 : ℚ) ≤ cE_pin3 ^ 4 := one_le_pow₀ one_le_cE_pin3
                                  exact one_le_mul_of_one_le_of_one_le h1 h2
                                haveI : Nonempty (Fin (10 - 10) → QM31) := ⟨fun i => Fin.elim0 i⟩
                                have huniv : uMean (fun rest : Fin (10 - 10) → QM31 =>
                                    E_circ lam chi (fun idx : Fin 10 =>
                                      if h : idx.val < 10 then pfx ⟨idx.val, h⟩
                                      else rest ⟨idx.val - 10, by omega⟩)) = E_circ lam chi pfx := by
                                  have heq : ∀ rest : Fin (10 - 10) → QM31,
                                      (fun idx : Fin 10 =>
                                        if h : idx.val < 10 then pfx ⟨idx.val, h⟩
                                        else rest ⟨idx.val - 10, by omega⟩) = pfx := by
                                    intro rest; funext idx; simp [idx.isLt]
                                  simp_rw [heq]; exact uMean_const _
                                rw [huniv]
                                have hEc_eq : E_circ lam chi pfx =
                                    (cQ_pin3 ^ 2 * cE_pin3 ^ 4) *
                                    (uMean fun t0 => uMean fun t1 => uMean fun g => uMean fun k =>
                                      uMean fun a0 => uMean fun a1 => uMean fun q =>
                                        ind (B ⟨lam, chi, pfx, t0, t1, g, k, a0, a1, q⟩)) := by
                                  dsimp only [E_circ, E_op]; simp_rw [uMean_const_mul]; ring
                                have hmn0 : 0 ≤ uMean (fun t0 => uMean fun t1 => uMean fun g => uMean fun k =>
                                      uMean fun a0 => uMean fun a1 => uMean fun q =>
                                        ind (B ⟨lam, chi, pfx, t0, t1, g, k, a0, a1, q⟩)) :=
                                  uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
                                    uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
                                    uMean_nonneg fun _ => ind_nonneg _
                                nlinarith)
                              (fun curSc alphaVec_w t_c S_c ht_c hS_c hfc_c halpha_eq => by
                                have hSc_le : S_c.card ≤ M + Q_fold + 75 := by omega
                                have hvec_eq : (fun i : Fin 10 => realRep (curSc.alpha.getD i.val PVSim.Semantic.zero)) = alphaVec_w := by
                                  funext i
                                  rw [halpha_eq]
                                  simp only [cur0, initialCursor4, List.nil_append, List.getD_eq_getElem?_getD,
                                    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
                                    realRep.apply_symm_apply]
                                let F25 : QM31 → ℚ := fun t0 => cQ_pin3 * (uMean fun t1 => E_op lam chi alphaVec_w t0 t1)
                                have hF25_0 : ∀ t0, 0 ≤ F25 t0 := fun t0 =>
                                  mul_nonneg hcQ0 (uMean_nonneg fun _ => hEop0 _ _ _ _ _)
                                let δ25 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                  ((36 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                let p25 := (b.arith4.encodeClaims (b.arith4.claimsRecord cols4 curSc.alpha)).1
                                refine (lazyMean_row_transport
                                  (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25))
                                  (semanticAbsorb_len_ne_33 x curSc.state 25 4 p25)
                                  (fun st => realRep (PVSim.Semantic.sample st)) cQ_pin3 qm31_sample_transport _
                                  t_c S_c ht_c (freshPrefix_table_none ht_c hfc_c (semanticAbsorb_take32 x curSc.state 25 4 p25))
                                  (fun v => obs v.2) (fun v => hobs1 v.2) F25 hF25_0 δ25 (by positivity)
                                  (fun a25 b25 c25 hfc25 => by
                                    let t25 := put (put (put t_c (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) a25) (bytes a25 ++ [1]) b25) (bytes a25 ++ [2]) c25
                                    let S25 := insert (bytes a25 ++ [2]) (insert (bytes a25 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) S_c))
                                    have ht25 : TableBounded t25 S25 :=
                                      tableBounded_put (tableBounded_put (tableBounded_put ht_c (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) a25) (bytes a25 ++ [1]) b25) (bytes a25 ++ [2]) c25
                                    have hS25_le : S25.card ≤ M + Q_fold + 78 := by
                                      dsimp only [S25]
                                      have h1 := Finset.card_insert_le (bytes a25 ++ [2]) (insert (bytes a25 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) S_c))
                                      have h2 := Finset.card_insert_le (bytes a25 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) S_c)
                                      have h3 := Finset.card_insert_le (AspisRR.Repaired.frameAddress x (.semantic curSc.state 25 4 p25)) S_c
                                      omega
                                    let t0 := realRep (PVSim.Semantic.sample b25)
                                    let δ26 : ℚ := (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                      ((33 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                    let p26 := (b.arith4.encodeEndpoint (b.arith4.endpointRecord cols4 (circleSample4 false b25))).1
                                    refine (lazyMean_row_transport
                                      (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26))
                                      (semanticAbsorb_len_ne_33 x c25 26 5 p26)
                                      (fun st => realRep (PVSim.Semantic.sample st)) cQ_pin3 qm31_sample_transport _
                                      t25 S25 ht25 (freshPrefix_table_none ht25 hfc25 (semanticAbsorb_take32 x c25 26 5 p26))
                                      (fun v => obs v.2) (fun v => hobs1 v.2) (fun t1 => E_op lam chi alphaVec_w t0 t1)
                                      (fun t1 => hEop0 _ _ _ _ _) δ26 (by positivity)
                                      (fun a26 b26 c26 hfc26 => by
                                        let t26 := put (put (put t25 (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) a26) (bytes a26 ++ [1]) b26) (bytes a26 ++ [2]) c26
                                        let S26 := insert (bytes a26 ++ [2]) (insert (bytes a26 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) S25))
                                        have ht26 : TableBounded t26 S26 :=
                                          tableBounded_put (tableBounded_put (tableBounded_put ht25 (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) a26) (bytes a26 ++ [1]) b26) (bytes a26 ++ [2]) c26
                                        have hS26_le : S26.card ≤ M + Q_fold + 81 := by
                                          dsimp only [S26]
                                          have h1 := Finset.card_insert_le (bytes a26 ++ [2]) (insert (bytes a26 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) S25))
                                          have h2 := Finset.card_insert_le (bytes a26 ++ [1]) (insert (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) S25)
                                          have h3 := Finset.card_insert_le (AspisRR.Repaired.frameAddress x (.semantic c25 26 5 p26)) S25
                                          omega
                                        let t1 := realRep (PVSim.Semantic.sample b26)
                                        dsimp only
                                        by_cases heqz : decide (circleSample4 false b25 = circleSample4 true b26) = true
                                        · rw [if_pos heqz]
                                          have hreq : realCircle false t0 = realCircle true t1 := by
                                            have hz : circleSample4 false b25 = circleSample4 true b26 := of_decide_eq_true heqz
                                            unfold realCircle
                                            simp only [t0, t1, realRep.symm_apply_apply]
                                            rw [← circleSample4_eq_ofQ false b25, ← circleSample4_eq_ofQ true b26, hz]
                                          rw [hvec_eq]
                                          have heq := heqcirc lam chi alphaVec_w t0 t1 t26 hreq
                                          have h1le : (1 : ℚ) ≤ cE_pin3 ^ 4 := one_le_pow₀ one_le_cE_pin3
                                          have hmn0 : 0 ≤ uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 =>
                                              uMean fun q => ind (B ⟨lam, chi, alphaVec_w, t0, t1, g, k, a0, a1, q⟩) :=
                                            uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
                                              uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _
                                          have hpos : 0 ≤ δ26 := by positivity
                                          dsimp only [E_op]; nlinarith
                                        · rw [if_neg heqz]
                                          have hstart_fresh : t26 (OpeningFrame5.start s.variant c26).address = none :=
                                            freshPrefix_table_none_suffix ht26 hfc26 (openingStart_suffix s.variant c26)
                                          refine (lazyMean_openingStaged_transport b.arith5
                                            (restrictMaterial5 ⟨mat4, curSc.alpha, circleSample4 false b25, circleSample4 true b26⟩)
                                            x s.variant c26 attempt ctx saltSeed onTerminal onQueryExhaust _
                                            t26 S26 ht26 hstart_fresh obs hobs1
                                            (fun g k a0 a1 q => ind (B ⟨lam, chi, alphaVec_w, t0, t1, g, k, a0, a1, q⟩))
                                            (fun _ _ _ _ _ => ind_nonneg _) countExhaust
                                            hterm hexh
                                            (fun g k a0 a1 qEmb t' => by
                                              have hpos_props :
                                                  (List.ofFn (fun i : Fin 22 => (qEmb i).val)).length = 22 ∧
                                                  (List.ofFn (fun i : Fin 22 => (qEmb i).val)).Nodup ∧
                                                  (∀ v ∈ List.ofFn (fun i : Fin 22 => (qEmb i).val), v < 4 * 65536) := by
                                                refine ⟨by simp, ?_, ?_⟩
                                                · rw [List.nodup_ofFn]
                                                  intro i j hij
                                                  exact qEmb.injective (Fin.ext hij)
                                                · intro v hv
                                                  rw [List.mem_ofFn] at hv
                                                  obtain ⟨i, rfl⟩ := hv
                                                  exact (qEmb i).isLt
                                              have hq_eq :
                                                  (if h : (List.ofFn (fun i : Fin 22 => (qEmb i).val)).length = 22 ∧
                                                      (List.ofFn (fun i : Fin 22 => (qEmb i).val)).Nodup ∧
                                                      (∀ v ∈ List.ofFn (fun i : Fin 22 => (qEmb i).val), v < 4 * 65536) then
                                                    { toFun := fun i => ⟨(List.ofFn (fun j : Fin 22 => (qEmb j).val))[i.val]'(by omega), h.2.2 _ (List.getElem_mem _)⟩
                                                      inj' := fun i j hij => by
                                                        apply Fin.ext
                                                        exact (List.Nodup.getElem_inj_iff h.2.1).mp (congrArg Fin.val hij) }
                                                  else defaultQueries) = qEmb := by
                                                rw [dif_pos hpos_props]
                                                apply Function.Embedding.ext; intro i
                                                apply Fin.ext
                                                simp only [Function.Embedding.coeFn_mk, List.getElem_ofFn]
                                              rw [hvec_eq, hq_eq]
                                              exact hchal ⟨lam, chi, alphaVec_w, t0, t1, g, k, a0, a1, qEmb⟩ t')).trans ?_
                                          dsimp only [E_op, δ26]
                                          have hcoll_op : ((32 * (S26.card + Q_fold + 20) + 300 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                              ((33 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                            apply div_le_div_of_nonneg_right _ (by positivity)
                                            have hnum : 32 * (S26.card + Q_fold + 20) + 300 ≤ 33 * (M + 2 * Q_fold + 200) := by
                                              have : S26.card + Q_fold + 20 ≤ M + 2 * Q_fold + 101 :=
                                                (Nat.add_le_add_right (Nat.add_le_add_right hS26_le Q_fold) 20).trans (le_of_eq (by ring))
                                              have h1 : 32 * (S26.card + Q_fold + 20) + 300 ≤ 32 * (M + 2 * Q_fold + 101) + 300 :=
                                                Nat.add_le_add_right (Nat.mul_le_mul_left 32 this) 300
                                              have h2 : 32 * (M + 2 * Q_fold + 101) + 300 ≤ 33 * (M + 2 * Q_fold + 200) := by
                                                linarith
                                              exact h1.trans h2
                                            exact_mod_cast hnum
                                          linarith)).trans ?_
                                    dsimp only [F25, δ25, δ26]
                                    have hnum : (33 * (M + 2 * Q_fold + 200) + (3 * S25.card + 6) : ℕ) ≤
                                        36 * (M + 2 * Q_fold + 200) := by linarith [hS25_le]
                                    have hcoll26 : ((33 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                        ((3 * S25.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                        ((36 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                      rw [← add_div, ← Nat.cast_add]
                                      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                    linarith)).trans ?_
                                have hF25_eq : cQ_pin3 * uMean F25 = E_circ lam chi alphaVec_w := by
                                  dsimp only [E_circ, F25]; rw [uMean_const_mul]; ring
                                have hnum : (36 * (M + 2 * Q_fold + 200) + (3 * S_c.card + 6) : ℕ) ≤
                                    39 * (M + 2 * Q_fold + 200) := by linarith [hSc_le]
                                have hcoll25 : ((36 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                    ((3 * S_c.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                    ((39 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                  rw [← add_div, ← Nat.cast_add]
                                  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                dsimp only [δ_sc, δ25] at *
                                linarith)).trans ?_
                            dsimp only [E_sc, B_sc, δ_sc]
                            have hnum : (39 * (M + 2 * Q_fold + 200) + 10 * (3 * S_sc.card + 90) : ℕ) ≤
                                69 * (M + 2 * Q_fold + 200) := by linarith [hSsc_le]
                            have hcollsc : ((39 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                ((10 * (3 * S_sc.card + 9 * 10) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                ((69 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                              rw [← add_div, ← Nat.cast_add]
                              exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                            linarith)).trans ?_
                        dsimp only [B_rows, B_sc]
                        have hnum : (69 * (M + 2 * Q_fold + 200) + 13 * (3 * S_r.card + 117) : ℕ) ≤
                            108 * (M + 2 * Q_fold + 200) := by linarith [hSr_le]
                        have hcollr : ((69 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                            ((13 * (3 * S_r.card + 9 * 13) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                            ((108 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                          rw [← add_div, ← Nat.cast_add]
                          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                        linarith)).trans ?_
                    dsimp only [B_rows, B_after_c2]
                    have hnum : (108 * (M + 2 * Q_fold + 200) + 2 * (S_c2.card + 1) : ℕ) ≤
                        110 * (M + 2 * Q_fold + 200) := by linarith [hSc2_le]
                    have hcoll1' : ((108 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                        ((2 * (S_c2.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                        ((110 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                      rw [← add_div, ← Nat.cast_add]
                      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                    linarith))).trans ?_
  rw [htop_eq]
  dsimp only [δ0, deltaColl_transcript]
  have hnum : (111 * (M + 2 * Q_fold + 200) + (3 * S.card + 6) : ℕ) ≤
      120 * (M + 2 * Q_fold + 200) := by unfold Q_fold; omega
  have hcoll0 : ((111 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
      ((3 * S.card + 6 : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
      ((120 * (M + 2 * Q_fold + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
  linarith

/-! ## 6. Headline Post-Prelude Corollaries: General Event `B` and Real Refusal -/

/-- **General One-Attempt Random-Oracle Transport for ANY Event `B : AttemptChallenge → Prop`**
(fixed payment `s`, fixed masks `ready`, fresh starting state `s0`):
over a uniformly random oracle starting from table `t` (`TableBounded t S`, `S.card ≤ M`),
the probability that the attempt draws a complete challenge tuple `x` with `x ∈ B` is at most
`transportC_pin3 * failFrac B + deltaColl_transcript M`,
where `transportC_pin3 = cQ_pin3^14 * cE_pin3^4 ≤ 127/125`. -/
theorem postPrelude_event_transport_le {C D : Type}
    (s : CallInputs21 C D) (witness : Witness) (ready : Ready) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (s0 : State) (pad : PVSim.Semantic.Padding)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M) (hfs0 : FreshPrefix s0 S)
    (B : AttemptChallenge → Prop) :
    lazyMean (postPreludeStaged s witness ready attempt ctx saltSeed s0 pad
      (.done false) (fun _ _ => .done false) (fun _ _ _ => .done false)
      (fun _ _ _ _ _ => .done false) (.done false) (fun x => .done (decide (B x))))
      t (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac B : ℚ) + deltaColl_transcript M := by
  have h := postPrelude_master_transport_le s witness ready attempt ctx saltSeed s0 pad
    (.done false) (fun _ _ => .done false) (fun _ _ _ => .done false)
    (fun _ _ _ _ _ => .done false) (.done false) (fun x => .done (decide (B x)))
    t S M ht hSM hfs0 (fun b => ind (b = true)) (fun _ => ind_le_one _) B false
    (fun _ => by simp [lazyMean, ind])
    (fun lam chi _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun lam chi alpha _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun lam chi alpha t0 t1 _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun _ => by simp [lazyMean, ind])
    (fun x _ => by
      simp only [lazyMean, ind, decide_eq_true_eq]
      exact le_rfl)
  simpa using h

private theorem vec7_apply_eq_of_lt5 {α β : Type*} (eval : α → β)
    (a b c d e f₁ g₁ f₂ g₂ : α) (k : Fin 7) (hk : k.val < 5) :
    eval ((![a, b, c, d, e, f₁, g₁] : Fin 7 → α) k) =
      eval ((![a, b, c, d, e, f₂, g₂] : Fin 7 → α) k) := by
  revert hk
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun k =>
    Fin.cases ?_ (fun k => Fin.cases ?_ (fun k hk => ?_) k) k) k) k) k
  · intro _; simp only [Matrix.cons_val_zero]
  · intro _; simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  · intro _; simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  · intro _; simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  · intro _; simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  · simp only [Fin.val_succ] at hk; omega

/-- `early16` and `earlySearch` depend only on `order`, `first`, `inactive`, `alpha`, and `shift`
(never on the circle points `zx`/`zy`, `gamma`, `kappa`, `alpha0`, `alpha1`, or `queries`). -/
private theorem early_iff_of_same_fields {Ch : Type}
    (c₁ c₂ : PTOP.GuardModel.Public Ch)
    (horder : c₁.order = c₂.order) (hfirst : c₁.first = c₂.first)
    (hinact : c₁.inactive = c₂.inactive) (halpha : c₁.alpha = c₂.alpha)
    (hshift : c₁.shift = c₂.shift) :
    (PTOP.GuardModel.early16 c₁ ↔ PTOP.GuardModel.early16 c₂) ∧
    (PTOP.GuardModel.earlySearch c₁ ↔ PTOP.GuardModel.earlySearch c₂) := by
  have hin : PTOP.GuardModel.inactive c₁ = PTOP.GuardModel.inactive c₂ := by
    funext r
    unfold PTOP.GuardModel.inactive PTOP.LinkModelPivot.allInactive
    rw [hinact]
  have hrw : ∀ (kind : Fin 7), kind.val < 5 → ∀ r,
      PTOP.GuardModel.rawWeight c₁ kind r = PTOP.GuardModel.rawWeight c₂ kind r := by
    intro kind hkind r
    unfold PTOP.GuardModel.rawWeight PTOP.GuardModel.weightAt PTOP.LinkModelPivot.allInactive
      PTOP.LateRows.functionals
    rw [horder, hfirst, hinact, halpha, hshift]
    exact vec7_apply_eq_of_lt5
      (fun (L : ((Fin 10 → Bool) → QM31) →ₗ[QM31] QM31) => L (Pi.single (PTOP.GuardModel.physicalRow r) 1))
      _ _ _ _ _ _ _ _ _ kind hkind
  have hraw16 : ∀ r (k : Fin 16),
      PTOP.GuardModel.raw c₁ r (Fin.castLE (by omega) k) =
      PTOP.GuardModel.raw c₂ r (Fin.castLE (by omega) k) := by
    intro r k
    unfold PTOP.GuardModel.raw
    have hk24 : (Fin.castLE (by omega : 16 ≤ 112) k).val < 24 := by
      have := k.isLt; simp; omega
    simp only [hk24, ↓reduceDIte]
    have hkind5 : (⟨1 + (Fin.castLE (by omega : 16 ≤ 112) k).val / 4, by omega⟩ : Fin 7).val < 5 := by
      have := k.isLt; simp; omega
    rw [hrw _ hkind5 r]
  have hbal16 : ∀ r (k : Fin 16),
      PTOP.GuardModel.balancedRaw c₁ 1023 r (Fin.castLE (by omega) k) =
      PTOP.GuardModel.balancedRaw c₂ 1023 r (Fin.castLE (by omega) k) := by
    intro r k
    unfold PTOP.GuardModel.balancedRaw
    rw [hin]
    split_ifs
    · change PTOP.GuardModel.raw c₁ r (Fin.castLE (by omega) k) -
          PTOP.GuardModel.raw c₁ 1023 (Fin.castLE (by omega) k) =
        PTOP.GuardModel.raw c₂ r (Fin.castLE (by omega) k) -
          PTOP.GuardModel.raw c₂ 1023 (Fin.castLE (by omega) k)
      rw [hraw16 r k, hraw16 1023 k]
    · exact hraw16 r k
  have he16 : PTOP.GuardModel.early16 c₁ ↔ PTOP.GuardModel.early16 c₂ := by
    unfold PTOP.GuardModel.early16 PTOP.GuardModel.covered
    have hproj : (fun r (k : Fin 16) => PTOP.GuardModel.balancedRaw c₁ 1023 r (Fin.castLE (by omega) k)) =
        (fun r (k : Fin 16) => PTOP.GuardModel.balancedRaw c₂ 1023 r (Fin.castLE (by omega) k)) := by
      funext r k; exact hbal16 r k
    simp only [hproj]
  have hsl : PTOP.GuardModel.semanticLinear c₁ = PTOP.GuardModel.semanticLinear c₂ := by
    funext lane row round; unfold PTOP.GuardModel.semanticLinear; rw [halpha]
  have hpc : PTOP.GuardModel.polyCoefficient c₁ = PTOP.GuardModel.polyCoefficient c₂ := by
    funext lane row round k; unfold PTOP.GuardModel.polyCoefficient; rw [hsl]
  have hsp : PTOP.GuardModel.semanticPrefix c₁ = PTOP.GuardModel.semanticPrefix c₂ := by
    funext row round; unfold PTOP.GuardModel.semanticPrefix; rw [halpha]
  have hse : PTOP.GuardModel.semantics c₁ = PTOP.GuardModel.semantics c₂ := by
    funext lane row coord; unfold PTOP.GuardModel.semantics; rw [hsp, hpc]
  have hbse : PTOP.GuardModel.balancedSemantics c₁ = PTOP.GuardModel.balancedSemantics c₂ := by
    funext lane row; unfold PTOP.GuardModel.balancedSemantics; rw [hin, hse]
  have hcov : PTOP.GuardModel.coverageColumn c₁ = PTOP.GuardModel.coverageColumn c₂ := by
    funext j coord
    unfold PTOP.GuardModel.coverageColumn
    rcases PTOP.GuardModel.coverageCell j with ⟨lane, row, beta⟩
    dsimp only
    by_cases h1 : coord.val < 1084
    · simp only [h1, ↓reduceDIte, hbse]
    · simp only [h1, ↓reduceDIte]
      refine if_congr Iff.rfl ?_ rfl
      simp only [hin]
      rw [hrw _ (by dsimp; omega) row, hrw _ (by dsimp; omega) 0]
  have hes : PTOP.GuardModel.earlySearch c₁ ↔ PTOP.GuardModel.earlySearch c₂ := by
    unfold PTOP.GuardModel.earlySearch
    rw [hin, hcov]
  exact ⟨he16, hes⟩

/-- Unconditional equivalence of `early16` and `earlySearch` between `realIssuedOf x` and
`issuedOf fallback x` for every `fallback` and every `x : AttemptChallenge` (even on `circleBad`). -/
theorem realIssuedOf_early_iff (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (PTOP.GuardModel.early16 (realIssuedOf x) ↔ PTOP.GuardModel.early16 (issuedOf fallback x)) ∧
    (PTOP.GuardModel.earlySearch (realIssuedOf x) ↔ PTOP.GuardModel.earlySearch (issuedOf fallback x)) := by
  have hgen : ∀ (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
      (qp : Nat → QM31 × QM31) (fp : Nat → WideE × WideE),
      let c₁ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp
        (toRealPublicChallenges7 x)
      let c₂ := PTOP.ComposeArithmetic22P.challengeOf22 g realRep PTOP.Satisfier.ext qp fp
        (toPublicChallenges7 fallback x)
      (PTOP.GuardModel.early16 c₁ ↔ PTOP.GuardModel.early16 c₂) ∧
      (PTOP.GuardModel.earlySearch c₁ ↔ PTOP.GuardModel.earlySearch c₂) :=
    fun g qp fp => early_iff_of_same_fields _ _ rfl rfl rfl rfl rfl
  exact hgen _ _ _

/-- **Post-Prelude Refusal Transport (all 6 challenge-side refusal exits + `.queryExhausted`)**:
bounds the probability of refusing via `.helperPole`, `.extraMask9`, `.equalCirclePoints`,
`.queryExhausted`, `.traceGuard`, `.guard4`, or `.publicCheck` by
`transportC_pin3 * failFrac (RefusedReal badPole) + 1 / 2^454 + deltaColl_transcript M`. -/
theorem postPrelude_refusal_transport_le {C D : Type}
    (s : CallInputs21 C D) (witness : Witness) (ready : Ready) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (s0 : State) (pad : PVSim.Semantic.Padding)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M) (hfs0 : FreshPrefix s0 S)
    (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (realIssuedOf x) ∨
      ¬ PTOP.GuardModel.earlySearch (realIssuedOf x)) :
    lazyMean (postPreludeStaged s witness ready attempt ctx saltSeed s0 pad
      (.done false) (fun _ _ => .done true) (fun _ _ _ => .done true)
      (fun _ _ _ _ _ => .done true) (.done true)
      (fun x =>
        let ch := toRealPublicChallenges7 x
        .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                       ManySpend.Quick.realModelGuard4 ch = false ∨
                       ManySpend.Quick.realModelNonDegenerateCheck ch = false))))
      t (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac (RefusedReal badPole) : ℚ) +
        1 / (2 : ℚ) ^ 454 + deltaColl_transcript M := by
  have h := postPrelude_master_transport_le s witness ready attempt ctx saltSeed s0 pad
    (.done false) (fun _ _ => .done true) (fun _ _ _ => .done true)
    (fun _ _ _ _ _ => .done true) (.done true)
    (fun x =>
      let ch := toRealPublicChallenges7 x
      .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                     ManySpend.Quick.realModelGuard4 ch = false ∨
                     ManySpend.Quick.realModelNonDegenerateCheck ch = false)))
    t S M ht hSM hfs0 (fun b => ind (b = true)) (fun _ => ind_le_one _)
    (RefusedReal badPole) true
    (fun _ => by simp [lazyMean, ind])
    (fun lam chi _ hh => by
      have hp : chi ∈ badPole lam := hpole_imp lam chi hh
      have hall : ∀ (alpha : Fin 10 → QM31) t0 t1 g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro alpha t0 t1 g k a0 a1 q
        simp only [ind, RefusedReal, hp, true_or, ↓reduceIte]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun lam chi alpha _ hem => by
      have hall : ∀ t0 t1 g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro t0 t1 g k a0 a1 q
        have hmem : RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩ := by
          rcases hextra_imp ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩ hem with he | he16 | hes
          · exact Or.inr (Or.inr (Or.inl he))
          · exact Or.inr (Or.inr (Or.inr (Or.inl he16)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hes))))
        simp [ind, hmem]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun lam chi alpha t0 t1 _ heq => by
      have hall : ∀ g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro g k a0 a1 q
        have hmem : RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩ :=
          Or.inr (Or.inl heq)
        simp [ind, hmem]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun x _ => by
      simp only [lazyMean, decide_eq_true_eq]
      apply ind_mono
      rintro (htg | hg4 | hnd)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htg)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg4))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hnd)))))))
  simpa using h

/-- **Coupled Post-Prelude Refusal Transport (via Circle Coupling Lemma `failFrac_refusedReal_le_exact`)**:
bridges the real circle map `circleSample4` to G34's `Refused fallback badPole` for ANY `fallback`,
adding the exact coupling term `transportC_pin3 * (2 * P^2 / P^4)`. -/
theorem postPrelude_refusal_transport_coupled_le {C D : Type}
    (s : CallInputs21 C D) (witness : Witness) (ready : Ready) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (s0 : State) (pad : PVSim.Semantic.Padding)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M) (hfs0 : FreshPrefix s0 S)
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) :
    lazyMean (postPreludeStaged s witness ready attempt ctx saltSeed s0 pad
      (.done false) (fun _ _ => .done true) (fun _ _ _ => .done true)
      (fun _ _ _ _ _ => .done true) (.done true)
      (fun x =>
        let ch := toRealPublicChallenges7 x
        .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                       ManySpend.Quick.realModelGuard4 ch = false ∨
                       ManySpend.Quick.realModelNonDegenerateCheck ch = false))))
      t (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
        1 / (2 : ℚ) ^ 454 + deltaColl_transcript M := by
  have hextra_real : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (realIssuedOf x) ∨
      ¬ PTOP.GuardModel.earlySearch (realIssuedOf x) := by
    intro x hem
    have ⟨h16, hs⟩ := realIssuedOf_early_iff fallback x
    rcases hextra_imp x hem with he | he16 | hes
    · exact Or.inl he
    · exact Or.inr (Or.inl (mt h16.mp he16))
    · exact Or.inr (Or.inr (mt hs.mp hes))
  have h1 := postPrelude_refusal_transport_le s witness ready attempt ctx saltSeed s0 pad
    t S M ht hSM hfs0 badPole hpole_imp hextra_real
  have hcoup : (failFrac (RefusedReal badPole) : ℚ) ≤
      (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        (2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4) := by
    have hnn := Circle.failFrac_refusedReal_le_exact fallback badPole
    exact_mod_cast hnn
  have hc0 : 0 ≤ transportC_pin3 := by
    unfold transportC_pin3
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14)
      (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
  have hmul : transportC_pin3 * (failFrac (RefusedReal badPole) : ℚ) ≤
      transportC_pin3 * ((failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        (2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) :=
    mul_le_mul_of_nonneg_left hcoup hc0
  linarith

#print axioms lazyMean_row_transport
#print axioms lazyMean_queryCode5_transport
#print axioms postPrelude_master_transport_le
#print axioms postPrelude_event_transport_le
#print axioms realIssuedOf_early_iff
#print axioms postPrelude_refusal_transport_le
#print axioms postPrelude_refusal_transport_coupled_le

end AspisCPT.Law

