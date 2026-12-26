import P16.SimTape
import P16.AdaptiveSound

noncomputable section
namespace V2.SimSound
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

/-! ### Part 1: Byte-key classification & `byteRun` consistency -/

theorem byteRun_consistent_aux (u : Exchange.User) (Q : ℕ) (tr : Exchange.Trace) (w : Words Q)
    (hcons : ∀ k d₁ d₂, (k, d₁) ∈ tr → (k, d₂) ∈ tr → d₁ = d₂) :
    ∀ k d₁ d₂, (k, d₁) ∈ byteRun u Q tr w → (k, d₂) ∈ byteRun u Q tr w → d₁ = d₂ := by
  induction Q generalizing tr with
  | zero => exact hcons
  | succ Q' ih =>
    simp only [byteRun]
    apply ih
    intro k d₁ d₂ h1 h2
    set k₀ := u Q' tr
    set y₀ := (tr.lookup k₀).getD (w 0)
    have hnew : ∀ d, (k₀, d) ∈ tr → d = y₀ := by
      intro d hd
      cases hlu : tr.lookup k₀ with
      | some v =>
        simp only [y₀, hlu, Option.getD_some]
        exact hcons k₀ d v hd (mem_of_lookup_eq_some hlu)
      | none =>
        exfalso
        have hmem_ne : ∀ (l : Exchange.Trace), (k₀, d) ∈ l → l.lookup k₀ ≠ none := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons p tl iht =>
            intro h
            rcases List.mem_cons.mp h with rfl | htl
            · simp [List.lookup]
            · by_cases heq : k₀ = p.1
              · simp [List.lookup, heq]
              · have hb : (k₀ == p.1) = false := beq_eq_false_iff_ne.mpr heq
                simp only [List.lookup, hb]; exact iht htl
        exact hmem_ne tr hd hlu
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · rw [(Prod.mk.inj h1').2, (Prod.mk.inj h2').2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
      exact (hnew d₂ h2').symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
      exact hnew d₁ h1'
    · exact hcons k d₁ d₂ h1' h2'

theorem byteRun_consistent (u : Exchange.User) (Q : ℕ) (w : Words Q) :
    ∀ k d₁ d₂, (k, d₁) ∈ byteRun u Q [] w → (k, d₂) ∈ byteRun u Q [] w → d₁ = d₂ :=
  byteRun_consistent_aux u Q [] w (fun _ _ _ h => by cases h)

theorem lookup_eq_some_iff_mem_of_consistent {tr : Exchange.Trace}
    (hcons : ∀ k d₁ d₂, (k, d₁) ∈ tr → (k, d₂) ∈ tr → d₁ = d₂) (k : Bytes) (d : Digest) :
    tr.lookup k = some d ↔ (k, d) ∈ tr := by
  constructor
  · exact mem_of_lookup_eq_some
  · intro hmem
    cases hlu : tr.lookup k with
    | some v =>
      exact congrArg some (hcons k v d (mem_of_lookup_eq_some hlu) hmem)
    | none =>
      exfalso
      induction tr with
      | nil => cases hmem
      | cons p tl ih =>
        rcases List.mem_cons.mp hmem with rfl | htl
        · simp [List.lookup] at hlu
        · by_cases heq : k = p.1
          · subst heq; simp [List.lookup] at hlu
          · have hb : (k == p.1) = false := beq_eq_false_iff_ne.mpr heq
            simp only [List.lookup, hb] at hlu
            exact ih (fun k' a b ha hb' => hcons k' a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb'))
              htl hlu

theorem branch_len (l r : Digest) : (Exchange.branch l r).length = 66 := by
  simp [Exchange.branch, octets]

theorem leaf_len {k : Bytes} (h : Exchange.leaf k) : k.length = 546 ∨ k.length = 194 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

theorem not_leaf_or_branch_of_len {k : Bytes}
    (h66 : k.length ≠ 66) (h194 : k.length ≠ 194) (h546 : k.length ≠ 546) :
    ¬ Exchange.leaf k ∧ ∀ l r, k ≠ Exchange.branch l r := by
  refine ⟨fun hl => ?_, fun l r hb => ?_⟩
  · rcases leaf_len hl with h | h <;> omega
  · rw [hb, branch_len] at h66; exact h66 rfl

theorem framed_len_props {x : Bytes} {r : ℕ} (h : framed x r) :
    x.length ≠ 0 ∧ x.length ≠ 66 ∧ x.length ≠ 194 ∧ x.length ≠ 546 ∧
    x.length ≠ Exchange.header.length + 2037 + 32 ∧ ¬ (33 ≤ x.length ∧ x.length ≤ 35) := by
  obtain ⟨tg, n, hsh, hlen, _⟩ := h
  obtain ⟨h2139, h66, h194, h546⟩ := shape_props r tg n hsh
  have hge38 : 38 ≤ 38 + tg.length + n := by omega
  rw [header_length]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem framed_not_merkle {x : Bytes} {r : ℕ} (h : framed x r) :
    ¬ Exchange.leaf x ∧ ∀ l r', x ≠ Exchange.branch l r' := by
  have hp := framed_len_props h
  exact not_leaf_or_branch_of_len hp.2.1 hp.2.2.1 hp.2.2.2.1

theorem drop32_eq2_not_merkle {x : Bytes} (h : x.drop 32 = [2]) :
    x.length = 33 ∧ ¬ Exchange.leaf x ∧ ∀ l r, x ≠ Exchange.branch l r := by
  have hlen : x.length = 33 := by
    have h1 := congrArg List.length h
    rw [List.length_drop] at h1
    simp at h1; omega
  exact ⟨hlen, not_leaf_or_branch_of_len (by omega) (by omega) (by omega)⟩

theorem slot_some_len {e : Fin orderF ≃ F} {r : ℕ} {suf : Bytes} {n : ℕ} {sl : Slot e}
    (h : Exchange.slot e r suf n = some sl) :
    1 ≤ suf.length ∧ suf.length ≤ 3 ∧ suf[0]? = some 1 := by
  unfold Exchange.slot at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, hpos, _⟩ := h
  unfold Exchange.position at hpos
  split at hpos
  · simp
  · simp
  · simp
  · cases hpos

theorem stageOf_ne_copy0 (m : ℕ) : ¬ ((stageOf m).1 = .copy ∧ (stageOf m).2 = 0) := by
  intro ⟨h1, h2⟩
  unfold stageOf at h1 h2
  by_cases ha : m ≤ 3
  · rw [if_pos ha] at h1 h2; dsimp at h2; omega
  rw [if_neg ha] at h1 h2
  by_cases hb : 5 ≤ m ∧ m ≤ 14
  · rw [if_pos hb] at h1; cases h1
  rw [if_neg hb] at h1 h2
  by_cases hc : 17 ≤ m ∧ m ≤ 26
  · rw [if_pos hc] at h1; cases h1
  rw [if_neg hc] at h1 h2
  by_cases hd : 50 ≤ m ∧ m ≤ 55
  · rw [if_pos hd] at h1; cases h1
  rw [if_neg hd] at h1 h2
  split at h1 <;> cases h1

theorem parse_copy0_len {x payload : Bytes} {d r : Digest}
    (h : parse x = .ask .copy 0 payload d r) :
    x.length = Exchange.header.length + 2037 + 32 ∧
    ¬ Exchange.leaf x ∧ ∀ l r', x ≠ Exchange.branch l r' := by
  unfold parse at h
  by_cases h1 : x = Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34)
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : Exchange.leaf x
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : x.length = Exchange.header.length + 2037 + 32 ∧ x.take Exchange.header.length = Exchange.header
  · have hlen := h3.1
    rw [header_length] at hlen
    exact ⟨h3.1, not_leaf_or_branch_of_len (by omega) (by omega) (by omega)⟩
  rw [if_neg h3] at h
  by_cases h4 : x.length = 66 ∧ x.take 34 = Exchange.reseed
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h5 : framed x (row x)
  · rw [if_pos h5] at h
    injection h with ht hn _ _ _
    exact absurd ⟨ht, hn⟩ (stageOf_ne_copy0 (row x))
  rw [if_neg h5] at h
  by_cases h6 : 33 ≤ x.length ∧ x.length ≤ 36 ∧ (x[32]? = some 1 ∨ x[32]? = some 2)
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h; cases h

theorem parse_prevState_some {x : Bytes} {d : Digest}
    (h : previousState (parse x) = some d) :
    ¬ Exchange.leaf x ∧ (∀ l r, x ≠ Exchange.branch l r) ∧ x ≠ [] ∧
    ((x.length = 66 ∧ x.take 34 = Exchange.reseed ∧ Exchange.digest x 34 = d) ∨
     (x.length ≠ 66 ∧ x.length ≠ Exchange.header.length + 2037 + 32 ∧ Exchange.digest x 0 = d)) := by
  unfold parse at h
  by_cases h1 : x = Exchange.branch (Exchange.digest x 2) (Exchange.digest x 34)
  · rw [if_pos h1] at h; simp [previousState] at h
  rw [if_neg h1] at h
  by_cases h2 : Exchange.leaf x
  · rw [if_pos h2] at h; simp [previousState] at h
  rw [if_neg h2] at h
  by_cases h3 : x.length = Exchange.header.length + 2037 + 32 ∧ x.take Exchange.header.length = Exchange.header
  · rw [if_pos h3] at h; simp [previousState] at h
  rw [if_neg h3] at h
  by_cases h4 : x.length = 66 ∧ x.take 34 = Exchange.reseed
  · rw [if_pos h4] at h
    simp only [previousState, Option.some.injEq] at h
    refine ⟨h2, fun l r hb => ?_, by intro he; rw [he] at h4; simp at h4, Or.inl ⟨h4.1, h4.2, h⟩⟩
    have hhead : (Exchange.branch l r).head? = (x.take 34).head? := by
      rw [← hb]; cases x with | nil => simp at h4 | cons a _ => rfl
    rw [h4.2] at hhead
    exact (by decide : (some (0x52 : UInt8)) ≠ some 0x55) hhead
  rw [if_neg h4] at h
  by_cases h5 : framed x (row x)
  · rw [if_pos h5] at h
    have hdeq : Exchange.digest x 0 = d := by
      have hne := stageOf_ne_copy0 (row x)
      revert h hne
      generalize stageOf (row x) = stg
      rcases stg with ⟨t, n⟩
      intro h hne
      cases t <;> cases n <;> simp only [previousState, Option.some.injEq] at h
      · cases h
      all_goals exact h
    have hp := framed_len_props h5
    refine ⟨h2, (framed_not_merkle h5).2, by intro he; rw [he] at hp; exact hp.1 rfl,
      Or.inr ⟨hp.2.1, hp.2.2.2.2.1, hdeq⟩⟩
  rw [if_neg h5] at h
  by_cases h6 : 33 ≤ x.length ∧ x.length ≤ 36 ∧ (x[32]? = some 1 ∨ x[32]? = some 2)
  · rw [if_pos h6] at h
    simp only [previousState, Option.some.injEq] at h
    have hlen : 33 ≤ x.length ∧ x.length ≤ 36 := ⟨h6.1, h6.2.1⟩
    have hnm := not_leaf_or_branch_of_len (k := x) (by omega) (by omega) (by omega)
    refine ⟨hnm.1, hnm.2, by intro he; rw [he] at hlen; simp at hlen,
      Or.inr ⟨by omega, by rw [header_length]; omega, h⟩⟩
  rw [if_neg h6] at h; simp [previousState] at h

/-! ### Part 2: `TraceEmbed` index map, `lookup`, `entry`, `beforeRead`, and `producer` transfer -/

theorem entry_cons_last (k : Bytes) (d : Digest) (tl : Exchange.Trace) :
    Exchange.entry ((k, d) :: tl) ⟨tl.length, Nat.lt_succ_self tl.length⟩ = some (k, d) := by
  unfold Exchange.entry
  have h : tl.length + 1 - (tl.length + 1) = 0 := Nat.sub_self _
  rw [show (⟨tl.length, Nat.lt_succ_self tl.length⟩ : Fin (tl.length + 1)).val = tl.length from rfl, h]
  rfl

theorem beforeRead_cons_last (k : Bytes) (d : Digest) (tl : Exchange.Trace) :
    beforeRead ((k, d) :: tl) ⟨tl.length, Nat.lt_succ_self tl.length⟩ = tl := by
  unfold beforeRead
  have h : tl.length + 1 - tl.length = 1 := by omega
  rw [show (⟨tl.length, Nat.lt_succ_self tl.length⟩ : Fin (tl.length + 1)).val = tl.length from rfl, h]
  rfl

theorem entry_cons_lt (k : Bytes) (d : Digest) (tl : Exchange.Trace) (i : Fin tl.length) :
    Exchange.entry ((k, d) :: tl) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = Exchange.entry tl i := by
  unfold Exchange.entry
  have h : tl.length + 1 - (i.val + 1) = (tl.length - (i.val + 1)) + 1 := by omega
  dsimp only
  rw [h, List.drop_succ_cons]

theorem beforeRead_cons_lt (k : Bytes) (d : Digest) (tl : Exchange.Trace) (i : Fin tl.length) :
    beforeRead ((k, d) :: tl) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = beforeRead tl i := by
  unfold beforeRead
  have h : tl.length + 1 - i.val = (tl.length - i.val) + 1 := by omega
  dsimp only
  rw [h, List.drop_succ_cons]

theorem entry_mem {tr : Exchange.Trace} {i : Fin tr.length} {k : Bytes} {d : Digest}
    (h : Exchange.entry tr i = some (k, d)) : (k, d) ∈ tr := by
  unfold Exchange.entry at h
  have hlt : tr.length - (i.val + 1) < tr.length := by omega
  have h1 : (tr.drop (tr.length - (i.val + 1))).head? = some tr[tr.length - (i.val + 1)] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hlt]
  rw [h1, Option.some.injEq] at h
  rw [← h]
  exact List.getElem_mem hlt

theorem beforeRead_length (tr : Exchange.Trace) (i : Fin tr.length) :
    (beforeRead tr i).length = i.val := by
  unfold beforeRead; rw [List.length_drop]; omega

theorem entry_beforeRead_eq (tr : Exchange.Trace) (k : Fin tr.length) (idx : ℕ)
    (hlt : idx < (beforeRead tr k).length) :
    Exchange.entry (beforeRead tr k) ⟨idx, hlt⟩ =
      Exchange.entry tr ⟨idx, lt_trans (by rw [beforeRead_length] at hlt; exact hlt) k.isLt⟩ := by
  have hlt_k : idx < k.val := by rw [beforeRead_length] at hlt; exact hlt
  have hlen : (tr.drop (tr.length - k.val)).length = k.val := by rw [List.length_drop]; omega
  unfold Exchange.entry beforeRead
  dsimp only
  rw [hlen, List.drop_drop]
  have hadd : tr.length - k.val + (k.val - (idx + 1)) = tr.length - (idx + 1) := by omega
  rw [hadd]

theorem traceEmbed_exists_map {P_tx : Store} {t_a t_m : Exchange.Trace}
    (hemb : TraceEmbed P_tx t_a t_m) :
    ∃ f : Fin t_a.length → Option (Fin t_m.length),
      (∀ i : Fin t_a.length, ∃ k d,
        Exchange.entry t_a i = some (k, d) ∧
        ((P_tx k = some d ∧ f i = none) ∨
         (P_tx k = none ∧ ∃ j : Fin t_m.length, f i = some j ∧
           Exchange.entry t_m j = some (k, d) ∧
           TraceEmbed P_tx (beforeRead t_a i) (beforeRead t_m j)))) ∧
      (∀ i₁ i₂ j₁ j₂, f i₁ = some j₁ → f i₂ = some j₂ → (i₁ < i₂ ↔ j₁ < j₂)) ∧
      (∀ j : Fin t_m.length, ∃ k d, Exchange.entry t_m j = some (k, d) ∧
        ((Exchange.leaf k ∨ ∃ l r, k = Exchange.branch l r) ∨
         ∃ i : Fin t_a.length, f i = some j)) := by
  induction hemb with
  | nil =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | @cons_tx k d tr_a tr_p hp hrest ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    let f' : Fin (tr_a.length + 1) → Option (Fin tr_p.length) := fun i =>
      if h : i.val < tr_a.length then f ⟨i.val, h⟩ else none
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < tr_a.length
      · have hfeq : f' i = f ⟨i.val, hi⟩ := dif_pos hi
        obtain ⟨k', d', hent, hcase⟩ := h1 ⟨i.val, hi⟩
        have hent' : Exchange.entry ((k, d) :: tr_a) i = some (k', d') := by
          change Exchange.entry ((k, d) :: tr_a) ⟨i.val, Nat.lt_succ_of_lt hi⟩ = some (k', d')
          exact (entry_cons_lt k d tr_a ⟨i.val, hi⟩).trans hent
        have hbr' : beforeRead ((k, d) :: tr_a) i = beforeRead tr_a ⟨i.val, hi⟩ := by
          change beforeRead ((k, d) :: tr_a) ⟨i.val, Nat.lt_succ_of_lt hi⟩ = _
          exact beforeRead_cons_lt k d tr_a ⟨i.val, hi⟩
        refine ⟨k', d', hent', ?_⟩
        rcases hcase with ⟨hpt, hfn⟩ | ⟨hpn, j, hfj, hmj, hbe⟩
        · exact Or.inl ⟨hpt, hfeq.trans hfn⟩
        · exact Or.inr ⟨hpn, j, hfeq.trans hfj, hmj, hbr' ▸ hbe⟩
      · have hilt : i.val < tr_a.length + 1 := by simpa only [List.length_cons] using i.isLt
        have heq : i = ⟨tr_a.length, Nat.lt_succ_self tr_a.length⟩ := Fin.ext (show i.val = tr_a.length by omega)
        subst heq
        exact ⟨k, d, entry_cons_last k d tr_a, Or.inl ⟨hp, dif_neg (lt_irrefl _)⟩⟩
    · intro i₁ i₂ j₁ j₂ hf₁ hf₂
      have hi₁ : i₁.val < tr_a.length := by
        by_contra h; rw [show f' i₁ = none from dif_neg h] at hf₁; cases hf₁
      have hi₂ : i₂.val < tr_a.length := by
        by_contra h; rw [show f' i₂ = none from dif_neg h] at hf₂; cases hf₂
      rw [show f' i₁ = f ⟨i₁.val, hi₁⟩ from dif_pos hi₁] at hf₁
      rw [show f' i₂ = f ⟨i₂.val, hi₂⟩ from dif_pos hi₂] at hf₂
      exact h2 ⟨i₁.val, hi₁⟩ ⟨i₂.val, hi₂⟩ j₁ j₂ hf₁ hf₂
    · intro j
      obtain ⟨k', d', hent, hcase⟩ := h3 j
      refine ⟨k', d', hent, ?_⟩
      rcases hcase with hm | ⟨i, hfi⟩
      · exact Or.inl hm
      · exact Or.inr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by
          show (if h : i.val < tr_a.length then f ⟨i.val, h⟩ else none) = some j
          rw [dif_pos i.isLt]; exact hfi⟩
  | @cons_both k d tr_a tr_p hp _ hrest ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    let f' : Fin (tr_a.length + 1) → Option (Fin (tr_p.length + 1)) := fun i =>
      if h : i.val < tr_a.length then (f ⟨i.val, h⟩).map (fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      else some ⟨tr_p.length, Nat.lt_succ_self tr_p.length⟩
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < tr_a.length
      · have hfeq : f' i = (f ⟨i.val, hi⟩).map (fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := dif_pos hi
        obtain ⟨k', d', hent, hcase⟩ := h1 ⟨i.val, hi⟩
        have hent' : Exchange.entry ((k, d) :: tr_a) i = some (k', d') := by
          change Exchange.entry ((k, d) :: tr_a) ⟨i.val, Nat.lt_succ_of_lt hi⟩ = some (k', d')
          exact (entry_cons_lt k d tr_a ⟨i.val, hi⟩).trans hent
        have hbr' : beforeRead ((k, d) :: tr_a) i = beforeRead tr_a ⟨i.val, hi⟩ := by
          change beforeRead ((k, d) :: tr_a) ⟨i.val, Nat.lt_succ_of_lt hi⟩ = _
          exact beforeRead_cons_lt k d tr_a ⟨i.val, hi⟩
        refine ⟨k', d', hent', ?_⟩
        rcases hcase with ⟨hpt, hfn⟩ | ⟨hpn, j, hfj, hmj, hbe⟩
        · exact Or.inl ⟨hpt, by rw [hfeq, hfn]; rfl⟩
        · refine Or.inr ⟨hpn, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, by rw [hfeq, hfj]; rfl, ?_, ?_⟩
          · exact (entry_cons_lt k d tr_p j).trans hmj
          · rw [hbr', beforeRead_cons_lt]; exact hbe
      · have hilt : i.val < tr_a.length + 1 := by simpa only [List.length_cons] using i.isLt
        have heq : i = ⟨tr_a.length, Nat.lt_succ_self tr_a.length⟩ := Fin.ext (show i.val = tr_a.length by omega)
        subst heq
        refine ⟨k, d, entry_cons_last k d tr_a, Or.inr ⟨hp, ⟨tr_p.length, Nat.lt_succ_self _⟩,
          dif_neg (lt_irrefl _), entry_cons_last k d tr_p, ?_⟩⟩
        rw [beforeRead_cons_last, beforeRead_cons_last]
        exact hrest
    · intro i₁ i₂ j₁ j₂ hf₁ hf₂
      by_cases hi₁ : i₁.val < tr_a.length <;> by_cases hi₂ : i₂.val < tr_a.length
      · rw [show f' i₁ = _ from dif_pos hi₁, Option.map_eq_some_iff] at hf₁
        rw [show f' i₂ = _ from dif_pos hi₂, Option.map_eq_some_iff] at hf₂
        obtain ⟨a₁, ha₁, rfl⟩ := hf₁
        obtain ⟨a₂, ha₂, rfl⟩ := hf₂
        exact h2 ⟨i₁.val, hi₁⟩ ⟨i₂.val, hi₂⟩ a₁ a₂ ha₁ ha₂
      · rw [show f' i₁ = _ from dif_pos hi₁, Option.map_eq_some_iff] at hf₁
        rw [show f' i₂ = _ from dif_neg hi₂, Option.some.injEq] at hf₂
        obtain ⟨a₁, _, rfl⟩ := hf₁; subst hf₂
        have : i₁.val < i₂.val := by omega
        have : a₁.val < tr_p.length := a₁.isLt
        exact iff_of_true (by exact ‹i₁.val < i₂.val›) (by exact ‹a₁.val < tr_p.length›)
      · rw [show f' i₁ = _ from dif_neg hi₁, Option.some.injEq] at hf₁
        rw [show f' i₂ = _ from dif_pos hi₂, Option.map_eq_some_iff] at hf₂
        subst hf₁; obtain ⟨a₂, _, rfl⟩ := hf₂
        have : ¬ (i₁.val < i₂.val) := by omega
        have : ¬ (tr_p.length < a₂.val) := by omega
        exact iff_of_false (by exact ‹¬ i₁.val < i₂.val›) (by exact ‹¬ tr_p.length < a₂.val›)
      · rw [show f' i₁ = _ from dif_neg hi₁, Option.some.injEq] at hf₁
        rw [show f' i₂ = _ from dif_neg hi₂, Option.some.injEq] at hf₂
        subst hf₁; subst hf₂
        have h1lt : i₁.val < tr_a.length + 1 := by simpa only [List.length_cons] using i₁.isLt
        have h2lt : i₂.val < tr_a.length + 1 := by simpa only [List.length_cons] using i₂.isLt
        have : i₁.val = i₂.val := by omega
        exact iff_of_false (by show ¬ i₁.val < i₂.val; omega) (lt_irrefl _)
    · intro j
      by_cases hj : j.val < tr_p.length
      · obtain ⟨k', d', hent, hcase⟩ := h3 ⟨j.val, hj⟩
        have hent' : Exchange.entry ((k, d) :: tr_p) j = some (k', d') := by
          change Exchange.entry ((k, d) :: tr_p) ⟨j.val, Nat.lt_succ_of_lt hj⟩ = some (k', d')
          exact (entry_cons_lt k d tr_p ⟨j.val, hj⟩).trans hent
        refine ⟨k', d', hent', ?_⟩
        rcases hcase with hm | ⟨i, hfi⟩
        · exact Or.inl hm
        · refine Or.inr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
          show (if h : i.val < tr_a.length then _ else _) = some j
          rw [dif_pos i.isLt, hfi]; rfl
      · have hjlt : j.val < tr_p.length + 1 := by simpa only [List.length_cons] using j.isLt
        have heq : j = ⟨tr_p.length, Nat.lt_succ_self tr_p.length⟩ := Fin.ext (show j.val = tr_p.length by omega)
        subst heq
        refine ⟨k, d, entry_cons_last k d tr_p, Or.inr ⟨⟨tr_a.length, Nat.lt_succ_self _⟩,
          dif_neg (lt_irrefl _)⟩⟩
  | @cons_merkle k d tr_a tr_p hm _ hrest ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    let f' : Fin tr_a.length → Option (Fin (tr_p.length + 1)) := fun i =>
      (f i).map (fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨k', d', hent, hcase⟩ := h1 i
      refine ⟨k', d', hent, ?_⟩
      rcases hcase with ⟨hpt, hfn⟩ | ⟨hpn, j, hfj, hmj, hbe⟩
      · exact Or.inl ⟨hpt, by simp [f', hfn]⟩
      · refine Or.inr ⟨hpn, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, by simp [f', hfj], ?_, ?_⟩
        · exact (entry_cons_lt k d tr_p j).trans hmj
        · rw [beforeRead_cons_lt]; exact hbe
    · intro i₁ i₂ j₁ j₂ hf₁ hf₂
      simp only [f', Option.map_eq_some_iff] at hf₁ hf₂
      obtain ⟨a₁, ha₁, rfl⟩ := hf₁
      obtain ⟨a₂, ha₂, rfl⟩ := hf₂
      exact h2 i₁ i₂ a₁ a₂ ha₁ ha₂
    · intro j
      by_cases hj : j.val < tr_p.length
      · obtain ⟨k', d', hent, hcase⟩ := h3 ⟨j.val, hj⟩
        have hent' : Exchange.entry ((k, d) :: tr_p) j = some (k', d') := by
          change Exchange.entry ((k, d) :: tr_p) ⟨j.val, Nat.lt_succ_of_lt hj⟩ = some (k', d')
          exact (entry_cons_lt k d tr_p ⟨j.val, hj⟩).trans hent
        refine ⟨k', d', hent', ?_⟩
        rcases hcase with hm' | ⟨i, hfi⟩
        · exact Or.inl hm'
        · exact Or.inr ⟨i, by simp [f', hfi]⟩
      · have hjlt : j.val < tr_p.length + 1 := by simpa only [List.length_cons] using j.isLt
        have heq : j = ⟨tr_p.length, Nat.lt_succ_self tr_p.length⟩ := Fin.ext (show j.val = tr_p.length by omega)
        subst heq
        exact ⟨k, d, entry_cons_last k d tr_p, Or.inl hm⟩

theorem traceEmbed_lookup_eq {P_tx : Store} {tr_a tr_p : Exchange.Trace}
    (hemb : TraceEmbed P_tx tr_a tr_p) {k : Bytes}
    (hp : P_tx k = none) (hnl : ¬ Exchange.leaf k) (hnb : ∀ l r, k ≠ Exchange.branch l r) :
    tr_a.lookup k = tr_p.lookup k := by
  induction hemb with
  | nil => rfl
  | @cons_tx k' d' _ _ hp' _ ih =>
    have hne : k ≠ k' := fun h => by subst h; rw [hp] at hp'; cases hp'
    have hb : (k == k') = false := beq_eq_false_iff_ne.mpr hne
    simp only [List.lookup, hb]; exact ih
  | @cons_both k' d' _ _ _ _ _ ih =>
    by_cases heq : k = k'
    · subst heq; simp [List.lookup]
    · have hb : (k == k') = false := beq_eq_false_iff_ne.mpr heq
      simp only [List.lookup, hb]; exact ih
  | @cons_merkle k' d' _ _ hm _ _ ih =>
    have hne : k ≠ k' := by
      intro h; subst h
      rcases hm with hl | ⟨l, r, hb'⟩
      · exact hnl hl
      · exact hnb l r hb'
    have hb : (k == k') = false := beq_eq_false_iff_ne.mpr hne
    simp only [List.lookup, hb]; exact ih

theorem traceEmbed_merkle_mem {P_tx : Store} {tr_a tr_p : Exchange.Trace}
    (hemb : TraceEmbed P_tx tr_a tr_p) {k : Bytes} {d : Digest}
    (hp : P_tx k = none) (hmem : (k, d) ∈ tr_a) : (k, d) ∈ tr_p := by
  induction hemb with
  | nil => cases hmem
  | @cons_tx k' d' _ _ hp' _ ih =>
    rcases List.mem_cons.mp hmem with h | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [hp] at hp'; cases hp'
    · exact ih htl
  | @cons_both k' d' _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with h | htl
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htl)
  | cons_merkle _ _ _ ih =>
    exact List.mem_cons_of_mem _ (ih hmem)

theorem producer_spec (tr : Exchange.Trace) (d : Digest) (idx : ℕ) (x : Bytes) :
    Exchange.producer tr d = some (idx, x) ↔
      ∃ hlt : idx < tr.length,
        Exchange.entry tr ⟨idx, hlt⟩ = some (x, d) ∧
        ¬ (33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1) ∧
        ∀ j : Fin tr.length, j.val < idx →
          ∀ x' y', Exchange.entry tr j = some (x', y') → y' = d →
            33 ≤ x'.length ∧ x'.length ≤ 35 ∧ x'[32]? = some 1 := by
  induction tr generalizing idx x with
  | nil =>
    simp only [Exchange.producer, List.length_nil]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; omega
  | cons p xs ih =>
    rcases p with ⟨xk, yk⟩
    simp only [Exchange.producer]
    cases hp_xs : Exchange.producer xs d with
    | some q =>
      have hor : (some q <|> (if yk = d ∧ ¬(33 ≤ xk.length ∧ xk.length ≤ 35 ∧ xk[32]? = some 1)
          then some (xs.length, xk) else none)) = some q := rfl
      rw [hor]
      constructor
      · intro h
        obtain rfl := Option.some.inj h
        obtain ⟨hlt, hent, hnsq, hmin⟩ := (ih idx x).mp hp_xs
        refine ⟨Nat.lt_succ_of_lt hlt, ?_, hnsq, fun j hj x' y' he hy => ?_⟩
        · exact (entry_cons_lt xk yk xs ⟨idx, hlt⟩).trans hent
        · have hjlt : j.val < xs.length := lt_trans hj hlt
          have hj_eq : j = ⟨j.val, Nat.lt_succ_of_lt hjlt⟩ := Fin.ext rfl
          have he' : Exchange.entry xs ⟨j.val, hjlt⟩ = some (x', y') :=
            (entry_cons_lt xk yk xs ⟨j.val, hjlt⟩).symm.trans (hj_eq ▸ he)
          exact hmin ⟨j.val, hjlt⟩ hj x' y' he' hy
      · rintro ⟨hlt, hent, hnsq, hmin⟩
        obtain ⟨hlt_q, hent_q, hnsq_q, hmin_q⟩ := (ih q.1 q.2).mp hp_xs
        have hlt_eq : q.1 = idx := by
          rcases lt_trichotomy q.1 idx with h1 | h1 | h1
          · exfalso
            exact hnsq_q (hmin ⟨q.1, Nat.lt_succ_of_lt hlt_q⟩ h1 q.2 d
              ((entry_cons_lt xk yk xs ⟨q.1, hlt_q⟩).trans hent_q) rfl)
          · exact h1
          · exfalso
            have hidx_lt : idx < xs.length := lt_trans h1 hlt_q
            have hidx_eq : (⟨idx, hlt⟩ : Fin ((xk, yk) :: xs).length) = ⟨idx, Nat.lt_succ_of_lt hidx_lt⟩ := Fin.ext rfl
            have hent' : Exchange.entry xs ⟨idx, hidx_lt⟩ = some (x, d) :=
              (entry_cons_lt xk yk xs ⟨idx, hidx_lt⟩).symm.trans (hidx_eq ▸ hent)
            exact hnsq (hmin_q ⟨idx, hidx_lt⟩ h1 x d hent' rfl)
        have hqx : q.2 = x := by
          have hidx_lt : idx < xs.length := hlt_eq ▸ hlt_q
          have hidx_eq : (⟨idx, hlt⟩ : Fin ((xk, yk) :: xs).length) = ⟨idx, Nat.lt_succ_of_lt hidx_lt⟩ := Fin.ext rfl
          have hent1 : Exchange.entry ((xk, yk) :: xs) ⟨idx, hlt⟩ = some (q.2, d) := by
            rw [hidx_eq]
            refine (entry_cons_lt xk yk xs ⟨idx, hidx_lt⟩).trans ?_
            have : (⟨idx, hidx_lt⟩ : Fin xs.length) = ⟨q.1, hlt_q⟩ := Fin.ext hlt_eq.symm
            rw [this]; exact hent_q
          rw [hent, Option.some.injEq, Prod.mk.injEq] at hent1
          exact hent1.1.symm
        exact congrArg some (Prod.ext hlt_eq hqx)
    | none =>
      have hor : (none <|> (if yk = d ∧ ¬(33 ≤ xk.length ∧ xk.length ≤ 35 ∧ xk[32]? = some 1)
          then some (xs.length, xk) else none)) =
          (if yk = d ∧ ¬(33 ≤ xk.length ∧ xk.length ≤ 35 ∧ xk[32]? = some 1)
          then some (xs.length, xk) else none) := rfl
      rw [hor]
      constructor
      · intro hcond
        split_ifs at hcond with hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcond)
        refine ⟨Nat.lt_succ_self xs.length, hc.1 ▸ entry_cons_last xk yk xs, hc.2, ?_⟩
        intro j hj x' y' he hy
        by_contra hnsq
        have hj_eq : j = ⟨j.val, Nat.lt_succ_of_lt hj⟩ := Fin.ext rfl
        have he' : Exchange.entry xs ⟨j.val, hj⟩ = some (x', y') :=
          (entry_cons_lt xk yk xs ⟨j.val, hj⟩).symm.trans (hj_eq ▸ he)
        have hex : ∃ a : ℕ, ∃ ha : a < xs.length, ∃ xa,
            Exchange.entry xs ⟨a, ha⟩ = some (xa, d) ∧ ¬ (33 ≤ xa.length ∧ xa.length ≤ 35 ∧ xa[32]? = some 1) :=
          ⟨j.val, hj, x', hy ▸ he', hnsq⟩
        obtain ⟨hlt0, x0, he0, hnsq0⟩ := Nat.find_spec hex
        have hprod0 : Exchange.producer xs d = some (Nat.find hex, x0) := by
          rw [ih]
          refine ⟨hlt0, he0, hnsq0, fun j' hj' x'' y'' he'' hy'' => ?_⟩
          by_contra hnsq''
          exact Nat.find_min hex hj' ⟨j'.isLt, x'', hy'' ▸ he'', hnsq''⟩
        rw [hprod0] at hp_xs; cases hp_xs
      · rintro ⟨hlt, hent, hnsq, hmin⟩
        have hidx : idx = xs.length := by
          by_contra hne
          have hlt' : idx < xs.length := by simp only [List.length_cons] at hlt; omega
          have hidx_eq : (⟨idx, hlt⟩ : Fin ((xk, yk) :: xs).length) = ⟨idx, Nat.lt_succ_of_lt hlt'⟩ := Fin.ext rfl
          have hent' : Exchange.entry xs ⟨idx, hlt'⟩ = some (x, d) :=
            (entry_cons_lt xk yk xs ⟨idx, hlt'⟩).symm.trans (hidx_eq ▸ hent)
          have hprod' : Exchange.producer xs d = some (idx, x) := by
            rw [ih]
            refine ⟨hlt', hent', hnsq, fun j hj x' y' he hy => ?_⟩
            exact hmin ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj x' y'
              ((entry_cons_lt xk yk xs j).trans he) hy
          rw [hprod'] at hp_xs; cases hp_xs
        subst hidx
        have hent' : Exchange.entry ((xk, yk) :: xs) ⟨xs.length, Nat.lt_succ_self _⟩ = some (x, d) := hent
        rw [entry_cons_last, Option.some.injEq, Prod.mk.injEq] at hent'
        obtain ⟨rfl, rfl⟩ := hent'
        rw [if_pos ⟨rfl, hnsq⟩]

/-! ### Part 3: Real-world acceptance, simulated-world extraction, and full trace transfer -/

def acceptsOnTrace (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
    (p : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z e l)
    (success : ∀ i, (Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    Run.Online.accepted e D packing layout z log success leaves p env x claims stops

def extractsOnTrace (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
    (scan : Scan) (p : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z e l)
    (success : ∀ i, (Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    Run.Online.accepted e D packing layout z log success leaves p env x claims stops ∧
    let a := Run.Online.attempt e D packing z log success leaves
    ∃ y, extract D Record.excluded
      (fill layout (Sequential.claim D layout z a).messages
        (allLeaves D layout z (Sequential.claim D layout z a))) a.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

section Transfer
attribute [local irreducible] Record.excluded
variable {I : Type} (family : I → PublicPayment) (e : Fin orderF ≃ F)
  (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
  (layout : Layout M F G Bytes)
  {n r : ℕ} {res : SimExec I}
  (inv : SimTraceInv family n r res)
  (hcons : ∀ k d₁ d₂, (k, d₁) ∈ res.tr_pure_final → (k, d₂) ∈ res.tr_pure_final → d₁ = d₂)
  (hnoTx : ¬ TxDigestHit res.toSimState)
  (hnoCol : ¬ HasPureCollision res.tr_pure_final)

include inv in
private theorem fresh_initial_not_in_P_tx {p' : Payment.Public} {env' : Envelope} {tail : Bytes}
    (hfresh : ∀ i ∈ res.qs, publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope)
    (htail : tail.length = 32) :
    res.P_tx (Exchange.header ++ publicBytes p' env' ++ tail) = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr hne)
  have hlen : (Exchange.header ++ publicBytes p' env' ++ tail).length =
      Exchange.header.length + 2037 + 32 := by
    rw [List.length_append, List.length_append, (sizes p' env').2, htail]
  rcases hcase with ⟨i, hi, _, hsl⟩ | ⟨h66, _⟩ | ⟨_, hne21, _⟩
  · rw [slice_header_publicBytes] at hsl
    exact hfresh i hi hsl
  · rw [hlen, header_length] at h66; omega
  · exact hne21 hlen

include inv hnoTx in
private theorem fresh_child_66_not_in_P_tx {k : Bytes}
    (h66 : k.length = 66) (hd : Exchange.digest k 34 ∈ res.tr_pure_mid.map Prod.snd) :
    res.P_tx k = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly k (Option.isSome_iff_ne_none.mpr hne)
  rcases hcase with ⟨_, _, h21, _⟩ | ⟨_, htx⟩ | ⟨hne66, _, _⟩
  · rw [h66, header_length] at h21; omega
  · obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd
    exact hnoTx ⟨kv, hkv, heq.symm ▸ htx⟩
  · exact hne66 h66

include inv hnoTx in
private theorem fresh_child_0_not_in_P_tx {k : Bytes}
    (hne66 : k.length ≠ 66) (hne21 : k.length ≠ Exchange.header.length + 2037 + 32)
    (hd : Exchange.digest k 0 ∈ res.tr_pure_mid.map Prod.snd) :
    res.P_tx k = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly k (Option.isSome_iff_ne_none.mpr hne)
  rcases hcase with ⟨_, _, h21, _⟩ | ⟨h66, _⟩ | ⟨_, _, htx⟩
  · exact hne21 h21
  · exact hne66 h66
  · obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd
    exact hnoTx ⟨kv, hkv, heq.symm ▸ htx⟩

include inv hcons in
private theorem lookup_final_eq_mid {k : Bytes} (hne : k ≠ []) :
    res.tr_pure_final.lookup k = res.tr_pure_mid.lookup k := by
  have hmid_sub : ∀ kv, kv ∈ res.tr_pure_mid → kv ∈ res.tr_pure_final := fun kv hkv => by
    rw [← inv.final_drop] at hkv
    exact List.mem_of_mem_drop hkv
  have hcons_mid : ∀ k' d₁ d₂, (k', d₁) ∈ res.tr_pure_mid → (k', d₂) ∈ res.tr_pure_mid → d₁ = d₂ :=
    fun k' d₁ d₂ h1 h2 => hcons k' d₁ d₂ (hmid_sub _ h1) (hmid_sub _ h2)
  cases hlu : res.tr_pure_final.lookup k with
  | some d =>
    have hmem_f : (k, d) ∈ res.tr_pure_final := mem_of_lookup_eq_some hlu
    have hmem_m : (k, d) ∈ res.tr_pure_mid := by
      rcases inv.final_mem (k, d) hmem_f with hm | hnil
      · exact hm
      · exact absurd hnil hne
    exact ((lookup_eq_some_iff_mem_of_consistent hcons_mid k d).mpr hmem_m).symm
  | none =>
    cases hlu' : res.tr_pure_mid.lookup k with
    | none => rfl
    | some d =>
      exfalso
      have hmem_f : (k, d) ∈ res.tr_pure_final := hmid_sub _ (mem_of_lookup_eq_some hlu')
      have h1 := (lookup_eq_some_iff_mem_of_consistent hcons k d).mpr hmem_f
      rw [hlu] at h1; cases h1

include inv in
private theorem entry_final_of_mid (j : Fin res.tr_pure_mid.length) :
    let j_p : Fin (r + 1124 * n) := ⟨j.val, lt_of_lt_of_le j.isLt inv.mid_len_le⟩
    Exchange.entry res.tr_pure_final j_p = Exchange.entry res.tr_pure_mid j ∧
    beforeRead res.tr_pure_final j_p = beforeRead res.tr_pure_mid j := by
  have h1 : r + 1124 * n - (j.val + 1) =
      (r + 1124 * n - res.tr_pure_mid.length) + (res.tr_pure_mid.length - (j.val + 1)) := by
    have := j.isLt; have := inv.mid_len_le; omega
  have h2 : r + 1124 * n - j.val =
      (r + 1124 * n - res.tr_pure_mid.length) + (res.tr_pure_mid.length - j.val) := by
    have := j.isLt; have := inv.mid_len_le; omega
  constructor
  · unfold Exchange.entry; dsimp only; rw [h1, ← List.drop_drop, inv.final_drop]
  · unfold beforeRead; dsimp only; rw [h2, ← List.drop_drop, inv.final_drop]

private theorem digest_octets_append (d : Digest) (suf : Bytes) :
    Exchange.digest (octets d ++ suf) 0 = d := by
  have h := Forest.recover [] suf d
  simpa only [List.nil_append, List.length_nil] using h

private theorem digest_reseed_octets (d : Digest) :
    Exchange.digest (Exchange.reseed ++ octets d) 34 = d := by
  have h := Forest.recover Exchange.reseed [] d
  simpa only [List.append_nil, reseed_length] using h

private theorem option_get_congr {α : Type} {o₁ o₂ : Option α}
    (h1 : o₁.isSome) (h2 : o₂.isSome) (heq : o₁ = o₂) :
    o₁.get h1 = o₂.get h2 := by
  subst heq; rfl

private theorem guard_eq_some_iff {P : Prop} [Decidable P] :
    (_root_.guard P : Option Unit) = some () ↔ P := by
  unfold _root_.guard
  by_cases h : P
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro hc; cases hc
    · intro hp; exact absurd hp h

private theorem ite_some_none_eq_some {α : Type} {P : Prop} [Decidable P] {a b : α} :
    (if P then some a else none) = some b ↔ P ∧ a = b := by
  by_cases h : P
  · rw [if_pos h, Option.some.injEq]; exact ⟨fun he => ⟨h, he⟩, fun hc => hc.2⟩
  · rw [if_neg h]
    constructor
    · intro hc; cases hc
    · intro hc; exact absurd hc.1 h

set_option maxHeartbeats 1200000 in
include inv hcons hnoTx hnoCol in
theorem acceptsOnTrace_transfer {p' : Payment.Public} {env' : Envelope}
    (hfresh : ∀ i ∈ res.qs, publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope)
    (hacc : acceptsOnTrace e D packing layout p' env' r res.tr_ask) :
    acceptsOnTrace e D packing layout p' env' (r + 1124 * n) res.tr_pure_final := by
  set Q := r + 1124 * n
  set t_a := res.tr_ask
  set t_m := res.tr_pure_mid
  set t_p := res.tr_pure_final
  have hlen_a : t_a.length = r := inv.ask_len
  have hlen_m : t_m.length ≤ Q := inv.mid_len_le
  have hdrop_eq : t_p.drop (Q - t_m.length) = t_m := inv.final_drop
  have hmid_sub : ∀ kv, kv ∈ t_m → kv ∈ t_p := fun kv hkv => by
    rw [← hdrop_eq] at hkv; exact List.mem_of_mem_drop hkv
  obtain ⟨f_raw, hf_entry, hf_mono, hf_surj⟩ := traceEmbed_exists_map inv.embed
  let castA : Fin r ≃ Fin t_a.length := (Fin.castOrderIso hlen_a.symm).toEquiv
  let fA : Fin r → Option (Fin t_m.length) := fun i => f_raw (castA i)
  let toP : Fin t_m.length → Fin Q := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hlen_m⟩
  have hent_cast : ∀ i : Fin r, Exchange.entry t_a i = Exchange.entry t_a (castA i) := fun i => by
    unfold Exchange.entry; simp [castA, hlen_a]
  have hbr_cast : ∀ i : Fin r, beforeRead t_a i = beforeRead t_a (castA i) := fun i => by
    unfold beforeRead; simp [castA, hlen_a]
  have hbr_len_a : ∀ i : Fin r, (beforeRead t_a i).length = i.val := fun i => by
    rw [hbr_cast, beforeRead_length]; rfl
  have hbr_entry_a : ∀ (i_cur : Fin r) (idx : ℕ) (hlt : idx < (beforeRead t_a i_cur).length),
      ∃ hlt_r : idx < r, idx < i_cur.val ∧
        Exchange.entry (beforeRead t_a i_cur) ⟨idx, hlt⟩ = Exchange.entry t_a ⟨idx, hlt_r⟩ := by
    intro i_cur idx hlt
    have hlt_v : idx < i_cur.val := by rw [hbr_len_a] at hlt; exact hlt
    have hlt_r : idx < r := lt_trans hlt_v i_cur.isLt
    have hlen_drop : (t_a.drop (r - i_cur.val)).length = i_cur.val := by
      rw [List.length_drop, hlen_a]; omega
    refine ⟨hlt_r, hlt_v, ?_⟩
    unfold Exchange.entry beforeRead
    dsimp only
    rw [hlen_drop, List.drop_drop]
    have hadd : r - i_cur.val + (i_cur.val - (idx + 1)) = r - (idx + 1) := by omega
    rw [hadd]
  have hf_mono_r : ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin t_m.length),
      fA i₁ = some j₁ → fA i₂ = some j₂ → (i₁ < i₂ ↔ j₁ < j₂) := by
    intro i₁ i₂ j₁ j₂ h1 h2
    exact (hf_mono (castA i₁) (castA i₂) j₁ j₂ h1 h2)
  have hf_inj_r : ∀ (i₁ i₂ : Fin r) (j : Fin t_m.length),
      fA i₁ = some j → fA i₂ = some j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl j ((hf_mono_r i₁ i₂ j j h1 h2).mp hlt)
    · exact lt_irrefl j ((hf_mono_r i₂ i₁ j j h2 h1).mp hgt)
  have hf_entry_r : ∀ i : Fin r, ∃ k d, Exchange.entry t_a i = some (k, d) ∧
      ((res.P_tx k = some d ∧ fA i = none) ∨
       (res.P_tx k = none ∧ ∃ j : Fin t_m.length, fA i = some j ∧
         Exchange.entry t_m j = some (k, d) ∧
         Exchange.entry t_p (toP j) = some (k, d) ∧
         beforeRead t_p (toP j) = beforeRead t_m j ∧
         TraceEmbed res.P_tx (beforeRead t_a i) (beforeRead t_m j))) := by
    intro i
    obtain ⟨k, d, he, hc⟩ := hf_entry (castA i)
    refine ⟨k, d, (hent_cast i).trans he, ?_⟩
    rcases hc with h1 | ⟨hpn, j, hfj, hmj, hbe⟩
    · exact Or.inl h1
    · obtain ⟨hep, hbrp⟩ := entry_final_of_mid family inv j
      exact Or.inr ⟨hpn, j, hfj, hmj, hep.trans hmj, hbrp, (hbr_cast i).symm ▸ hbe⟩
  have hf_none_iff : ∀ (i : Fin r) (k : Bytes) (d : Digest),
      Exchange.entry t_a i = some (k, d) → res.P_tx k = none →
      ∃ j : Fin t_m.length, fA i = some j ∧ Exchange.entry t_m j = some (k, d) ∧
        Exchange.entry t_p (toP j) = some (k, d) ∧ beforeRead t_p (toP j) = beforeRead t_m j ∧
        TraceEmbed res.P_tx (beforeRead t_a i) (beforeRead t_m j) ∧ d ∈ t_m.map Prod.snd := by
    intro i k d he hp
    obtain ⟨k', d', he', hc⟩ := hf_entry_r i
    rw [he, Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rcases hc with ⟨hpt, _⟩ | ⟨_, j, hfj, hmj, hep, hbrp, hbe⟩
    · rw [hp] at hpt; cases hpt
    · exact ⟨j, hfj, hmj, hep, hbrp, hbe, List.mem_map.mpr ⟨(k, d), entry_mem hmj, rfl⟩⟩
  have hio_eq : ∀ (i : Fin r) (j : Fin t_m.length), fA i = some j →
      Strict.input t_p (toP j) = Strict.input t_a i ∧ Strict.output t_p (toP j) = Strict.output t_a i ∧
      Strict.output t_a i ∈ t_m.map Prod.snd := by
    intro i j hfj
    obtain ⟨k, d, he, hc⟩ := hf_entry_r i
    rcases hc with ⟨_, hfn⟩ | ⟨_, j', hfj', hmj, hep, _, _⟩
    · rw [hfj] at hfn; cases hfn
    · rw [hfj, Option.some.injEq] at hfj'; subst hfj'
      refine ⟨by simp [Strict.input, he, hep], by simp [Strict.output, he, hep], ?_⟩
      simp only [Strict.output, he, Option.getD_some]
      exact List.mem_map.mpr ⟨(k, d), entry_mem hmj, rfl⟩
  -- Global `producer` transfer on `beforeRead t_a i_cur` ↔ `beforeRead t_m j_cur`
  have hprod_a_to_m : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length),
      fA i_cur = some j_cur →
      ∀ (d : Digest) (idx_a : ℕ) (x : Bytes),
      d ∈ t_m.map Prod.snd → ¬ Exchange.leaf x → (∀ l r', x ≠ Exchange.branch l r') →
      Exchange.producer (beforeRead t_a i_cur) d = some (idx_a, x) →
      ∃ (ha : idx_a < r) (j_m : Fin t_m.length),
        fA ⟨idx_a, ha⟩ = some j_m ∧ j_m < j_cur ∧
        Exchange.producer (beforeRead t_m j_cur) d = some (j_m.val, x) := by
    intro i_cur j_cur hfic d idx_a x hd_mid hnl hnb hpa
    obtain ⟨hlt_a, hent_a, hnsq, hmin_a⟩ := (producer_spec _ d idx_a x).mp hpa
    obtain ⟨ha, hlt_br, hbr_eq⟩ := hbr_entry_a i_cur idx_a hlt_a
    have hea_full : Exchange.entry t_a ⟨idx_a, ha⟩ = some (x, d) := hbr_eq.symm.trans hent_a
    have hpt_none : res.P_tx x = none := by
      by_contra hne
      obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨k0, d0, he0, hc0⟩ := hf_entry_r ⟨idx_a, ha⟩
      rw [hea_full, Option.some.injEq, Prod.mk.injEq] at he0; rcases he0 with ⟨rfl, rfl⟩
      rcases hc0 with ⟨hpt, _⟩ | ⟨hpn, _⟩
      · have htx_d := (inv.txOnly x (Option.isSome_iff_ne_none.mpr (by rw [hpt]; exact Option.some_ne_none _))).2.2.2.2 d hpt hnsq
        obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd_mid
        exact hnoTx ⟨kv, hkv, heq.symm ▸ htx_d⟩
      · rw [hpn] at hd'; cases hd'
    obtain ⟨j_m, hfjm, hmj, _, _, _, _⟩ := hf_none_iff ⟨idx_a, ha⟩ x d hea_full hpt_none
    have hj_lt : j_m < j_cur := (hf_mono_r ⟨idx_a, ha⟩ i_cur j_m j_cur hfjm hfic).mp hlt_br
    refine ⟨ha, j_m, hfjm, hj_lt, ?_⟩
    rw [producer_spec]
    have hlen_m' : (beforeRead t_m j_cur).length = j_cur.val := beforeRead_length t_m j_cur
    refine ⟨by rw [hlen_m']; exact hj_lt, ?_, hnsq, fun j' hj' x' y' he' hy' => ?_⟩
    · rw [entry_beforeRead_eq]; exact hmj
    · rw [hy'] at he'
      have hj'_lt_v : j'.val < j_cur.val := by have := j'.isLt; omega
      have hj'_lt : j'.val < t_m.length := lt_trans hj'_lt_v j_cur.isLt
      have he'_full : Exchange.entry t_m ⟨j'.val, hj'_lt⟩ = some (x', d) :=
        (entry_beforeRead_eq t_m j_cur j'.val j'.isLt).symm.trans he'
      have hx_eq : x' = x := by
        by_contra hne
        exact hnoCol ⟨(x', d), hmid_sub _ (entry_mem he'_full), (x, d), hmid_sub _ (entry_mem hmj), hne, rfl⟩
      subst hx_eq
      obtain ⟨k'', d'', he'', hc''⟩ := hf_surj ⟨j'.val, hj'_lt⟩
      rw [he'_full, Option.some.injEq, Prod.mk.injEq] at he''; rcases he'' with ⟨rfl, rfl⟩
      rcases hc'' with hmk | ⟨i_raw, hfir⟩
      · exfalso; rcases hmk with hl' | ⟨l, r', hb'⟩
        · exact hnl hl'
        · exact hnb l r' hb'
      · let i' : Fin r := castA.symm i_raw
        have hfi' : fA i' = some ⟨j'.val, hj'_lt⟩ := by simp [fA, i', hfir]
        have hi'_lt : i' < ⟨idx_a, ha⟩ := (hf_mono_r i' ⟨idx_a, ha⟩ ⟨j'.val, hj'_lt⟩ j_m hfi' hfjm).mpr hj'
        have hi'_lt_br : i'.val < (beforeRead t_a i_cur).length := by
          rw [hbr_len_a]; exact lt_trans hi'_lt hlt_br
        obtain ⟨k''', d''', he''', hc'''⟩ := hf_entry_r i'
        rcases hc''' with ⟨_, hfn⟩ | ⟨_, j''', hfj''', hmj''', _, _, _⟩
        · rw [hfi'] at hfn; cases hfn
        · rw [hfi', Option.some.injEq] at hfj'''; subst hfj'''
          rw [he'_full, Option.some.injEq, Prod.mk.injEq] at hmj'''; rcases hmj''' with ⟨rfl, rfl⟩
          obtain ⟨_, _, hbr_eq'⟩ := hbr_entry_a i_cur i'.val hi'_lt_br
          exact hmin_a ⟨i'.val, hi'_lt_br⟩ hi'_lt x' d (hbr_eq'.trans he''') rfl
  have hprod_m_to_a : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length),
      fA i_cur = some j_cur →
      ∀ (d : Digest) (idx_m : ℕ) (x : Bytes),
      ¬ Exchange.leaf x → (∀ l r', x ≠ Exchange.branch l r') →
      Exchange.producer (beforeRead t_m j_cur) d = some (idx_m, x) →
      ∃ (hm : idx_m < t_m.length) (i_a : Fin r),
        fA i_a = some ⟨idx_m, hm⟩ ∧ i_a < i_cur ∧
        Exchange.producer (beforeRead t_a i_cur) d = some (i_a.val, x) := by
    intro i_cur j_cur hfic d idx_m x hnl hnb hpm
    obtain ⟨hlt_m, hent_m, hnsq, hmin_m⟩ := (producer_spec _ d idx_m x).mp hpm
    have hlt_br : idx_m < j_cur.val := by rw [beforeRead_length] at hlt_m; exact hlt_m
    have hm : idx_m < t_m.length := lt_trans hlt_br j_cur.isLt
    have hem_full : Exchange.entry t_m ⟨idx_m, hm⟩ = some (x, d) :=
      (entry_beforeRead_eq t_m j_cur idx_m hlt_m).symm.trans hent_m
    have hd_mid : d ∈ t_m.map Prod.snd := List.mem_map.mpr ⟨(x, d), entry_mem hem_full, rfl⟩
    obtain ⟨k0, d0, he0, hc0⟩ := hf_surj ⟨idx_m, hm⟩
    rw [hem_full, Option.some.injEq, Prod.mk.injEq] at he0; rcases he0 with ⟨rfl, rfl⟩
    rcases hc0 with hmk | ⟨i_raw, hfir⟩
    · exfalso; rcases hmk with hl' | ⟨l, r', hb'⟩
      · exact hnl hl'
      · exact hnb l r' hb'
    let i_a : Fin r := castA.symm i_raw
    have hfia : fA i_a = some ⟨idx_m, hm⟩ := by simp [fA, i_a, hfir]
    have hia_lt : i_a < i_cur := (hf_mono_r i_a i_cur ⟨idx_m, hm⟩ j_cur hfia hfic).mpr hlt_br
    obtain ⟨k1, d1, he1, hc1⟩ := hf_entry_r i_a
    rcases hc1 with ⟨_, hfn⟩ | ⟨_, j1, hfj1, hmj1, _, _, _⟩
    · rw [hfia] at hfn; cases hfn
    rw [hfia, Option.some.injEq] at hfj1; subst hfj1
    rw [hem_full, Option.some.injEq, Prod.mk.injEq] at hmj1; rcases hmj1 with ⟨rfl, rfl⟩
    refine ⟨hm, i_a, hfia, hia_lt, ?_⟩
    rw [producer_spec]
    have hlen_a' : (beforeRead t_a i_cur).length = i_cur.val := hbr_len_a i_cur
    have hia_br : i_a.val < (beforeRead t_a i_cur).length := by rw [hlen_a']; exact hia_lt
    refine ⟨hia_br, ?_, hnsq, fun i' hi' x' y' he' hy' => ?_⟩
    · obtain ⟨_, _, hbr_eq⟩ := hbr_entry_a i_cur i_a.val hia_br
      exact hbr_eq.trans he1
    · rw [hy'] at he'
      obtain ⟨hi'_lt, _, hbr_eq'⟩ := hbr_entry_a i_cur i'.val i'.isLt
      have he'_full : Exchange.entry t_a ⟨i'.val, hi'_lt⟩ = some (x', d) := hbr_eq'.symm.trans he'
      obtain ⟨k2, d2, he2, hc2⟩ := hf_entry_r ⟨i'.val, hi'_lt⟩
      rw [he'_full, Option.some.injEq, Prod.mk.injEq] at he2; rcases he2 with ⟨rfl, rfl⟩
      rcases hc2 with ⟨hpt, _⟩ | ⟨_, j', hfj', hmj', _, _, _⟩
      · by_contra hnsq'
        have htx_d := (inv.txOnly x' (Option.isSome_iff_ne_none.mpr (by rw [hpt]; exact Option.some_ne_none _))).2.2.2.2 d hpt hnsq'
        obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd_mid
        exact hnoTx ⟨kv, hkv, heq.symm ▸ htx_d⟩
      · have hj'_lt : j' < ⟨idx_m, hm⟩ := (hf_mono_r ⟨i'.val, hi'_lt⟩ i_a j' ⟨idx_m, hm⟩ hfj' hfia).mp hi'
        have hj'_br : j'.val < (beforeRead t_m j_cur).length := by
          rw [beforeRead_length]; exact lt_trans hj'_lt hlt_br
        have he_jm : Exchange.entry (beforeRead t_m j_cur) ⟨j'.val, hj'_br⟩ = some (x', d) :=
          (entry_beforeRead_eq t_m j_cur j'.val hj'_br).trans hmj'
        exact hmin_m ⟨j'.val, hj'_br⟩ hj'_lt x' d he_jm rfl
  -- Helper: backward chain in `t_a` ending at `pos` with `fA pos = some j_pos` stays in `t_m.map Prod.snd`
  have hback_out : ∀ (i_cur : Fin r) (start k : ℕ) (i₀ : ℕ) (x₀ : Bytes) (pos : Fin r) (j_pos : Fin t_m.length),
      fA pos = some j_pos →
      (∃ hi₀ : i₀ < r, Exchange.entry t_a ⟨i₀, hi₀⟩ = some (x₀, Strict.output t_a ⟨i₀, hi₀⟩)) →
      Exchange.back (beforeRead t_a i_cur) start k i₀ x₀ = some pos.val →
      ∃ hi₀ : i₀ < r, ∃ j₀ : Fin t_m.length, fA ⟨i₀, hi₀⟩ = some j₀ := by
    intro i_cur start k
    induction k with
    | zero =>
      intro i₀ x₀ pos j_pos hfpos ⟨hi₀, hei₀⟩ hb
      unfold Exchange.back at hb
      split_ifs at hb with hnf hst0
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
        obtain ⟨⟨j, y⟩, hpy, hmatch⟩ := hb
        cases hpy_k : parse y with
        | ask t_k n_k _ _ _ =>
          cases t_k <;> cases n_k <;> simp only [hpy_k] at hmatch
          · obtain rfl := Option.some.inj hmatch
            obtain ⟨hlt_p, hent_p, _, _⟩ := (producer_spec _ _ _ _).mp hpy
            obtain ⟨_, _, hbr_eq⟩ := hbr_entry_a i_cur pos.val hlt_p
            have he_pos : Exchange.entry t_a pos = some (y, Exchange.digest x₀ 0) := hbr_eq.symm.trans hent_p
            have hdig_mid : Exchange.digest x₀ 0 ∈ t_m.map Prod.snd := by
              have h2 := (hio_eq pos j_pos hfpos).2.2
              simp only [Strict.output, he_pos, Option.getD_some] at h2; exact h2
            have hfp := framed_len_props hnf
            have hpt0 := fresh_child_0_not_in_P_tx family inv hnoTx hfp.2.1 hfp.2.2.2.2.1 hdig_mid
            obtain ⟨j₀, hfj₀, _⟩ := hf_none_iff ⟨i₀, hi₀⟩ x₀ _ hei₀ hpt0
            exact ⟨hi₀, j₀, hfj₀⟩
          all_goals cases hmatch
        | _ => simp only [hpy_k] at hmatch; cases hmatch
      · obtain rfl := Option.some.inj hb
        exact ⟨pos.isLt, j_pos, hfpos⟩
    | succ k' ih =>
      intro i₀ x₀ pos j_pos hfpos ⟨hi₀, hei₀⟩ hb
      unfold Exchange.back at hb
      split_ifs at hb with hnf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨⟨ia, a⟩, hpa, hrest⟩ := hb
      split_ifs at hrest with hna
      simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨⟨jy, y⟩, hpy, hb'⟩ := hrest
      obtain ⟨hlty, henty, _, _⟩ := (producer_spec _ _ _ _).mp hpy
      obtain ⟨hjy_lt, _, hbr_y⟩ := hbr_entry_a i_cur jy hlty
      have hey_full : Exchange.entry t_a ⟨jy, hjy_lt⟩ = some (y, Exchange.digest a 0) := hbr_y.symm.trans henty
      have hy_out : Strict.output t_a ⟨jy, hjy_lt⟩ = Exchange.digest a 0 := by simp [Strict.output, hey_full]
      obtain ⟨_, j_y, hfjy⟩ := ih jy y pos j_pos hfpos ⟨hjy_lt, hy_out ▸ hey_full⟩ hb'
      have hda_mid : Exchange.digest a 0 ∈ t_m.map Prod.snd := by
        have := (hio_eq ⟨jy, hjy_lt⟩ j_y hfjy).2.2; rwa [hy_out] at this
      have ha_len : a.length = 33 := (drop32_eq2_not_merkle (not_not.mp hna)).1
      have hpta := fresh_child_0_not_in_P_tx family inv hnoTx (by omega) (by rw [header_length]; omega) hda_mid
      obtain ⟨hlta, henta, _, _⟩ := (producer_spec _ _ _ _).mp hpa
      obtain ⟨hia_lt, _, hbr_a⟩ := hbr_entry_a i_cur ia hlta
      have hea_full : Exchange.entry t_a ⟨ia, hia_lt⟩ = some (a, Exchange.digest x₀ 0) := hbr_a.symm.trans henta
      obtain ⟨_, _, _, _, _, _, hdx_mid⟩ := hf_none_iff ⟨ia, hia_lt⟩ a _ hea_full hpta
      have hfp := framed_len_props hnf
      have hptx := fresh_child_0_not_in_P_tx family inv hnoTx hfp.2.1 hfp.2.2.2.2.1 hdx_mid
      obtain ⟨j₀, hfj₀, _⟩ := hf_none_iff ⟨i₀, hi₀⟩ x₀ _ hei₀ hptx
      exact ⟨hi₀, j₀, hfj₀⟩
  have hlocate_out : ∀ (i_cur : Fin r) (d : Digest) (n_sc fuel : ℕ) (pos : Fin r) (j_pos : Fin t_m.length)
      (r_row n_out : ℕ),
      fA pos = some j_pos →
      Exchange.locate (beforeRead t_a i_cur) d n_sc fuel = some (pos.val, r_row, n_out) →
      d ∈ t_m.map Prod.snd := by
    intro i_cur d n_sc fuel
    induction fuel generalizing d n_sc with
    | zero => intro _ _ _ _ _ h; cases h
    | succ fuel' ih =>
      intro pos j_pos r_row n_out hfpos hloc
      unfold Exchange.locate at hloc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hloc
      obtain ⟨⟨ix, x⟩, hpx, hrest⟩ := hloc
      obtain ⟨hltx, hentx, _, _⟩ := (producer_spec _ _ _ _).mp hpx
      obtain ⟨hix_lt, _, hbr_x⟩ := hbr_entry_a i_cur ix hltx
      have hex_full : Exchange.entry t_a ⟨ix, hix_lt⟩ = some (x, d) := hbr_x.symm.trans hentx
      have hx_out : Strict.output t_a ⟨ix, hix_lt⟩ = d := by simp [Strict.output, hex_full]
      split_ifs at hrest with hd2 hbad hr3 hr6
      · have hd0_mid := ih (Exchange.digest x 0) (n_sc + 1) pos j_pos r_row n_out hfpos hrest
        have hxlen : x.length = 33 := (drop32_eq2_not_merkle hd2).1
        have hptx := fresh_child_0_not_in_P_tx family inv hnoTx (by omega) (by rw [header_length]; omega) hd0_mid
        obtain ⟨_, _, _, _, _, _, hd_mid⟩ := hf_none_iff ⟨ix, hix_lt⟩ x d hex_full hptx
        exact hd_mid
      · simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨j_b, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Option.some.inj hret)
        obtain ⟨_, j₀, hfj₀⟩ := hback_out i_cur 0 (row x) ix x pos j_pos hfpos ⟨hix_lt, hx_out ▸ hex_full⟩ hjb
        have := (hio_eq ⟨ix, hix_lt⟩ j₀ hfj₀).2.2; rwa [hx_out] at this
      · simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨j_b, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Option.some.inj hret)
        obtain ⟨_, j₀, hfj₀⟩ := hback_out i_cur 5 (row x - 5) ix x pos j_pos hfpos ⟨hix_lt, hx_out ▸ hex_full⟩ hjb
        have := (hio_eq ⟨ix, hix_lt⟩ j₀ hfj₀).2.2; rwa [hx_out] at this
      · obtain ⟨hpos_eq, _, _⟩ := Prod.mk.inj (Option.some.inj hrest)
        have hix_pos : (⟨ix, hix_lt⟩ : Fin r) = pos := Fin.ext hpos_eq
        rw [hix_pos] at hx_out
        have := (hio_eq pos j_pos hfpos).2.2; rwa [hx_out] at this
  -- Forward `back` and `locate` transfer (`t_a → t_m`)
  have hback_a_to_m : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length), fA i_cur = some j_cur →
      ∀ (start k : ℕ) (i₀ : Fin r) (j₀ : Fin t_m.length) (x₀ : Bytes) (pos : Fin r) (j_pos : Fin t_m.length),
      fA i₀ = some j₀ → fA pos = some j_pos →
      Exchange.back (beforeRead t_a i_cur) start k i₀.val x₀ = some pos.val →
      Exchange.back (beforeRead t_m j_cur) start k j₀.val x₀ = some j_pos.val := by
    intro i_cur j_cur hfic start k
    induction k with
    | zero =>
      intro i₀ j₀ x₀ pos j_pos hfi₀ hfpos hb
      unfold Exchange.back at hb ⊢
      split_ifs at hb ⊢ with hnf hst0
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb ⊢
        obtain ⟨⟨j, y⟩, hpy, hmatch⟩ := hb
        cases hpy_k : parse y with
        | ask t_k n_k _ _ _ =>
          cases t_k <;> cases n_k <;> simp only [hpy_k] at hmatch
          · obtain rfl := Option.some.inj hmatch
            obtain ⟨hlt_p, hent_p, _, _⟩ := (producer_spec _ _ _ _).mp hpy
            obtain ⟨_, _, hbr_p⟩ := hbr_entry_a i_cur pos.val hlt_p
            have he_pos : Exchange.entry t_a pos = some (y, Exchange.digest x₀ 0) := hbr_p.symm.trans hent_p
            have hdig_mid : Exchange.digest x₀ 0 ∈ t_m.map Prod.snd := by
              have h2 := (hio_eq pos j_pos hfpos).2.2
              simp only [Strict.output, he_pos, Option.getD_some] at h2; exact h2
            have hnm := parse_copy0_len hpy_k
            obtain ⟨ha, j_m, hfjm, _, hpm⟩ := hprod_a_to_m i_cur j_cur hfic _ pos.val y hdig_mid hnm.2.1 hnm.2.2 hpy
            have hjeq : j_m = j_pos := Option.some.inj (hfjm.symm.trans hfpos)
            subst hjeq
            refine ⟨(j_m.val, y), hpm, ?_⟩
            simp [hpy_k]
          all_goals cases hmatch
        | _ => simp only [hpy_k] at hmatch; cases hmatch
      · obtain hpos_eq := Option.some.inj hb
        have : i₀ = pos := Fin.ext hpos_eq
        subst this
        have : j₀ = j_pos := Option.some.inj (hfi₀.symm.trans hfpos)
        rw [this]
    | succ k' ih =>
      intro i₀ j₀ x₀ pos j_pos _ hfpos hb
      unfold Exchange.back at hb ⊢
      split_ifs at hb ⊢ with hnf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb ⊢
      obtain ⟨⟨ia, a⟩, hpa, hrest⟩ := hb
      split_ifs at hrest with hna
      simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨⟨jy, y⟩, hpy, hb'⟩ := hrest
      obtain ⟨hlty, henty, _, _⟩ := (producer_spec _ _ _ _).mp hpy
      obtain ⟨hjy_lt, _, hbr_y⟩ := hbr_entry_a i_cur jy hlty
      have hey_full : Exchange.entry t_a ⟨jy, hjy_lt⟩ = some (y, Exchange.digest a 0) := hbr_y.symm.trans henty
      have hy_out : Strict.output t_a ⟨jy, hjy_lt⟩ = Exchange.digest a 0 := by simp [Strict.output, hey_full]
      obtain ⟨_, j_y, hfjy⟩ := hback_out i_cur start k' jy y pos j_pos hfpos ⟨hjy_lt, hy_out ▸ hey_full⟩ hb'
      have hda_mid : Exchange.digest a 0 ∈ t_m.map Prod.snd := by
        have := (hio_eq ⟨jy, hjy_lt⟩ j_y hfjy).2.2; rwa [hy_out] at this
      have ha_nm := drop32_eq2_not_merkle (not_not.mp hna)
      have ha_len : a.length = 33 := ha_nm.1
      have hpta := fresh_child_0_not_in_P_tx family inv hnoTx (by omega) (by rw [header_length]; omega) hda_mid
      obtain ⟨hlta, henta, _, _⟩ := (producer_spec _ _ _ _).mp hpa
      obtain ⟨hia_lt, _, hbr_a⟩ := hbr_entry_a i_cur ia hlta
      have hea_full : Exchange.entry t_a ⟨ia, hia_lt⟩ = some (a, Exchange.digest x₀ 0) := hbr_a.symm.trans henta
      obtain ⟨_, _, _, _, _, _, hdx_mid⟩ := hf_none_iff ⟨ia, hia_lt⟩ a _ hea_full hpta
      obtain ⟨_, ja_m, _, _, hpa_m⟩ := hprod_a_to_m i_cur j_cur hfic _ ia a hdx_mid ha_nm.2.1 ha_nm.2.2 hpa
      have hy_nm : ¬ Exchange.leaf y ∧ ∀ l r', y ≠ Exchange.branch l r' := by
        have hfy : framed y (start + k') := by
          cases k' with
          | zero => unfold Exchange.back at hb'; split_ifs at hb' with h1 <;> exact h1
          | succ k'' => unfold Exchange.back at hb'; split_ifs at hb' with h1; exact h1
        exact framed_not_merkle hfy
      obtain ⟨_, jy_m, hfjym, _, hpy_m⟩ := hprod_a_to_m i_cur j_cur hfic _ jy y hda_mid hy_nm.1 hy_nm.2 hpy
      refine ⟨(ja_m.val, a), hpa_m, ?_⟩
      rw [if_neg hna]
      simp only [Option.bind_eq_some_iff]
      refine ⟨(jy_m.val, y), hpy_m, ih ⟨jy, hjy_lt⟩ jy_m y pos j_pos hfjym hfpos hb'⟩
  have hlocate_a_to_m : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length), fA i_cur = some j_cur →
      ∀ (d : Digest) (n_sc fuel : ℕ) (pos : Fin r) (j_pos : Fin t_m.length) (r_row n_out : ℕ),
      fA pos = some j_pos →
      Exchange.locate (beforeRead t_a i_cur) d n_sc fuel = some (pos.val, r_row, n_out) →
      Exchange.locate (beforeRead t_m j_cur) d n_sc fuel = some (j_pos.val, r_row, n_out) := by
    intro i_cur j_cur hfic d n_sc fuel
    induction fuel generalizing d n_sc with
    | zero => intro _ _ _ _ _ h; cases h
    | succ fuel' ih =>
      intro pos j_pos r_row n_out hfpos hloc
      have hd_mid := hlocate_out i_cur d n_sc (fuel' + 1) pos j_pos r_row n_out hfpos hloc
      unfold Exchange.locate at hloc ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hloc ⊢
      obtain ⟨⟨ix, x⟩, hpx, hrest⟩ := hloc
      obtain ⟨hltx, hentx, _, _⟩ := (producer_spec _ _ _ _).mp hpx
      obtain ⟨hix_lt, _, _⟩ := hbr_entry_a i_cur ix hltx
      split_ifs at hrest with hd2 hbad hr3 hr6
      · have hnm := drop32_eq2_not_merkle hd2
        obtain ⟨_, jx_m, _, _, hpx_m⟩ := hprod_a_to_m i_cur j_cur hfic d ix x hd_mid hnm.2.1 hnm.2.2 hpx
        refine ⟨(jx_m.val, x), hpx_m, ?_⟩
        rw [if_pos hd2]
        exact ih (Exchange.digest x 0) (n_sc + 1) pos j_pos r_row n_out hfpos hrest
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨_, jx_m, hfjxm, _, hpx_m⟩ := hprod_a_to_m i_cur j_cur hfic d ix x hd_mid hnm.1 hnm.2 hpx
        simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨j_b, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret)
        refine ⟨(jx_m.val, x), hpx_m, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_pos hr3]
        simp only [Option.bind_eq_some_iff]
        exact ⟨j_pos.val, hback_a_to_m i_cur j_cur hfic 0 (row x) ⟨ix, hix_lt⟩ jx_m x pos j_pos hfjxm hfpos hjb, rfl⟩
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨_, jx_m, hfjxm, _, hpx_m⟩ := hprod_a_to_m i_cur j_cur hfic d ix x hd_mid hnm.1 hnm.2 hpx
        simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨j_b, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret)
        refine ⟨(jx_m.val, x), hpx_m, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_neg hr3, if_pos hr6]
        simp only [Option.bind_eq_some_iff]
        exact ⟨j_pos.val, hback_a_to_m i_cur j_cur hfic 5 (row x - 5) ⟨ix, hix_lt⟩ jx_m x pos j_pos hfjxm hfpos hjb, rfl⟩
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨_, jx_m, hfjxm, _, hpx_m⟩ := hprod_a_to_m i_cur j_cur hfic d ix x hd_mid hnm.1 hnm.2 hpx
        obtain ⟨hpos_eq, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrest)
        have hix_pos : (⟨ix, hix_lt⟩ : Fin r) = pos := Fin.ext hpos_eq
        rw [hix_pos] at hfjxm
        have hjeq : jx_m = j_pos := Option.some.inj (hfjxm.symm.trans hfpos)
        subst hjeq
        refine ⟨(jx_m.val, x), hpx_m, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_neg hr3, if_neg hr6]
  -- Reverse `back` and `locate` transfer (`t_m → t_a`)
  have hback_m_to_a : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length), fA i_cur = some j_cur →
      ∀ (start k : ℕ) (i₀ : Fin r) (j₀ : Fin t_m.length) (x₀ : Bytes) (idx_m : ℕ),
      fA i₀ = some j₀ →
      Exchange.back (beforeRead t_m j_cur) start k j₀.val x₀ = some idx_m →
      ∃ (hm : idx_m < t_m.length) (pos : Fin r), fA pos = some ⟨idx_m, hm⟩ ∧
        Exchange.back (beforeRead t_a i_cur) start k i₀.val x₀ = some pos.val := by
    intro i_cur j_cur hfic start k
    induction k with
    | zero =>
      intro i₀ j₀ x₀ idx_m hfi₀ hb
      unfold Exchange.back at hb ⊢
      split_ifs at hb ⊢ with hnf hst0
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb ⊢
        obtain ⟨⟨jm, y⟩, hpy, hmatch⟩ := hb
        cases hpy_k : parse y with
        | ask t_k n_k _ _ _ =>
          cases t_k <;> cases n_k <;> simp only [hpy_k] at hmatch
          · obtain rfl := Option.some.inj hmatch
            have hnm := parse_copy0_len hpy_k
            obtain ⟨hm, pos, hfpos, _, hpa⟩ := hprod_m_to_a i_cur j_cur hfic _ jm y hnm.2.1 hnm.2.2 hpy
            refine ⟨hm, pos, hfpos, (pos.val, y), hpa, ?_⟩
            simp [hpy_k]
          all_goals cases hmatch
        | _ => simp only [hpy_k] at hmatch; cases hmatch
      · obtain rfl := Option.some.inj hb
        exact ⟨j₀.isLt, i₀, hfi₀, rfl⟩
    | succ k' ih =>
      intro i₀ j₀ x₀ idx_m _ hb
      unfold Exchange.back at hb ⊢
      split_ifs at hb ⊢ with hnf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb ⊢
      obtain ⟨⟨ja, a⟩, hpa, hrest⟩ := hb
      split_ifs at hrest with hna
      simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨⟨jy, y⟩, hpy, hb'⟩ := hrest
      have ha_nm := drop32_eq2_not_merkle (not_not.mp hna)
      obtain ⟨_, ia, _, _, hpa_a⟩ := hprod_m_to_a i_cur j_cur hfic _ ja a ha_nm.2.1 ha_nm.2.2 hpa
      have hy_nm : ¬ Exchange.leaf y ∧ ∀ l r', y ≠ Exchange.branch l r' := by
        have hfy : framed y (start + k') := by
          cases k' with
          | zero => unfold Exchange.back at hb'; split_ifs at hb' with h1 <;> exact h1
          | succ k'' => unfold Exchange.back at hb'; split_ifs at hb' with h1; exact h1
        exact framed_not_merkle hfy
      obtain ⟨hjy_m, iy, hfiy, _, hpy_a⟩ := hprod_m_to_a i_cur j_cur hfic _ jy y hy_nm.1 hy_nm.2 hpy
      obtain ⟨hm, pos, hfpos, hb_a⟩ := ih iy ⟨jy, hjy_m⟩ y idx_m hfiy hb'
      refine ⟨hm, pos, hfpos, (ia.val, a), hpa_a, ?_⟩
      rw [if_neg hna]
      simp only [Option.bind_eq_some_iff]
      exact ⟨(iy.val, y), hpy_a, hb_a⟩
  have hlocate_m_to_a : ∀ (i_cur : Fin r) (j_cur : Fin t_m.length), fA i_cur = some j_cur →
      ∀ (d : Digest) (n_sc fuel : ℕ) (idx_m r_row n_out : ℕ),
      Exchange.locate (beforeRead t_m j_cur) d n_sc fuel = some (idx_m, r_row, n_out) →
      ∃ (hm : idx_m < t_m.length) (pos : Fin r), fA pos = some ⟨idx_m, hm⟩ ∧
        Exchange.locate (beforeRead t_a i_cur) d n_sc fuel = some (pos.val, r_row, n_out) := by
    intro i_cur j_cur hfic d n_sc fuel
    induction fuel generalizing d n_sc with
    | zero => intro _ _ _ h; cases h
    | succ fuel' ih =>
      intro idx_m r_row n_out hloc
      unfold Exchange.locate at hloc ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hloc ⊢
      obtain ⟨⟨jx, x⟩, hpx, hrest⟩ := hloc
      split_ifs at hrest with hd2 hbad hr3 hr6
      · have hnm := drop32_eq2_not_merkle hd2
        obtain ⟨_, ix, _, _, hpx_a⟩ := hprod_m_to_a i_cur j_cur hfic d jx x hnm.2.1 hnm.2.2 hpx
        obtain ⟨hm, pos, hfpos, hloc_a⟩ := ih (Exchange.digest x 0) (n_sc + 1) idx_m r_row n_out hrest
        refine ⟨hm, pos, hfpos, (ix.val, x), hpx_a, ?_⟩
        rw [if_pos hd2]; exact hloc_a
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨hjx_m, ix, hfix, _, hpx_a⟩ := hprod_m_to_a i_cur j_cur hfic d jx x hnm.1 hnm.2 hpx
        simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨jb, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret)
        obtain ⟨hm, pos, hfpos, hjb_a⟩ := hback_m_to_a i_cur j_cur hfic 0 (row x) ix ⟨jx, hjx_m⟩ x jb hfix hjb
        refine ⟨hm, pos, hfpos, (ix.val, x), hpx_a, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_pos hr3]
        simp only [Option.bind_eq_some_iff]
        exact ⟨pos.val, hjb_a, rfl⟩
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨hjx_m, ix, hfix, _, hpx_a⟩ := hprod_m_to_a i_cur j_cur hfic d jx x hnm.1 hnm.2 hpx
        simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨jb, hjb, hret⟩ := hrest
        dsimp only [Pure.pure, Option.pure_def] at hret
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret)
        obtain ⟨hm, pos, hfpos, hjb_a⟩ := hback_m_to_a i_cur j_cur hfic 5 (row x - 5) ix ⟨jx, hjx_m⟩ x jb hfix hjb
        refine ⟨hm, pos, hfpos, (ix.val, x), hpx_a, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_neg hr3, if_pos hr6]
        simp only [Option.bind_eq_some_iff]
        exact ⟨pos.val, hjb_a, rfl⟩
      · have hfr : framed x (row x) := (not_or.mp hbad).1 |> not_not.mp
        have hnm := framed_not_merkle hfr
        obtain ⟨hjx_m, ix, hfix, _, hpx_a⟩ := hprod_m_to_a i_cur j_cur hfic d jx x hnm.1 hnm.2 hpx
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrest)
        refine ⟨hjx_m, ix, hfix, (ix.val, x), hpx_a, ?_⟩
        rw [if_neg hd2, if_neg hbad, if_neg hr3, if_neg hr6]
  -- `route` equivalence for any `pos` with `fA pos = some j_pos`
  have hroute_a_to_p : ∀ (i_sq : Fin r) (pos : Fin r) (j_pos : Fin t_m.length) (sl : Slot e),
      fA pos = some j_pos →
      Exchange.route e t_a i_sq = some (pos, sl) →
      ∃ j_sq : Fin t_m.length, fA i_sq = some j_sq ∧
        Exchange.route e t_p (toP j_sq) = some (toP j_pos, sl) := by
    intro i_sq pos j_pos sl hfpos hrt
    unfold Exchange.route at hrt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrt
    obtain ⟨⟨x, y⟩, he_sq, ⟨j_v, r_row, n_sc⟩, hloc, sl', hsl, hfin⟩ := hrt
    split_ifs at hfin with hlt
    obtain ⟨hpos_v, rfl⟩ := Prod.mk.inj (Option.some.inj hfin)
    have hj_eq : j_v = pos.val := congrArg Fin.val hpos_v
    subst hj_eq
    have hd_mid := hlocate_out i_sq (Exchange.digest x 0) 0 8 pos j_pos r_row n_sc hfpos hloc
    have hsuf := slot_some_len hsl
    have hdrop_len : (x.drop 32).length = x.length - 32 := List.length_drop
    have hxlen : 33 ≤ x.length ∧ x.length ≤ 35 := by dsimp only at hsuf; omega
    have hpt_sq := fresh_child_0_not_in_P_tx family inv hnoTx (by omega) (by rw [header_length]; omega) hd_mid
    obtain ⟨j_sq, hfjsq, _, hep_sq, hbrp_sq, _, _⟩ := hf_none_iff i_sq x y he_sq hpt_sq
    have hloc_m := hlocate_a_to_m i_sq j_sq hfjsq (Exchange.digest x 0) 0 8 pos j_pos r_row n_sc hfpos hloc
    have hj_lt : j_pos.val < j_sq.val := (hf_mono_r pos i_sq j_pos j_sq hfpos hfjsq).mp hlt
    refine ⟨j_sq, hfjsq, ?_⟩
    unfold Exchange.route
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨(x, y), hep_sq, (j_pos.val, r_row, n_sc), hbrp_sq.symm ▸ hloc_m, sl', hsl, ?_⟩
    rw [dif_pos hj_lt]
  have hroute_p_to_a : ∀ (j_sq : Fin t_m.length) (pos_p : Fin Q) (sl : Slot e),
      Exchange.route e t_p (toP j_sq) = some (pos_p, sl) →
      ∃ (i_sq : Fin r) (pos : Fin r) (j_pos : Fin t_m.length),
        fA i_sq = some j_sq ∧ fA pos = some j_pos ∧ toP j_pos = pos_p ∧
        Exchange.route e t_a i_sq = some (pos, sl) := by
    intro j_sq pos_p sl hrt
    unfold Exchange.route at hrt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrt
    obtain ⟨⟨x, y⟩, hep_sq, ⟨j_v, r_row, n_sc⟩, hloc, sl', hsl, hfin⟩ := hrt
    split_ifs at hfin with hlt
    obtain ⟨hpos_eq, rfl⟩ := Prod.mk.inj (Option.some.inj hfin)
    obtain ⟨hep, hbrp⟩ := entry_final_of_mid family inv j_sq
    rw [hep] at hep_sq
    rw [hbrp] at hloc
    have hsuf := slot_some_len hsl
    have hdrop_len : (x.drop 32).length = x.length - 32 := List.length_drop
    have hxlen : 33 ≤ x.length ∧ x.length ≤ 35 := by dsimp only at hsuf; omega
    have hnm := not_leaf_or_branch_of_len (k := x) (by omega) (by omega) (by omega)
    obtain ⟨k0, d0, he0, hc0⟩ := hf_surj j_sq
    rw [hep_sq, Option.some.injEq, Prod.mk.injEq] at he0; rcases he0 with ⟨rfl, rfl⟩
    rcases hc0 with hmk | ⟨i_raw, hfir⟩
    · exfalso; rcases hmk with hl' | ⟨l, r', hb'⟩
      · exact hnm.1 hl'
      · exact hnm.2 l r' hb'
    let i_sq : Fin r := castA.symm i_raw
    have hfjsq : fA i_sq = some j_sq := by simp [fA, i_sq, hfir]
    obtain ⟨k1, d1, he1, hc1⟩ := hf_entry_r i_sq
    rcases hc1 with ⟨_, hfn⟩ | ⟨_, j1, hfj1, hmj1, _, _, _⟩
    · rw [hfjsq] at hfn; cases hfn
    rw [hfjsq, Option.some.injEq] at hfj1; subst hfj1
    rw [hep_sq, Option.some.injEq, Prod.mk.injEq] at hmj1; rcases hmj1 with ⟨rfl, rfl⟩
    obtain ⟨hm, pos, hfpos, hloc_a⟩ := hlocate_m_to_a i_sq j_sq hfjsq (Exchange.digest x 0) 0 8 j_v r_row n_sc hloc
    have hpos_lt : pos.val < i_sq.val := (hf_mono_r pos i_sq ⟨j_v, hm⟩ j_sq hfpos hfjsq).mpr hlt
    refine ⟨i_sq, pos, ⟨j_v, hm⟩, hfjsq, hfpos, Fin.ext (congrArg Fin.val hpos_eq), ?_⟩
    unfold Exchange.route
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨(x, y), he1, (pos.val, r_row, n_sc), hloc_a, sl', hsl, ?_⟩
    rw [dif_pos hpos_lt]
  -- Now unpack `hacc` on `t_a`
  obtain ⟨hval, l, log, succ, leaves, x, claims, stops, hparse, ⟨perm, c₁, c₂, v, hnodes⟩, hg0, hg1, hacc_air⟩ := hacc
  obtain ⟨d_end, hd_end⟩ := Option.ne_none_iff_exists'.mp hparse
  obtain ⟨clk_c, hsteps⟩ := log.clock
  -- Step A: Prove EVERY `a ∈ l` has `fA a = some j_a` AND is non-Merkle!
  have hall_both : ∀ a ∈ l, (∃ j_a : Fin t_m.length, fA a = some j_a) ∧
      ¬ Exchange.leaf (input t_a a) ∧ ∀ l' r', input t_a a ≠ Exchange.branch l' r' := by
    -- Locate `copy 0` at the very bottom of `l`
    have hcopy0_some := log.complete .copy 0 (by decide)
    obtain ⟨sr0, hsr0⟩ := Option.isSome_iff_exists.mp hcopy0_some
    obtain ⟨hkey0, pre, hl_eq⟩ := Run.found t_a .copy 0 hsr0
    have hscript0 : (Run.script log .copy 0).pos = sr0.pos := by
      unfold Run.script; simp [hsr0]
    have hcopy0_inp : input t_a sr0.pos = Exchange.header ++ publicBytes p' env' ++ slice x 16 32 := by
      rw [← hscript0]; exact parseProof_copy0_input hd_end
    have hfmt : format x := by
      unfold parseProof at hd_end
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd_end
      obtain ⟨_, hgd, _⟩ := hd_end
      unfold _root_.guard at hgd; split at hgd
      · rename_i hc; exact hc.2
      · cases hgd
    have htail_len : (slice x 16 32).length = 32 := by
      unfold slice; rw [List.length_take, List.length_drop, hfmt.1]; decide
    have hpt0 : res.P_tx (Strict.input t_a sr0.pos) = none := by
      rw [hcopy0_inp]; exact fresh_initial_not_in_P_tx family inv hfresh htail_len
    have hsteps_suf : ∀ (p₁ p₂ : List (Fin r)) (c : ℕ), Run.Steps e t_a c (p₁ ++ p₂) → ∃ c', Run.Steps e t_a c' p₂ := by
      intro p₁
      induction p₁ with
      | nil => intro p₂ c h; exact ⟨c, h⟩
      | cons hd tl ih =>
        intro p₂ c h
        cases h with
        | push _ hpre => exact ih p₂ _ hpre
    have hpath0_nil : sr0.path = [] := by
      rw [hl_eq] at hsteps
      obtain ⟨c', hsuf⟩ := hsteps_suf pre (sr0.pos :: sr0.path) clk_c hsteps
      cases hsuf with
      | push _ _ _ hlink =>
        rw [hkey0] at hlink
        simp only [previousState] at hlink
        cases hsp : sr0.path with
        | nil => rfl
        | cons _ _ => rw [hsp] at hlink; simp at hlink
    have hl_eq' : l = pre ++ [sr0.pos] := by rw [hl_eq, hpath0_nil]
    have hbase : (∃ j₀ : Fin t_m.length, fA sr0.pos = some j₀) ∧
        ¬ Exchange.leaf (Strict.input t_a sr0.pos) ∧ ∀ l' r', Strict.input t_a sr0.pos ≠ Exchange.branch l' r' := by
      obtain ⟨k0, d0, he0, _⟩ := hf_entry_r sr0.pos
      have hin0 : Strict.input t_a sr0.pos = k0 := by simp [Strict.input, he0]
      rw [hin0] at hpt0
      obtain ⟨j₀, hfj₀, _⟩ := hf_none_iff sr0.pos k0 d0 he0 hpt0
      have hnm0 := parse_copy0_len hkey0
      exact ⟨⟨j₀, hfj₀⟩, hnm0.2.1, hnm0.2.2⟩
    have hind : ∀ (p₁ : List (Fin r)) (c : ℕ), Run.Steps e t_a c (p₁ ++ [sr0.pos]) →
        ∀ a ∈ p₁ ++ [sr0.pos], (∃ j_a : Fin t_m.length, fA a = some j_a) ∧
          ¬ Exchange.leaf (Strict.input t_a a) ∧ ∀ l' r', Strict.input t_a a ≠ Exchange.branch l' r' := by
      intro p₁
      induction p₁ with
      | nil =>
        intro _ _ a ha
        simp only [List.nil_append, List.mem_singleton] at ha
        subst ha; exact hbase
      | cons hd tl ih =>
        intro c hst a ha
        cases hst with
        | push _ hpre _ hlink =>
          have htl_all := ih _ hpre
          rcases List.mem_cons.mp ha with h_eq | hmem
          · rw [h_eq]
            set prev_pos := (tl ++ [sr0.pos]).head (by simp)
            have hhead_mem : (tl ++ [sr0.pos]).head? = some prev_pos :=
              List.head?_eq_some_head (by simp)
            have hprev_in : prev_pos ∈ tl ++ [sr0.pos] := List.head_mem (by simp)
            obtain ⟨⟨j_prev, hfj_prev⟩, _, _⟩ := htl_all prev_pos hprev_in
            have hprev_mid : Strict.output t_a prev_pos ∈ t_m.map Prod.snd := (hio_eq prev_pos j_prev hfj_prev).2.2
            have hlink' : previousState (Strict.key t_a hd) = some (Strict.output t_a prev_pos) := by
              rw [hlink]
              change Option.map (Strict.output t_a) (tl ++ [sr0.pos]).head? = some (Strict.output t_a prev_pos)
              rw [hhead_mem]; rfl
            obtain ⟨hnl_hd, hnb_hd, _, hcl⟩ := parse_prevState_some hlink'
            have hpt_hd : res.P_tx (Strict.input t_a hd) = none := by
              rcases hcl with ⟨h66, _, hdig⟩ | ⟨hn66, hn21, hdig⟩
              · exact fresh_child_66_not_in_P_tx family inv hnoTx h66 (hdig ▸ hprev_mid)
              · exact fresh_child_0_not_in_P_tx family inv hnoTx hn66 hn21 (hdig ▸ hprev_mid)
            obtain ⟨k_h, d_h, he_h, _⟩ := hf_entry_r hd
            have hin_h : Strict.input t_a hd = k_h := by simp [Strict.input, he_h]
            rw [hin_h] at hpt_hd
            obtain ⟨j_h, hfj_h, _⟩ := hf_none_iff hd k_h d_h he_h hpt_hd
            exact ⟨⟨j_h, hfj_h⟩, hnl_hd, hnb_hd⟩
          · exact htl_all a hmem
    rw [hl_eq'] at hsteps ⊢
    exact hind pre clk_c hsteps
  have hall_in_m : ∀ a ∈ l, ∃ j_a : Fin t_m.length, fA a = some j_a :=
    fun a ha => (hall_both a ha).1
  have hQ_pos : 0 < Q := by
    have hcopy0_some := log.complete .copy 0 (by decide)
    obtain ⟨sr0, _⟩ := Option.isSome_iff_exists.mp hcopy0_some
    exact lt_of_le_of_lt (Nat.zero_le sr0.pos.val) (lt_of_lt_of_le sr0.pos.isLt (Nat.le_add_right r (1124 * n)))
  -- Map `l` to `l' : List (Fin Q)` via total map `fP`
  let fP : Fin r → Fin Q := fun a =>
    match fA a with
    | some j => toP j
    | none => ⟨0, hQ_pos⟩
  have hfP_of : ∀ (a : Fin r) (j : Fin t_m.length), fA a = some j → fP a = toP j := fun a j h => by
    simp [fP, h]
  let l' : List (Fin Q) := l.map fP
  -- Step B: Transfer `Steps` → `Recorded t_p e l'`
  have hprodAt_transfer : ∀ (a : Fin r) (j_a : Fin t_m.length),
      fA a = some j_a →
      (¬ Exchange.leaf (Strict.input t_a a) ∧ ∀ l' r', Strict.input t_a a ≠ Exchange.branch l' r') →
      producerAt e t_a a → producerAt e t_p (toP j_a) := by
    intro a j_a hfja hnm ⟨hfirst, hbr_lu, hass_none⟩
    obtain ⟨k, d, he_a, hc⟩ := hf_entry_r a
    rcases hc with ⟨_, hfn⟩ | ⟨hpt_none, j', hfj', hmj, hep, hbrp, hbe⟩
    · rw [hfja] at hfn; cases hfn
    rw [hfja, Option.some.injEq] at hfj'; subst hfj'
    have hin_a : Strict.input t_a a = k := by simp [Strict.input, he_a]
    have hin_p : Strict.input t_p (toP j_a) = k := by simp [Strict.input, hep]
    have hnm_k : ¬ Exchange.leaf k ∧ ∀ l' r', k ≠ Exchange.branch l' r' := by
      rwa [hin_a] at hnm
    refine ⟨?_, ?_, ?_⟩
    · intro j' hj' heq_in
      have hj'_lt : j'.val < t_m.length := lt_trans hj' j_a.isLt
      let j'_m : Fin t_m.length := ⟨j'.val, hj'_lt⟩
      have htoP : toP j'_m = j' := Fin.ext rfl
      rw [← htoP] at heq_in
      obtain ⟨hep', _⟩ := entry_final_of_mid family inv j'_m
      obtain ⟨k', d', he'_m, hc'⟩ := hf_surj j'_m
      have hin' : Strict.input t_p (toP j'_m) = k' := by
        unfold Strict.input; rw [hep', he'_m]; rfl
      rw [hin', hin_p] at heq_in; subst heq_in
      rcases hc' with hmk | ⟨i_raw, hfir⟩
      · rcases hmk with hl' | ⟨l₀, r₀, hb'⟩
        · exact hnm_k.1 hl'
        · exact hnm_k.2 l₀ r₀ hb'
      · let i' : Fin r := castA.symm i_raw
        have hfi' : fA i' = some j'_m := by simp [fA, i', hfir]
        have hi'_lt : i' < a := (hf_mono_r i' a j'_m j_a hfi' hfja).mpr hj'
        have hin_i' := (hio_eq i' j'_m hfi').1
        exact hfirst i' hi'_lt (hin_i'.symm.trans (hin'.trans hin_a.symm))
    · rw [hbrp, hin_p]
      rw [hin_a] at hbr_lu
      rw [← traceEmbed_lookup_eq hbe hpt_none hnm_k.1 hnm_k.2]
      exact hbr_lu
    · unfold assignment
      split_ifs with hex
      · rfl
      · cases hrt : Exchange.route e t_p (toP j_a) with
        | none => rfl
        | some r_p =>
          exfalso
          rcases r_p with ⟨pos_p, sl⟩
          obtain ⟨i_a', pos, j_pos, hfia', hfpos, rfl, hrt_a⟩ := hroute_p_to_a j_a pos_p sl hrt
          have heqa : i_a' = a := hf_inj_r i_a' a j_a hfia' hfja
          rw [heqa] at hrt_a
          unfold assignment at hass_none
          split_ifs at hass_none with hex_a
          · obtain ⟨i_e, hi_e_lt, hrt_e⟩ := hex_a
            rw [hrt_a] at hrt_e
            obtain ⟨j_e, hfje, hrt_ep⟩ := hroute_a_to_p i_e pos j_pos sl hfpos hrt_e
            have hje_lt : toP j_e < toP j_a := (hf_mono_r i_e a j_e j_a hfje hfja).mp hi_e_lt
            exact hex ⟨toP j_e, hje_lt, hrt_ep.trans hrt.symm⟩
          · rw [hrt_a] at hass_none; cases hass_none
  have hsteps_p : ∀ (p₁ : List (Fin r)) (c : ℕ),
      (∀ a ∈ p₁, (∃ j_a : Fin t_m.length, fA a = some j_a) ∧
        ¬ Exchange.leaf (Strict.input t_a a) ∧ ∀ l' r', Strict.input t_a a ≠ Exchange.branch l' r') →
      Run.Steps e t_a c p₁ → Run.Steps e t_p c (p₁.map fP) := by
    intro p₁ c hall hst
    induction hst with
    | nil => exact .nil
    | @push _ _ ll a hpre hprod hlink htime hstamp ih =>
      obtain ⟨⟨j_a, hfja⟩, hnm⟩ := hall a List.mem_cons_self
      have hpre_all : ∀ b ∈ ll, (∃ j_b : Fin t_m.length, fA b = some j_b) ∧
          ¬ Exchange.leaf (Strict.input t_a b) ∧ ∀ l' r', Strict.input t_a b ≠ Exchange.branch l' r' :=
        fun b hb => hall b (List.mem_cons_of_mem _ hb)
      have hfpa : fP a = toP j_a := hfP_of a j_a hfja
      have hkey_eq : Strict.key t_p (fP a) = Strict.key t_a a := by
        rw [hfpa]; unfold Strict.key; rw [(hio_eq a j_a hfja).1]
      have hhead_eq : (ll.map fP).head?.map (Strict.output t_p) =
          ll.head?.map (Strict.output t_a) := by
        cases ll with
        | nil => rfl
        | cons b bs =>
          obtain ⟨⟨j_b, hfjb⟩, _, _⟩ := hpre_all b List.mem_cons_self
          simp only [List.map_cons, List.head?_cons, Option.map_some, hfP_of b j_b hfjb]
          exact congrArg some (hio_eq b j_b hfjb).2.1
      rw [List.map_cons]
      refine Run.Steps.push (fP a) (ih hpre_all)
        (hfpa ▸ hprodAt_transfer a j_a hfja hnm hprod)
        (by rw [hkey_eq, hlink]; exact hhead_eq.symm)
        htime (fun i k hk hlab => hstamp i k hk (hkey_eq ▸ hlab))
  have hfindSlot : ∀ (i : Test) (k : ℕ) (p₁ : List (Fin r)),
      (∀ a ∈ p₁, ∃ j_a : Fin t_m.length, fA a = some j_a) →
      Run.findSlot t_p i k (p₁.map fP) =
        (Run.findSlot t_a i k p₁).map (fun sr => ⟨fP sr.pos, sr.prev, sr.root, sr.path.map fP⟩) := by
    intro i k p₁
    induction p₁ with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hall
      obtain ⟨j_a, hfja⟩ := hall a List.mem_cons_self
      have hio := hio_eq a j_a hfja
      have hfpa : fP a = toP j_a := hfP_of a j_a hfja
      have hkey_eq : Strict.key t_p (fP a) = Strict.key t_a a := by rw [hfpa]; unfold Strict.key; rw [hio.1]
      have htl := ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, Run.findSlot]
      rw [hkey_eq, hfpa, hio.1]
      cases hka : Strict.key t_a a with
      | ask j n data d rt =>
        dsimp only
        by_cases hc : i = j ∧ k = n ∧ data = Strict.input t_a a
        · rw [if_pos hc, if_pos hc]; simp [hfpa]
        · rw [if_neg hc, if_neg hc]; exact htl
      | _ => exact htl
  have log' : Run.Recorded t_p e l' := {
    clock := ⟨clk_c, hsteps_p l clk_c hall_both hsteps⟩
    capacity := by rw [List.length_map]; exact log.capacity
    complete := fun i k hk => by
      rw [hfindSlot i k l hall_in_m, Option.isSome_map]
      exact log.complete i k hk
  }
  have hscript_eq : ∀ i k,
      Run.script log' i k =
        ⟨fP (Run.script log i k).pos, (Run.script log i k).prev,
         (Run.script log i k).root, (Run.script log i k).path.map fP⟩ := by
    intro i k
    unfold Run.script
    have hfs_ik := hfindSlot i k l hall_in_m
    have hfs_c0 := hfindSlot .copy 0 l hall_in_m
    have hget0 : (Run.findSlot t_p .copy 0 l').get (log'.complete .copy 0 (by decide)) =
        ⟨fP ((Run.findSlot t_a .copy 0 l).get (log.complete .copy 0 (by decide))).pos,
         ((Run.findSlot t_a .copy 0 l).get (log.complete .copy 0 (by decide))).prev,
         ((Run.findSlot t_a .copy 0 l).get (log.complete .copy 0 (by decide))).root,
         ((Run.findSlot t_a .copy 0 l).get (log.complete .copy 0 (by decide))).path.map fP⟩ := by
      have h0 := log.complete .copy 0 (by decide)
      obtain ⟨sr0, hsr0⟩ := Option.isSome_iff_exists.mp h0
      have hsr0' : Run.findSlot t_p .copy 0 l' = some ⟨fP sr0.pos, sr0.prev, sr0.root, sr0.path.map fP⟩ := by
        rw [hfs_c0, hsr0]; rfl
      simp only [hsr0, hsr0', Option.get_some]
    rw [hfs_ik, hget0]
    cases Run.findSlot t_a i k l <;> rfl
  have hscript_mem : ∀ i k, (Run.script log i k).pos ∈ l := by
    intro i k
    cases hfs : Run.findSlot t_a i k l with
    | some sr =>
      have hsc : Run.script log i k = sr := by unfold Run.script; simp [hfs]
      rw [hsc]
      obtain ⟨_, pre, hl⟩ := Run.found t_a i k hfs
      rw [hl]; exact List.mem_append_right _ List.mem_cons_self
    | none =>
      have h0 := log.complete .copy 0 (by decide)
      obtain ⟨sr0, hsr0⟩ := Option.isSome_iff_exists.mp h0
      have hsc : Run.script log i k = sr0 := by unfold Run.script; simp [hfs, hsr0]
      rw [hsc]
      obtain ⟨_, pre, hl⟩ := Run.found t_a .copy 0 hsr0
      rw [hl]; exact List.mem_append_right _ List.mem_cons_self
  -- Step C: Transfer `issue`, `squeeze`, `probe`, `readStream`, `readCoins`, `attempt.w`
  have hissue_unique : ∀ {M' : ℕ} (tr : Exchange.Trace) (resv : Reservoir e M')
      (b₁ b₂ : Bytes) (i₁ i₂ : Fin M') (y₁ y₂ : Digest),
      Exchange.issue e tr b₁ i₁ resv y₁ → Exchange.issue e tr b₂ i₂ resv y₂ →
      i₁ = i₂ ∧ b₁ = b₂ ∧ y₁ = y₂ := by
    intro M' tr resv b₁ b₂ i₁ i₂ y₁ y₂ ⟨he₁, _, ha₁⟩ ⟨he₂, _, ha₂⟩
    have hrt : ∀ (i : Fin M'), assignment e tr i = some resv →
        Exchange.route e tr i = some resv ∧ ∀ j < i, Exchange.route e tr j ≠ some resv := by
      intro i ha
      unfold assignment at ha
      by_cases hex : ∃ j < i, Exchange.route e tr j = Exchange.route e tr i
      · rw [if_pos hex] at ha; cases ha
      · rw [if_neg hex] at ha
        exact ⟨ha, fun j hj hrej => hex ⟨j, hj, hrej.trans ha.symm⟩⟩
    obtain ⟨hr₁, hmin₁⟩ := hrt i₁ ha₁
    obtain ⟨hr₂, hmin₂⟩ := hrt i₂ ha₂
    have hi : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact absurd hr₁ (hmin₂ i₁ hlt)
      · rfl
      · exact absurd hr₂ (hmin₁ i₂ hgt)
    subst hi
    obtain ⟨hb, hy⟩ := Prod.mk.inj (Option.some.inj (he₁.symm.trans he₂))
    exact ⟨rfl, hb, hy⟩
  have hissue_iff : ∀ (pos : Fin r) (j_pos : Fin t_m.length) (sl : Slot e) (b : Bytes) (y : Digest),
      fA pos = some j_pos →
      ((∃ i_sq : Fin r, Exchange.issue e t_a b i_sq (pos, sl) y) ↔
       (∃ idx_p : Fin Q, Exchange.issue e t_p b idx_p (toP j_pos, sl) y)) := by
    intro pos j_pos sl b y hfpos
    constructor
    · rintro ⟨i_sq, he_a, hbr_a, hass_a⟩
      have hrt_a : Exchange.route e t_a i_sq = some (pos, sl) := by
        unfold assignment at hass_a; split_ifs at hass_a with hex; exact hass_a
      obtain ⟨j_sq, hfjsq, hrt_p⟩ := hroute_a_to_p i_sq pos j_pos sl hfpos hrt_a
      obtain ⟨k0, d0, he0, hc0⟩ := hf_entry_r i_sq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he_a.symm.trans he0))
      rcases hc0 with ⟨_, hfn⟩ | ⟨hpt_none, j', hfj', _, hep_sq, hbrp_sq, hbe_sq⟩
      · rw [hfjsq] at hfn; cases hfn
      rw [hfjsq, Option.some.injEq] at hfj'; subst hfj'
      have hnm_b : ¬ Exchange.leaf b ∧ ∀ l' r', b ≠ Exchange.branch l' r' := by
        unfold Exchange.route at hrt_a
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrt_a
        obtain ⟨⟨x, y'⟩, hex, ⟨_, _, _⟩, _, sl', hsl', _⟩ := hrt_a
        obtain ⟨hxb, _⟩ := Prod.mk.inj (Option.some.inj (he_a.symm.trans hex))
        rw [← hxb] at hsl'
        have hsuf := slot_some_len hsl'
        have hdrop_len : (b.drop 32).length = b.length - 32 := List.length_drop
        dsimp only at hsuf
        exact not_leaf_or_branch_of_len (by omega) (by omega) (by omega)
      refine ⟨toP j_sq, hep_sq, ?_, ?_⟩
      · rw [hbrp_sq, ← traceEmbed_lookup_eq hbe_sq hpt_none hnm_b.1 hnm_b.2]; exact hbr_a
      · unfold assignment
        rw [if_neg]
        · exact hrt_p
        · rintro ⟨idx', hlt', hrt'⟩
          have hj'_lt : idx'.val < t_m.length := lt_trans hlt' j_sq.isLt
          have htoP' : toP ⟨idx'.val, hj'_lt⟩ = idx' := Fin.ext rfl
          rw [← htoP', hrt_p] at hrt'
          obtain ⟨i', pos', j_pos', hfi', hfpos', hpos_eq, hrt_a'⟩ := hroute_p_to_a ⟨idx'.val, hj'_lt⟩ (toP j_pos) sl hrt'
          have hjeq : j_pos' = j_pos := Fin.ext (congrArg (fun x : Fin Q => x.val) hpos_eq)
          rw [hjeq] at hfpos'
          have hpeq : pos' = pos := hf_inj_r pos' pos j_pos hfpos' hfpos
          rw [hpeq] at hrt_a'
          have hi'_lt : i' < i_sq := (hf_mono_r i' i_sq ⟨idx'.val, hj'_lt⟩ j_sq hfi' hfjsq).mpr hlt'
          unfold assignment at hass_a
          rw [if_pos ⟨i', hi'_lt, hrt_a'.trans hrt_a.symm⟩] at hass_a
          cases hass_a
    · rintro ⟨idx_p, he_p, hbr_p, hass_p⟩
      have hrt_p : Exchange.route e t_p idx_p = some (toP j_pos, sl) := by
        unfold assignment at hass_p; split_ifs at hass_p with hex; exact hass_p
      have hidx_lt_m : idx_p.val < t_m.length := by
        by_contra hge
        have hmem_p : (b, y) ∈ t_p := by
          have hlt_fp : idx_p.val < t_p.length := by rw [inv.final_len]; exact idx_p.isLt
          have he_p' : Exchange.entry t_p ⟨idx_p.val, hlt_fp⟩ = some (b, y) := by
            unfold Exchange.entry at he_p ⊢
            dsimp only at he_p ⊢
            rw [inv.final_len]; exact he_p
          exact entry_mem he_p'
        have hb_len : 33 ≤ b.length := by
          unfold Exchange.route at hrt_p
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrt_p
          obtain ⟨⟨x, y'⟩, hex, ⟨_, _, _⟩, _, sl', hsl', _⟩ := hrt_p
          obtain ⟨hxb, _⟩ := Prod.mk.inj (Option.some.inj (he_p.symm.trans hex))
          rw [← hxb] at hsl'
          have hsuf := slot_some_len hsl'
          have hdrop_len : (b.drop 32).length = b.length - 32 := List.length_drop
          dsimp only at hsuf; omega
        have hmem_m : (b, y) ∈ t_m := by
          rcases inv.final_mem (b, y) hmem_p with hm | hnil
          · exact hm
          · dsimp only at hnil; rw [hnil] at hb_len; simp at hb_len
        have hmem_br : (b, y) ∈ beforeRead t_p idx_p := by
          unfold beforeRead
          have hsplit : Q - t_m.length = (Q - idx_p.val) + (idx_p.val - t_m.length) := by omega
          have hmem_d : (b, y) ∈ t_p.drop (Q - t_m.length) := hdrop_eq.symm ▸ hmem_m
          rw [hsplit, ← List.drop_drop] at hmem_d
          exact List.mem_of_mem_drop hmem_d
        have hlu_some := (lookup_eq_some_iff_mem_of_consistent
          (fun k d₁ d₂ h1 h2 => hcons k d₁ d₂ (List.mem_of_mem_drop h1) (List.mem_of_mem_drop h2)) b y).mpr hmem_br
        unfold beforeRead at hbr_p
        rw [hlu_some] at hbr_p; cases hbr_p
      let j_sq : Fin t_m.length := ⟨idx_p.val, hidx_lt_m⟩
      have htoP_sq : toP j_sq = idx_p := Fin.ext rfl
      rw [← htoP_sq] at he_p hbr_p hass_p hrt_p
      obtain ⟨i_sq, pos', j_pos', hfjsq, hfpos', hpos_eq, hrt_a⟩ := hroute_p_to_a j_sq (toP j_pos) sl hrt_p
      have hjeq : j_pos' = j_pos := Fin.ext (congrArg (fun x : Fin Q => x.val) hpos_eq)
      rw [hjeq] at hfpos'
      have hpeq : pos' = pos := hf_inj_r pos' pos j_pos hfpos' hfpos
      rw [hpeq] at hrt_a
      obtain ⟨k0, d0, he0, hc0⟩ := hf_entry_r i_sq
      rcases hc0 with ⟨_, hfn⟩ | ⟨hpt_none, j', hfj', _, hep_sq, hbrp_sq, hbe_sq⟩
      · rw [hfjsq] at hfn; cases hfn
      rw [hfjsq, Option.some.injEq] at hfj'; subst hfj'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he_p.symm.trans hep_sq))
      have hnm_b : ¬ Exchange.leaf b ∧ ∀ l' r', b ≠ Exchange.branch l' r' := by
        unfold Exchange.route at hrt_a
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrt_a
        obtain ⟨⟨x, y'⟩, hex, ⟨_, _, _⟩, _, sl', hsl', _⟩ := hrt_a
        obtain ⟨hxb, _⟩ := Prod.mk.inj (Option.some.inj (he0.symm.trans hex))
        rw [← hxb] at hsl'
        have hsuf := slot_some_len hsl'
        have hdrop_len : (b.drop 32).length = b.length - 32 := List.length_drop
        dsimp only at hsuf
        exact not_leaf_or_branch_of_len (by omega) (by omega) (by omega)
      refine ⟨i_sq, he0, ?_, ?_⟩
      · rw [hbrp_sq, ← traceEmbed_lookup_eq hbe_sq hpt_none hnm_b.1 hnm_b.2] at hbr_p; exact hbr_p
      · unfold assignment
        rw [if_neg]
        · exact hrt_a
        · rintro ⟨i', hlt', hrt'⟩
          rw [hrt_a] at hrt'
          obtain ⟨j', hfj', hrt_p'⟩ := hroute_a_to_p i' pos j_pos sl hfpos hrt'
          have hj'_lt : toP j' < toP j_sq := (hf_mono_r i' i_sq j' j_sq hfj' hfjsq).mp hlt'
          unfold assignment at hass_p
          rw [if_pos ⟨toP j', hj'_lt, hrt_p'.trans hrt_p.symm⟩] at hass_p
          cases hass_p
  have hsqueeze_eq : ∀ (pos : Fin r) (j_pos : Fin t_m.length) (sl : Slot e) (b : Bytes),
      fA pos = some j_pos →
      Exchange.squeeze e t_p b (toP j_pos, sl) = Exchange.squeeze e t_a b (pos, sl) := by
    intro pos j_pos sl b hfpos
    unfold Exchange.squeeze
    have hex_iff : (∃ y, ∃ idx_p : Fin Q, Exchange.issue e t_p b idx_p (toP j_pos, sl) y) ↔
        (∃ y, ∃ i_sq : Fin r, Exchange.issue e t_a b i_sq (pos, sl) y) :=
      ⟨fun ⟨y, h⟩ => ⟨y, (hissue_iff pos j_pos sl b y hfpos).mpr h⟩,
       fun ⟨y, h⟩ => ⟨y, (hissue_iff pos j_pos sl b y hfpos).mp h⟩⟩
    by_cases h : ∃ y, ∃ i_sq : Fin r, Exchange.issue e t_a b i_sq (pos, sl) y
    · rw [dif_pos (hex_iff.mpr h), dif_pos h]
      apply congrArg some
      obtain ⟨idx_p, h1⟩ := (hex_iff.mpr h).choose_spec
      obtain ⟨i_sq, h2⟩ := h.choose_spec
      obtain ⟨idx_p', h2'⟩ := (hissue_iff pos j_pos sl b h.choose hfpos).mp ⟨i_sq, h2⟩
      exact (hissue_unique t_p (toP j_pos, sl) b b idx_p idx_p' _ _ h1 h2').2.2
    · rw [dif_neg (fun hp => h (hex_iff.mp hp)), dif_neg h]
  have hprobe_eq : ∀ (pos : Fin r) (j_pos : Fin t_m.length)
      (i : Test) (k : Fin (v2 e i).count) (j : Fin (width i)),
      fA pos = some j_pos →
      Run.probe e t_p (toP j_pos) i k j = Run.probe e t_a pos i k j := by
    intro pos j_pos i k j hfpos
    unfold Run.probe
    have hsq : ∀ b, Exchange.squeeze e t_p b (toP j_pos, ⟨i, k, j⟩) =
        Exchange.squeeze e t_a b (pos, ⟨i, k, j⟩) := fun b => hsqueeze_eq pos j_pos ⟨i, k, j⟩ b hfpos
    simp only [hsq]
  have hreadStream_iff : ∀ (pos : Fin r) (j_pos : Fin t_m.length)
      (i : Test) (v' : Fin (v2 e i).count → (v2 e i).Y),
      fA pos = some j_pos →
      (Run.readStream e t_p (toP j_pos) i v' ↔ Run.readStream e t_a pos i v') := by
    intro pos j_pos i v' hfpos
    cases i with
    | ood =>
      have hf : (fun k : Fin 3 => Run.probe e t_p (toP j_pos) .ood k) =
          (fun k : Fin 3 => Run.probe e t_a pos .ood k) :=
        funext fun k => funext fun j => hprobe_eq pos j_pos .ood k j hfpos
      show (∀ k : Fin 3, Partial.outside Record.excluded (reduce e) 16 (Run.probe e t_p (toP j_pos) .ood k) = some (v' k)) ↔
           (∀ k : Fin 3, Partial.outside Record.excluded (reduce e) 16 (Run.probe e t_a pos .ood k) = some (v' k))
      exact forall_congr' fun k => by rw [congrFun hf k]
    | queries =>
      have hf : Run.probe e t_p (toP j_pos) .queries (0 : Fin 1) =
          Run.probe e t_a pos .queries (0 : Fin 1) :=
        funext fun j => hprobe_eq pos j_pos .queries (0 : Fin 1) j hfpos
      show (Partial.scan 64 (Partial.unpack (Run.probe e t_p (toP j_pos) .queries (0 : Fin 1))) ∅ = some (v' (0 : Fin 1) : Sample).val) ↔
           (Partial.scan 64 (Partial.unpack (Run.probe e t_a pos .queries (0 : Fin 1))) ∅ = some (v' (0 : Fin 1) : Sample).val)
      rw [hf]
    | copy | theta | equality | mu | eta | masked | affineBatch | kappa | fold₀ | fold₁ | residual | finalBatch | finalRounds =>
      exact forall_congr' fun k => by
        have hpk := hprobe_eq pos j_pos _ k (0 : Fin 1) hfpos
        exact exists_congr fun y => by rw [hpk]
  have hreadCoins_eq : ∀ i : Test,
      Run.Online.readCoins e D packing t_p log' i = Run.Online.readCoins e D packing t_a log i := by
    have hother : ∀ (stage : Test),
        (match stage with | .masked => False | .finalRounds => False | _ => True) →
        Run.Online.readCoins e D packing t_p log' stage =
          Run.Online.readCoins e D packing t_a log stage := by
      intro stage hst
      obtain ⟨j_pos, hfj⟩ := hall_in_m (Run.script log stage 0).pos (hscript_mem stage 0)
      have hpred_eq : Run.readStream e t_p (toP j_pos) stage =
          Run.readStream e t_a (Run.script log stage 0).pos stage :=
        funext fun v' => propext (hreadStream_iff _ j_pos stage v' hfj)
      cases stage <;> try cases hst
      all_goals
        dsimp only [Run.Online.readCoins, Run.Online.issued]
        rw [hscript_eq _ 0, hfP_of _ j_pos hfj, hpred_eq]
    intro i
    cases i with
    | masked =>
      apply congrArg (Run.Online.collect e)
      funext j
      obtain ⟨j_pos, hfj⟩ := hall_in_m (Run.script log .masked j.val).pos (hscript_mem .masked j.val)
      rw [hscript_eq .masked j.val, hfP_of _ j_pos hfj]
      exact hprobe_eq _ j_pos .masked j (0 : Fin 1) hfj
    | finalRounds =>
      apply congrArg (Run.Online.collect e)
      funext j
      obtain ⟨j_pos, hfj⟩ := hall_in_m (Run.script log .finalRounds j.val).pos (hscript_mem .finalRounds j.val)
      rw [hscript_eq .finalRounds j.val, hfP_of _ j_pos hfj]
      exact hprobe_eq _ j_pos .finalRounds j (0 : Fin 1) hfj
    | _ => exact hother _ trivial
  have success' : ∀ i, (Run.Online.readCoins e D packing t_p log' i).isSome := fun i => by
    rw [hreadCoins_eq]; exact succ i
  let a_orig := Run.Online.attempt e D packing t_a log succ leaves
  let a_new := Run.Online.attempt e D packing t_p log' success' leaves
  have hw_eq : a_new.w = a_orig.w := by
    funext i
    exact option_get_congr (success' i) (succ i) (hreadCoins_eq i)
  -- Step D: Transfer `parseProof`
  have hlookup_child0 : ∀ {k : Bytes} {d : Digest},
      d ∈ t_m.map Prod.snd →
      k.length ≠ 0 → k.length ≠ 66 → k.length ≠ 194 → k.length ≠ 546 →
      k.length ≠ Exchange.header.length + 2037 + 32 →
      Exchange.digest k 0 = d →
      t_p.lookup k = t_a.lookup k ∧ ∀ v', t_a.lookup k = some v' → v' ∈ t_m.map Prod.snd := by
    intro k d hd h0 h66 h194 h546 h2139 hdig
    have hpt := fresh_child_0_not_in_P_tx family inv hnoTx h66 h2139 (hdig ▸ hd)
    have hnm := not_leaf_or_branch_of_len h66 h194 h546
    have hkne : k ≠ [] := fun he => h0 (by rw [he]; rfl)
    have heq_am : t_a.lookup k = t_m.lookup k := traceEmbed_lookup_eq inv.embed hpt hnm.1 hnm.2
    have heq_lu : t_p.lookup k = t_a.lookup k :=
      (lookup_final_eq_mid family inv hcons hkne).trans heq_am.symm
    refine ⟨heq_lu, fun v' hv' => ?_⟩
    have hm : t_m.lookup k = some v' := heq_am.symm.trans hv'
    exact List.mem_map.mpr ⟨(k, v'), mem_of_lookup_eq_some hm, rfl⟩
  have hlookup_octets : ∀ {d : Digest} {suf : Bytes},
      d ∈ t_m.map Prod.snd → 1 ≤ suf.length → suf.length ≤ 4 →
      t_p.lookup (octets d ++ suf) = t_a.lookup (octets d ++ suf) ∧
      ∀ v', t_a.lookup (octets d ++ suf) = some v' → v' ∈ t_m.map Prod.snd := by
    intro d suf hd h1 h4
    have hlen : (octets d ++ suf).length = 32 + suf.length := by
      rw [List.length_append, octets_length]
    exact hlookup_child0 hd (by omega) (by omega) (by omega) (by omega)
      (by rw [header_length]; omega) (digest_octets_append d suf)
  have hlookup_reseed : ∀ {d : Digest}, d ∈ t_m.map Prod.snd →
      t_p.lookup (Exchange.reseed ++ octets d) = t_a.lookup (Exchange.reseed ++ octets d) ∧
      ∀ v', t_a.lookup (Exchange.reseed ++ octets d) = some v' → v' ∈ t_m.map Prod.snd := by
    intro d hd
    have hlen : (Exchange.reseed ++ octets d).length = 66 := by
      rw [List.length_append, reseed_length, octets_length]
    have hpt := fresh_child_66_not_in_P_tx family inv hnoTx hlen ((digest_reseed_octets d).symm ▸ hd)
    have hnl : ¬ Exchange.leaf (Exchange.reseed ++ octets d) := fun hl => by
      rcases leaf_len hl with h | h <;> omega
    have hnb : ∀ l' r', Exchange.reseed ++ octets d ≠ Exchange.branch l' r' := fun l' r' hb => by
      have hhead := congrArg List.head? hb
      exact (by decide : (some (0x55 : UInt8)) ≠ some 0x52) hhead
    have hkne : Exchange.reseed ++ octets d ≠ [] := fun he => by rw [he] at hlen; cases hlen
    have heq_am : t_a.lookup (Exchange.reseed ++ octets d) = t_m.lookup (Exchange.reseed ++ octets d) :=
      traceEmbed_lookup_eq inv.embed hpt hnl hnb
    have heq_lu : t_p.lookup (Exchange.reseed ++ octets d) = t_a.lookup (Exchange.reseed ++ octets d) :=
      (lookup_final_eq_mid family inv hcons hkne).trans heq_am.symm
    refine ⟨heq_lu, fun v' hv' => ?_⟩
    have hm : t_m.lookup (Exchange.reseed ++ octets d) = some v' := heq_am.symm.trans hv'
    exact List.mem_map.mpr ⟨(Exchange.reseed ++ octets d, v'), mem_of_lookup_eq_some hm, rfl⟩
  have hscanBlocks : ∀ (m_sc : ℕ) (d d_out : Digest),
      d ∈ t_m.map Prod.snd →
      scanBlocks t_a m_sc d = some d_out →
      scanBlocks t_p m_sc d = some d_out ∧ d_out ∈ t_m.map Prod.snd := by
    intro m_sc
    induction m_sc with
    | zero =>
      intro d d_out hd hs
      obtain rfl := Option.some.inj hs
      exact ⟨rfl, hd⟩
    | succ m' ih =>
      intro d d_out hd hs
      unfold scanBlocks at hs ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs ⊢
      obtain ⟨_, hgd, next, hadv, hrest⟩ := hs
      have hlu1 := (hlookup_octets (suf := [1]) hd (by decide) (by decide)).1
      have ⟨hlu2, hnext_mid⟩ := hlookup_octets (suf := [2]) hd (by decide) (by decide)
      obtain ⟨hrest_p, hout_mid⟩ := ih next d_out (hnext_mid next hadv) hrest
      refine ⟨⟨(), ?_, next, ?_, hrest_p⟩, hout_mid⟩
      · unfold presentHash at hgd ⊢; rwa [hlu1]
      · unfold Sequential.advance at hadv ⊢; rwa [hlu2]
  have hsqueezeRow : ∀ (r_row : ℕ) (d d_out : Digest),
      d ∈ t_m.map Prod.snd →
      squeezeRow t_a stops r_row d = some d_out →
      squeezeRow t_p stops r_row d = some d_out ∧ d_out ∈ t_m.map Prod.snd := by
    intro r_row d d_out hd hs
    unfold squeezeRow at hs ⊢
    by_cases h34 : r_row = 34
    · rw [if_pos h34] at hs ⊢
      exact hscanBlocks (stops.scan.val + 1) d d_out hd hs
    · rw [if_neg h34] at hs ⊢
      by_cases h27 : r_row = 27
      · rw [if_pos h27] at hs ⊢
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs ⊢
        obtain ⟨_, hgd, next, hadv, hres⟩ := hs
        have hgd' : _root_.guard (∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
            presentHash t_p d [1, i.val.toUInt8, n.toUInt8] = true) = some () := by
          unfold _root_.guard at hgd ⊢
          split_ifs at hgd with hc
          have hc' : ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
              presentHash t_p d [1, i.val.toUInt8, n.toUInt8] = true := by
            intro i n hn
            have hlu := (hlookup_octets (suf := [1, i.val.toUInt8, n.toUInt8]) hd (by simp) (by simp)).1
            unfold presentHash; rw [hlu]; exact hc i n hn
          rw [if_pos hc']; rfl
        have hsuf_len : (2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8)).length = 4 := by simp
        have ⟨hlu_adv, hnext_mid⟩ := hlookup_octets (suf := 2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8))
          hd (by omega) (by omega)
        have ⟨hlu_res, hout_mid⟩ := hlookup_reseed (hnext_mid next hadv)
        exact ⟨⟨(), hgd', next, by unfold Sequential.advance at hadv ⊢; rwa [hlu_adv], by rwa [hlu_res]⟩,
          hout_mid d_out hres⟩
      · rw [if_neg h27] at hs ⊢
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs ⊢
        obtain ⟨_, hgd, hadv⟩ := hs
        have hgd' : _root_.guard (if r_row = 30 then
              ∀ i : Fin 29, ∀ j : Fin 2, presentHash t_p d [1, (i.val + 1).toUInt8, j.val.toUInt8] = true
            else if r_row = 32 ∨ r_row = 33 then ∀ j : Fin 2, presentHash t_p d [1, j.val.toUInt8] = true
            else presentHash t_p d [1] = true) = some () := by
          rw [guard_eq_some_iff] at hgd ⊢
          by_cases h30 : r_row = 30
          · rw [if_pos h30] at hgd ⊢
            intro i j
            have hlu := (hlookup_octets (suf := [1, (i.val + 1).toUInt8, j.val.toUInt8]) hd (by simp) (by simp)).1
            unfold presentHash; rw [hlu]; exact hgd i j
          · rw [if_neg h30] at hgd ⊢
            by_cases h32 : r_row = 32 ∨ r_row = 33
            · rw [if_pos h32] at hgd ⊢
              intro j
              have hlu := (hlookup_octets (suf := [1, j.val.toUInt8]) hd (by simp) (by simp)).1
              unfold presentHash; rw [hlu]; exact hgd j
            · rw [if_neg h32] at hgd ⊢
              have hlu := (hlookup_octets (suf := [1]) hd (by decide) (by decide)).1
              unfold presentHash; rw [hlu]; exact hgd
        have ⟨hlu_adv, hout_mid⟩ := hlookup_octets (suf := [2]) hd (by decide) (by decide)
        exact ⟨⟨(), hgd', by unfold Sequential.advance at hadv ⊢; rwa [hlu_adv]⟩, hout_mid d_out hadv⟩
  have hstep_tr : ∀ (r_row : ℕ) (st st_out : Digest),
      st ∈ t_m.map Prod.snd →
      Sequential.step t_a (Run.script log) x claims stops st r_row = some st_out →
      Sequential.step t_p (Run.script log') x claims stops st r_row = some st_out ∧ st_out ∈ t_m.map Prod.snd := by
    intro r_row st st_out hst hstep_a
    unfold Sequential.step at hstep_a ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep_a ⊢
    obtain ⟨f, hf, _, hgd, abs_d, habs, hsq⟩ := hstep_a
    have hkey_len : ∃ tg n_s, Exchange.shape r_row = some (tg, n_s) ∧
        (octets st ++ f).length = 38 + tg.length + n_s := by
      unfold frameBytes at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨⟨tg, n_s⟩, hsh, hcond⟩ := hf
      rw [ite_some_none_eq_some] at hcond
      obtain ⟨⟨_, hlen_p, _⟩, rfl⟩ := hcond
      refine ⟨tg, n_s, hsh, ?_⟩
      simp only [List.length_append, octets_length, le32_length, List.length_cons, List.length_nil, hlen_p]
      omega
    obtain ⟨tg, n_s, hsh, hlen_k⟩ := hkey_len
    obtain ⟨h2139, h66, h194, h546, _⟩ := shape_props r_row tg n_s hsh
    have hdig : Exchange.digest (octets st ++ f) 0 = st := digest_octets_append st f
    have ⟨hlu_k, habs_mid⟩ := hlookup_child0 hst (by omega) (by omega) (by omega) (by omega)
      (by rw [header_length]; omega) hdig
    obtain ⟨hsq_p, hout_mid⟩ := hsqueezeRow r_row abs_d st_out (habs_mid abs_d habs) hsq
    obtain ⟨j_s, hfjs⟩ := hall_in_m (Run.script log (stageOf r_row).1 (stageOf r_row).2).pos (hscript_mem _ _)
    have hin_eq : Strict.input t_p (Run.script log' (stageOf r_row).1 (stageOf r_row).2).pos =
        Strict.input t_a (Run.script log (stageOf r_row).1 (stageOf r_row).2).pos := by
      rw [hscript_eq, hfP_of _ j_s hfjs]; exact (hio_eq _ j_s hfjs).1
    refine ⟨⟨f, hf, (), by rwa [hin_eq], abs_d, by rwa [hlu_k], hsq_p⟩, hout_mid⟩
  have hfold_tr : ∀ (rs : List ℕ) (st st_out : Digest),
      st ∈ t_m.map Prod.snd →
      rs.foldlM (Sequential.step t_a (Run.script log) x claims stops) st = some st_out →
      rs.foldlM (Sequential.step t_p (Run.script log') x claims stops) st = some st_out := by
    intro rs
    induction rs with
    | nil => intro st st_out _ h; exact h
    | cons r_row tl ih =>
      intro st st_out hst h
      simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨mid, hm, hrest⟩ := h
      obtain ⟨hm_p, hmid_in⟩ := hstep_tr r_row st mid hst hm
      exact ⟨mid, hm_p, ih mid st_out hmid_in hrest⟩
  have hparse' : parseProof t_p (Run.script log') x claims stops (publicBytes p' env') ≠ none := by
    have hparse_eq : parseProof t_p (Run.script log') x claims stops (publicBytes p' env') = some d_end := by
      unfold parseProof at hd_end ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd_end ⊢
      obtain ⟨_, hgd1, _, hgd2, init, hinit, hfold⟩ := hd_end
      have hfmt : format x := by
        unfold _root_.guard at hgd1; split_ifs at hgd1 with hc; exact hc.2
      have htail_len : (slice x 16 32).length = 32 := by
        unfold slice; rw [List.length_take, List.length_drop, hfmt.1]; decide
      set k0 := Exchange.header ++ publicBytes p' env' ++ slice x 16 32
      have hpt0 := fresh_initial_not_in_P_tx family inv hfresh htail_len
      have hk0_len : k0.length = 2139 := by
        simp only [k0, List.length_append, header_length, (sizes p' env').2, htail_len]
      have hnm0 := not_leaf_or_branch_of_len (k := k0) (by omega) (by omega) (by omega)
      have hk0_ne : k0 ≠ [] := fun he => by rw [he] at hk0_len; cases hk0_len
      have heq_am0 : t_a.lookup k0 = t_m.lookup k0 := traceEmbed_lookup_eq inv.embed hpt0 hnm0.1 hnm0.2
      have hlu0 : t_p.lookup k0 = t_a.lookup k0 :=
        (lookup_final_eq_mid family inv hcons hk0_ne).trans heq_am0.symm
      have hinit_mid : init ∈ t_m.map Prod.snd := by
        have hm : t_m.lookup k0 = some init := heq_am0.symm.trans hinit
        exact List.mem_map.mpr ⟨(k0, init), mem_of_lookup_eq_some hm, rfl⟩
      obtain ⟨j0, hfj0⟩ := hall_in_m (Run.script log .copy 0).pos (hscript_mem .copy 0)
      have hin0_eq : Strict.input t_p (Run.script log' .copy 0).pos = Strict.input t_a (Run.script log .copy 0).pos := by
        rw [hscript_eq, hfP_of _ j0 hfj0]; exact (hio_eq _ j0 hfj0).1
      exact ⟨(), hgd1, (), by rwa [hin0_eq], init, by rwa [hlu0], hfold_tr rows init d_end hinit_mid hfold⟩
    rw [hparse_eq]; exact Option.some_ne_none _
  -- Step E: Transfer `Nodes` (`Merge`) and `Sequential.claim.messages`
  have hmerge_tr : ∀ (u : Run.Locations) (data : Fin 21 → Bytes) (rt : Digest) (layers : Run.Layers),
      Run.Merge t_a u data rt layers → Run.Merge t_p u data rt layers := by
    intro u data rt layers hm
    refine ⟨hm.range, fun j => ?_, fun n hn i hi => ?_, hm.top⟩
    · refine ⟨(hm.leaves j).1, ?_⟩
      have hpt : res.P_tx (data j) = none := by
        by_contra hne
        exact (inv.txOnly _ (Option.isSome_iff_ne_none.mpr hne)).1 (hm.leaves j).1
      exact hmid_sub _ (traceEmbed_merkle_mem inv.embed hpt (hm.leaves j).2)
    · have hpt : res.P_tx (Exchange.branch (layers n (2 * i)) (layers n (2 * i + 1))) = none := by
        by_contra hne
        exact (inv.txOnly _ (Option.isSome_iff_ne_none.mpr hne)).2.1 _ _ rfl
      exact hmid_sub _ (traceEmbed_merkle_mem inv.embed hpt (hm.parents n hn i hi))
  have hnodes' : Run.Nodes D t_p a_new x perm c₁ c₂ v := {
    bytes := fun j => by
      have h := hnodes.bytes j
      change openingsAt x (perm j) = (a_new.leaves.first (index D Record.excluded a_new.w j),
        a_new.leaves.second (index D Record.excluded a_new.w j),
        a_new.leaves.folded (index D Record.excluded a_new.w j).1)
      rw [hw_eq]; exact h
    first := by
      have h1 := hmerge_tr _ _ _ _ hnodes.first
      have hloc : Run.loc D a_new = Run.loc D a_orig := by unfold Run.loc; rw [hw_eq]
      have hrt : (a_new.script .copy 0).root = (a_orig.script .copy 0).root := by
        dsimp only [a_new, a_orig, Run.Online.attempt]; rw [hscript_eq]
      rwa [hloc, hrt]
    second := by
      have h2 := hmerge_tr _ _ _ _ hnodes.second
      have hloc : Run.loc D a_new = Run.loc D a_orig := by unfold Run.loc; rw [hw_eq]
      have hrt : (a_new.script .theta 0).root = (a_orig.script .theta 0).root := by
        dsimp only [a_new, a_orig, Run.Online.attempt]; rw [hscript_eq]
      rwa [hloc, hrt]
    fold := by
      have h3 := hmerge_tr _ _ _ _ hnodes.fold
      have hloc : Run.foldedLoc D a_new = Run.foldedLoc D a_orig := by unfold Run.foldedLoc; rw [hw_eq]
      have hrt : (a_new.script .fold₁ 0).root = (a_orig.script .fold₁ 0).root := by
        dsimp only [a_new, a_orig, Run.Online.attempt]; rw [hscript_eq]
      rwa [hloc, hrt]
    roots := by
      have hr := hnodes.roots
      dsimp only [a_new, a_orig, Run.Online.attempt] at hr ⊢
      rw [hscript_eq .copy 0, hscript_eq .theta 0, hscript_eq .fold₁ 0]
      exact hr
    slots := by
      have hs := hnodes.slots
      have hloc : Run.loc D a_new = Run.loc D a_orig := by unfold Run.loc; rw [hw_eq]
      have hfloc : Run.foldedLoc D a_new = Run.foldedLoc D a_orig := by unfold Run.foldedLoc; rw [hw_eq]
      rwa [hloc, hfloc]
    geometry := by
      have hg := hnodes.geometry
      have hri : Run.rowIndex D a_new perm = Run.rowIndex D a_orig perm := by unfold Run.rowIndex; rw [hw_eq]
      rwa [hri]
  }
  have hbodies_eq : bodies t_p (Run.script log') = bodies t_a (Run.script log) := by
    funext j n
    unfold bodies
    split_ifs with hn
    · obtain ⟨j_s, hfjs⟩ := hall_in_m (Run.script log j n).pos (hscript_mem j n)
      rw [hscript_eq j n, hfP_of _ j_s hfjs, (hio_eq _ j_s hfjs).1]
    · rfl
  have hmsg_eq : (Sequential.claim D layout t_p a_new).messages =
      (Sequential.claim D layout t_a a_orig).messages := by
    show messages D layout ⟨bodies t_p a_new.script, a_new.leaves, a_new.w⟩ =
      messages D layout ⟨bodies t_a a_orig.script, a_orig.leaves, a_orig.w⟩
    have hsc_new : a_new.script = Run.script log' := rfl
    have hsc_orig : a_orig.script = Run.script log := rfl
    have hlv_eq : a_new.leaves = a_orig.leaves := rfl
    rw [hsc_new, hsc_orig, hbodies_eq, hlv_eq, hw_eq]
  refine ⟨hval, l', log', success', leaves, x, claims, stops,
    hparse', ⟨perm, c₁, c₂, v, hnodes'⟩, ?_, ?_, ?_⟩
  · change readG claims 0 = secondOut D Record.excluded (Sequential.claim D layout t_p a_new).messages a_new.w
    rw [hmsg_eq, hw_eq]; exact hg0
  · change readG claims 1 = queryClaim D Record.excluded (Sequential.claim D layout t_p a_new).messages a_new.w
    rw [hmsg_eq, hw_eq]; exact hg1
  · change Accept D (Payment.completeAir p'.toStatement D) Record.excluded
      (fill layout (Sequential.claim D layout t_p a_new).messages leaves) a_new.w
    rw [hmsg_eq, hw_eq]; exact hacc_air

end Transfer

/-! ### Part 4: Simulation-soundness bound, headline theorems, and redirect resistance -/

def simSoundBound (n r q k p : ℕ) : ℝ :=
  campaignBound n q k p +
  1369 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) +
  ((r : ℝ) + 1124 * (n : ℝ)) ^ 2 / (radix : ℝ) +
  (((r + 1124 * n : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) + ((J (r + 1124 * n) : ℚ) : ℝ))

/-- Freshness side condition: `(p', env')` satisfies `Pred` and its public input bytes
differ from every honest payment queried in `qs`. -/
def freshPredicate {I : Type} (family : I → PublicPayment)
    (Pred : Payment.Public → Envelope → Prop) (qs : List I)
    (p' : Payment.Public) (env' : Envelope) : Prop :=
  Pred p' env' ∧ ∀ i ∈ qs, publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope

/-- Real-world (or coupled-world) fresh-forgery event on an observed `(tr_ask, qs)` view. -/
def freshForged {I : Type} (family : I → PublicPayment) (e : Fin orderF ≃ F)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (Pred : Payment.Public → Envelope → Prop) (r : ℕ)
    (view : Exchange.Trace × List I) : Prop :=
  ∃ p' env', freshPredicate family Pred view.2 p' env' ∧
    acceptsOnTrace e D packing layout p' env' r view.1

/-- Simulated-world joint distribution over simulator randomness `ω` and pure-oracle words `w`. -/
def simWorldLaw (e : Fin orderF ≃ F) (n r : ℕ) :
    PMF ((Fin n → SimStep) × Words (r + 1124 * n)) :=
  (simTapeLaw e n).bind fun ω => (uniformOfFintype (Words (r + 1124 * n))).map fun w => (ω, w)

/-- Simulated-world witness extraction event on `(ω, w)`: the pure-oracle trace `tr_pure_final`
yields an accepting V2 proof AND an extracted valid witness for a fresh `(p', env')`
satisfying `Pred`. -/
def simExtracted {I V : Type} (family : I → PublicPayment) (e : Fin orderF ≃ F)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) {n r : ℕ}
    (t : Client I V n r) (sw : (Fin n → SimStep) × Words (r + 1124 * n)) : Prop :=
  let res := execSim e family t sw.1 (r + 1124 * n) le_rfl sw.2 [] start [] [] []
  ∃ p' env', freshPredicate family Pred res.qs p' env' ∧
    extractsOnTrace e D packing layout scan p' env' (r + 1124 * n) res.tr_pure_final

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

private theorem yes_map_le_of_close {A : Type} {p q : PMF A} {ε : ℝ}
    (h : Close p q ε) (f : A → Bool) :
    yes (p.map f) ≤ yes (q.map f) + ε := by
  have h1 := h (PMF.pure ∘ f)
  change |yes (p.map f) - yes (q.map f)| ≤ ε at h1
  linarith [(abs_sub_le_iff.mp h1).1]

/-- **Headline Theorem 1 (Witness-Free Simulation Extractability for Aspis V2)**:
for any adaptive attacker `t` seeing up to `n` honest V2 proofs from `Wire.real` and making
`r ≤ q + 1369 * k + 2^28 * p` random-oracle queries, and any statement predicate `Pred`,
the probability that `t` produces an accepting V2 proof for a fresh `(p', env')` satisfying
`Pred` exceeds the probability that a valid witness for such a fresh `(p', env')` is
extracted in the simulated pure-oracle world (`simWorldLaw`) by at most
`simSoundBound n r q k p`. -/
theorem simSoundExtractable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (freshForged family e D packing layout Pred r (projectView x)))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p := by
  set Q := r + 1124 * n
  set ev : Exchange.Trace × List I → Bool :=
    fun v => decide (freshForged family e D packing layout Pred r v)
  -- Step 1: Real campaign → Ideal simulator (`campaignPrivacy`)
  have hpriv : Close ((Wire.real e family w (record t [] [])).map projectView)
      ((Wire.interact e family (record t [] []) start).map projectView)
      (campaignBound n q k p) :=
    Close.map (campaignPrivacy e family w actOf (record t [] []) q k p queries hreal) projectView
  -- Step 2: Ideal simulator → Coupled simulator (`Close_interact_coupled`)
  have hdisj0 : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have htx0 : TxOnly family start [] [] := fun _ h => by
    unfold start at h; simp at h
  have hcoupl := Close_interact_coupled e family t [] start [] [] [] hdisj0 htx0
  rw [combineStore_empty_start] at hcoupl
  have hdist := hpriv.trans hcoupl
  have hstep12 : yes ((Wire.real e family w (record t [] [])).map (fun x => ev (projectView x))) ≤
      yes ((coupledInteract e family t [] start [] [] []).map (fun st => ev (st.tr_ask, st.qs))) +
        (campaignBound n q k p + 1124 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h1 := yes_map_le_of_close hdist ev
    simpa only [PMF.map_comp, Function.comp_def, List.length_nil, Nat.cast_zero, zero_add] using h1
  -- Step 3: Re-express `coupledInteract` as `simWorldLaw.map (execSim ...).toSimState`
  have hcoupl_eq : coupledInteract e family t [] start [] [] [] =
      (simWorldLaw e n r).map
        (fun sw => (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  let forgedSW : (Fin n → SimStep) × Words Q → Prop := fun sw =>
    let res := execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []
    freshForged family e D packing layout Pred r (res.tr_ask, res.qs)
  let extSW : (Fin n → SimStep) × Words Q → Prop :=
    simExtracted family e D packing layout scan Pred t
  let txHitSW : (Fin n → SimStep) × Words Q → Prop := fun sw =>
    TxDigestHit (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).toSimState
  let colSW : (Fin n → SimStep) × Words Q → Prop := fun sw =>
    HasPureCollision (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).tr_pure_final
  let adFailSW : (Fin n → SimStep) × Words Q → Prop := fun sw =>
    adaptiveWireFailure e D packing layout scan Pred Q
      (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).tr_pure_final
  have himp : ∀ sw, forgedSW sw → extSW sw ∨ txHitSW sw ∨ colSW sw ∨ adFailSW sw := by
    intro sw hforg
    by_cases htx : txHitSW sw
    · exact Or.inr (Or.inl htx)
    by_cases hcol : colSW sw
    · exact Or.inr (Or.inr (Or.inl hcol))
    by_cases hext : extSW sw
    · exact Or.inl hext
    right; right; right
    rcases hforg with ⟨p', env', ⟨hpred, hfresh⟩, hacc⟩
    have hinv := execSim_invariants e family t sw.1 sw.2
    have htr_eq := execSim_tr_pure_eq_byteRun e family t sw.1 sw.2
    have hcons : ∀ k d₁ d₂,
        (k, d₁) ∈ (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).tr_pure_final →
        (k, d₂) ∈ (execSim e family t sw.1 Q le_rfl sw.2 [] start [] [] []).tr_pure_final →
        d₁ = d₂ := by
      rw [htr_eq]; exact byteRun_consistent (simUser e family t sw.1) Q sw.2
    have hacc_p := acceptsOnTrace_transfer family e D packing layout hinv hcons htx hcol hfresh hacc
    obtain ⟨hval, l', log', succ', leaves, x, claims, stops, hacc_w⟩ := hacc_p
    refine ⟨p', env', hpred, hval, l', log', succ', leaves, x, claims, stops, hacc_w, ?_⟩
    dsimp only
    intro hwit
    exact hext ⟨p', env', ⟨hpred, hfresh⟩, hval, l', log', succ', leaves, x, claims, stops, hacc_w, hwit⟩
  -- Step 4: Union bound on `simWorldLaw`
  have yes_dec_eq : ∀ (P : ((Fin n → SimStep) × Words Q) → Prop)
      (d1 d2 : ∀ sw, Decidable (P sw)),
      yes ((simWorldLaw e n r).map (fun sw => @decide (P sw) (d1 sw))) =
      yes ((simWorldLaw e n r).map (fun sw => @decide (P sw) (d2 sw))) := by
    intro P d1 d2
    congr 1; congr 1; funext sw
    exact decide_eq_decide.mpr Iff.rfl
  have hunion : yes ((simWorldLaw e n r).map (fun sw => decide (forgedSW sw))) ≤
      yes ((simWorldLaw e n r).map (fun sw => decide (extSW sw))) +
      yes ((simWorldLaw e n r).map (fun sw => decide (txHitSW sw))) +
      yes ((simWorldLaw e n r).map (fun sw => decide (colSW sw))) +
      yes ((simWorldLaw e n r).map (fun sw => decide (adFailSW sw))) := by
    have h0 := yes_pure_decide_le (simWorldLaw e n r) forgedSW
      (fun sw => extSW sw ∨ txHitSW sw ∨ colSW sw ∨ adFailSW sw) himp
    have h1 := yes_map_or_le (simWorldLaw e n r) extSW (fun sw => txHitSW sw ∨ colSW sw ∨ adFailSW sw)
    have h2 := yes_map_or_le (simWorldLaw e n r) txHitSW (fun sw => colSW sw ∨ adFailSW sw)
    have h3 := yes_map_or_le (simWorldLaw e n r) colSW adFailSW
    have h3' : yes ((simWorldLaw e n r).map (fun sw => @decide (colSW sw ∨ adFailSW sw) (Classical.propDecidable _))) ≤
        yes ((simWorldLaw e n r).map (fun sw => decide (colSW sw))) +
        yes ((simWorldLaw e n r).map (fun sw => decide (adFailSW sw))) :=
      le_trans (le_of_eq (yes_dec_eq (fun sw => colSW sw ∨ adFailSW sw) _ _)) h3
    have h23 : yes ((simWorldLaw e n r).map (fun sw => @decide (txHitSW sw ∨ colSW sw ∨ adFailSW sw) (Classical.propDecidable _))) ≤
        yes ((simWorldLaw e n r).map (fun sw => decide (txHitSW sw))) +
        (yes ((simWorldLaw e n r).map (fun sw => decide (colSW sw))) +
         yes ((simWorldLaw e n r).map (fun sw => decide (adFailSW sw)))) :=
      le_trans (le_of_eq (yes_dec_eq (fun sw => txHitSW sw ∨ colSW sw ∨ adFailSW sw) _ _))
        (le_trans h2 (add_le_add le_rfl h3'))
    have h123 : yes ((simWorldLaw e n r).map (fun sw => @decide (extSW sw ∨ txHitSW sw ∨ colSW sw ∨ adFailSW sw) (Classical.propDecidable _))) ≤
        yes ((simWorldLaw e n r).map (fun sw => decide (extSW sw))) +
        (yes ((simWorldLaw e n r).map (fun sw => decide (txHitSW sw))) +
        (yes ((simWorldLaw e n r).map (fun sw => decide (colSW sw))) +
         yes ((simWorldLaw e n r).map (fun sw => decide (adFailSW sw))))) :=
      le_trans (le_of_eq (yes_dec_eq (fun sw => extSW sw ∨ txHitSW sw ∨ colSW sw ∨ adFailSW sw) _ _))
        (le_trans h1 (add_le_add le_rfl h23))
    have htot := le_trans h0 h123
    simpa only [add_assoc] using htot
  have hforg_eq : yes ((coupledInteract e family t [] start [] [] []).map (fun st => ev (st.tr_ask, st.qs))) =
      yes ((simWorldLaw e n r).map (fun sw => decide (forgedSW sw))) := by
    rw [hcoupl_eq, PMF.map_comp]; rfl
  -- Bound Term 2 (`txHitSW`)
  have htx_le : yes ((simWorldLaw e n r).map (fun sw => decide (txHitSW sw))) ≤
      245 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) := by
    have h := prob_txDigestHit_le e family t
    rw [hcoupl_eq, PMF.map_comp] at h
    exact h
  -- Bound Term 3 (`colSW`)
  have hcol_le : yes ((simWorldLaw e n r).map (fun sw => decide (colSW sw))) ≤
      ((r : ℝ) + 1124 * (n : ℝ)) ^ 2 / (radix : ℝ) := by
    unfold simWorldLaw
    rw [PMF.map_bind]
    refine yes_bind_le (simTapeLaw e n) _ _ (by positivity) fun ω _ => ?_
    rw [PMF.map_comp]
    have hfn : ((fun sw => decide (colSW sw)) ∘ fun w => (ω, w)) =
        fun w : Words Q => decide (HasPureCollision (byteRun (simUser e family t ω) Q [] w)) := by
      funext w
      show decide (HasPureCollision (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).tr_pure_final) =
        decide (HasPureCollision (byteRun (simUser e family t ω) (r + 1124 * n) [] w))
      exact congrArg (fun tr => decide (HasPureCollision tr)) (execSim_tr_pure_eq_byteRun e family t ω w)
    rw [hfn, yes_map_bool_eq_chance, ← prob_eq_chance]
    have h := prob_pureCollision_le (simUser e family t ω) Q
    simpa only [Q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  -- Bound Term 4 (`adFailSW`)
  have had_le : yes ((simWorldLaw e n r).map (fun sw => decide (adFailSW sw))) ≤
      ((Q : ℝ) * ((factor * readLimit : ℚ) : ℝ) + ((J Q : ℚ) : ℝ)) := by
    unfold simWorldLaw
    rw [PMF.map_bind]
    have hnn : (0 : ℝ) ≤ (Q : ℝ) * ((factor * readLimit : ℚ) : ℝ) + ((J Q : ℚ) : ℝ) := by
      have hf0 : (0 : ℚ) ≤ factor := by
        unfold factor; exact le_max_of_le_left (le_max_of_le_left (by norm_num))
      have hrl0 : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
      have hJ0 : (0 : ℚ) ≤ J Q := by unfold J; positivity
      have hfrR : (0 : ℝ) ≤ ((factor * readLimit : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hf0 hrl0
      have hJR : (0 : ℝ) ≤ ((J Q : ℚ) : ℝ) := by exact_mod_cast hJ0
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg Q) hfrR) hJR
    refine yes_bind_le (simTapeLaw e n) _ _ hnn fun ω _ => ?_
    rw [PMF.map_comp]
    have hfn : ((fun sw => decide (adFailSW sw)) ∘ fun w => (ω, w)) =
        fun w : Words Q => decide (adaptiveWireFailure e D packing layout scan Pred Q
          (byteRun (simUser e family t ω) Q [] w)) := by
      funext w
      show decide (adaptiveWireFailure e D packing layout scan Pred (r + 1124 * n)
          (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).tr_pure_final) =
        decide (adaptiveWireFailure e D packing layout scan Pred (r + 1124 * n)
          (byteRun (simUser e family t ω) (r + 1124 * n) [] w))
      exact congrArg (fun tr => decide (adaptiveWireFailure e D packing layout scan Pred (r + 1124 * n) tr))
        (execSim_tr_pure_eq_byteRun e family t ω w)
    rw [hfn, yes_map_bool_eq_chance, ← prob_eq_chance]
    have h := (adaptiveByteOracle (simUser e family t ω) e D packing layout scan hp C₀ bch Pred Q).1
    have hR : (prob (V2.Sound.event fun y =>
        adaptiveWireFailure e D packing layout scan Pred Q
          (byteRun (simUser e family t ω) Q [] y)) : ℝ) ≤
        ((Q * (factor * readLimit) + J Q : ℚ) : ℝ) := by exact_mod_cast h
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using hR
  -- Combine all four bounds
  unfold simSoundBound
  have h1369 : 1124 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) +
      245 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) =
      1369 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) := by ring
  linarith [hstep12, hforg_eq, hunion, htx_le, hcol_le, had_le, h1369]

/-- **Headline Theorem 2 (Simulation Unforgeability / Witness-Free Soundness)**:
whenever `Pred` specifies statements admitting no valid witness (`∀ p' env', Pred p' env' →
¬ ∃ y, Valid (Payment.relation p'.toStatement D) y`), an adaptive attacker seeing `n` honest
V2 proofs from `Wire.real` and making `r ≤ q + 1369 * k + 2^28 * p` random-oracle queries
produces an accepting V2 proof for a fresh `(p', env')` satisfying `Pred` with probability
at most `simSoundBound n r q k p`. -/
theorem simSoundUnforgeable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop)
    (hnoWit : ∀ p' env', Pred p' env' → ¬ ∃ y, Valid (Payment.relation p'.toStatement D) y) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (freshForged family e D packing layout Pred r (projectView x)))) ≤
      simSoundBound n r q k p := by
  have h := simSoundExtractable e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
  have hzero : yes ((simWorldLaw e n r).map
      (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) = 0 := by
    have hfalse : (fun sw => decide (simExtracted family e D packing layout scan Pred t sw)) =
        Function.const _ false := by
      funext sw
      apply decide_eq_false
      rintro ⟨p', env', ⟨hpred, _⟩, _, _, _, _, _, _, _, _, _, y, _, hval⟩
      exact hnoWit p' env' hpred ⟨y, hval⟩
    rw [hfalse, PMF.map_const]
    simp [yes]
  linarith

/-! ### Part 5: Explicit Redirect-Resistance Corollaries

Changing ANY payment field (`recipient`, `destination`, `delivery`, `payout`, `amount`,
`fee`, `nullifier`, `asset`, or `transfer`) relative to every queried honest payment
automatically implies `publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope`
via `P16/Binding.lean`, yielding direct redirect-resistance bounds with zero extra loss. -/

/-- General redirect-resistance lift: any field-level freshness condition `Fresh qs p' env'`
that implies `publicBytes` freshness inherits `simSoundExtractable`. -/
theorem redirect_resistance_of_fresh {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop)
    (Fresh : List I → Payment.Public → Envelope → Prop)
    (hfresh : ∀ qs p' env', Pred p' env' → Fresh qs p' env' →
      ∀ i ∈ qs, publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ Fresh (projectView x).2 p' env' ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p := by
  have hmono : yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ Fresh (projectView x).2 p' env' ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (freshForged family e D packing layout Pred r (projectView x)))) := by
    apply yes_pure_decide_le
    rintro x ⟨p', env', hpred, hfr, hacc⟩
    exact ⟨p', env', ⟨hpred, hfresh (projectView x).2 p' env' hpred hfr⟩, hacc⟩
  exact hmono.trans (simSoundExtractable e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred)

/-- Redirect resistance against changing the transfer `recipient`. -/
theorem redirect_recipient {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = true ∧
          (∀ i ∈ (projectView x).2, p'.recipient ≠ (family i).data.recipient) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p := by
  refine (yes_pure_decide_le _ _ _ ?_).trans
    (redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
      (fun qs p' _ => p'.transfer = true ∧ ∀ i ∈ qs, p'.recipient ≠ (family i).data.recipient)
      (fun _ _ _ _ ⟨ht, hne⟩ i hi => publicBytes_ne_of_recipient_ne ht (hne i hi)))
  rintro x ⟨p', env', hp', ht, hne, hacc⟩
  exact ⟨p', env', hp', ⟨ht, hne⟩, hacc⟩

/-- Redirect resistance against changing the withdrawal `destination`. -/
theorem redirect_destination {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.destination ≠ (family i).data.destination) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p := by
  refine (yes_pure_decide_le _ _ _ ?_).trans
    (redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
      (fun qs p' _ => p'.transfer = false ∧ ∀ i ∈ qs, p'.destination ≠ (family i).data.destination)
      (fun _ _ _ _ ⟨hf, hne⟩ i hi => publicBytes_ne_of_destination_ne hf (hne i hi)))
  rintro x ⟨p', env', hp', hf, hne, hacc⟩
  exact ⟨p', env', hp', ⟨hf, hne⟩, hacc⟩

/-- Redirect resistance against changing the envelope `delivery` address. -/
theorem redirect_delivery {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, env'.delivery ≠ (family i).envelope.delivery) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs _ env' => ∀ i ∈ qs, env'.delivery ≠ (family i).envelope.delivery)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_delivery_ne (hne i hi))

/-- Redirect resistance against changing the withdrawal `amount`. -/
theorem redirect_amount {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.amount ≠ (family i).data.amount) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p := by
  refine (yes_pure_decide_le _ _ _ ?_).trans
    (redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
      (fun qs p' _ => p'.transfer = false ∧ ∀ i ∈ qs, p'.amount ≠ (family i).data.amount)
      (fun _ _ _ _ ⟨hf, hne⟩ i hi => publicBytes_ne_of_amount_ne hf (hne i hi)))
  rintro x ⟨p', env', hp', hf, hne, hacc⟩
  exact ⟨p', env', hp', ⟨hf, hne⟩, hacc⟩

/-- Redirect resistance against changing the `fee`. -/
theorem redirect_fee {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.fee ≠ (family i).data.fee) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs p' _ => ∀ i ∈ qs, p'.fee ≠ (family i).data.fee)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_fee_ne (hne i hi))

/-- Redirect resistance against changing the `nullifier`. -/
theorem redirect_nullifier {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.nullifier ≠ (family i).data.nullifier) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs p' _ => ∀ i ∈ qs, p'.nullifier ≠ (family i).data.nullifier)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_nullifier_ne (hne i hi))

/-- Redirect resistance against changing the `payout` address. -/
theorem redirect_payout {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.payout ≠ (family i).data.payout) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs p' _ => ∀ i ∈ qs, p'.payout ≠ (family i).data.payout)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_payout_ne (hne i hi))

/-- Redirect resistance against changing the `asset` identifier. -/
theorem redirect_asset {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.asset ≠ (family i).data.asset) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs p' _ => ∀ i ∈ qs, p'.asset ≠ (family i).data.asset)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_asset_ne (hne i hi))

/-- Redirect resistance against toggling the `transfer` flag (withdrawal vs transfer). -/
theorem redirect_transfer {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.transfer ≠ (family i).data.transfer) ∧
          acceptsOnTrace e D packing layout p' env' r (projectView x).1))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      simSoundBound n r q k p :=
  redirect_resistance_of_fresh e family w actOf t q k p queries hreal D packing layout hp C₀ bch scan Pred
    (fun qs p' _ => ∀ i ∈ qs, p'.transfer ≠ (family i).data.transfer)
    (fun _ _ _ _ hne i hi => publicBytes_ne_of_transfer_ne (hne i hi))

#print axioms acceptsOnTrace_transfer
#print axioms simSoundExtractable
#print axioms simSoundUnforgeable
#print axioms redirect_resistance_of_fresh
#print axioms redirect_recipient
#print axioms redirect_destination
#print axioms redirect_delivery
#print axioms redirect_amount
#print axioms redirect_fee
#print axioms redirect_nullifier
#print axioms redirect_payout
#print axioms redirect_asset
#print axioms redirect_transfer

end V2.SimSound
