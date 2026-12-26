import fwd8.OrderedScaled

/-!
# Deriving Trace Hygiene and Interleaved Supertrace Transport from `Exchange.byteRun` (`fwd8.TraceFromClean`)

Discharges the deterministic trace assumptions `TraceConditions` (`separate`, `earlier`, `unique`)
and `LeafInjective` of `TopForward.lean` directly from the byte-oracle execution
`t = Exchange.byteRun u Q [] y`, `Exchange.Lift e u Q t l`, and `RO.Clean (fun _ _ _ => False) l`:

1. **Unconditional `byteRun` properties**: `byteRun` has length `Q`, is key-consistent (repeated
   queries receive the exact cached first digest, handling duplicate identical keys uniformly),
   every member of `t` has a chronological `Fresh` first occurrence, and `Uncontested e t Q` holds
   unconditionally for EVERY `byteRun` trace (even without `Clean`!).
2. **Clean-log collision and ordering properties**: from `Exchange.Lift e u Q t l` and
   `RO.Clean (fun _ _ _ => False) l`, we prove:
   - `clean_lift_leaf_injective` (eliminating `LeafInjective`),
   - `clean_lift_separate` (eliminating `TraceConditions.separate`), and
   - `clean_lift_earlier` (eliminating `TraceConditions.earlier`).
3. **Interleaved supertrace and duplicate-key transport**: defines `TraceContains t H ks`
   (every verifier key in `ks` appears in `t` with digest `H k`, allowing arbitrary attacker
   queries before, between, and after verifier queries, as well as duplicate identical keys)
   and proves lookup agreement, `Merge` transport, and `RO.next` duplicate idempotence.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Refine.Fwd8

open V2.Sound
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: Unconditional `byteRun` consistency, length, indexing, and duplicate caching -/

/-- Key-consistency of a byte-oracle trace: identical keys always carry identical digests. -/
def TraceConsistent (t : Exchange.Trace) : Prop :=
  ∀ {k d₁ d₂}, (k, d₁) ∈ t → (k, d₂) ∈ t → d₁ = d₂

theorem lookup_eq_some_of_mem_consistent {t : Exchange.Trace} (hc : TraceConsistent t)
    {k : Bytes} {d : Digest} (hmem : (k, d) ∈ t) : t.lookup k = some d := by
  induction t with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', d'⟩
    simp only [List.lookup_cons]
    by_cases heq : (k == k') = true
    · have hk : k = k' := beq_iff_eq.mp heq
      subst hk
      simp only [heq]
      have hd_eq : d' = d := hc List.mem_cons_self hmem
      rw [hd_eq]
    · have hne : k ≠ k' := fun h => heq (beq_iff_eq.mpr h)
      have hfalse : (k == k') = false := beq_false_of_ne hne
      rw [hfalse]
      have hmem' : (k, d) ∈ tl := by
        rcases List.mem_cons.mp hmem with h0 | htl
        · exact absurd (Prod.mk.inj h0).1 hne
        · exact htl
      exact ih (fun h1 h2 => hc (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) hmem'

theorem mem_of_lookup_eq_some {t : Exchange.Trace} {k : Bytes} {d : Digest}
    (h : t.lookup k = some d) : (k, d) ∈ t := by
  induction t with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', d'⟩
    simp only [List.lookup_cons] at h
    cases heq : (k == k') with
    | true =>
      rw [heq] at h
      have hk : k = k' := beq_iff_eq.mp heq
      have hd_eq : d' = d := Option.some.inj h
      subst hk hd_eq
      exact List.mem_cons_self
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem traceConsistent_cons_cached {t : Exchange.Trace} (hc : TraceConsistent t)
    (k : Bytes) (w : Digest) :
    TraceConsistent ((k, (t.lookup k).getD w) :: t) := by
  intro k' d₁ d₂ h1 h2
  rcases List.mem_cons.mp h1 with h10 | h1' <;> rcases List.mem_cons.mp h2 with h20 | h2'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    exact (Prod.mk.inj h20).2.symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    have hl := lookup_eq_some_of_mem_consistent hc h2'
    rw [hl, Option.getD_some]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h20
    have hl := lookup_eq_some_of_mem_consistent hc h1'
    rw [hl, Option.getD_some]
  · exact hc h1' h2'

theorem byteRun_length_gen (u : User) (n : ℕ) (base : Exchange.Trace) (w : Words n) :
    (byteRun u n base w).length = n + base.length := by
  induction n generalizing base with
  | zero => simp [byteRun]
  | succ n ih =>
    rw [byteRun, ih]
    simp only [List.length_cons]
    omega

theorem byteRun_length (u : User) (Q : ℕ) (w : Words Q) :
    (byteRun u Q [] w).length = Q := by
  simpa using byteRun_length_gen u Q [] w

theorem byteRun_consistent_gen (u : User) (n : ℕ) (base : Exchange.Trace) (w : Words n)
    (hc : TraceConsistent base) : TraceConsistent (byteRun u n base w) := by
  induction n generalizing base with
  | zero => exact hc
  | succ n ih =>
    rw [byteRun]
    exact ih _ (Fin.tail w) (traceConsistent_cons_cached hc _ _)

theorem byteRun_consistent (u : User) (Q : ℕ) (w : Words Q) :
    TraceConsistent (byteRun u Q [] w) :=
  byteRun_consistent_gen u Q [] w (fun h => by cases h)

/-- Duplicate identical keys in `byteRun` always receive the exact cached first digest. -/
theorem byteRun_duplicate_cached (u : User) (Q : ℕ) (w : Words Q)
    {k : Bytes} {d₁ d₂ : Digest}
    (h1 : (k, d₁) ∈ byteRun u Q [] w) (h2 : (k, d₂) ∈ byteRun u Q [] w) :
    d₁ = d₂ :=
  byteRun_consistent u Q w h1 h2

/-- `RO.next` is completely idempotent on repeated keys, preserving both log entries and `Clean`. -/
theorem ro_next_duplicate_idempotent {P X : Type} (l : Log P X) (k : Key P) (a : Answer X)
    (hmem : ∃ b, (k, b) ∈ l) : RO.next l k a = l := by
  unfold RO.next
  exact ite_eq_left hmem

theorem lift_length {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) : t.length = Q := by
  rw [← v.byteLog]; exact byteRun_length u Q v.offers

theorem lift_consistent {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) : TraceConsistent t := by
  rw [← v.byteLog]; exact byteRun_consistent u Q v.offers

/-! ### Part 2: Chronological `Fresh` first occurrences in any trace of length `Q` -/

/-- Local copy of `V2.Refine.OnlineProof.Fresh` (definitionally identical). -/
def FreshAt {Q : ℕ} (t : Exchange.Trace) (a : Fin Q) (x : Bytes) (y : Digest) : Prop :=
  entry t a = some (x, y) ∧ (beforeRead t a).lookup x = none

theorem entry_eq_getElem {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q) (a : Fin Q) :
    entry t a = some (t[Q - (a.val + 1)]'(by omega)) := by
  unfold entry
  rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]

theorem mem_of_entry {Q : ℕ} {t : Exchange.Trace} {a : Fin Q} {x : Bytes} {d : Digest}
    (h : entry t a = some (x, d)) : (x, d) ∈ t :=
  List.mem_of_mem_drop (List.mem_of_mem_head? h)

theorem freshAt_of_lookup {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    (hc : TraceConsistent t) {x : Bytes} {d : Digest} (hl : t.lookup x = some d) :
    ∃ a : Fin Q, FreshAt t a x d := by
  have hmem : (x, d) ∈ t := mem_of_lookup_eq_some hl
  -- Find the earliest chronological index `a : Fin Q` where `t[Q - (a + 1)].1 = x`
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hex : ∃ a : Fin Q, (t[Q - (a.val + 1)]'(by omega)).1 = x := by
    refine ⟨⟨Q - 1 - k, by omega⟩, ?_⟩
    have hidx : Q - (Q - 1 - k + 1) = k := by omega
    simp only [hidx, hget]
  let S : Finset (Fin Q) := Finset.univ.filter fun a => (t[Q - (a.val + 1)]'(by omega)).1 = x
  have hne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let a := S.min' hne
  have ha_mem := (Finset.mem_filter.mp (S.min'_mem hne)).2
  have ha_min : ∀ b : Fin Q, b < a → (t[Q - (b.val + 1)]'(by omega)).1 ≠ x := fun b hlt heq =>
    not_lt_of_ge (S.min'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) hlt
  have hpair : t[Q - (a.val + 1)]'(by omega) = (x, d) := by
    have hmem_a : t[Q - (a.val + 1)]'(by omega) ∈ t := List.getElem_mem _
    cases hpe : t[Q - (a.val + 1)]'(by omega) with
    | mk kx dx =>
      rw [hpe] at ha_mem hmem_a
      dsimp only at ha_mem
      subst ha_mem
      exact Prod.ext rfl (hc hmem_a hmem)
  refine ⟨a, ?_, ?_⟩
  · rw [entry_eq_getElem hlen a, hpair]
  · rw [List.lookup_eq_none_iff]
    intro p hp
    have hp_drop : p ∈ t.drop (Q - a.val) := hp
    have hdrop_len : (t.drop (Q - a.val)).length = a.val := by
      rw [List.length_drop, hlen]; omega
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp_drop
    rw [List.getElem_drop] at hpj
    let b : Fin Q := ⟨a.val - 1 - j, by omega⟩
    have hblt : b < a := by change a.val - 1 - j < a.val; omega
    have hidx : Q - a.val + j = Q - (b.val + 1) := by dsimp only [b]; omega
    have hne_x := ha_min b hblt
    have heq_p : t[Q - (b.val + 1)]'(by omega) = p := by
      have hget' : t[Q - a.val + j]'(by omega) = t[Q - (b.val + 1)]'(by omega) := by
        congr 1
      exact hget'.symm.trans hpj
    rw [heq_p] at hne_x
    exact bne_iff_ne.mpr (Ne.symm hne_x)

theorem freshAt_lt_ne {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    {a : Fin Q} {x : Bytes} {d : Digest} (hf : FreshAt t a x d) :
    ∀ b : Fin Q, b < a → input t b ≠ x := by
  intro b hlt heq
  have hmem : (x, output t b) ∈ beforeRead t a := by
    have hb := entry_eq_getElem hlen b
    have h1 : (t[Q - (b.val + 1)]'(by omega)).1 = x := by
      unfold input at heq; rw [hb] at heq; exact heq
    have h2 : (t[Q - (b.val + 1)]'(by omega)).2 = output t b := by
      unfold output; rw [hb]; rfl
    have hpair : t[Q - (b.val + 1)]'(by omega) = (x, output t b) := Prod.ext h1 h2
    rw [beforeRead, ← hpair]
    have hidx : Q - (b.val + 1) = (Q - a.val) + (a.val - (b.val + 1)) := by omega
    have hlt' : a.val - (b.val + 1) < (t.drop (Q - a.val)).length := by
      rw [List.length_drop, hlen]; omega
    have hget : (t.drop (Q - a.val))[a.val - (b.val + 1)]'hlt' = t[Q - (b.val + 1)]'(by omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hget]
    exact List.getElem_mem _
  have hne := bne_iff_ne.mp (List.lookup_eq_none_iff.mp hf.2 (x, output t b) hmem)
  exact hne rfl

theorem freshAt_unique_index {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    {a b : Fin Q} {x : Bytes} {d₁ d₂ : Digest}
    (ha : FreshAt t a x d₁) (hb : FreshAt t b x d₂) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hne := freshAt_lt_ne hlen hb a hlt
    exact (hne (by unfold input; rw [ha.1]; rfl)).elim
  · rfl
  · have hne := freshAt_lt_ne hlen ha b hgt
    exact (hne (by unfold input; rw [hb.1]; rfl)).elim

/-! ### Part 3: Unconditional `Uncontested` for EVERY `byteRun` trace -/

theorem bytes_eq_of_digest_and_drop32 {x y : Bytes} (hx : 32 ≤ x.length) (hy : 32 ≤ y.length)
    (hd : digest x 0 = digest y 0) (hr : x.drop 32 = y.drop 32) : x = y := by
  have htake : x.take 32 = y.take 32 := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, min_eq_left hx, min_eq_left hy]
    · intro i hi1 hi2
      rw [List.length_take, min_eq_left hx] at hi1
      let j : Fin 32 := ⟨i, hi1⟩
      have hj := congrFun (congrArg (finFunctionFinEquiv (m := 256) (n := 32)).symm hd) j
      simp only [digest, Equiv.symm_apply_apply] at hj
      have hval := congrArg Fin.val hj
      dsimp only [j] at hval
      rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some] at hval
      rw [List.getElem_take, List.getElem_take]
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hval)
  rw [← List.take_append_drop 32 x, ← List.take_append_drop 32 y, htake, hr]

theorem framed_zero_payload_drop32 {x : Bytes} {r : ℕ}
    (hf : framed x r) (hsh : shape r = some ([0], 0)) :
    x.length = 39 ∧ x.drop 32 = [0, (160 + r).toUInt8, 0] ++ le32 0 := by
  obtain ⟨tag, n, hs, hlen, hpre⟩ := hf
  rw [hsh, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have hlen39 : x.length = 39 := by simpa using hlen
  have hdrop_len : (x.drop 32).length = 7 := by rw [List.length_drop, hlen39]
  have htake : (x.drop 32).take 7 = x.drop 32 := List.take_of_length_le (by omega)
  refine ⟨hlen39, ?_⟩
  have hpre' : (x.drop 32).take 7 = [0, (160 + r).toUInt8, 0] ++ le32 0 := by
    simpa [List.append_assoc] using hpre
  rwa [htake] at hpre'

theorem producer_entry_of_prefix {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    {n : ℕ} (hn : n ≤ Q) {d : Digest} {i : ℕ} {x : Bytes}
    (hp : producer (t.drop (Q - n)) d = some (i, x)) :
    ∃ hi : i < n, entry t (⟨i, lt_of_lt_of_le hi hn⟩ : Fin Q) = some (x, d) ∧ (x, d) ∈ t := by
  have hgen : ∀ (l : Exchange.Trace) (d : Digest) (i : ℕ) (x : Bytes),
      producer l d = some (i, x) →
      ∃ hi : i < l.length, l[l.length - (i + 1)]'(by omega) = (x, d) := by
    intro l
    induction l with
    | nil => intro d i x h; simp [producer] at h
    | cons hd tl ih =>
      intro d i x h
      rcases hd with ⟨k, v⟩
      rw [producer] at h
      cases htl : producer tl d with
      | some z =>
        rw [htl] at h
        change some z = some (i, x) at h
        obtain rfl := Option.some.inj h
        obtain ⟨hi, hget⟩ := ih d i x htl
        refine ⟨Nat.lt_succ_of_lt hi, ?_⟩
        have hidx : (tl.length + 1) - (i + 1) = (tl.length - (i + 1)) + 1 := by omega
        simpa [List.length_cons, hidx] using hget
      | none =>
        rw [htl] at h
        change (if _ then some _ else none) = some (i, x) at h
        split at h
        · rename_i good
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨Nat.lt_succ_self _, ?_⟩
          have hidx : (tl.length + 1) - (tl.length + 1) = 0 := by omega
          simp only [List.length_cons, hidx, List.getElem_cons_zero]
          exact Prod.ext rfl good.1
        · contradiction
  obtain ⟨hi, hget⟩ := hgen (t.drop (Q - n)) d i x hp
  have hdl : (t.drop (Q - n)).length = n := by rw [List.length_drop, hlen]; omega
  rw [List.getElem_drop] at hget
  have hi' : i < n := hdl ▸ hi
  refine ⟨hi', ?_, ?_⟩
  · have he := entry_eq_getElem hlen ⟨i, lt_of_lt_of_le hi' hn⟩
    have hidx : Q - n + ((t.drop (Q - n)).length - (i + 1)) = Q - (i + 1) := by omega
    simp only [hidx] at hget
    exact he.trans (congrArg some hget)
  · have hmem : t[Q - n + ((t.drop (Q - n)).length - (i + 1))]'(by omega) ∈ t := List.getElem_mem _
    rwa [hget] at hmem

theorem back_unique_key {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    (hc : TraceConsistent t) (start : ℕ) (hstart : start = 0 ∨ start = 5) :
    ∀ (n : ℕ) (hn_range : (start = 0 → n ≤ 3) ∧ (start = 5 → n ≤ 9))
      {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ Q) (hm₂ : m₂ ≤ Q)
      {i₁ i₂ j : ℕ} {x₁ x₂ : Bytes}
      (hi₁ : ∃ d₁, producer (t.drop (Q - m₁)) d₁ = some (i₁, x₁))
      (hi₂ : ∃ d₂, producer (t.drop (Q - m₂)) d₂ = some (i₂, x₂)),
      back (t.drop (Q - m₁)) start n i₁ x₁ = some j →
      back (t.drop (Q - m₂)) start n i₂ x₂ = some j →
      x₁ = x₂ := by
  intro n
  induction n with
  | zero =>
    intro _ m₁ m₂ hm₁ hm₂ i₁ i₂ j x₁ x₂ hi₁ hi₂ hb₁ hb₂
    unfold back at hb₁ hb₂
    by_cases hf1 : framed x₁ start
    · by_cases hf2 : framed x₂ start
      · simp only [hf1, hf2, not_true_eq_false, ↓reduceIte] at hb₁ hb₂
        by_cases hs0 : start = 0
        · subst hs0
          simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb₁ hb₂
          obtain ⟨⟨j1, y1⟩, hp1, hm1⟩ := hb₁
          obtain ⟨⟨j2, y2⟩, hp2, hm2⟩ := hb₂
          have hj1 : j1 = j := by
            cases hpy : parse y1 with
            | ask st sl _ _ _ =>
              rw [hpy] at hm1
              cases st <;> simp at hm1
              cases sl <;> simp at hm1
              exact hm1
            | _ => simp [hpy] at hm1
          have hj2 : j2 = j := by
            cases hpy : parse y2 with
            | ask st sl _ _ _ =>
              rw [hpy] at hm2
              cases st <;> simp at hm2
              cases sl <;> simp at hm2
              exact hm2
            | _ => simp [hpy] at hm2
          subst hj1 hj2
          obtain ⟨h1lt, hent1, _⟩ := producer_entry_of_prefix hlen hm₁ hp1
          obtain ⟨h2lt, hent2, _⟩ := producer_entry_of_prefix hlen hm₂ hp2
          have hpair : (y1, digest x₁ 0) = (y2, digest x₂ 0) :=
            Option.some.inj (hent1.symm.trans (by convert hent2))
          have hdig : digest x₁ 0 = digest x₂ 0 := (Prod.mk.inj hpair).2
          obtain ⟨hl1, hd1⟩ := framed_zero_payload_drop32 hf1 (by decide)
          obtain ⟨hl2, hd2⟩ := framed_zero_payload_drop32 hf2 (by decide)
          exact bytes_eq_of_digest_and_drop32 (by omega) (by omega) hdig (hd1.trans hd2.symm)
        · simp only [hs0, ↓reduceIte, Option.some.injEq] at hb₁ hb₂
          subst hb₁ hb₂
          obtain ⟨d1, hp1⟩ := hi₁
          obtain ⟨d2, hp2⟩ := hi₂
          obtain ⟨_, hent1, _⟩ := producer_entry_of_prefix hlen hm₁ hp1
          obtain ⟨_, hent2, _⟩ := producer_entry_of_prefix hlen hm₂ hp2
          exact (Prod.mk.inj (Option.some.inj (hent1.symm.trans (by convert hent2)))).1
      · simp [hf2] at hb₂
    · simp [hf1] at hb₁
  | succ n ih =>
    intro hrange m₁ m₂ hm₁ hm₂ i₁ i₂ j x₁ x₂ _ _ hb₁ hb₂
    unfold back at hb₁ hb₂
    by_cases hf1 : framed x₁ (start + n + 1)
    · by_cases hf2 : framed x₂ (start + n + 1)
      · simp only [hf1, hf2, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind,
          Option.bind_eq_some_iff] at hb₁ hb₂
        obtain ⟨⟨ia1, a1⟩, hpa1, hrest1⟩ := hb₁
        obtain ⟨⟨ia2, a2⟩, hpa2, hrest2⟩ := hb₂
        by_cases ha1 : a1.drop 32 = [2]
        · by_cases ha2 : a2.drop 32 = [2]
          · rw [ite_eq_right (not_not.mpr ha1)] at hrest1
            rw [ite_eq_right (not_not.mpr ha2)] at hrest2
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest1 hrest2
            obtain ⟨⟨iy1, y1⟩, hpy1, hbk1⟩ := hrest1
            obtain ⟨⟨iy2, y2⟩, hpy2, hbk2⟩ := hrest2
            have hy_eq : y1 = y2 := ih ⟨fun h => by have := hrange.1 h; omega,
              fun h => by have := hrange.2 h; omega⟩ hm₁ hm₂ ⟨_, hpy1⟩ ⟨_, hpy2⟩ hbk1 hbk2
            obtain ⟨_, _, hmem_y1⟩ := producer_entry_of_prefix hlen hm₁ hpy1
            obtain ⟨_, _, hmem_y2⟩ := producer_entry_of_prefix hlen hm₂ hpy2
            rw [hy_eq] at hmem_y1
            have hdig_a : digest a1 0 = digest a2 0 := hc hmem_y1 hmem_y2
            have hlen_a1 : 32 ≤ a1.length := by
              have h := congrArg List.length ha1; simp at h; omega
            have hlen_a2 : 32 ≤ a2.length := by
              have h := congrArg List.length ha2; simp at h; omega
            have ha_eq : a1 = a2 :=
              bytes_eq_of_digest_and_drop32 hlen_a1 hlen_a2 hdig_a (ha1.trans ha2.symm)
            obtain ⟨_, _, hmem_a1⟩ := producer_entry_of_prefix hlen hm₁ hpa1
            obtain ⟨_, _, hmem_a2⟩ := producer_entry_of_prefix hlen hm₂ hpa2
            rw [ha_eq] at hmem_a1
            have hdig_x : digest x₁ 0 = digest x₂ 0 := hc hmem_a1 hmem_a2
            have hsh : shape (start + n + 1) = some ([0], 0) := by
              rcases hstart with rfl | rfl
              · have := hrange.1 rfl; unfold shape; rw [ite_eq_left (by omega)]
              · have := hrange.2 rfl; unfold shape; rw [ite_eq_left (by omega)]
            obtain ⟨hl1, hd1⟩ := framed_zero_payload_drop32 hf1 hsh
            obtain ⟨hl2, hd2⟩ := framed_zero_payload_drop32 hf2 hsh
            exact bytes_eq_of_digest_and_drop32 (by omega) (by omega) hdig_x (hd1.trans hd2.symm)
          · simp [ha2] at hrest2
        · simp [ha1] at hrest1
      · simp [hf2] at hb₂
    · simp [hf1] at hb₁

theorem locate_n_le (l : Exchange.Trace) (d : Digest) (n fuel j r nOut : ℕ)
    (h : Exchange.locate l d n fuel = some (j, r, nOut)) : n ≤ nOut := by
  induction fuel generalizing d n with
  | zero => simp [Exchange.locate] at h
  | succ fuel ih =>
    unfold Exchange.locate at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, x⟩, _, hrest⟩ := h
    by_cases h2 : x.drop 32 = [2]
    · rw [ite_eq_left h2] at hrest
      exact Nat.le_of_succ_le (ih (digest x 0) (n + 1) hrest)
    · rw [ite_eq_right h2] at hrest
      dsimp only at hrest
      by_cases hbad : ¬framed x (row x) ∨ n ≠ 0 ∧ row x ≠ 34
      · rw [ite_eq_left hbad] at hrest; contradiction
      · rw [ite_eq_right hbad] at hrest
        split_ifs at hrest
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
          obtain ⟨_, _, heq⟩ := hrest
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact le_refl _
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
          obtain ⟨_, _, heq⟩ := hrest
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact le_refl _
        · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj hrest)
          exact le_refl _

theorem locate_unique_digest {Q : ℕ} {t : Exchange.Trace} (hlen : t.length = Q)
    (hc : TraceConsistent t) (fuel : ℕ) :
    ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ Q) (hm₂ : m₂ ≤ Q) {d₁ d₂ : Digest} {n pos r nOut : ℕ},
      Exchange.locate (t.drop (Q - m₁)) d₁ n fuel = some (pos, r, nOut) →
      Exchange.locate (t.drop (Q - m₂)) d₂ n fuel = some (pos, r, nOut) →
      d₁ = d₂ := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [Exchange.locate] at h
  | succ fuel ih =>
    intro m₁ m₂ hm₁ hm₂ d₁ d₂ n pos r nOut hl₁ hl₂
    unfold Exchange.locate at hl₁ hl₂
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl₁ hl₂
    obtain ⟨⟨i₁, x₁⟩, hp₁, hr₁⟩ := hl₁
    obtain ⟨⟨i₂, x₂⟩, hp₂, hr₂⟩ := hl₂
    by_cases h21 : x₁.drop 32 = [2]
    · rw [ite_eq_left h21] at hr₁
      have hlt : n < nOut := locate_n_le _ _ (n + 1) fuel pos r nOut hr₁
      have h22 : x₂.drop 32 = [2] := by
        by_contra hne
        rw [ite_eq_right hne] at hr₂
        dsimp only at hr₂
        by_cases hbad : ¬framed x₂ (row x₂) ∨ n ≠ 0 ∧ row x₂ ≠ 34
        · rw [ite_eq_left hbad] at hr₂; contradiction
        · rw [ite_eq_right hbad] at hr₂
          split_ifs at hr₂
          · simp only [Option.bind_eq_some_iff] at hr₂
            obtain ⟨_, _, heq⟩ := hr₂
            have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).2
            omega
          · simp only [Option.bind_eq_some_iff] at hr₂
            obtain ⟨_, _, heq⟩ := hr₂
            have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).2
            omega
          · have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hr₂)).2).2
            omega
      rw [ite_eq_left h22] at hr₂
      have hdig := ih hm₁ hm₂ hr₁ hr₂
      have hl1 : 32 ≤ x₁.length := by have h := congrArg List.length h21; simp at h; omega
      have hl2 : 32 ≤ x₂.length := by have h := congrArg List.length h22; simp at h; omega
      have hx_eq : x₁ = x₂ := bytes_eq_of_digest_and_drop32 hl1 hl2 hdig (h21.trans h22.symm)
      obtain ⟨_, _, hm1⟩ := producer_entry_of_prefix hlen hm₁ hp₁
      obtain ⟨_, _, hm2⟩ := producer_entry_of_prefix hlen hm₂ hp₂
      rw [hx_eq] at hm1
      exact hc hm1 hm2
    · rw [ite_eq_right h21] at hr₁
      dsimp only at hr₁
      have hnot_bad1 : ¬(¬framed x₁ (row x₁) ∨ n ≠ 0 ∧ row x₁ ≠ 34) := by
        intro hb; rw [ite_eq_left hb] at hr₁; contradiction
      rw [ite_eq_right hnot_bad1] at hr₁
      have hneq_n : n = nOut ∧ row x₁ = r := by
        split_ifs at hr₁
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₁
          obtain ⟨_, _, heq⟩ := hr₁
          have h := Prod.mk.inj (Option.some.inj heq)
          have h2 := Prod.mk.inj h.2
          exact ⟨h2.2, h2.1⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₁
          obtain ⟨_, _, heq⟩ := hr₁
          have h := Prod.mk.inj (Option.some.inj heq)
          have h2 := Prod.mk.inj h.2
          exact ⟨h2.2, h2.1⟩
        · have h := Prod.mk.inj (Option.some.inj hr₁)
          have h2 := Prod.mk.inj h.2
          exact ⟨h2.2, h2.1⟩
      have h22 : x₂.drop 32 ≠ [2] := by
        intro h22
        rw [ite_eq_left h22] at hr₂
        have hlt := locate_n_le _ _ (n + 1) fuel pos r nOut hr₂
        omega
      rw [ite_eq_right h22] at hr₂
      dsimp only at hr₂
      have hnot_bad2 : ¬(¬framed x₂ (row x₂) ∨ n ≠ 0 ∧ row x₂ ≠ 34) := by
        intro hb; rw [ite_eq_left hb] at hr₂; contradiction
      rw [ite_eq_right hnot_bad2] at hr₂
      have hrow2 : row x₂ = r := by
        split_ifs at hr₂
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₂
          obtain ⟨_, _, heq⟩ := hr₂
          exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).1
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₂
          obtain ⟨_, _, heq⟩ := hr₂
          exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).1
        · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hr₂)).2).1
      rw [hneq_n.2] at hr₁
      rw [hrow2] at hr₂
      by_cases hr_lo : r ≤ 3
      · rw [ite_eq_left hr_lo] at hr₁ hr₂
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₁ hr₂
        obtain ⟨j1, hb1, heq1⟩ := hr₁
        obtain ⟨j2, hb2, heq2⟩ := hr₂
        have hj1 : j1 = pos := (Prod.mk.inj (Option.some.inj heq1)).1
        have hj2 : j2 = pos := (Prod.mk.inj (Option.some.inj heq2)).1
        subst hj1 hj2
        have hx_eq := back_unique_key hlen hc 0 (.inl rfl) r ⟨fun _ => hr_lo, fun h => by omega⟩
          hm₁ hm₂ ⟨_, hp₁⟩ ⟨_, hp₂⟩ hb1 hb2
        obtain ⟨_, _, hm1⟩ := producer_entry_of_prefix hlen hm₁ hp₁
        obtain ⟨_, _, hm2⟩ := producer_entry_of_prefix hlen hm₂ hp₂
        rw [hx_eq] at hm1
        exact hc hm1 hm2
      · rw [ite_eq_right hr_lo] at hr₁ hr₂
        by_cases hr_mid : 6 ≤ r ∧ r ≤ 14
        · rw [ite_eq_left hr_mid] at hr₁ hr₂
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr₁ hr₂
          obtain ⟨j1, hb1, heq1⟩ := hr₁
          obtain ⟨j2, hb2, heq2⟩ := hr₂
          have hj1 : j1 = pos := (Prod.mk.inj (Option.some.inj heq1)).1
          have hj2 : j2 = pos := (Prod.mk.inj (Option.some.inj heq2)).1
          subst hj1 hj2
          have hx_eq := back_unique_key hlen hc 5 (.inr rfl) (r - 5)
            ⟨fun h => by omega, fun _ => by omega⟩ hm₁ hm₂ ⟨_, hp₁⟩ ⟨_, hp₂⟩ hb1 hb2
          obtain ⟨_, _, hm1⟩ := producer_entry_of_prefix hlen hm₁ hp₁
          obtain ⟨_, _, hm2⟩ := producer_entry_of_prefix hlen hm₂ hp₂
          rw [hx_eq] at hm1
          exact hc hm1 hm2
        · rw [ite_eq_right hr_mid] at hr₁ hr₂
          have hi1 : i₁ = pos := (Prod.mk.inj (Option.some.inj hr₁)).1
          have hi2 : i₂ = pos := (Prod.mk.inj (Option.some.inj hr₂)).1
          subst hi1 hi2
          obtain ⟨_, hent1, _⟩ := producer_entry_of_prefix hlen hm₁ hp₁
          obtain ⟨_, hent2, _⟩ := producer_entry_of_prefix hlen hm₂ hp₂
          exact (Prod.mk.inj (Option.some.inj (hent1.symm.trans (by convert hent2)))).2

theorem locate_n_zero_of_ne_34 (l : Exchange.Trace) (d : Digest) (n fuel pos r nOut : ℕ)
    (h : Exchange.locate l d n fuel = some (pos, r, nOut)) : nOut ≠ 0 → r = 34 := by
  induction fuel generalizing d n with
  | zero => simp [Exchange.locate] at h
  | succ fuel ih =>
    unfold Exchange.locate at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, x⟩, _, hrest⟩ := h
    by_cases h2 : x.drop 32 = [2]
    · rw [ite_eq_left h2] at hrest
      exact ih (digest x 0) (n + 1) hrest
    · rw [ite_eq_right h2] at hrest
      dsimp only at hrest
      by_cases hbad : ¬framed x (row x) ∨ n ≠ 0 ∧ row x ≠ 34
      · rw [ite_eq_left hbad] at hrest; contradiction
      · rw [ite_eq_right hbad] at hrest
        have hok : n = 0 ∨ row x = 34 := by tauto
        have heq : row x = r ∧ n = nOut := by
          split_ifs at hrest
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
            obtain ⟨_, _, h0⟩ := hrest
            exact Prod.mk.inj (Prod.mk.inj (Option.some.inj h0)).2
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
            obtain ⟨_, _, h0⟩ := hrest
            exact Prod.mk.inj (Prod.mk.inj (Option.some.inj h0)).2
          · exact Prod.mk.inj (Prod.mk.inj (Option.some.inj hrest)).2
        intro hne
        rw [← heq.1]
        exact hok.resolve_left (by omega)

theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem slot_injective {e : Fin orderF ≃ F} {r₁ r₂ n₁ n₂ : ℕ} {s₁ s₂ : Bytes} {sl : Slot e}
    (hn1 : n₁ ≠ 0 → r₁ = 34) (hn2 : n₂ ≠ 0 → r₂ = 34)
    (h1 : slot e r₁ s₁ n₁ = some sl) (h2 : slot e r₂ s₂ n₂ = some sl) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ n₁ = n₂ := by
  unfold slot at h1 h2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
  obtain ⟨⟨i1, j1⟩, hp1, hs1⟩ := h1
  obtain ⟨⟨i2, j2⟩, hp2, hs2⟩ := h2
  split at hs1 <;> try contradiction
  split at hs2 <;> try contradiction
  have heq := Option.some.inj (hs1.trans hs2.symm)
  have ht : (stageOf r₁).1 = (stageOf r₂).1 := congrArg Sigma.fst heq
  have hi : i1 = i2 := congrArg (fun z : Slot e => z.2.1.val) heq
  have hj : j1 = j2 := congrArg (fun z : Slot e => z.2.2.val) heq
  -- Classify `(r, s, n, i, j)` uniquely by `(stageOf r).1`
  have hclass : ∀ {r n i j : ℕ} {s : Bytes}, (n ≠ 0 → r = 34) → position r s n = some (i, j) →
      (match (stageOf r).1 with
       | .copy => r ≤ 3 ∧ s = [1] ∧ n = 0 ∧ i = r
       | .theta => r = 4 ∧ s = [1] ∧ n = 0
       | .equality => 5 ≤ r ∧ r ≤ 14 ∧ s = [1] ∧ n = 0 ∧ i = r - 5
       | .mu => r = 15 ∧ s = [1] ∧ n = 0
       | .eta => r = 16 ∧ s = [1] ∧ n = 0
       | .masked => 17 ≤ r ∧ r ≤ 26 ∧ s = [1] ∧ n = 0 ∧ i = r - 17
       | .ood => r = 27 ∧ ∃ a b : UInt8, s = [1, a, b] ∧ n = 0 ∧ i = a.toNat ∧ j = b.toNat
       | .affineBatch => r = 30 ∧ ∃ a b : UInt8, s = [1, a, b] ∧ 1 ≤ a.toNat ∧ b.toNat < 2 ∧ n = 0 ∧ i = 2 * (a.toNat - 1) + b.toNat
       | .kappa => r = 31 ∧ s = [1] ∧ n = 0
       | .fold₀ => r = 32 ∧ ∃ a : UInt8, s = [1, a] ∧ n = 0 ∧ i = a.toNat
       | .fold₁ => r = 33 ∧ ∃ a : UInt8, s = [1, a] ∧ n = 0 ∧ i = a.toNat
       | .queries => r = 34 ∧ s = [1] ∧ j = n
       | .residual => r = 35 ∧ s = [1] ∧ n = 0
       | .finalBatch => r = 49 ∧ s = [1] ∧ n = 0
       | .finalRounds => 50 ≤ r ∧ r ≤ 55 ∧ s = [1] ∧ n = 0 ∧ i = r - 50) := by
    intro r n i j s hn hp
    have hn0 (hne : r ≠ 34) : n = 0 := Classical.byContradiction fun h0 => hne (hn h0)
    unfold position at hp
    split at hp
    · split_ifs at hp with h34 h3 h514 h1726 h5055 hrest
      · subst h34; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp); exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        have hst : (stageOf r).1 = .copy := by unfold stageOf; rw [ite_eq_left h3]
        rw [hst]; exact ⟨h3, rfl, hn0 (by omega), rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        have hst : (stageOf r).1 = .equality := by
          unfold stageOf; rw [ite_eq_right (by omega), ite_eq_left h514]
        rw [hst]; exact ⟨h514.1, h514.2, rfl, hn0 (by omega), rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        have hst : (stageOf r).1 = .masked := by
          unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1726]
        rw [hst]; exact ⟨h1726.1, h1726.2, rfl, hn0 (by omega), rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        have hst : (stageOf r).1 = .finalRounds := by
          unfold stageOf
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left h5055]
        rw [hst]; exact ⟨h5055.1, h5055.2, rfl, hn0 (by omega), rfl⟩
      · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, hn0 (by decide)⟩
    · rename_i a
      split_ifs at hp with h3233
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        rcases h3233 with rfl | rfl
        · exact ⟨rfl, a, rfl, hn0 (by decide), rfl⟩
        · exact ⟨rfl, a, rfl, hn0 (by decide), rfl⟩
    · rename_i a b
      split_ifs at hp with h27 h30
      · subst h27; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        exact ⟨rfl, a, b, rfl, hn0 (by decide), rfl, rfl⟩
      · rcases h30 with ⟨rfl, ha, hb⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        exact ⟨rfl, a, b, rfl, ha, hb, hn0 (by decide), rfl⟩
    · contradiction
  have hc1 := hclass hn1 hp1
  have hc2 := hclass hn2 hp2
  rw [← ht] at hc2
  cases hst : (stageOf r₁).1 <;> rw [hst] at hc1 hc2
  · exact ⟨by omega, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.1.trans hc2.2.2.1.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · exact ⟨by omega, hc1.2.2.1.trans hc2.2.2.1.symm, hc1.2.2.2.1.trans hc2.2.2.2.1.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · exact ⟨by omega, hc1.2.2.1.trans hc2.2.2.1.symm, hc1.2.2.2.1.trans hc2.2.2.2.1.symm⟩
  · obtain ⟨rfl, a1, b1, rfl, hn1', hi1, hj1⟩ := hc1
    obtain ⟨rfl, a2, b2, rfl, hn2', hi2, hj2⟩ := hc2
    have ha : a1 = a2 := uint8_eq_of_toNat_eq (by omega)
    have hb : b1 = b2 := uint8_eq_of_toNat_eq (by omega)
    exact ⟨rfl, by rw [ha, hb], hn1'.trans hn2'.symm⟩
  · obtain ⟨rfl, a1, b1, rfl, ha1, hb1, hn1', hi1⟩ := hc1
    obtain ⟨rfl, a2, b2, rfl, ha2, hb2, hn2', hi2⟩ := hc2
    have ha : a1 = a2 := uint8_eq_of_toNat_eq (by omega)
    have hb : b1 = b2 := uint8_eq_of_toNat_eq (by omega)
    exact ⟨rfl, by rw [ha, hb], hn1'.trans hn2'.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · obtain ⟨rfl, a1, rfl, hn1', hi1⟩ := hc1
    obtain ⟨rfl, a2, rfl, hn2', hi2⟩ := hc2
    have ha : a1 = a2 := uint8_eq_of_toNat_eq (by omega)
    exact ⟨rfl, by rw [ha], hn1'.trans hn2'.symm⟩
  · obtain ⟨rfl, a1, rfl, hn1', hi1⟩ := hc1
    obtain ⟨rfl, a2, rfl, hn2', hi2⟩ := hc2
    have ha : a1 = a2 := uint8_eq_of_toNat_eq (by omega)
    exact ⟨rfl, by rw [ha], hn1'.trans hn2'.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, by omega⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · exact ⟨hc1.1.trans hc2.1.symm, hc1.2.1.trans hc2.2.1.symm, hc1.2.2.trans hc2.2.2.symm⟩
  · exact ⟨by omega, hc1.2.2.1.trans hc2.2.2.1.symm, hc1.2.2.2.1.trans hc2.2.2.2.1.symm⟩

/-- Unconditional proof of `Uncontested`: for ANY key-consistent trace `t` of length `Q`
(in particular EVERY `byteRun u Q [] y` trace, even without `Clean`), two queries routing to
the same `(pos, slot)` must have identical input bytes. -/
theorem uncontested_of_consistent {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (hlen : t.length = Q) (hc : TraceConsistent t) :
    ∀ (a b : Fin Q) (r : Reservoir e Q), route e t a = some r → route e t b = some r →
      input t a = input t b := by
  intro a b res ha hb
  unfold route at ha hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha hb
  obtain ⟨⟨xa, da⟩, hea, ⟨ja, ra, na⟩, hla, sla, hsa, hresa⟩ := ha
  obtain ⟨⟨xb, db⟩, heb, ⟨jb, rb, nb⟩, hlb, slb, hsb, hresb⟩ := hb
  split at hresa <;> try contradiction
  split at hresb <;> try contradiction
  have hpeq := Option.some.inj (hresa.trans hresb.symm)
  have hj_eq : ja = jb := congrArg (fun z : Reservoir e Q => z.1.val) hpeq
  have hsl_eq : sla = slb := congrArg Prod.snd hpeq
  subst hsl_eq
  obtain ⟨hr_eq, hdrop_eq, hn_eq⟩ := slot_injective
    (locate_n_zero_of_ne_34 _ _ 0 8 _ _ _ hla)
    (locate_n_zero_of_ne_34 _ _ 0 8 _ _ _ hlb) hsa hsb
  subst hr_eq hn_eq hj_eq
  have hdig : digest xa 0 = digest xb 0 :=
    locate_unique_digest hlen hc 8 (le_of_lt a.isLt) (le_of_lt b.isLt) hla hlb
  have hlen_a : 32 ≤ xa.length := by
    have hdrop_ne : xa.drop 32 ≠ [] := by
      unfold slot at hsa
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsa
      obtain ⟨_, hp, _⟩ := hsa
      intro hempty
      rw [hempty] at hp
      simp [position] at hp
    by_contra hlt
    exact hdrop_ne (List.drop_eq_nil_of_le (by omega))
  have hlen_b : 32 ≤ xb.length := by
    have hdrop_ne : xb.drop 32 ≠ [] := by
      unfold slot at hsb
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsb
      obtain ⟨_, hp, _⟩ := hsb
      intro hempty
      rw [hempty] at hp
      simp [position] at hp
    by_contra hlt
    exact hdrop_ne (List.drop_eq_nil_of_le (by omega))
  have hx_eq : xa = xb := bytes_eq_of_digest_and_drop32 hlen_a hlen_b hdig hdrop_eq
  unfold input
  rw [hea, heb, hx_eq]
  rfl

theorem clean_lift_uncontested {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) :
    ∀ (a b : Fin Q) (r : Reservoir e Q), route e t a = some r → route e t b = some r →
      input t a = input t b :=
  uncontested_of_consistent (lift_length v) (lift_consistent v)

/-! ### Part 4: Clean-log collision-freeness and ordering (`LeafInjective`, `separate`, `earlier`) -/

/-- `Eligible` and `StateKey` and `Consumer` (definitionally identical to `StateOrigin.lean`). -/
def EligibleKey (x : Bytes) : Prop := ¬(33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)

def StateKeyP (x : Bytes) : Prop :=
  (∃ r, framed x r) ∨ x.drop 32 = [2] ∨
  (x.length = header.length + 2037 + 32 ∧ x.take header.length = header)

def ConsumerP (x : Bytes) : Prop :=
  (∃ r, framed x r) ∨ x.drop 32 = [2] ∨
  (33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)

theorem slot_implies_not_eligible {e : Fin orderF ≃ F} {x : Bytes} {r n : ℕ} {sl : Slot e}
    (hs : slot e r (x.drop 32) n = some sl) : ¬ EligibleKey x := by
  unfold slot at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨i, j⟩, hp, _⟩ := hs
  have hdrop : (x.drop 32 = [1]) ∨ (∃ a, x.drop 32 = [1, a]) ∨ (∃ a b, x.drop 32 = [1, a, b]) := by
    unfold position at hp
    split at hp
    · exact .inl ‹_›
    · exact .inr (.inl ⟨_, ‹_›⟩)
    · exact .inr (.inr ⟨_, _, ‹_›⟩)
    · contradiction
  intro hel
  apply hel
  rcases hdrop with h | ⟨a, h⟩ | ⟨a, b, h⟩
  · have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_cons, List.length_nil] at hlen
    have h32 : x[32]? = some 1 := by rw [← List.head?_drop, h]; rfl
    exact ⟨by omega, by omega, h32⟩
  · have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_cons, List.length_nil] at hlen
    have h32 : x[32]? = some 1 := by rw [← List.head?_drop, h]; rfl
    exact ⟨by omega, by omega, h32⟩
  · have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_cons, List.length_nil] at hlen
    have h32 : x[32]? = some 1 := by rw [← List.head?_drop, h]; rfl
    exact ⟨by omega, by omega, h32⟩

theorem eligible_unrouted {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace} {a : Fin Q}
    {x : Bytes} {d : Digest} (he : entry t a = some (x, d)) (hel : EligibleKey x) :
    assignment e t a = none := by
  have hroute : route e t a = none := by
    unfold route
    rw [he]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hl : Exchange.locate (beforeRead t a) (digest x 0) 0 8 with
    | none => rfl
    | some z =>
      rcases z with ⟨j, r, n⟩
      simp only [Option.bind_some]
      cases hs : slot e r (x.drop 32) n with
      | none => rfl
      | some sl => exact (slot_implies_not_eligible hs hel).elim
  unfold assignment
  rw [hroute]
  split_ifs <;> rfl

theorem eligible_mem_log {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)
    {x : Bytes} {d : Digest} (hmem : (x, d) ∈ t) (hel : EligibleKey x) :
    ∃ a : Fin Q, FreshAt t a x d ∧
      At l (cellAt v a).pre (parse x) (v.calls a) ∧ (v.calls a).1 = d := by
  have hlen : t.length = Q := lift_length v
  have hc : TraceConsistent t := lift_consistent v
  obtain ⟨a, hf⟩ := freshAt_of_lookup hlen hc (lookup_eq_some_of_mem_consistent hc hmem)
  have hinp : input t a = x := by unfold input; rw [hf.1]; rfl
  have hout : output t a = d := by unfold output; rw [hf.1]; rfl
  have hprod : producerAt e t a :=
    ⟨fun b hlt => by rw [hinp]; exact freshAt_lt_ne hlen hf b hlt,
     by rw [hinp]; exact hf.2,
     eligible_unrouted hf.1 hel⟩
  obtain ⟨hat, hdig⟩ := Strict.record v hprod
  rw [Strict.key, hinp] at hat
  rw [hout] at hdig
  exact ⟨a, hf, hat, hdig.symm⟩

theorem leaf_eligible {x : Bytes} (hl : Exchange.leaf x) : EligibleKey x := by
  rintro ⟨hlo, hhi, _⟩
  rcases hl with ⟨h546, _⟩ | ⟨h194, _⟩ <;> omega

theorem stateKey_eligible {x : Bytes} (hs : StateKeyP x) : EligibleKey x := by
  rintro ⟨hlo, hhi, h1⟩
  rcases hs with ⟨r, tag, n, _, hlen, _⟩ | h2 | ⟨hlen, _⟩
  · omega
  · rw [← List.head?_drop, h2] at h1; contradiction
  · unfold header at hlen; simp at hlen; omega

private theorem mem_of_at {P X : Type} {l pre : Log P X} {k : Key P} {a : Answer X}
    (h : At l pre k a) : (k, a) ∈ l := by
  obtain ⟨n, rfl⟩ := h
  exact List.mem_append_right _ List.mem_cons_self

/-- Eliminates `LeafInjective`: in any clean lifted `byteRun` trace, distinct leaf preimages cannot
share a digest. -/
theorem clean_lift_leaf_injective {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) (ok : Clean (fun _ _ _ => False) l) :
    ∀ {x y d}, (x, d) ∈ t → (y, d) ∈ t → Exchange.leaf x → Exchange.leaf y → x = y := by
  intro x y d hx hy hlx hly
  obtain ⟨ax, _, hax, hdx⟩ := eligible_mem_log v hx (leaf_eligible hlx)
  obtain ⟨ay, _, hay, hdy⟩ := eligible_mem_log v hy (leaf_eligible hly)
  have hpeq : parse x = parse y := RO.binding ok (mem_of_at hax) (mem_of_at hay) (hdx.trans hdy.symm)
  exact Exchange.distinct hpeq

/-- Eliminates `TraceConditions.separate`: in any clean lifted `byteRun` trace, a `StateKey` and
an `Eligible` key sharing a digest must be equal. -/
theorem clean_lift_separate {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) (ok : Clean (fun _ _ _ => False) l) :
    ∀ {x y d}, (x, d) ∈ t → (y, d) ∈ t → StateKeyP x → EligibleKey y → x = y := by
  intro x y d hx hy hsx hely
  obtain ⟨ax, _, hax, hdx⟩ := eligible_mem_log v hx (stateKey_eligible hsx)
  obtain ⟨ay, _, hay, hdy⟩ := eligible_mem_log v hy hely
  have hpeq : parse x = parse y := RO.binding ok (mem_of_at hax) (mem_of_at hay) (hdx.trans hdy.symm)
  exact Exchange.distinct hpeq

theorem framed_shape_valid {y : Bytes} {r : ℕ} (hf : framed y r) :
    row y = r ∧ y.length ≠ 66 ∧ y.length ≠ 194 ∧ y.length ≠ 546 ∧
    y.length ≠ header.length + 2037 + 32 := by
  obtain ⟨tag, n, hsh, hlen, hpre⟩ := hf
  have hhdr : header.length = 74 := by decide
  have hr_and_len : r ≤ 55 ∧ y.length ≠ 66 ∧ y.length ≠ 194 ∧ y.length ≠ 546 ∧
      y.length ≠ header.length + 2037 + 32 := by
    rw [hhdr]
    unfold shape at hsh
    split_ifs at hsh with h1 h2 h3 h4 h5 h6
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega
    · split at hsh <;> try contradiction
      all_goals (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh); simp at hlen; omega)
  have hrow : row y = r := by
    have hr_le : r ≤ 55 := hr_and_len.1
    have h33 : y[33]? = some (160 + r).toUInt8 := by
      have h1 : ((y.drop 32).take (6 + tag.length))[1]? =
          ([0, (160 + r).toUInt8] ++ tag ++ le32 n)[1]? := congrArg (·[1]?) hpre
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h1
      simpa using h1
    unfold row
    rw [h33, Option.getD_some]
    have hmod : (160 + r).toUInt8.toNat = 160 + r := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (show 160 + r < 2 ^ 8 by omega)
    rw [hmod]; omega
  exact ⟨hrow, hr_and_len.2⟩

theorem consumer_ref_digest0 {y : Bytes} (hc : ConsumerP y) : digest y 0 ∈ refs (parse y) := by
  have hhdr : header.length = 74 := by decide
  rcases hc with ⟨r, hf⟩ | h2 | ⟨hlo, hhi, h1⟩
  · obtain ⟨hrow, h66, h194, h546, hhdr_ne⟩ := framed_shape_valid hf
    have hnot_br : y ≠ branch (digest y 2) (digest y 34) := fun h => by
      have hl := congrArg List.length h
      simp [branch, octets] at hl
      omega
    have hnot_lf : ¬ Exchange.leaf y := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have hnot_hdr : ¬(y.length = header.length + 2037 + 32 ∧ y.take header.length = header) :=
      fun h => hhdr_ne h.1
    have hnot_res : ¬(y.length = 66 ∧ y.take 34 = reseed) := fun h => h66 h.1
    have hfr : framed y (row y) := hrow.symm ▸ hf
    unfold parse
    rw [ite_eq_right hnot_br, ite_eq_right hnot_lf, ite_eq_right hnot_hdr,
      ite_eq_right hnot_res, ite_eq_left hfr]
    simp [refs]
  · have hlen33 : y.length = 33 := by
      have h := congrArg List.length h2; rw [List.length_drop] at h; simp at h; omega
    have h32 : y[32]? = some 2 := by rw [← List.head?_drop, h2]; rfl
    have hnot_br : y ≠ branch (digest y 2) (digest y 34) := fun h => by
      have hl := congrArg List.length h; simp [branch, octets] at hl; omega
    have hnot_lf : ¬ Exchange.leaf y := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have hnot_hdr : ¬(y.length = header.length + 2037 + 32 ∧ y.take header.length = header) :=
      fun h => by omega
    have hnot_res : ¬(y.length = 66 ∧ y.take 34 = reseed) := fun h => by omega
    have hnot_fr : ¬ framed y (row y) := by
      rintro ⟨tag, n, _, hlen, _⟩; omega
    unfold parse
    rw [ite_eq_right hnot_br, ite_eq_right hnot_lf, ite_eq_right hnot_hdr,
      ite_eq_right hnot_res, ite_eq_right hnot_fr,
      ite_eq_left (⟨by omega, by omega, Or.inr h32⟩ : 33 ≤ y.length ∧ y.length ≤ 36 ∧ (y[32]? = some 1 ∨ y[32]? = some 2))]
    simp [refs]
  · have hnot_br : y ≠ branch (digest y 2) (digest y 34) := fun h => by
      have hl := congrArg List.length h; simp [branch, octets] at hl; omega
    have hnot_lf : ¬ Exchange.leaf y := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have hnot_hdr : ¬(y.length = header.length + 2037 + 32 ∧ y.take header.length = header) :=
      fun h => by omega
    have hnot_res : ¬(y.length = 66 ∧ y.take 34 = reseed) := fun h => by omega
    have hnot_fr : ¬ framed y (row y) := by
      rintro ⟨tag, n, _, hlen, _⟩; omega
    unfold parse
    rw [ite_eq_right hnot_br, ite_eq_right hnot_lf, ite_eq_right hnot_hdr,
      ite_eq_right hnot_res, ite_eq_right hnot_fr,
      ite_eq_left (⟨by omega, by omega, Or.inl h1⟩ : 33 ≤ y.length ∧ y.length ≤ 36 ∧ (y[32]? = some 1 ∨ y[32]? = some 2))]
    simp [refs]

theorem logAt_mono_mem {P X : Type} {Q : ℕ} (f : Exchange.Tape X Q → Fin Q → Key P)
    (w : Exchange.Tape X Q) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {e : Entry P X}
    (hmem : e ∈ logAt f w n₁) : e ∈ logAt f w n₂ := by
  induction n₂, hle using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih =>
    rw [logAt]
    split_ifs
    · unfold RO.next
      split_ifs
      · exact ih
      · exact List.mem_cons_of_mem _ ih
    · exact ih

/-- Eliminates `TraceConditions.earlier`: in any clean lifted `byteRun` trace, a `StateKey`
producing `digest y 0` must be queried strictly earlier than any `Consumer` `y`. -/
theorem clean_lift_earlier {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) (ok : Clean (fun _ _ _ => False) l) :
    ∀ {a b : Fin Q} {x y : Bytes} {d : Digest},
      FreshAt t a x (digest y 0) → FreshAt t b y d → StateKeyP x → ConsumerP y → a < b := by
  intro a b x y d hfa hfb hsx hcy
  have hlen := lift_length v
  have href : digest y 0 ∈ refs (parse y) := consumer_ref_digest0 hcy
  have hprod_a : producerAt e t a :=
    ⟨fun j hlt => by
        have hinp : input t a = x := by unfold input; rw [hfa.1]; rfl
        rw [hinp]; exact freshAt_lt_ne hlen hfa j hlt,
     by have hinp : input t a = x := by unfold input; rw [hfa.1]; rfl
        rw [hinp]; exact hfa.2,
     eligible_unrouted hfa.1 (stateKey_eligible hsx)⟩
  obtain ⟨hat_a, hout_a⟩ := Strict.record v hprod_a
  have hda : (v.calls a).1 = digest y 0 := by
    rw [← hout_a]; unfold output; rw [hfa.1]; rfl
  have hsafe_a : RO.Safe (cellAt v a).pre (key t a) (v.calls a) := by
    obtain ⟨newer, hnewer⟩ := hat_a
    rw [hnewer] at ok
    clear hnewer
    induction newer with
    | nil => exact ok.2.1
    | cons _ _ ih => exact ih ok.1
  by_contra hnotlt
  rcases lt_or_eq_of_le (not_lt.mp hnotlt) with hba | rfl
  · -- `b < a`: `(parse y, v.calls b)` is inserted into `logAt` at step `b`, hence in `(cellAt v a).pre`
    have hfirst_b : At (logAt (fun _ j => parse (keyAt u v.offers j)) v.calls (b.val + 1))
        (logAt (fun _ j => parse (keyAt u v.offers j)) v.calls b.val)
        (parse (keyAt u v.offers b)) (v.calls b) := by
      have hnew : ∀ j : Fin Q, j < b → parse (keyAt u v.offers j) ≠ parse (keyAt u v.offers b) := by
        intro j hlt heq
        have hkeq := Exchange.distinct heq
        rw [← Strict.requestAt v j, ← Strict.requestAt v b] at hkeq
        have hinp_b : input t b = y := by unfold input; rw [hfb.1]; rfl
        rw [hinp_b] at hkeq
        exact freshAt_lt_ne hlen hfb j hlt hkeq
      -- `first` at step `b.val + 1`:
      have habs : ¬ ∃ ans, (parse (keyAt u v.offers b), ans) ∈
          logAt (fun _ j => parse (keyAt u v.offers j)) v.calls b.val := by
        have : ∀ m, m ≤ b.val → ¬ ∃ ans, (parse (keyAt u v.offers b), ans) ∈
            logAt (fun _ j => parse (keyAt u v.offers j)) v.calls m := by
          intro m hm
          induction m with
          | zero => simp [logAt]
          | succ m ih =>
            rw [logAt, dite_eq_left (show m < Q by omega), RO.next]
            split_ifs
            · exact ih (by omega)
            · rintro ⟨ans, hans⟩
              rcases List.mem_cons.mp hans with h0 | htl
              · exact hnew ⟨m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (congrArg Prod.fst h0).symm
              · exact ih (by omega) ⟨ans, htl⟩
        exact this b.val le_rfl
      rw [logAt, dite_eq_left b.isLt, RO.next, ite_eq_right habs]
      exact ⟨[], rfl⟩
    obtain ⟨nb, hnb⟩ := hfirst_b
    have hmem_b1 : (parse (keyAt u v.offers b), v.calls b) ∈
        logAt (fun _ j => parse (keyAt u v.offers j)) v.calls (b.val + 1) := by
      rw [hnb]; simp
    have hmem_a : (parse (keyAt u v.offers b), v.calls b) ∈ (cellAt v a).pre :=
      logAt_mono_mem _ v.calls (Nat.succ_le_of_lt hba) hmem_b1
    have hkey_b : keyAt u v.offers b = y := by
      rw [← Strict.requestAt v b]; unfold input; rw [hfb.1]; rfl
    rw [hkey_b] at hmem_a
    have hmarked : digest y 0 ∈ marked (cellAt v a).pre := (RO.recorded hmem_a).2 href
    exact hsafe_a (Finset.mem_union_right _ (hda.symm ▸ hmarked))
  · -- `b = a`: `x = y`, so `digest y 0 ∈ refs (key t b)` contradicts `hsafe_a`
    have hxy : x = y := (Prod.mk.inj (Option.some.inj (hfa.1.symm.trans hfb.1))).1
    have hkb : Strict.key t b = parse y := by
      unfold Strict.key input; rw [hfa.1, hxy]; rfl
    rw [hkb] at hsafe_a
    exact hsafe_a (Finset.mem_union_left _ (hda.symm ▸ href))

/-! ### Part 5: Interleaved supertrace containment (`TraceContains`) and `Merge` transport -/

/-- Every verifier key in `ks` is present in the (possibly interleaved, duplicate-containing)
byte-oracle trace `t` with the digest matching `H`. -/
def TraceContains (t : Exchange.Trace) (H : Bytes → Digest) (ks : List Bytes) : Prop :=
  ∀ k ∈ ks, (k, H k) ∈ t

theorem traceContains_lookup {t : Exchange.Trace} {H : Bytes → Digest} {ks : List Bytes}
    (hc : TraceConsistent t) (hsub : TraceContains t H ks) {k : Bytes} (hk : k ∈ ks) :
    t.lookup k = some (H k) :=
  lookup_eq_some_of_mem_consistent hc (hsub k hk)

theorem traceContains_dedup_iff (t : Exchange.Trace) (H : Bytes → Digest) (ks : List Bytes) :
    TraceContains t H ks ↔ ∀ k ∈ ks.dedup, (k, H k) ∈ t := by
  constructor
  · intro h k hk; exact h k (List.mem_dedup.mp hk)
  · intro h k hk; exact h k (List.mem_dedup.mpr hk)

/-- Transport `Run.Merge` from any subtrace `t₁` to any supertrace `t₂` containing all pairs
of `t₁` (used to lift `exact_openings` from verifier-only `history H ks` to the full interleaved
adversary+verifier trace `t = byteRun u Q [] y`). -/
theorem merge_of_subtrace {t₁ t₂ : Exchange.Trace}
    (hsub : ∀ p ∈ t₁, p ∈ t₂)
    {idxs : Fin 21 → ℕ} {ls : Fin 21 → Bytes} {root : Digest} {a : Layers}
    (hm : Run.Merge t₁ idxs ls root a) :
    Run.Merge t₂ idxs ls root a where
  range := hm.range
  leaves j := ⟨(hm.leaves j).1, hsub _ (hm.leaves j).2⟩
  parents n hn i hi := hsub _ (hm.parents n hn i hi)
  top := hm.top

#print axioms byteRun_length
#print axioms byteRun_consistent
#print axioms byteRun_duplicate_cached
#print axioms ro_next_duplicate_idempotent
#print axioms freshAt_of_lookup
#print axioms uncontested_of_consistent
#print axioms clean_lift_uncontested
#print axioms clean_lift_leaf_injective
#print axioms clean_lift_separate
#print axioms clean_lift_earlier
#print axioms traceContains_lookup
#print axioms merge_of_subtrace

end V2.Refine.Fwd8
