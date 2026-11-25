import CallLawPivot
import OracleBudget

/-! Finite conditional mathematics for one bounded prover call.
No concrete program instance or source attachment is asserted. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.SpecBoundPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.CallLawPivot PTOP.T1AssemblyPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

/-- `alias_coverage` is the pointwise renew-pair slot cover of the fresh
execution, not an atom-bound premise. Intentional cache repeats are omitted.
Shared-carrier leaves require structural disequality (e.g. an index field),
not a false product law pivot for two addresses depending on that same carrier.
`charge` lists only cost-bearing pairs; structural pairs cost zero. -/
theorem alias_bound
    {Addr Ans PC Pi ARest ACar : Type*}
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {N L P : ℕ}
    (S : Finset Addr) (p : PC → Tree Addr Ans Pi N)
    (slot : Fin N → Space Addr Ans PC N → Addr)
    (earlier later : Fin L → Fin N)
    (ordered : ∀ l, earlier l < later l)
    (alias_coverage : ∀ x, Alias S p x →
      ∃ l, slot (earlier l) x = slot (later l) x)
    (charge : Fin P → Fin L)
    (pair_discharge : ∀ l, (∀ x, slot (earlier l) x ≠ slot (later l) x) ∨
      ∃ i, charge i = l)
    (ar : Fin P → Space Addr Ans PC N → ARest)
    (ac : Fin P → Space Addr Ans PC N → ACar)
    (aw : Fin P → ARest → ℚ)
    (alias_nonneg : ∀ i r, 0 ≤ aw i r)
    (alias_total : ∀ i, ∑ r, aw i r = 1)
    (alias_product : ∀ i, SameLaw weight (fun x => (ar i x, ac i x))
      (fun z : ARest × ACar => aw i z.1 / Fintype.card ACar) id)
    (ae : Fin P → ARest → ACar → Addr)
    (aj : Fin P → ARest → Addr)
    (alias_injective : ∀ i r, Function.Injective (ae i r))
    (alias_addresses : ∀ i x,
      slot (later (charge i)) x = ae i (ar i x) (ac i x) ∧
      slot (earlier (charge i)) x = aj i (ar i x))
    (M : ℕ) (positive : 0 < M) (alias_size : M ≤ Fintype.card ACar) :
    mass weight (Alias S p) ≤ (P : ℚ) / M := by
  let cell := fun (i : Fin P) (x : Space Addr Ans PC N) =>
    slot (earlier (charge i)) x = slot (later (charge i)) x
  have bound (i : Fin P) : mass weight (cell i) ≤ 1 / (Fintype.card ACar : ℚ) := by
    have he : cell i = fun x => ae i (ar i x) (ac i x) ∈ ({aj i (ar i x)} : Finset Addr) := by
      funext x
      simp only [cell, (alias_addresses i x).1, (alias_addresses i x).2,
        Finset.mem_singleton, eq_comm]
    rw [he, law_event (alias_product i) (fun z : ARest × ACar => ae i z.1 z.2 ∈ {aj i z.1})]
    exact carrier_queries (aw i) (alias_nonneg i) (alias_total i) (ae i)
      (alias_injective i) (fun r => {aj i r}) 1 (by intro r; simp)
  have cover : ∀ x, Alias S p x → ∃ i, cell i x := by
    intro x hx
    obtain ⟨l,hl⟩ := alias_coverage x hx
    rcases pair_discharge l with hs | ⟨i,hi⟩
    · exact False.elim (hs x hl)
    · exact ⟨i, by simpa only [cell, hi] using hl⟩
  calc
    _ ≤ mass weight (fun x => ∃ i, cell i x) := mass_mono weight weight_nonneg cover
    _ ≤ ∑ i, mass weight (cell i) := mass_exists_le weight weight_nonneg cell
    _ ≤ ∑ _i : Fin P, 1 / (Fintype.card ACar : ℚ) := Finset.sum_le_sum (fun i _ => bound i)
    _ = (P : ℚ) / Fintype.card ACar := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast positive)
      (by exact_mod_cast alias_size)

/-- Every non-shared final cache entry came from an executed read or the
initial cache. This is independent of the observer and of renew/cache mode. -/
theorem fresh_cache_read {Addr Ans Z : Type*} [Fintype Addr] [Fintype Ans]
    [Nonempty Ans] {n : ℕ} (S : Finset Addr) (t : Tree Addr Ans Z n)
    (c : Cache Addr Ans) (u : Fin n → Ans) (sigma : ↥S → Ans) (a : Addr)
    (hs : a ∉ S) (hc : (fresh S t c u sigma).cache a ≠ none) :
    c a ≠ none ∨ a ∈ (fresh S t c u sigma).reads := by
  induction t generalizing c with
  | done z => exact Or.inl hc
  | skip t ih => exact ih c (Fin.tail u) hc
  | ask m b k ih =>
    let v := if hb : b ∈ S then sigma ⟨b,hb⟩ else
      if m = .renew then u 0 else (c b).getD (u 0)
    change (fresh S (k v) (Function.update c b (some v)) (Fin.tail u) sigma).cache a ≠ none at hc
    have h := ih v (Function.update c b (some v)) (Fin.tail u) hc
    by_cases hab : a = b
    · subst b
      exact Or.inr (by simp [fresh, hs])
    · rcases h with h | h
      · exact Or.inl (by simpa [Function.update_of_ne hab] using h)
      · exact Or.inr (by simpa [fresh, v, hab] using
          (show a ∈ (if b ∈ S then
            (fresh S (k v) (Function.update c b (some v)) (Fin.tail u) sigma).reads
            else insert b (fresh S (k v) (Function.update c b (some v)) (Fin.tail u) sigma).reads) from
              by split_ifs <;> simp_all))

theorem spec_shape_bound
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1)
    (site : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a)
    (rest : ∀ T, Fin N → Space Addr Ans PC N → Rest)
    (carrier : ∀ T, Fin N → Space Addr Ans PC N → Car)
    (wr : ∀ T, Fin N → Rest → ℚ)
    (carrier_nonneg : ∀ T i r, 0 ≤ wr T i r)
    (carrier_total : ∀ T i, ∑ r, wr T i r = 1)
    (carrier_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (rest T i x, carrier T i x))
        (fun z : Rest × Car => wr T i z.1 / Fintype.card Car) id)
    (oracle : ∀ T, Fin N → Rest → Addr → Ans)
    (oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x))
    (enc : ∀ T, Fin N → Rest → Car → Addr)
    (carrier_injective : ∀ T i r, Function.Injective (enc T i r))
    (carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x))
    (ell : ∀ T, Fin N → Rest → Car → Leak)
    (publicView : ∀ T, Fin N → Rest → Leak → Publication Pi K × (Addr → Ans))
    (leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x)))
    (M V : ℕ) (positive : 0 < M) (carrier_size : M ≤ Fintype.card Car)
    (leakage_size : Fintype.card Leak ≤ V)
    (slot : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (earlier later : Fin L → Fin N) (ordered : ∀ l, earlier l < later l)
    (alias_coverage : ∀ T, valid T → ∀ x, Alias S (family T) x →
      ∃ l, slot T (earlier l) x = slot T (later l) x)
    (charge : Fin P → Fin L)
    (pair_discharge : ∀ T, valid T → ∀ l,
      (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l)
    (ar : ∀ T, Fin P → Space Addr Ans PC N → ARest)
    (ac : ∀ T, Fin P → Space Addr Ans PC N → ACar)
    (aw : ∀ T, Fin P → ARest → ℚ)
    (alias_nonneg : ∀ T i r, 0 ≤ aw T i r)
    (alias_total : ∀ T i, ∑ r, aw T i r = 1)
    (alias_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (ar T i x, ac T i x))
        (fun z : ARest × ACar => aw T i z.1 / Fintype.card ACar) id)
    (ae : ∀ T, Fin P → ARest → ACar → Addr)
    (aj : ∀ T, Fin P → ARest → Addr)
    (alias_injective : ∀ T i r, Function.Injective (ae T i r))
    (alias_addresses : ∀ T, valid T → ∀ i x,
      slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
      slot T (earlier (charge i)) x = aj T i (ar T i x))
    (alias_size : M ≤ Fintype.card ACar) :
    let pub := fun sigma => callLaw
      (attemptLaw pivot aSource bSource terminal (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  dsimp only
  intro T ht d
  have chain := call_privacy_chain S pivot aSource bSource terminal issued cOf aOf bOf
    publishOut failed refused stop family valid split factor degree aBalanced bBalanced
    validSpec eps stopBound mark det b1 ow how total T ht d
  have ab := alias_bound S (family T) (slot T) earlier later ordered
    (alias_coverage T ht) charge (pair_discharge T ht) (ar T) (ac T) (aw T)
    (alias_nonneg T) (alias_total T) (alias_product T ht) (ae T) (aj T)
    (alias_injective T) (alias_addresses T ht) M positive alias_size
  have pb := pre_any_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T) (site T)
    (read_coverage T ht) (rest T) (carrier T) (wr T) (carrier_nonneg T)
    (carrier_total T) (carrier_product T ht) (oracle T) (oracle_rest T ht)
    (enc T) (carrier_injective T) (carrier_address T ht) M positive carrier_size
  have hidden_cover : ∀ x a, Hidden S det (freshRun S (family T) x).output
      (freshRun S (family T) x).cache a → ∃ i, site T i x = a := by
    intro x a ha
    apply read_coverage T ht x a
    have hh := fresh_cache_read S (family T x.2.1) (fun _ => none) x.2.2
      (sharedContext S x.1) a ha.1 ha.2.1
    exact hh.resolve_left (by simp)
  have hb := fresh_tape_hit_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T)
    mark det (b1 T ht) (site T) hidden_cover
    (fun i => rest T i.2) (fun i => carrier T i.2) (fun i => wr T i.2)
    (fun i => carrier_nonneg T i.2) (fun i => carrier_total T i.2)
    (fun i => carrier_product T ht i.2) (fun i => enc T i.2)
    (fun i => carrier_injective T i.2) (fun i x _ => carrier_address T ht i.2 x)
    (fun i => ell T i.2) (fun i => publicView T i.2)
    (fun i => leakage_factor T ht i.2) M V positive carrier_size leakage_size
  have mix {e : OC → Space Addr Ans PC N → Prop} {b : ℚ}
      (h : ∀ o, mass weight (e o) ≤ b) :
      mass (productWeight ow weight) (fun z => e z.1 z.2) ≤ b := by
    rw [mass_product]
    calc
      _ ≤ ∑ o, ow o * b := Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (how o))
      _ = b := by rw [← Finset.sum_mul, total, one_mul]
  have aa := mix (e := fun _ => Alias S (family T)) (fun _ => ab)
  have pp := mix (e := fun o => PreAny S (family T) (d o)) (fun o => pb (d o))
  have hh := mix (e := fun o => Hit S (family T) det (d o)) (fun o => hb (d o))
  exact chain.trans (by linarith)

/-- Explicit challenge atom for p=2^31-1, retaining exhaustion rather
than conditioning on a successful sample. -/
def aQ : ℚ := 5444517880876220229045745149051146347265 / (2 : ℚ)^256

/-- Worst allocation of a total query budget: all queries after publication. -/
def numericBudget (q : ℕ) : ℚ :=
  (327022704349516 + (q : ℚ) * 25574312 * 9) / ((2 : ℚ)^256 - 1) +
    8 * (1088 * aQ)

theorem query_allocation (Q1 Q2 q : ℕ) (budget : Q1 + Q2 ≤ q) :
    (Q1 : ℚ) + Q2 * 9 ≤ (q : ℚ) * 9 := by
  have h : (Q1 : ℚ) + Q2 ≤ q := by exact_mod_cast budget
  have h0 : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg _
  linarith

/-- Every number in the specialization is explicit. The inventory equality
is a source-independent count, not an assertion that this program uses it. -/
theorem spec_shape_numeric (N P V M K Q1 Q2 : ℕ) (eps : ℚ)
    (inventory : N = PTOP.OracleBudget.nTotal) (slots : N = 25574312)
    (pair_capacity : P ≤ PTOP.OracleBudget.pairs)
    (leakage : V = 9) (carrier_size : M = 2^256 - 1)
    (attempts : K = 8) (stop_mass : eps = 1088 * aQ)
    (queries : Q1 + Q2 ≤ 2^127) :
    (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps <
      1 / (2 : ℚ)^100 := by
  have hp : (P : ℚ) ≤ 327022704349516 := by
    exact_mod_cast pair_capacity.trans_eq PTOP.OracleBudget.inventory.2.2.2.2
  have hq := query_allocation Q1 Q2 (2^127) queries
  have hd : (0 : ℚ) < (2 : ℚ)^256 - 1 := by norm_num
  have hc : ((2^256 - 1 : ℕ) : ℚ) = (2 : ℚ)^256 - 1 := by norm_num
  rw [slots, leakage, carrier_size, attempts, stop_mass, hc]
  have hle : (P : ℚ) / ((2 : ℚ)^256 - 1) +
      (Q1 : ℚ) * 25574312 / ((2 : ℚ)^256 - 1) +
      (Q2 : ℚ) * 25574312 * 9 / ((2 : ℚ)^256 - 1) + 8 * (1088 * aQ) ≤
      numericBudget (2^127) := by
    unfold numericBudget
    have hnum : (P : ℚ) + Q1 * 25574312 + Q2 * 25574312 * 9 ≤
        327022704349516 + ((2^127 : ℕ) : ℚ) * 25574312 * 9 := by linarith
    have hh := div_le_div_of_nonneg_right hnum hd.le
    linarith
  have small : numericBudget (2^127) < 1 / (2 : ℚ)^100 := by
    norm_num [numericBudget, aQ]
  exact hle.trans_lt small

theorem numericBudget_mono {q r : ℕ} (h : q ≤ r) : numericBudget q ≤ numericBudget r := by
  have hr : (q : ℚ) ≤ r := by exact_mod_cast h
  have hd : (0 : ℚ) < (2 : ℚ)^256 - 1 := by norm_num
  unfold numericBudget
  apply add_le_add _ (le_refl _)
  apply div_le_div_of_nonneg_right _ hd.le
  linarith

/-- The passing/failing powers refer to the uniform bound for every split
Q1+Q2≤q. The failing endpoint is attained by Q1=0, Q2=q and full pair capacity. -/
theorem largest_power :
    numericBudget (2^128) < 1 / (2 : ℚ)^100 ∧
    ∀ k : ℕ, 128 < k → ¬ numericBudget (2^k) < 1 / (2 : ℚ)^100 := by
  refine ⟨by norm_num [numericBudget, aQ], ?_⟩
  intro k hk hbad
  have hm := numericBudget_mono (Nat.pow_le_pow_right (by omega : 0 < 2)
    (by omega : 129 ≤ k))
  have hf : 1 / (2 : ℚ)^100 ≤ numericBudget (2^129) := by
    norm_num [numericBudget, aQ]
  linarith

#print axioms fresh_cache_read
#print axioms alias_bound
#print axioms spec_shape_bound
#print axioms spec_shape_numeric
#print axioms largest_power
end PTOP.SpecBoundPivot
