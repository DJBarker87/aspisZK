import PrivacyGame

/-! Second pass, finite mathematics per publication. No change to PrivacyGame.
The off-alias law is a restricted JOINT law, with two explicit removed masses.
Pre independence is a product law of prover/tape projections, never an
observer-specific success bound. The last section isolates no-repeat lazy
sampling; intentional cached repeats require the extension described there. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PrivacyGame

def restrict {X : Type*} (w : X → ℚ) (bad : X → Prop) (x : X) : ℚ :=
  if bad x then 0 else w x

theorem restrict_nonneg {X : Type*} (w : X → ℚ) (bad : X → Prop)
    (hw : ∀ x, 0 ≤ w x) : ∀ x, 0 ≤ restrict w bad x := by
  intro x
  by_cases h : bad x <;> simp [restrict, h, hw x]

theorem mass_restrict {X : Type*} [Fintype X] (w : X → ℚ) (bad e : X → Prop) :
    mass (restrict w bad) e = mass w (fun x => e x ∧ ¬bad x) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hb : bad x <;> by_cases he : e x <;> simp [restrict, hb, he]

theorem remove_mass {X : Type*} [Fintype X] (w : X → ℚ) (bad e : X → Prop)
    (hw : ∀ x, 0 ≤ w x) :
    0 ≤ mass w e - mass (restrict w bad) e ∧
      mass w e - mass (restrict w bad) e ≤ mass w bad := by
  rw [mass_restrict]
  constructor
  · exact sub_nonneg.mpr (mass_mono w hw (fun _ h => h.1))
  · have h : mass w e ≤ mass w (fun x => e x ∧ ¬bad x) + mass w bad := by
      simp only [mass, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases hb : bad x <;> by_cases he : e x <;> simp [hb, he, hw x]
    linarith

theorem add_removed_masses {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℚ) (v : Y → ℚ) (bad : X → Prop) (badI : Y → Prop)
    (e : X → Prop) (f : Y → Prop) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (r : ℚ) (h : |mass (restrict w bad) e - mass (restrict v badI) f| ≤ r) :
    |mass w e - mass v f| ≤ r + mass w bad + mass v badI := by
  have hr := remove_mass w bad e hw
  have hi := remove_mass v badI f hv
  have hb := mass_nonneg w hw bad
  have hc := mass_nonneg v hv badI
  rw [abs_le] at h ⊢
  constructor <;> linarith

section OffAlias
variable {A B Pi C : Type*} [Fintype A] [Fintype B] [Fintype Pi] [Fintype C]

/-- The ideal bad event belongs to the PUBLIC ideal experiment. It has no
observer or witness argument. Existence of this exact restricted law is an
obligation, not a consequence of a publication marginal alone. -/
def OffAliasLaw (p : C → Prover A B Pi) (pub : Pi → ℚ)
    (det : Pi → A → Option B) (badI : IdealTape A B Pi → Prop) : Prop :=
  SameLaw (restrict realWeight (Alias p)) (splitPair p det)
    (restrict (idealWeight pub) badI) (idealPair det)

private theorem privacy_game_off_alias_at {Q : ℕ} (p : C → Prover A B Pi)
    (pub : Pi → ℚ) (hp : ∀ pi, 0 ≤ pub pi) (det : Pi → A → Option B)
    (badI : IdealTape A B Pi → Prop) (law : OffAliasLaw p pub det badI)
    (d : Observer A B Pi Q) :
    |mass realWeight (fun x => realOut d p x = true) -
      mass (idealWeight pub) (fun x => idealOut d det x = true)| ≤
    mass realWeight (Hit d p det) + mass realWeight (Pre d p det) +
      mass realWeight (Alias p) + mass (idealWeight pub) badI := by
  let w := restrict (realWeight (A := A) (B := B) (C := C)) (Alias p)
  let v := restrict (idealWeight pub) badI
  have hw0 : ∀ x : RealTape A B C, 0 ≤ realWeight x :=
    fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hv0 : ∀ x : IdealTape A B Pi, 0 ≤ idealWeight pub x :=
    fun x => mul_nonneg (hp x.1) (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hw := restrict_nonneg realWeight (Alias p) hw0
  have hv := restrict_nonneg (idealWeight pub) badI hv0
  let b : (Pi × (A → B)) → Prop := fun z =>
    touched d (table z.2) z.1 (preMarked d det z.1)
  let out : (Pi × (A → B)) → Prop := fun z =>
    d.output z.1 (trace d (table z.2) z.1 Q) = true
  let preI : IdealTape A B Pi → Prop := fun x =>
    touched d (idealTable d det x.1 x.2) x.1 (preMarked d det x.1)
  have hi (x : IdealTape A B Pi) : preI x ↔ b (idealPair det x) :=
    touched_invariant d _ _ _ _ (ideal_agrees d det x.1 x.2)
  have ht (x : IdealTape A B Pi) (hx : ¬preI x) :
      idealOut d det x = d.output x.1 (trace d (table (programmed det x.1 x.2)) x.1 Q) := by
    rw [idealOut, trace_off_touched d _ _ _ _ (ideal_agrees d det x.1 x.2) hx Q le_rfl]
  have hg : mass w (fun x => out (splitPair p det x) ∧ ¬b (splitPair p det x)) =
      mass v (fun x => idealOut d det x = true ∧ ¬preI x) := by
    rw [law_event law (fun z => out z ∧ ¬b z)]
    apply Finset.sum_congr rfl
    intro x _
    have he : (out (idealPair det x) ∧ ¬b (idealPair det x)) ↔
        (idealOut d det x = true ∧ ¬preI x) := by
      by_cases hx : preI x
      · simp [hx, (hi x).mp hx]
      · rw [ht x hx]
        exact and_congr Iff.rfl (not_congr (hi x).symm)
    simp only [he, v]
  have hb : mass w (fun x => b (splitPair p det x)) = mass v preI := by
    rw [law_event law b]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hi x, v]
  have hoff (x : RealTape A B C) (hx : ¬Hit d p det x) :
      (realOut d p x = true ↔ out (splitPair p det x)) := by
    have hh := congrArg Prod.snd (same_view_off_hit d (p x.2.1) det x.1 x.2.2 hx)
    dsimp only at hh
    change d.output ((p x.2.1).publish x.1) _ = true ↔
      d.output ((p x.2.1).publish x.1) _ = true
    dsimp only [splitPair]
    rw [hh]
  have bound := identical_until_bad w v hw hv
    (fun x => realOut d p x = true) (fun x => out (splitPair p det x))
    (fun x => idealOut d det x = true) (Hit d p det)
    (fun x => b (splitPair p det x)) preI hoff hg hb
  have hbad : mass w (fun x => Hit d p det x ∨ b (splitPair p det x)) ≤
      mass w (fun x => Hit d p det x ∨ Pre d p det x) := by
    apply mass_mono w hw
    intro x hx
    rcases hx with hh | hpre
    · exact Or.inl hh
    · by_cases hh : Hit d p det x
      · exact Or.inl hh
      · right
        rcases hpre with ⟨j, hj, hb⟩
        have he := trace_off_touched d (table x.1) (table (splitPair p det x).2)
          (splitPair p det x).1 (marked (hidden det (p x.2.1) x.1))
          (by
            intro a ha
            rcases a with ⟨k, a⟩
            cases a with
            | none => rfl
            | some a =>
              have hn : ¬hidden det (p x.2.1) x.1 a := fun hc => ha ⟨a, rfl, hc⟩
              simp [splitPair, table, OracleSplit.split, hn]) hh j (Nat.le_of_lt hj)
        dsimp only [splitPair] at he hb
        exact ⟨j, hj, by rw [← he] at hb; exact hb⟩
  have hr : mass w (fun x => Hit d p det x ∨ Pre d p det x) ≤
      mass realWeight (Hit d p det) + mass realWeight (Pre d p det) := by
    rw [mass_restrict]
    exact (mass_mono realWeight hw0 (fun _ h => h.1)).trans
      (mass_union realWeight hw0 _ _)
  exact add_removed_masses realWeight (idealWeight pub) (Alias p) badI _ _ hw0 hv0 _
    ((bound.trans hbad).trans hr)

/-- All randomized observers, with both removed masses explicit. The bounds
on those masses may be supplied afterwards, without altering this theorem. -/
theorem privacy_game_off_alias {W O : Type*} [Fintype O] {Q : ℕ}
    (family : W → C → Prover A B Pi) (valid : W → Prop)
    (pub : Pi → ℚ) (hp : ∀ pi, 0 ≤ pub pi) (det : Pi → A → Option B)
    (badI : IdealTape A B Pi → Prop)
    (law : ∀ w, valid w → OffAliasLaw (family w) pub det badI)
    (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o) :
    ∀ w, valid w → ∀ d : O → Observer A B Pi Q,
    |mass (productWeight ow realWeight) (fun z => realOut (d z.1) (family w) z.2 = true) -
      mass (productWeight ow (idealWeight pub)) (fun z => idealOut (d z.1) det z.2 = true)| ≤
    mass (productWeight ow realWeight) (fun z => Hit (d z.1) (family w) det z.2) +
    mass (productWeight ow realWeight) (fun z => Pre (d z.1) (family w) det z.2) +
    mass (productWeight ow realWeight) (fun z => Alias (family w) z.2) +
    mass (productWeight ow (idealWeight pub)) (fun z => badI z.2) := by
  intro w hw d
  simp only [mass_product]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, |ow o * mass realWeight (fun x => realOut (d o) (family w) x = true) -
        ow o * mass (idealWeight pub) (fun x => idealOut (d o) det x = true)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (how o)]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left
        (privacy_game_off_alias_at (family w) pub hp det badI (law w hw) (d o)) (how o)
end OffAlias

section PreCarriers
variable {A B Pi Coins R C : Type*}
    [Fintype A] [Fintype B] [Fintype Pi] [Fintype Coins] [Fintype R] [Fintype C]

/-- First-phase-only trace. It cannot inspect the publication. -/
def firstPast {Q : ℕ} (d : Observer A B Pi Q) (h : A → B) (j : ℕ) :=
  OracleSplit.answers (fun a : Option A => a.map h) d.before j

theorem first_prefix {Q : ℕ} (d : Observer A B Pi Q) (h : A → B) (pi : Pi)
    (j : ℕ) (hj : d.inFirst (trace d (table h) pi j) = true) :
    trace d (table h) pi j = firstPast d h j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : d.inFirst (trace d (table h) pi j) = true := by
      cases he : d.inFirst (trace d (table h) pi j)
      · have hc := d.firstClosed _ [table h (d.next pi (trace d (table h) pi j))] he
        change d.inFirst (trace d (table h) pi j ++
          [table h (d.next pi (trace d (table h) pi j))]) = true at hj
        rw [hc] at hj
        cases hj
      · rfl
    have ht := ih hp
    change trace d (table h) pi j ++ [table h (d.next pi (trace d (table h) pi j))] =
      firstPast d h j ++ [(d.before (firstPast d h j)).map h]
    simp only [Observer.next]
    rw [if_pos hp]
    simp only [table]
    rw [ht]

/-- All first-phase queried addresses, independent of pi. Optional slots and
repeated queries do not enlarge this set. Q1 below bounds its cardinality. -/
def firstReads {Q : ℕ} (d : Observer A B Pi Q) (h : A → B) : Finset A :=
  Finset.univ.filter (fun a => ∃ j < Q,
    d.inFirst (firstPast d h j) = true ∧ d.before (firstPast d h j) = some a)

theorem pre_in_firstReads {Q : ℕ} (d : Observer A B Pi Q)
    (p : Coins → Prover A B Pi) (det : Pi → A → Option B)
    (x : RealTape A B Coins) (hx : Pre d p det x) :
    ∃ a b, a ∈ firstReads d x.1 ∧ det ((p x.2.1).publish x.1) a = some b := by
  rcases hx with ⟨j, hj, hf, a, b, ha, hd⟩
  change d.inFirst (trace d (table x.1) ((p x.2.1).publish x.1) j) = true at hf
  have ht := first_prefix d x.1 ((p x.2.1).publish x.1) j hf
  refine ⟨a, b, ?_, hd⟩
  simp only [firstReads, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨j, hj, ?_, ?_⟩
  · simpa only [← ht] using hf
  · simpa only [Observer.next, hf, ↓reduceIte, ← ht] using ha

/-- Counting inverse images of a bounded query set, with no conditioning. -/
theorem carrier_queries [Nonempty C] (wr : R → ℚ) (hw : ∀ r, 0 ≤ wr r)
    (ht : ∑ r, wr r = 1) (enc : R → C → A)
    (hinj : ∀ r, Function.Injective (enc r)) (queries : R → Finset A)
    (Q1 : ℕ) (hq : ∀ r, (queries r).card ≤ Q1) :
    mass (fun z : R × C => wr z.1 / Fintype.card C)
      (fun z => enc z.1 z.2 ∈ queries z.1) ≤ (Q1 : ℚ) / Fintype.card C := by
  have hc : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have cnt (r : R) : (Finset.univ.filter (fun c => enc r c ∈ queries r)).card ≤ Q1 := by
    have he := Finset.card_le_card_of_injOn (enc r)
      (s := Finset.univ.filter (fun c => enc r c ∈ queries r)) (t := queries r)
      (by intro c h; exact (Finset.mem_filter.mp h).2)
      (by intro a _ b _ h; exact hinj r h)
    exact he.trans (hq r)
  calc
    _ = ∑ r, ((Finset.univ.filter (fun c => enc r c ∈ queries r)).card : ℚ) *
        (wr r / Fintype.card C) := by
      simp only [mass, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ r, (Q1 : ℚ) * (wr r / Fintype.card C) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt r) (div_nonneg (hw r) hc.le)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ht]
      ring

/-- Observer-free independence: each det-address carrier is uniform and
independent of Rest, which determines the entire prepublication oracle.
Every address in dom det is covered by at most Ndet sites. Predictable
addresses must be excluded from det. Q1 counts D1's distinct queries only;
D2 still has the unrestricted remaining Q-slot observer interface. -/
theorem pre_from_carriers [Nonempty C] {Q Ndet : ℕ}
    (p : Coins → Prover A B Pi) (det : Pi → A → Option B)
    (site : Fin Ndet → RealTape A B Coins → A)
    (cover : ∀ x a b, det ((p x.2.1).publish x.1) a = some b → ∃ n, site n x = a)
    (rest : Fin Ndet → RealTape A B Coins → R)
    (carrier : Fin Ndet → RealTape A B Coins → C)
    (wr : Fin Ndet → R → ℚ)
    (hw : ∀ n r, 0 ≤ wr n r) (ht : ∀ n, ∑ r, wr n r = 1)
    (independent : ∀ n, SameLaw realWeight (fun x => (rest n x, carrier n x))
      (fun z : R × C => wr n z.1 / Fintype.card C) id)
    (oracle : Fin Ndet → R → A → B)
    (oracle_rest : ∀ n x, x.1 = oracle n (rest n x))
    (enc : Fin Ndet → R → C → A) (hinj : ∀ n r, Function.Injective (enc n r))
    (address : ∀ n x, site n x = enc n (rest n x) (carrier n x)) :
    ∀ (d : Observer A B Pi Q) (Q1 : ℕ),
      (∀ h, (firstReads d h).card ≤ Q1) →
      mass realWeight (Pre d p det) ≤ (Q1 : ℚ) * Ndet / Fintype.card C := by
  classical
  intro d Q1 hq
  have hw0 : ∀ x : RealTape A B Coins, 0 ≤ realWeight x :=
    fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  let cell : Fin Ndet → RealTape A B Coins → Prop :=
    fun n x => site n x ∈ firstReads d x.1
  have bound (n : Fin Ndet) : mass realWeight (cell n) ≤ (Q1 : ℚ) / Fintype.card C := by
    have he : cell n = fun x => enc n (rest n x) (carrier n x) ∈
        firstReads d (oracle n (rest n x)) := by
      funext x
      simp only [cell, address n x, oracle_rest n x]
    rw [he, law_event (independent n) (fun z : R × C =>
      enc n z.1 z.2 ∈ firstReads d (oracle n z.1))]
    exact carrier_queries (wr n) (hw n) (ht n) (enc n) (hinj n)
      (fun r => firstReads d (oracle n r)) Q1 (fun r => hq _)
  have coverPre : ∀ x, Pre d p det x → ∃ n, cell n x := by
    intro x hx
    obtain ⟨a, b, ha, hb⟩ := pre_in_firstReads d p det x hx
    obtain ⟨n, hn⟩ := cover x a b hb
    exact ⟨n, by simpa only [cell, hn] using ha⟩
  have union : mass realWeight (fun x => ∃ n, cell n x) ≤
      ∑ n, mass realWeight (cell n) := by
    simp only [mass]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ∃ n, cell n x
    · have hex := hx
      obtain ⟨n, hn⟩ := hx
      rw [if_pos hex]
      exact (by simpa only [hn, ↓reduceIte] using
        (Finset.single_le_sum (f := fun i => @ite ℚ (cell i x) (Classical.propDecidable _) (realWeight x) 0)
          (fun i _ => by split_ifs <;> simp [hw0 x]) (Finset.mem_univ n)))
    · simp only [if_neg hx]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hw0 x])
  calc
    _ ≤ mass realWeight (fun x => ∃ n, cell n x) := mass_mono realWeight hw0 coverPre
    _ ≤ ∑ n, mass realWeight (cell n) := union
    _ ≤ ∑ _n : Fin Ndet, (Q1 : ℚ) / Fintype.card C := Finset.sum_le_sum (fun n _ => bound n)
    _ = _ := by simp; ring
end PreCarriers


section TapeNormalForm
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]

/-- Finite expectation, used only for symbolic counting. -/
def average {X : Type*} [Fintype X] (f : X → ℚ) : ℚ :=
  (∑ x, f x) / Fintype.card X

theorem average_const {X : Type*} [Fintype X] [Nonempty X] (c : ℚ) :
    average (fun _ : X => c) = c := by
  have hn : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, hn]

theorem average_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℚ) : average (fun x => f (e x)) = average f := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

theorem average_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℚ) :
    average f = average (fun x => average (fun y => f (x,y))) := by
  simp only [average, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [← Finset.sum_div]
  ring

theorem average_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℚ) :
    average (fun x => average (f x)) = average (fun y => average (fun x => f x y)) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

def tapeConsEquiv (n : ℕ) : (Fin (n+1) → B) ≃ B × (Fin n → B) where
  toFun t := (t 0, Fin.tail t)
  invFun z := Fin.cons z.1 z.2
  left_inv t := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  right_inv z := by rcases z with ⟨b,t⟩; simp

theorem average_tape_succ (n : ℕ) (f : (Fin (n+1) → B) → ℚ) :
    average f = average (fun b => average (fun t => f (Fin.cons b t))) := by
  rw [← average_equiv (tapeConsEquiv (B := B) n).symm f, average_prod]
  rfl

/-- Exchange one table entry with an independent answer. This is an actual
bijection of finite function tables, not an independence assumption. -/
def exchange (a : A) : ((A → B) × B) ≃ ((A → B) × B) where
  toFun z := (Function.update z.1 a z.2, z.1 a)
  invFun z := (Function.update z.1 a z.2, z.1 a)
  left_inv z := by
    rcases z with ⟨h,b⟩
    apply Prod.ext
    · funext x; by_cases hx : x = a <;> simp [hx]
    · simp
  right_inv z := by
    rcases z with ⟨h,b⟩
    apply Prod.ext
    · funext x; by_cases hx : x = a <;> simp [hx]
    · simp

theorem average_read (a : A) (f : B → (A → B) → ℚ)
    (off : ∀ b h v, f b (Function.update h a v) = f b h) :
    average (fun h => f (h a) h) = average (fun b => average (f b)) := by
  calc
    _ = average (fun z : (A → B) × B => f (z.1 a) z.1) := by
      rw [average_prod]
      simp only [average_const]
    _ = average (fun z : (A → B) × B => f z.2 (Function.update z.1 a z.2)) := by
      symm
      simpa [exchange] using
        average_equiv (exchange (B := B) a) (fun z : (A → B) × B => f (z.1 a) z.1)
    _ = average (fun z : (A → B) × B => f z.2 z.1) := by simp_rw [off]
    _ = _ := by rw [average_prod, average_comm]

/-- The oracle elsewhere, with read coordinates erased rather than assigned
an arbitrary default value. -/
def elsewhere (used : Finset A) (h : A → B) : A → Option B :=
  fun a => if a ∈ used then none else some (h a)

/-- Aborts at ANY repeated read. This restriction is deliberate: `distinct`
labels do not suffice for independent-coordinate tape answers. -/
def oracleWalk (next : List (Option B) → Option A) :
    ℕ → List (Option B) → Finset A → (A → B) →
      Option (List (Option B) × (A → Option B))
  | 0, past, used, h => some (past, elsewhere used h)
  | n+1, past, used, h => match next past with
    | none => oracleWalk next n (past ++ [none]) used h
    | some a => if a ∈ used then none else
        oracleWalk next n (past ++ [some (h a)]) (insert a used) h

/-- Independent uniform coordinates are consumed even at optional non-read
slots. They are ignored at such slots. There is no oracle in the answer rule. -/
def tapeWalk (next : List (Option B) → Option A) :
    (n : ℕ) → List (Option B) → Finset A → (Fin n → B) → (A → B) →
      Option (List (Option B) × (A → Option B))
  | 0, past, used, _, h => some (past, elsewhere used h)
  | n+1, past, used, t, h => match next past with
    | none => tapeWalk next n (past ++ [none]) used (Fin.tail t) h
    | some a => if a ∈ used then none else
        tapeWalk next n (past ++ [some (t 0)]) (insert a used) (Fin.tail t) h

theorem oracleWalk_off (next : List (Option B) → Option A) (n : ℕ)
    (past : List (Option B)) (used : Finset A) (h k : A → B)
    (agree : ∀ a, a ∉ used → h a = k a) :
    oracleWalk next n past used h = oracleWalk next n past used k := by
  induction n generalizing past used with
  | zero =>
    simp only [oracleWalk]
    congr 2
    funext a
    by_cases ha : a ∈ used <;> simp [elsewhere, ha, agree a]
  | succ n ih =>
    cases he : next past with
    | none => simp only [oracleWalk, he]; exact ih _ _ agree
    | some a =>
      by_cases ha : a ∈ used
      · simp [oracleWalk, he, ha]
      · simp only [oracleWalk, he, ha, ↓reduceIte, agree a ha]
        apply ih
        intro x hx
        exact agree x (fun hm => hx (Finset.mem_insert_of_mem hm))

/-- Symbolic deferred sampling, by induction on the slot count. `test` may
inspect the entire answer sequence and the oracle at ALL unread addresses.
The abort flag is included, so this also transports the no-repeat sub-law. -/
theorem tape_normal_form_expectation (next : List (Option B) → Option A)
    (n : ℕ) (past : List (Option B)) (used : Finset A)
    (test : Option (List (Option B) × (A → Option B)) → ℚ) :
    average (fun h => test (oracleWalk next n past used h)) =
      average (fun t : Fin n → B => average (fun h => test (tapeWalk next n past used t h))) := by
  induction n generalizing past used with
  | zero => simp only [oracleWalk, tapeWalk, average_const]
  | succ n ih =>
    rw [average_tape_succ]
    cases he : next past with
    | none =>
      simp only [oracleWalk, tapeWalk, he, Fin.tail_cons]
      rw [← ih]
      simp only [average_const]
    | some a =>
      by_cases ha : a ∈ used
      · simp only [oracleWalk, tapeWalk, he, ha, ↓reduceIte, average_const]
      · simp only [oracleWalk, tapeWalk, he, ha, ↓reduceIte, Fin.cons_zero, Fin.tail_cons]
        rw [average_read a (fun b h =>
          test (oracleWalk next n (past ++ [some b]) (insert a used) h))]
        · apply congrArg average
          funext b
          exact ih _ _
        · intro b h v
          apply congrArg test
          apply oracleWalk_off
          intro x hx
          have hxa : x ≠ a := fun he => hx (by simp [he])
          simp [hxa]

/-- No-repeat TAPE normal form, generic over the existing Prover. Joint law
includes publication, every executed answer, and the whole oracle elsewhere.
`none` marks an aborted repeated read; its complement is the requested
no-repeat sub-law. The tape and the elsewhere table are independently uniform. -/
theorem tape_normal_form {Pi : Type*} (p : Prover A B Pi) :
    SameLaw (uniform (X := A → B))
      (fun h => (oracleWalk p.next p.slots [] ∅ h).map
        (fun z => (p.output z.1, z.1, z.2)))
      (uniform (X := (Fin p.slots → B) × (A → B)))
      (fun z => (tapeWalk p.next p.slots [] ∅ z.1 z.2).map
        (fun z => (p.output z.1, z.1, z.2))) := by
  intro atom
  have h := tape_normal_form_expectation p.next p.slots [] ∅
    (fun x => if x.map (fun z => (p.output z.1, z.1, z.2)) = atom then 1 else 0)
  rw [← average_prod (fun z : (Fin p.slots → B) × (A → B) =>
    if (tapeWalk p.next p.slots [] ∅ z.1 z.2).map
      (fun z => (p.output z.1, z.1, z.2)) = atom then 1 else 0)] at h
  simp only [average] at h
  simp_rw [Finset.sum_div, ite_div, one_div, zero_div] at h
  simp only [mass, uniform, one_div]
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> split_ifs <;> rfl

/-- Any repeated read, unlike the selectively labelled Alias predicate. -/
def AnyRepeat {Pi : Type*} (p : Prover A B Pi) (h : A → B) : Prop :=
  ∃ j k a, j < k ∧ k < p.slots ∧
    p.next (p.past h j) = some a ∧ p.next (p.past h k) = some a

def readSet {Pi : Type*} (p : Prover A B Pi) (h : A → B) : ℕ → Finset A
  | 0 => ∅
  | j+1 => match p.next (p.past h j) with
    | none => readSet p h j
    | some a => insert a (readSet p h j)

theorem mem_readSet {Pi : Type*} (p : Prover A B Pi) (h : A → B) (n : ℕ) (a : A) :
    a ∈ readSet p h n ↔ ∃ j < n, p.next (p.past h j) = some a := by
  induction n with
  | zero => simp [readSet]
  | succ n ih =>
    rw [readSet]
    cases he : p.next (p.past h n) with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨j,hj,h⟩; exact ⟨j, Nat.lt_succ_of_lt hj,h⟩
      · rintro ⟨j,hj,h⟩
        have hjn : j < n := by
          by_contra hn
          have : j = n := by omega
          subst j
          simp [he] at h
        exact ⟨j,hjn,h⟩
    | some b =>
      rw [Finset.mem_insert, ih]
      constructor
      · rintro (hab | ⟨j,hj,h⟩)
        · exact ⟨n, Nat.lt_succ_self n, by simpa [hab] using he⟩
        · exact ⟨j,Nat.lt_succ_of_lt hj,h⟩
      · rintro ⟨j,hj,h⟩
        by_cases hjn : j < n
        · exact Or.inr ⟨j,hjn,h⟩
        · have : j = n := by omega
          subst j
          exact Or.inl (Option.some.inj (h.symm.trans he))

/-- Connect the new forward recursion to the EXISTING answers recursion.
No semantics of Prover are postulated at this interface. -/
theorem oracleWalk_answers {Pi : Type*} (p : Prover A B Pi) (h : A → B)
    (off : ¬AnyRepeat p h) (n j : ℕ) (hj : j+n ≤ p.slots) :
    oracleWalk p.next n (p.past h j) (readSet p h j) h =
      some (p.past h (j+n), elsewhere (readSet p h (j+n)) h) := by
  induction n generalizing j with
  | zero => simp [oracleWalk]
  | succ n ih =>
    have hk : j+1+n ≤ p.slots := by omega
    have ht : j+(n+1) = (j+1)+n := by omega
    rw [ht]
    cases he : p.next (p.past h j) with
    | none =>
      have hp : p.past h (j+1) = p.past h j ++ [none] := by
        change p.past h j ++ [(p.next (p.past h j)).map h] = _
        simp only [he, Option.map_none, Option.map_some]
      have hs : readSet p h (j+1) = readSet p h j := by simp [readSet, he]
      simpa only [oracleWalk, he, ← hp, ← hs] using ih (j+1) hk
    | some a =>
      have ha : a ∉ readSet p h j := by
        intro hm
        obtain ⟨k,hk,heq⟩ := (mem_readSet p h j a).mp hm
        exact off ⟨k,j,a,hk,by omega,heq,he⟩
      have hp : p.past h (j+1) = p.past h j ++ [some (h a)] := by
        change p.past h j ++ [(p.next (p.past h j)).map h] = _
        simp only [he, Option.map_none, Option.map_some]
      have hs : readSet p h (j+1) = insert a (readSet p h j) := by simp [readSet, he]
      simpa only [oracleWalk, he, ha, ↓reduceIte, ← hp, ← hs] using ih (j+1) hk

/-- In particular the real side of tape_normal_form is the actual existing
publication and answers, with H restricted to the complement of all reads. -/
theorem normal_form_real_off_repeat {Pi : Type*} (p : Prover A B Pi) (h : A → B)
    (off : ¬AnyRepeat p h) :
    (oracleWalk p.next p.slots [] ∅ h).map (fun z => (p.output z.1, z.1, z.2)) =
      some (p.publish h, p.past h p.slots, elsewhere (readSet p h p.slots) h) := by
  have ht := oracleWalk_answers p h off p.slots 0 (by omega)
  simpa only [Nat.zero_add, Prover.past, OracleSplit.answers, readSet, Option.map_some,
    Prover.publish] using congrArg (Option.map (fun z => (p.output z.1, z.1, z.2))) ht

/-- The abort flag is exactly the all-repeat event, rather than just an
arbitrary failure flag introduced by the normal-form proof. -/
theorem oracleWalk_repeat {Pi : Type*} (p : Prover A B Pi) (h : A → B)
    (n j : ℕ) (collision : ∃ k a, j ≤ k ∧ k < j+n ∧
      a ∈ readSet p h k ∧ p.next (p.past h k) = some a) :
    oracleWalk p.next n (p.past h j) (readSet p h j) h = none := by
  induction n generalizing j with
  | zero => obtain ⟨k,a,hk,hn,_⟩ := collision; omega
  | succ n ih =>
    cases he : p.next (p.past h j) with
    | none =>
      have hp : p.past h (j+1) = p.past h j ++ [none] := by
        change p.past h j ++ [(p.next (p.past h j)).map h] = _
        simp only [he, Option.map_none]
      have hs : readSet p h (j+1) = readSet p h j := by simp [readSet, he]
      have hc : ∃ k a, j+1 ≤ k ∧ k < j+1+n ∧
          a ∈ readSet p h k ∧ p.next (p.past h k) = some a := by
        obtain ⟨k,a,hk,hn,hm,hr⟩ := collision
        have hne : k ≠ j := by intro hk; subst k; simp [he] at hr
        exact ⟨k,a,by omega,by omega,hm,hr⟩
      simpa only [oracleWalk, he, ← hp, ← hs] using ih (j+1) hc
    | some a =>
      by_cases ha : a ∈ readSet p h j
      · simp [oracleWalk, he, ha]
      · have hp : p.past h (j+1) = p.past h j ++ [some (h a)] := by
          change p.past h j ++ [(p.next (p.past h j)).map h] = _
          simp only [he, Option.map_some]
        have hs : readSet p h (j+1) = insert a (readSet p h j) := by simp [readSet, he]
        have hc : ∃ k b, j+1 ≤ k ∧ k < j+1+n ∧
            b ∈ readSet p h k ∧ p.next (p.past h k) = some b := by
          obtain ⟨k,b,hk,hn,hm,hr⟩ := collision
          have hne : k ≠ j := by
            intro hk
            subst k
            have hb : b = a := Option.some.inj (hr.symm.trans he)
            exact ha (hb ▸ hm)
          exact ⟨k,b,by omega,by omega,hm,hr⟩
        simpa only [oracleWalk, he, ha, ↓reduceIte, ← hp, ← hs] using ih (j+1) hc

theorem normal_form_abort_iff {Pi : Type*} (p : Prover A B Pi) (h : A → B) :
    oracleWalk p.next p.slots [] ∅ h = none ↔ AnyRepeat p h := by
  constructor
  · intro hn
    by_contra off
    have hs := oracleWalk_answers p h off p.slots 0 (by omega)
    simp only [Nat.zero_add, Prover.past, OracleSplit.answers, readSet] at hs
    rw [hn] at hs
    cases hs
  · rintro ⟨j,k,a,hjk,hk,hj,ha⟩
    have hm : a ∈ readSet p h k := (mem_readSet p h k a).mpr ⟨j,hjk,hj⟩
    simpa only [Nat.zero_add, Prover.past, OracleSplit.answers, readSet] using
      oracleWalk_repeat p h p.slots 0 ⟨k,a,Nat.zero_le k,by simpa using hk,hm,ha⟩

/-- Precise next-step semantics: on a repeated read use the earlier cached
answer, ignoring this slot's tape coordinate; fresh reads use t 0. This
function is oracle-free and supports the intentional attempt-frame reread. -/
def cachedTapeState (next : List (Option B) → Option A) :
    (n : ℕ) → List (Option B) → (A → Option B) → (Fin n → B) →
      List (Option B) × (A → Option B)
  | 0, past, cache, _ => (past, cache)
  | n+1, past, cache, t => match next past with
    | none => cachedTapeState next n (past ++ [none]) cache (Fin.tail t)
    | some a =>
        let b := (cache a).getD (t 0)
        cachedTapeState next n (past ++ [some b])
          (Function.update cache a (some b)) (Fin.tail t)

/-- Exact next theorem to establish, NOT a theorem or a premise used above.
No all-repeat exclusion: the joint output includes the complete answer list,
so any labelled-alias flag computed from it can subsequently be transported.
Coins can be fixed and then averaged. -/
def CachedNormalFormNext {Pi : Type*} (p : Prover A B Pi) : Prop :=
  SameLaw (uniform (X := A → B))
    (fun h => (p.publish h, p.past h p.slots,
      elsewhere (readSet p h p.slots) h))
    (uniform (X := (Fin p.slots → B) × (A → B)))
    (fun z =>
      let run := cachedTapeState p.next p.slots [] (fun _ => none) z.1
      (p.output run.1, run.1, fun a => if (run.2 a).isSome then none else some (z.2 a)))

end TapeNormalForm

/-! The proposed blind_from_tape implication is false without coverage of
PROGRAMMED addresses by the read inventory. This tiny counterexample has a
normalized public T1, and its read-slot T2 is vacuous, but it programs one
unread bit. No theorem named blind_from_tape is asserted for these premises. -/
namespace TapeObstruction

def zeroReads : Prover Unit Bool Unit where
  slots := 0
  next := fun _ => none
  output := fun _ => ()
  distinct := fun _ _ => False

def unreadDet (_ : Unit) (_ : Unit) : Option Bool := some false

theorem t1 : SameLaw (uniform (X := Fin 0 → Bool))
    (fun _ => zeroReads.output []) (uniform (X := Unit)) id := by
  intro u
  cases u
  simp [SameLaw, mass, uniform, zeroReads]

theorem read_slot_t2 : ∀ h a, zeroReads.reads h a →
    unreadDet (zeroReads.publish h) a = some (h a) := by
  intro h a ⟨j,hj,_⟩
  change j < 0 at hj
  omega

theorem not_blind : ¬BlindLaw (fun _ : Unit => zeroReads) uniform unreadDet := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  intro hl
  have he := law_event hl (fun z : Unit × (Unit → Bool) => z.2 () = true)
  have hi : mass (idealWeight (uniform (X := Unit)))
      (fun y => (idealPair unreadDet y).2 () = true) = 0 := by
    simp [mass, idealPair, programmed, unreadDet]
  rw [hi] at he
  let x : RealTape Unit Bool Unit := (fun _ => true, (), fun _ => false)
  have hx : (splitPair (fun _ : Unit => zeroReads) unreadDet x).2 () = true := by
    simp [splitPair, hidden, Prover.reads, zeroReads, OracleSplit.split, x]
  have lower : realWeight x ≤ mass realWeight
      (fun y => (splitPair (fun _ : Unit => zeroReads) unreadDet y).2 () = true) := by
    have hh := Finset.single_le_sum
      (f := fun y : RealTape Unit Bool Unit =>
        @ite ℚ ((splitPair (fun _ : Unit => zeroReads) unreadDet y).2 () = true)
          (Classical.propDecidable _) (realWeight y) 0)
      (fun y _ => by split_ifs <;> simp [realWeight, uniform]) (Finset.mem_univ x)
    simpa only [hx, ↓reduceIte, mass] using hh
  have positive : (0 : ℚ) < realWeight x := by
    unfold realWeight uniform
    exact div_pos zero_lt_one (by exact_mod_cast Fintype.card_pos)
  linarith

end TapeObstruction

#print axioms privacy_game_off_alias
#print axioms pre_from_carriers
#print axioms tape_normal_form
#print axioms normal_form_real_off_repeat
#print axioms normal_form_abort_iff
#print axioms TapeObstruction.not_blind
end PTOP.PrivacyGame
