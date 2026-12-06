import EndCertified

/-! Authored finite model. Public support may be a graph. Neither centre is
required to be linear, and no affinity in the whole seed is assumed. -/
noncomputable section
open scoped BigOperators
namespace PTOP.Triangular
open PTOP.SequentialFibre PTOP.EndCertified
attribute [local instance] Classical.propDecidable
variable {A B U V : Type*}
  [Fintype A] [DecidableEq A] [AddCommGroup A]
  [Fintype B] [DecidableEq B] [AddCommGroup B]
  [DecidableEq U] [AddCommGroup U] [DecidableEq V] [AddCommGroup V]

def coset (K : AddSubgroup A) (x : A) : Finset A :=
  Finset.univ.filter (fun a => a - x ∈ K)

def Inv (e : Finset (A × B)) (KA : AddSubgroup A) (KB : AddSubgroup B) : Prop :=
  ∃ b₀ : B, ∃ a₀ : B → A, ∀ a b,
    (a,b) ∈ e ↔ b - b₀ ∈ KB ∧ a - a₀ b ∈ KA

theorem initial : Inv (Finset.univ : Finset (A × B)) ⊤ ⊤ := by
  exact ⟨0, fun _ => 0, by simp⟩

theorem coset_card (K : AddSubgroup A) (x : A) :
    (coset K x).card = (coset K 0).card := by
  apply Finset.card_bij (fun a _ => a - x)
  · intro a ha; simpa [coset] using ha
  · intro a ha b hb he; exact (sub_left_inj).mp he
  · intro a ha
    refine ⟨a + x, ?_, by abel⟩
    simpa [coset] using ha

/-- Attainment from completeness at one centre and equality of directions. -/
theorem attain (K : AddSubgroup A) (L : A →+ V) (x : A) (c y z : V)
    (D : AddSubgroup V) (dir : K.map L = D)
    (hx : L x + c - z ∈ D) (hy : y - z ∈ D) :
    ∃ a, a - x ∈ K ∧ L a + c = y := by
  have hd : y - (L x + c) ∈ K.map L := by
    rw [dir]
    convert D.sub_mem hy hx using 1 <;> abel
  obtain ⟨d, hd, he⟩ := hd
  refine ⟨x + d, by simpa using hd, ?_⟩
  rw [map_add, he]
  abel

/-- Every attained affine fibre is a translated kernel, with exact count. -/
theorem affine_count (K : AddSubgroup A) (L : A →+ V) (x : A) (c y : V)
    (hit : ∃ a, a - x ∈ K ∧ L a + c = y) :
    ((coset K x).filter (fun a => L a + c = y)).card =
      (coset (K ⊓ L.ker) 0).card := by
  obtain ⟨a₁, ha₁, hy⟩ := hit
  have upd := affine_record_update K L {a | a - x ∈ K} x a₁ (y-c)
    (by intro a; rfl) ha₁ ((eq_sub_iff_add_eq).mpr hy)
  have he : (coset K x).filter (fun a => L a + c = y) =
      coset (K ⊓ L.ker) a₁ := by
    ext a
    simpa [coset, eq_sub_iff_add_eq] using upd a
  rw [he, coset_card]

/-- Public data: U is a coset; V(u) is a coset with common direction DV.
The graph u ↦ v₀(u) can be nonlinear. All data here may depend on history. -/
structure Record (e : Finset (A × B)) (KA : AddSubgroup A) (KB : AddSubgroup B)
    (s : Finset (U × V)) where
  M : B →+ U
  L : A →+ V
  c : U
  N : B → V
  u₀ : U
  v₀ : U → V
  DU : AddSubgroup U
  DV : AddSubgroup V
  support : ∀ u v, (u,v) ∈ s ↔ u-u₀ ∈ DU ∧ v-v₀ u ∈ DV
  bdir : KB.map M = DU
  adir : KA.map L = DV
  complete : ∀ a b, (a,b) ∈ e → (M b+c, L a+N b) ∈ s

def Record.value {e : Finset (A × B)} {KA : AddSubgroup A} {KB : AddSubgroup B}
    {s : Finset (U × V)} (r : Record e KA KB s) (p : A × B) : U × V :=
  (r.M p.2 + r.c, r.L p.1 + r.N p.2)

variable {e : Finset (A × B)} {KA : AddSubgroup A} {KB : AddSubgroup B}
  {s : Finset (U × V)}

/-- Exactly |KB ∩ ker M| times |KA ∩ ker L| for every supported pair. -/
theorem triangular_count (inv : Inv e KA KB) (r : Record e KA KB s)
    (y : U × V) (hy : y ∈ s) :
    (e.filter (fun p => r.value p = y)).card =
      (coset (KB ⊓ r.M.ker) 0).card * (coset (KA ⊓ r.L.ker) 0).card := by
  obtain ⟨b₀, a₀, hi⟩ := inv
  have base : (a₀ b₀,b₀) ∈ e := (hi _ _).mpr (by simp)
  have hc := (r.support _ _).mp (r.complete _ _ base)
  have hy' := (r.support _ _).mp hy
  have bhit := attain KB r.M b₀ r.c y.1 r.u₀ r.DU r.bdir hc.1 hy'.1
  have acount : ∀ b, b-b₀ ∈ KB → r.M b+r.c = y.1 →
      ((coset KA (a₀ b)).filter (fun a => r.L a+r.N b=y.2)).card =
        (coset (KA ⊓ r.L.ker) 0).card := by
    intro b hb hu
    have hh := (r.support _ _).mp (r.complete (a₀ b) b ((hi _ _).mpr ⟨hb, by simp⟩))
    rw [hu] at hh
    exact affine_count KA r.L (a₀ b) (r.N b) y.2
      (attain KA r.L (a₀ b) (r.N b) y.2 (r.v₀ y.1) r.DV r.adir hh.2 hy'.2)
  rw [card_slices]
  have slices : ∀ b, slice (e.filter (fun p => r.value p = y)) b =
      if b ∈ (coset KB b₀).filter (fun b => r.M b+r.c=y.1) then
        (coset KA (a₀ b)).filter (fun a => r.L a+r.N b=y.2) else ∅ := by
    intro b
    ext a
    simp only [Record.value]
    by_cases hb : b ∈ (coset KB b₀).filter (fun b => r.M b+r.c=y.1)
    · rw [if_pos hb]
      have hh : b-b₀ ∈ KB ∧ r.M b+r.c=y.1 := by simpa [coset] using hb
      simp [slice, coset, hi, hh.1, hh.2, Prod.ext_iff]
    · rw [if_neg hb]
      have hh : ¬ (b-b₀ ∈ KB ∧ r.M b+r.c=y.1) := by simpa [coset] using hb
      simp [slice, coset, hi, Prod.ext_iff]
      tauto
  simp_rw [slices]
  have counts : ∀ b, (if b ∈ (coset KB b₀).filter (fun b => r.M b+r.c=y.1) then
        (coset KA (a₀ b)).filter (fun a => r.L a+r.N b=y.2) else ∅).card =
      if b ∈ (coset KB b₀).filter (fun b => r.M b+r.c=y.1) then
        (coset (KA ⊓ r.L.ker) 0).card else 0 := by
    intro b
    split_ifs with hb
    · exact acount b (by simpa [coset] using (Finset.mem_filter.mp hb).1)
        (Finset.mem_filter.mp hb).2
    · rfl
  simp_rw [counts]
  simp only [Finset.sum_ite_mem, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, Finset.univ_inter]
  rw [affine_count KB r.M b₀ r.c y.1 bhit]

theorem triangular_balanced (inv : Inv e KA KB) (r : Record e KA KB s) :
    Balanced e r.value s := by
  apply balanced_of_equal
  · intro p hp; exact r.complete p.1 p.2 hp
  · intro y hy z hz
    rw [triangular_count inv r y hy, triangular_count inv r z hz]

/-- Supported observations retain ALL b in their M-fibre: no extra b filter
arises from v, since every old a-slice covers V(u). Centres may be nonlinear. -/
theorem triangular_update (inv : Inv e KA KB) (r : Record e KA KB s)
    (y : U × V) (hy : y ∈ s) :
    Inv (e.filter (fun p => r.value p = y)) (KA ⊓ r.L.ker) (KB ⊓ r.M.ker) := by
  obtain ⟨b₀, a₀, hi⟩ := inv
  have hc := (r.support _ _).mp
    (r.complete (a₀ b₀) b₀ ((hi _ _).mpr (by simp)))
  have hy' := (r.support _ _).mp hy
  obtain ⟨b₁, hb₁, hu₁⟩ := attain KB r.M b₀ r.c y.1 r.u₀ r.DU r.bdir hc.1 hy'.1
  have bupd := affine_record_update KB r.M {b | b-b₀ ∈ KB} b₀ b₁ (y.1-r.c)
    (by intro b; rfl) hb₁ ((eq_sub_iff_add_eq).mpr hu₁)
  have hit : ∀ b, b-b₁ ∈ KB ⊓ r.M.ker →
      ∃ a, a-a₀ b ∈ KA ∧ r.L a+r.N b=y.2 := by
    intro b hb
    have hb' := (bupd b).mpr hb
    have hu : r.M b+r.c=y.1 := (eq_sub_iff_add_eq).mp hb'.2
    have hh := (r.support _ _).mp
      (r.complete (a₀ b) b ((hi _ _).mpr ⟨hb'.1, by simp⟩))
    rw [hu] at hh
    exact attain KA r.L (a₀ b) (r.N b) y.2 (r.v₀ y.1) r.DV r.adir hh.2 hy'.2
  let a₁ : B → A := fun b => if hb : b-b₁ ∈ KB ⊓ r.M.ker then
    Classical.choose (hit b hb) else 0
  refine ⟨b₁, a₁, ?_⟩
  intro a b
  rw [Finset.mem_filter]
  change (((a,b) ∈ e ∧ (r.M b+r.c, r.L a+r.N b) = y) ↔ _)
  rw [hi]
  by_cases hb : b-b₁ ∈ KB ⊓ r.M.ker
  · have ha₁ : a₁ b-a₀ b ∈ KA ∧ r.L (a₁ b)+r.N b=y.2 := by
      dsimp only [a₁]
      rw [dif_pos hb]
      exact Classical.choose_spec (hit b hb)
    have aupd := affine_record_update KA r.L {a | a-a₀ b ∈ KA} (a₀ b) (a₁ b)
      (y.2-r.N b) (by intro a; rfl) ha₁.1 ((eq_sub_iff_add_eq).mpr ha₁.2)
    have hb' := (bupd b).mpr hb
    have hu := (eq_sub_iff_add_eq).mp hb'.2
    constructor
    · rintro ⟨⟨hb0, ha⟩, hv⟩
      exact ⟨hb, (aupd a).mp ⟨ha, (eq_sub_iff_add_eq).mpr (congrArg Prod.snd hv)⟩⟩
    · rintro ⟨_, ha⟩
      have hh := (aupd a).mpr ha
      exact ⟨⟨hb'.1, hh.1⟩, Prod.ext hu ((eq_sub_iff_add_eq).mp hh.2)⟩
  · have no : ¬ (b-b₀ ∈ KB ∧ r.M b+r.c=y.1) := by
      intro hh; apply hb; exact (bupd b).mp ⟨hh.1, (eq_sub_iff_add_eq).mpr hh.2⟩
    simp only [Prod.ext_iff, Prod.fst, Prod.snd]
    constructor
    · rintro ⟨⟨hb0, ha⟩, hu, hv⟩; exact (no ⟨hb0, hu⟩).elim
    · rintro ⟨hb, ha⟩; contradiction

/-- Public direction functions are shared by all witnesses. This interface
contains equations, completeness and directions; it contains no Inv or balance.
Only proper prefixes of passing complete histories will be required. -/
def Local {W : Type*} (step : List (U × V) → Step W (A × B) (U × V))
    (KA : List (U × V) → AddSubgroup A) (KB : List (U × V) → AddSubgroup B)
    (w : W) (h : List (U × V)) : Prop :=
  match step h with
  | .kernel _ => ∀ y, KA (y::h) = KA h ∧ KB (y::h) = KB h
  | .retry _ => ∀ y, KA (y::h) = ⊤ ∧ KB (y::h) = ⊤
  | .record f s => ∃ r : Record (consistent step w h) (KA h) (KB h) s,
      f w = r.value ∧ ∀ y, KA (y::h) = KA h ⊓ r.L.ker ∧ KB (y::h) = KB h ⊓ r.M.ker

variable {W : Type*}

theorem parent_nonzero (step : List (U × V) → Step W (A × B) (U × V))
    (w : W) (h : List (U × V)) (y : U × V) (hn : real step w (y::h) ≠ 0) :
    real step w h ≠ 0 := by
  intro hz
  apply hn
  cases hs : step h with
  | record f s => exact record_null step w h y f s hs hz
  | kernel k =>
    simpa [real, weight, consistent, hs, mul_assoc] using
      (congrArg (fun z : ℚ => k y * z) hz)
  | retry k =>
    change weight step w h * (consistent step w h).card = 0 at hz
    simp only [real, weight, consistent, hs]
    rw [hz, mul_zero, zero_div, zero_mul]

/-- The invariant is derived from its initial instance and record updates.
Null histories need no centre and are never normalized. -/
theorem path_inv (step : List (U × V) → Step W (A × B) (U × V))
    (KA : List (U × V) → AddSubgroup A) (KB : List (U × V) → AddSubgroup B)
    (w : W) (h : List (U × V))
    (init : Inv (Finset.univ : Finset (A × B)) (KA []) (KB []))
    (locals : ∀ p, p.IsSuffix h → p.length < h.length → Local step KA KB w p)
    (hn : real step w h ≠ 0) : Inv (consistent step w h) (KA h) (KB h) := by
  induction h with
  | nil => exact init
  | cons y h ih =>
    have old := ih (fun p hp hl => locals p (hp.trans (List.suffix_cons y h))
      (Nat.lt_trans hl (by simp))) (parent_nonzero step w h y hn)
    have loc := locals h (List.suffix_cons y h) (by simp)
    cases hs : step h with
    | kernel k =>
      have hh : ∀ y, KA (y::h) = KA h ∧ KB (y::h) = KB h := by
        simpa [Local, hs] using loc
      simpa [consistent, hs, (hh y).1, (hh y).2] using old
    | retry k =>
      have hh : ∀ y, KA (y::h) = ⊤ ∧ KB (y::h) = ⊤ := by
        simpa [Local, hs] using loc
      simpa [consistent, hs, (hh y).1, (hh y).2] using
        (initial : Inv (Finset.univ : Finset (A × B)) ⊤ ⊤)
    | record f s =>
      obtain ⟨r, he, hu⟩ : ∃ r : Record (consistent step w h) (KA h) (KB h) s,
          f w = r.value ∧ ∀ y, KA (y::h) = KA h ⊓ r.L.ker ∧ KB (y::h) = KB h ⊓ r.M.ker := by
        simpa [Local, hs] using loc
      have ne : (consistent step w (y::h)).Nonempty := by
        apply Finset.card_pos.mp
        by_contra hz
        have hc : (consistent step w (y::h)).card = 0 := Nat.eq_zero_of_not_pos hz
        exact hn (by simp [real, hc])
      obtain ⟨p, hp⟩ := ne
      have hp' : p ∈ consistent step w h ∧ r.value p = y := by
        simpa [consistent, hs, he] using hp
      have hy : y ∈ s := hp'.2 ▸ r.complete p.1 p.2 hp'.1
      have upd := triangular_update old r y hy
      simpa [consistent, hs, he, (hu y).1, (hu y).2] using upd

theorem end_condition (step : List (U × V) → Step W (A × B) (U × V))
    (KA : List (U × V) → AddSubgroup A) (KB : List (U × V) → AddSubgroup B)
    (init : Inv (Finset.univ : Finset (A × B)) (KA []) (KB []))
    (n : ℕ) (pass : (Fin n → U × V) → Prop)
    (locals : ∀ h, pass h → ∀ w p, p.IsSuffix (List.ofFn h) → p.length < n →
      Local step KA KB w p) : EndCondition step n pass := by
  intro h hh w p hp hl f s hs hr
  have hl' : p.length < n := by simpa using hl
  have inv := path_inv step KA KB w p init (fun q hq hlen =>
    locals h hh w q (hq.trans hp) (Nat.lt_trans hlen hl')) hr
  have loc := locals h hh w p hp hl'
  obtain ⟨r, he, hu⟩ : ∃ r : Record (consistent step w p) (KA p) (KB p) s,
      f w = r.value ∧ ∀ y, KA (y::p) = KA p ⊓ r.L.ker ∧ KB (y::p) = KB p ⊓ r.M.ker := by
    simpa [Local, hs] using loc
  rw [he]
  exact triangular_balanced inv r

section Composition
variable [Nonempty A] [Nonempty B] [Fintype U] [Fintype V]

theorem triangular_attempt (step : List (U × V) → Step W (A × B) (U × V))
    (KA : List (U × V) → AddSubgroup A) (KB : List (U × V) → AddSubgroup B)
    (init : Inv (Finset.univ : Finset (A × B)) (KA []) (KB []))
    (n : ℕ) (pass : (Fin n → U × V) → Prop) (lawful : AttemptKernel step)
    (locals : ∀ h, pass h → ∀ w p, p.IsSuffix (List.ofFn h) → p.length < n →
      Local step KA KB w p)
    (w₀ w₁ : W) (o : Option (Fin n → U × V)) :
    observation step n pass w₀ o = observation step n pass w₁ o :=
  observation_independent step lawful n pass (end_condition step KA KB init n pass locals) w₀ w₁ o

theorem triangular_retry (steps : ℕ → List (U × V) → Step W (A × B) (U × V))
    (KA : ℕ → List (U × V) → AddSubgroup A) (KB : ℕ → List (U × V) → AddSubgroup B)
    (init : ∀ k, Inv (Finset.univ : Finset (A × B)) (KA k []) (KB k []))
    (n : ℕ) (pass : ℕ → (Fin n → U × V) → Prop)
    (lawful : ∀ k, AttemptKernel (steps k))
    (locals : ∀ k h, pass k h → ∀ w p, p.IsSuffix (List.ofFn h) → p.length < n →
      Local (steps k) (KA k) (KB k) w p)
    (w₀ w₁ : W) (k fuel : ℕ) (v : RetryView (Fin n → U × V)) :
    retryMass (fun k => observation (steps k) n (pass k)) w₀ k fuel v =
      retryMass (fun k => observation (steps k) n (pass k)) w₁ k fuel v :=
  bounded_retry_observation steps n pass lawful
    (fun k => end_condition (steps k) (KA k) (KB k) (init k) n (pass k) (locals k)) w₀ w₁ k fuel v
end Composition

/-- Use twice, once for each block. Complete-stack surjectivity gives each
physical direction after earlier kernels. ι need not be onto its ambient type. -/
theorem stacked_direction {X : Type*} [AddCommGroup X] {n : ℕ} {D : Fin n → Type*}
    [∀ i, AddCommGroup (D i)] (P : A →+ ((i : Fin n) → D i))
    (full : Function.Surjective P) (j : Fin n) (ι : D j →+ X) :
    (prefixDirection P j.val).map (ι.comp ((Pi.evalAddMonoidHom D j).comp P)) =
      (⊤ : AddSubgroup (D j)).map ι := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨P a j, trivial, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, ha, he⟩ := fresh_onto P full j d
    exact ⟨a, ha, by change ι (P a j) = ι d; rw [he]⟩

/-- One full stack for each block supplies both rank fields of Record.
Remaining arguments are source equations, public support chart, and completeness. -/
def stacked_record {na nb : ℕ} {DA : Fin na → Type*} {DB : Fin nb → Type*}
    [∀ i, AddCommGroup (DA i)] [∀ i, AddCommGroup (DB i)]
    (PA : A →+ ((i : Fin na) → DA i)) (PB : B →+ ((i : Fin nb) → DB i))
    (ontoA : Function.Surjective PA) (ontoB : Function.Surjective PB)
    (ja : Fin na) (jb : Fin nb) (ia : DA ja →+ V) (ib : DB jb →+ U)
    (e : Finset (A × B)) (s : Finset (U × V)) (c : U) (N : B → V)
    (u₀ : U) (v₀ : U → V)
    (support : ∀ u v, (u,v) ∈ s ↔
      u-u₀ ∈ (⊤ : AddSubgroup (DB jb)).map ib ∧
      v-v₀ u ∈ (⊤ : AddSubgroup (DA ja)).map ia)
    (complete : ∀ a b, (a,b) ∈ e →
      (ib (PB b jb)+c, ia (PA a ja)+N b) ∈ s) :
    Record e (prefixDirection PA ja.val) (prefixDirection PB jb.val) s where
  M := ib.comp ((Pi.evalAddMonoidHom DB jb).comp PB)
  L := ia.comp ((Pi.evalAddMonoidHom DA ja).comp PA)
  c := c
  N := N
  u₀ := u₀
  v₀ := v₀
  DU := (⊤ : AddSubgroup (DB jb)).map ib
  DV := (⊤ : AddSubgroup (DA ja)).map ia
  support := support
  bdir := stacked_direction PB ontoB jb ib
  adir := stacked_direction PA ontoA ja ia
  complete := complete

#print axioms triangular_count
#print axioms triangular_balanced
#print axioms triangular_update
#print axioms path_inv
#print axioms end_condition
#print axioms triangular_attempt
#print axioms triangular_retry
#print axioms stacked_direction
#print axioms stacked_record
end PTOP.Triangular
