import Sound.Failure
import Sound.ListCaps
import Sound.Quintic

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound.Record

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

private theorem finite_of_order {A : Type} {n : ℕ} (h : Nat.card A = p^n) :
    Finite A := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ prime_p.ne_zero)

local instance : Fintype F := @Fintype.ofFinite _ (finite_of_order card_f)
local instance : Fintype G := @Fintype.ofFinite _ (finite_of_order field_tower.2)

def excluded : Finset F := univ.image (algebraMap M F)

theorem excluded_size : excluded.card = p := by
  rw [excluded, card_image_of_injective _ (algebraMap M F).injective, card_univ, ZMod.card]

local instance : Nonempty (Outside excluded) := by
  apply Fintype.card_pos_iff.mp
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_coe, excluded_size,
    ← Nat.card_eq_fintype_card, card_f]
  exact Nat.sub_pos_of_lt (by
    simpa only [pow_one] using pow_lt_pow_right₀ prime_p.one_lt (by decide : 1 < 5))

structure Domain where
  circle : Circle → F
  line₁ : Line₁ → G
  line₂ : Line₂ → G
  distinct : Function.Injective circle
  first : Function.Injective line₁
  second : Function.Injective line₂

variable (D : Domain)

def nodes : Nodes G :=
  ⟨fun i => algebraMap F G (D.circle i), D.line₁, D.line₂,
    (algebraMap F G).injective.comp D.distinct, D.first, D.second⟩

def protocol := stage excluded (algebraMap F G) (nodes D)

/-- At the OOD stage the input is the word fixed before the triple,
with no list cardinality or probability premise. -/
structure Prover where
  word : History (protocol D) .ood → Circle → Fin 30 → F
  moves : ∀ i, i ≠ Test.ood → History (protocol D) i → (protocol D i).message

variable (P : Prover D)

def strategy : Strategy (protocol D) := by
  intro i
  by_cases hi : i = Test.ood
  · subst i
    exact fun h => (circle_candidates _ D.distinct (P.word h)).choose
  · exact P.moves i hi

theorem all_candidates (h : History (protocol D) .ood) :
    let t : Candidates F := strategy D P .ood h
    ↑t.list = matching D.circle (P.word h) 1024 101951 := by
  exact (circle_candidates _ D.distinct (P.word h)).choose_spec

theorem bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 G) :
    prob (failure excluded (algebraMap F G) (nodes D) (strategy D P)) ≤ R ∧ R < unit133 :=
  transcript _ _ _ _ bch25_theorem_4_6 card_f field_tower.2 excluded_size
    (algebraMap F G).injective

#print axioms excluded_size
#print axioms all_candidates
#print axioms bound
end V2.Sound.Record
