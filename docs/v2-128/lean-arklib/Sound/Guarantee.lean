import Sound.Count
import Sound.Record

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

section Generic
variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

variable (scan : Scan) (perm : Row ≃ Row) (air : Relation B E)

/-- An acceptance must have a unique pinned tuple, correct claims, and a
valid trace extracted from the same tuple. None of the event tables enter
this predicate. -/
def Unexplained :=
  Accept D A m T w ∧ ¬ ∃ v a, Solution D A m T w v ∧
    extract D m T w scan perm air = some a ∧ Valid air a ∧
      ∀ j i, D.b (a j i) = trace D v j (perm i)

theorem inclusion {bits layout} (C : Codes D) (rows : RowLayout D A perm air)
    (laws : Identities D A m T w p bits layout)
    (bad : Unexplained D A m T w scan perm air) : w ∈ modelFailure D m p := by
  by_contra h
  obtain ⟨v,hv⟩ := core D A m T w p bits layout C laws bad.1 h
  obtain ⟨a,ha⟩ := extract_solution D A m T w scan perm air C rows hv
  exact bad.2 ⟨v,a,hv,ha⟩

theorem no_witness (acc : Accept D A m T w) (empty : ¬ ∃ a, Valid air a) :
    Unexplained D A m T w scan perm air := by
  refine ⟨acc,?_⟩
  rintro ⟨_,a,_,_,ha,_⟩
  exact empty ⟨a,ha⟩

attribute [local irreducible] modelFailure

theorem guarantee (P : Prover D m) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (laws : ∀ r, Identities D A m (run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133 := by
  have bound := model_bound D m p bch25_theorem_4_6 hf hg hm
  exact ⟨(bind_event (fun r => Unexplained D A m (run D m P r) r scan perm air) (modelFailure D m p)
    (fun r => inclusion D A m (run D m P r) r p scan perm air C rows (laws r))).trans
    bound.1,bound.2⟩

end Generic

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

private theorem finiteOrder {U : Type} {n : ℕ} (h : Nat.card U = p^n) :
    Finite U := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ prime_p.ne_zero)

local instance : Fintype F := @Fintype.ofFinite _ (finiteOrder card_f)
local instance : Fintype G := @Fintype.ofFinite _ (finiteOrder field_tower.2)

local instance : Nonempty (Outside Record.excluded) := by
  apply Fintype.card_pos_iff.mp
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Record.excluded_size,
    ← Nat.card_eq_fintype_card, card_f]
  exact Nat.sub_pos_of_lt (by
    simpa only [pow_one] using pow_lt_pow_right₀ prime_p.one_lt (by decide : 1 < 5))

/-- V2 fields with the base subfield excluded at all three OOD draws.
BCH+25, Theorem 4.6, ECCC TR25-169, pp. 28–29, as in Query.lean. -/
theorem exact_fields (D : Geometry M F G) (A : Air F G)
    (p : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : Row ≃ Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (laws : ∀ r, Identities D A Record.excluded (run D Record.excluded P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  guarantee D A Record.excluded p scan perm air P C rows laws bch25_theorem_4_6
    card_f field_tower.2 Record.excluded_size

#print axioms inclusion
#print axioms no_witness
#print axioms exact_fields
end V2.Sound.IOP
