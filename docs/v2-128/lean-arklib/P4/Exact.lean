import Sound.Registered

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.Concrete

scoped instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

theorem finiteOrder {U : Type} {n : ℕ} (h : Nat.card U = p^n) :
    Finite U := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ prime_p.ne_zero)

scoped instance : Fintype F := @Fintype.ofFinite _ (finiteOrder card_f)
scoped instance : Fintype G := @Fintype.ofFinite _ (finiteOrder field_tower.2)

scoped instance : Nonempty (Outside Record.excluded) := by
  apply Fintype.card_pos_iff.mp
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Record.excluded_size,
    ← Nat.card_eq_fintype_card, card_f]
  exact Nat.sub_pos_of_lt (by
    simpa only [pow_one] using pow_lt_pow_right₀ prime_p.one_lt (by decide : 1 < 5))


attribute [-instance] Fintype.decidablePiFintype in
open IOP in
theorem exact_registered (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout)
    (bch : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  exact_fields D A (register D Record.excluded C P s) P scan perm air C rows
    (fun r => assemble D A Record.excluded r s bits layout P C (tables r)) bch

#print axioms finiteOrder
#print axioms exact_registered
end V2.Sound.Concrete
