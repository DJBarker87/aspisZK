import BCH.Bridge
import P4.Exact

open Polynomial Finset
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Sound.Record

/-- `V2.Sound.Record.bound` with `BCH25_Theorem_4_6 G` discharged from ArkLib. -/
theorem bound_discharged (D : Domain) (P : Prover D) :
    prob (failure excluded (algebraMap F G) (nodes D) (strategy D P)) ≤ R ∧ R < unit133 :=
  bound D P (bch25_theorem_4_6_proved G)

#print axioms bound_discharged

end V2.Sound.Record

namespace V2.Sound.IOP

section Generic

variable {B E K : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K]
variable (p : Strategy (Game D m))
variable (scan : Scan) (perm : Row ≃ Row) (air : Relation B E)

/-- `V2.Sound.IOP.guarantee` with `BCH25_Theorem_4_6 K` discharged from ArkLib. -/
theorem guarantee_discharged (P : Prover D m) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (laws : ∀ r, Identities D A m (run D m P r) r p bits layout)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  guarantee D A m p scan perm air P C rows laws (bch25_theorem_4_6_proved K) hf hg hm

/-- `V2.Sound.IOP.registered_bound` with `BCH25_Theorem_4_6 K` discharged from ArkLib. -/
theorem registered_bound_discharged (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links E)
    (P : Prover D m) (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A m (run D m P r) r p bits layout)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  registered_bound D A m p bits layout P C scan perm air rows tables
    (bch25_theorem_4_6_proved K) hf hg hm

end Generic

/-- `V2.Sound.IOP.exact_fields` with `BCH25_Theorem_4_6 G` discharged from ArkLib. -/
theorem exact_fields_discharged (D : Geometry M F G) (A : Air F G)
    (p : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : Row ≃ Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (laws : ∀ r, Identities D A Record.excluded (run D Record.excluded P r) r p bits layout) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  exact_fields D A p P scan perm air C rows laws (bch25_theorem_4_6_proved G)

#print axioms guarantee_discharged
#print axioms registered_bound_discharged
#print axioms exact_fields_discharged

end V2.Sound.IOP

namespace V2.Sound.Concrete

attribute [-instance] Fintype.decidablePiFintype in
open IOP in
/-- `V2.Sound.Concrete.exact_registered` with `BCH25_Theorem_4_6 G` discharged from ArkLib. -/
theorem exact_registered_discharged (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  exact_registered D A s P scan perm air C rows tables (bch25_theorem_4_6_proved G)

#print axioms exact_registered_discharged

end V2.Sound.Concrete
