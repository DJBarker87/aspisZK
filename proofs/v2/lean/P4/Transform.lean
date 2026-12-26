import P4.Restoration
import P4.Paths

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO
open IOP

variable {P X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m

/-- The public relation can vary among submitted transcripts. -/
structure Submission (P X : Type) where
  A : Air F G
  air : Relation M F
  perm : IOP.Row ≃ IOP.Row
  w : Coins D m
  roots : Roots P X
  leaves : Leaves P
  messages : Messages M F G

variable (layout : Layout M F G P) (scan : Scan)
  (submit : Log P X → Submission D P X → Prop)

/-- Extraction consults the table at each root absorption, whereas
verification reads only the supplied leaves. -/
def win (l : Log P X) : Prop :=
  ∃ u, submit l u ∧ Paths D m u.w layout u.roots u.leaves l ∧
    Accept D u.A m (fill layout u.messages u.leaves) u.w ∧
    ¬ ∃ a, extract D m (fill layout u.messages (complete layout u.roots)) u.w
      scan u.perm u.air = some a ∧ Valid u.air a

variable (sample : Sampler (Game D Record.excluded) X)
  (book : Book (Game D Record.excluded) P X)

/-- Restoration applies before the verdict. -/
structure Restoration (C : Codes D) : Prop where
  recover : ∀ (l : Log P X) (u : Submission D P X), submit l u →
    Paths D Record.excluded u.w layout u.roots u.leaves l →
    Clean (fun _ _ _ => False) l →
    RowLayout D u.A u.perm u.air ∧ Registered D Record.excluded sample book l u.w u.A C
      (fill layout u.messages (complete layout u.roots))

theorem unmarked {bad : Fault P X} {l : Log P X} (ok : Clean bad l) :
      Clean (fun _ _ _ => False) l := by
  induction l with
  | nil => trivial
  | cons e l ih => exact ⟨ih ok.1,ok.2.1,id⟩

theorem extractable (C : Codes D) (restore : Restoration D layout submit sample book C)
    (l : Log P X) (ok : Clean (fault S sample book) l) : ¬win D layout scan submit l := by
  rintro ⟨u,hs,hp,ha,hx⟩
  obtain ⟨rows,reg⟩ := restore.recover l u hs hp (unmarked ok)
  have accept := replace D u.A m u.w layout u.messages u.roots u.leaves ok hp ha
  apply explained D m sample book l u.w u.A scan u.perm u.air C rows ok reg
  refine ⟨accept,?_⟩
  rintro ⟨_,a,_,h,v,_⟩
  exact hx ⟨a,h,v⟩

theorem per_stage (bch : BCH25_Theorem_4_6 G) (i : Test) (t : (S i).message) :
    prob (event ((S i).bad t)) ≤ cost i :=
  local_bound m D.e D.nodes bch card_f field_tower.2 Record.excluded_size D.e.injective i t

variable [Fintype X] [Nonempty X]

theorem transform (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * cost i ≤ ε) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => win D layout scan submit (RO.run policy Q [] w)) ≤ Q * ε + J Q :=
  budget _ (local_error S sample book b nonneg density (per_stage D bch) cap)
    policy Q _ (extractable D layout scan submit sample book C restore)

theorem exact_transform
    (submit' : Log P (Coins D m) → Submission D P (Coins D m) → Prop)
    (book' : Book S P (Coins D m))
    (C : Codes D) (restore : Restoration D layout submit' (exactDraw S) book' C)
    (bch : BCH25_Theorem_4_6 G) (policy : Policy P (Coins D m)) (Q : ℕ) :
    prob (event fun w => win D layout scan submit' (RO.run policy Q [] w)) ≤
      Q * readLimit + J Q :=
  transform D layout scan submit' (exactDraw S) book' C restore bch
    (fun _ => 1) (fun _ => zero_le_one) (exact_density S)
    (fun i => (one_mul _).le.trans (read_bound i)) policy Q

/-- The excess over the uniform trial term is separated out. -/
theorem biased_transform (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G) (δ : ℚ) (pos : 0 ≤ δ)
    (density : ∀ i, Density (sample i) (1 + δ)) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => win D layout scan submit (RO.run policy Q [] w)) ≤
      Q * R + J Q + Q * δ * R := by
  have h := add_nonneg zero_le_one pos
  exact (transform D layout scan submit sample book C restore bch
    (fun _ => 1 + δ) (fun _ => h) density (scaled h) policy Q).trans_eq (by ring)

#print axioms unmarked
#print axioms extractable
#print axioms per_stage
#print axioms transform
#print axioms exact_transform
#print axioms biased_transform
end V2.Sound.RO
