import P4.Draw
import P4.Merkle
import P4.Exact

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO
open IOP

variable {B E K P X : Type} [Field B] [Field E] [Field K] [Fintype E] [Fintype K]
  (D : Geometry B E K) (m : Finset E) [Nonempty (Outside m)]
  (sample : Sampler (Game D m) X) (book : Book (Game D m) P X)
  (l : Log P X) (w : Coins D m) (s : Strategy (Game D m))

local notation "S" => Game D m

/-- Only the earlier table and the absorbed key enter book. -/
def Logged (i : Test) (n : ℕ) (t : (S i).message) (y : (S i).coins) :=
  ∃ pre p d r a, At l pre (.ask i n p d r) a ∧
    sample i a.2 = some y ∧ book pre (.ask i n p d r) i = t

theorem clean_draw (ok : Clean (fault S sample book) l)
    {i n t y} (call : Logged D m sample book l i n t y) : ¬(S i).bad t y := by
  obtain ⟨pre,p,d,r,a,h,hs,rfl⟩ := call
  intro hb
  exact (prior_clean ok h).2 ⟨y,hs,hb⟩

/-- For the two interactive sumchecks only the current coordinate and
the polynomials at the current prefix have to agree. Other coordinates
of the oracle response are independent unused padding. -/
structure Restored : Prop where
  block : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    Logged D m sample book l i 0 (play S s i w) (w i)
  semantic : ∀ j : Fin 10, ∃ (t : Rounds E) (y : Fin 10 → E),
    Logged D m sample book l .masked j.val t y ∧ y j = (w .masked : Fin 10 → E) j ∧
    t.sent j (prefixAt j y) = (play S s .masked w : Rounds E).sent j (prefixAt j (w .masked)) ∧
    ∀ u, t.truth j u (prefixAt j y) =
      (play S s .masked w : Rounds E).truth j u (prefixAt j (w .masked))
  last : ∀ j : Fin 6, ∃ (t : Sequence E K 6 1 2) (y : Fin 6 → E),
    Logged D m sample book l .finalRounds j.val t y ∧
    y j = (w .finalRounds : Fin 6 → E) j ∧ t j (prefixAt j y) =
      (play S s .finalRounds w : Sequence E K 6 1 2) j (prefixAt j (w .finalRounds))

attribute [local irreducible] modelFailure rowEvent

attribute [-instance] Fintype.decidablePiFintype in
theorem outside (ok : Clean (fault S sample book) l)
    (h : Restored D m sample book l w s) : ∀ i, w ∉ rowEvent S s i := by
  intro i hi
  unfold rowEvent at hi
  rw [occurs] at hi
  by_cases a : i = .masked
  · subst i
    obtain ⟨j,u,ne,eq⟩ := hi
    obtain ⟨t,y,call,coin,sent,truth⟩ := h.semantic j
    apply clean_draw D m sample book l ok call
    change wrong t y
    refine ⟨j,u,?_⟩
    dsimp only
    rw [sent,truth,coin]
    exact ⟨ne,eq⟩
  by_cases b : i = .finalRounds
  · subst i
    obtain ⟨j,cancelled⟩ := hi
    obtain ⟨t,y,call,coin,poly⟩ := h.last j
    apply clean_draw D m sample book l ok call
    change erased D.e t y
    exact ⟨j,by rw [poly,coin]; exact cancelled⟩
  exact clean_draw D m sample book l ok (h.block i a b) hi

variable (A : Air E K) (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation B E)

/-- A deterministic restoration certificate for a submitted transcript.
The tables need agree only on this transcript. The same book is used on
all branches and all submissions. -/
def Registered (C : Codes D) (T : Messages B E K) :=
  ∃ (prover : Prover D m) (p : Strategy S), ∃ bits layout,
    T = IOP.run D m prover w ∧ Tables D A m T w p bits layout ∧
    Restored D m sample book l w (register D m C prover p)

theorem explained (C : Codes D) (rows : RowLayout D A perm air)
    (ok : Clean (fault S sample book) l) {T : Messages B E K}
    (h : Registered D m sample book l w A C T) :
    ¬ Unexplained D A m T w scan perm air := by
  obtain ⟨prover,p,bits,layout,rfl,tables,h⟩ := h
  rintro ⟨acc,fail⟩
  have laws := assemble D A m w p bits layout prover C tables
  obtain ⟨v,hv⟩ := IOP.sound D A m _ w _ bits layout C laws acc (outside D m sample book l w _ ok h)
  obtain ⟨a,ha⟩ := extract_solution D A m _ w scan perm air C rows hv
  exact fail ⟨v,a,hv,ha⟩

#print axioms clean_draw
#print axioms outside
#print axioms explained
end V2.Sound.RO
