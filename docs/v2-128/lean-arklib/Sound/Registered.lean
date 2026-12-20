import Sound.Prefixes

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

variable (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links E)

/-- The remaining premises concern the bounded polynomial tables and
the equations for the public functionals, partial sums and copy helpers. -/
structure Tables : Prop where
  final : FinalTests D A m T w p
  parity : ∀ v, listed D T v → DirectionTest (msg D m w p .affineBatch) (γ D m w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m w p .affineBatch) (γ D m w) (discrepancy D A m T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .kappa : Polys K 469 7) (claimPoly D m T w - truePoly D A m w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₀ : Fold Line₁ K).discrepancy (firstError D A m T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₁ : Fold Line₂ K).discrepancy (secondError D A m T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m T w p bits v
  copy : CopyTests D A m T w p layout

variable (P : Prover D m) (C : Codes D)

theorem assemble (t : Tables D A m (run D m P w) w p bits layout) :
    Identities D A m (run D m P w) w (register D m C P p) bits layout := by
  refine ⟨actual_oracles D m w C P p,?_,?_,t.endpoint,?_,?_⟩
  · obtain ⟨a,b,c,d⟩ := t.final
    exact ⟨a,b,c,d⟩
  · exact ⟨t.parity,t.values,t.kappa,t.first,t.second,
      fun v h => (full_candidates D m w C P p v).mpr h⟩
  · intro v hv hc
    obtain ⟨a,b,c,d,e,f⟩ := t.semantic v hv hc
    exact ⟨a,b,c,d,e,f⟩
  · obtain ⟨a,b,c,d⟩ := t.copy
    exact ⟨a,b,c,d⟩

variable (scan : Scan) (perm : Row ≃ Row) (air : Relation B E)

attribute [local irreducible] modelFailure

theorem registered_inclusion (rows : RowLayout D A perm air)
    (tables : Tables D A m (run D m P w) w p bits layout)
    (bad : FalseAcceptance D A m (run D m P w) w ∨
      Unexplained D A m (run D m P w) w scan perm air) :
    w ∈ modelFailure D m (register D m C P p) := by
  have laws := assemble D A m w p bits layout P C tables
  refine bad.elim (fun h => ?_) (fun h => ?_)
  · exact false_implies_failure D A m (run D m P w) w (register D m C P p)
      bits layout C laws h
  · exact inclusion D A m (run D m P w) w (register D m C P p) scan perm air C rows laws h

include C in
theorem registered_bound (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A m (run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133 :=
  guarantee D A m (register D m C P p) scan perm air P C rows
    (fun r => assemble D A m r p bits layout P C (tables r)) bch25_theorem_4_6 hf hg hm

#print axioms registered_inclusion
#print axioms assemble
#print axioms registered_bound
end V2.Sound.IOP
