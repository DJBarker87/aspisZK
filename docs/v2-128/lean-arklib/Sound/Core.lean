import Sound.Copy

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

variable (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links E)

def EndpointLaw (v : Tuple E) :=
  let t := points D m w
  let f := trueAnswers D A m w v
  ∀ j, (v j).eval t.1 = (1+t.1^2)^512 * f 4 j ∧
    (v j).eval t.2.1 = (1+t.2.1^2)^512 * f 5 j ∧
    (v j).eval t.2.2 = (1+t.2.2^2)^512 * f 6 j

/-- Polynomial identities and registration in the strategy of Transcript.lean.
The strategy is fixed across tapes in the probability theorem. -/
structure Identities : Prop where
  oracles : Oracles D m T w p
  final : FinalTests D A m T w p
  opening : OpeningTests D A m T w p
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m T w p bits v
  copy : CopyTests D A m T w p layout

structure Solution (v : Tuple E) : Prop where
  member : listed D T v
  code : InCode D v
  samples : agreesOn D T (support D m T w) v
  folds : Backwards D m T w (support D m T w) (primal D m w v)
  base : ∃ a : Fin 27 → Row → B, ∀ j i, trace D v j i = D.b (a j i)
  pins : Pins D m T w v
  unique : ∀ u, listed D T u → Pins D m T w u → u = v
  answers : ∀ i j, discrepancy D A m T w v i j = 0
  rows : ValidRows D A m w v
  links : ∀ i, A.link (trace D v) i = 0

attribute [-instance] Fintype.decidablePiFintype in
theorem core (C : Codes D) (laws : Identities D A m T w p bits layout)
    (acc : Accept D A m T w) (outside : w ∉ modelFailure D m p) :
    ∃ v, Solution D A m T w v := by
  have safe := safe_of_outside D m w p outside
  have hit := sampled D A m T w p laws.oracles laws.final safe acc
  have enough : Enough D m w p := by
    by_contra hn
    apply outside
    unfold modelFailure
    rw [mem_union]
    right
    rw [occurs]
    exact ⟨hit,hn⟩
  obtain ⟨c,b⟩ := recover D m T w p C laws.oracles enough
  obtain ⟨v,hv,ag,eq⟩ := liftColumns D m T w p C laws.oracles enough b
  obtain ⟨hc,rfl⟩ := circle_member D A m T w p C laws.opening safe hv eq
  have correct := bindClaims D A m T w p C laws.opening laws.final safe acc hv hc b
  have pin : Pins D m T w v := by
    have ep := laws.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers D A m T w correct] at ep
    exact ep
  have rows := constraints D A m T w p safe acc (laws.semantic v hv hc) correct
  exact ⟨v,hv,hc,ag,b,base_descent D T C hv,pin,
    fun u hu pu => uniquePin D A m T w p laws.opening safe hu hv pu pin,correct,rows,
    copy_links D A m T w p laws.copy safe hv hc rows⟩

attribute [local irreducible] modelFailure rowEvent
attribute [-instance] Fintype.decidablePiFintype in
/-- A tape avoiding all fifteen row events meets the hypotheses of core. -/
theorem sound (C : Codes D) (laws : Identities D A m T w p bits layout)
    (acc : Accept D A m T w) (good : ∀ i, w ∉ rowEvent (Game D m) p i) :
    ∃ v, Solution D A m T w v := by
  apply core D A m T w p bits layout C laws acc
  intro bad
  have hg := (covered D m p) (x := w) bad
  unfold groups at hg
  rw [mem_biUnion] at hg
  obtain ⟨i,_,hi⟩ := hg
  exact good i hi

/-- This failure predicate mentions only the received symbols, code,
endpoints and constraints. It is independent of the accounting strategy. -/
def FalseAcceptance :=
  Accept D A m T w ∧ ¬ ∃ v, listed D T v ∧ InCode D v ∧ Pins D m T w v ∧
    ValidRows D A m w v ∧ ∀ i, A.link (trace D v) i = 0

theorem false_implies_failure (C : Codes D) (laws : Identities D A m T w p bits layout)
    (bad : FalseAcceptance D A m T w) : w ∈ modelFailure D m p := by
  by_contra h
  obtain ⟨v,s⟩ := core D A m T w p bits layout C laws bad.1 h
  exact bad.2 ⟨v,s.member,s.code,s.pins,s.rows,s.links⟩

theorem model_bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) : prob (modelFailure D m p) ≤ R ∧ R < unit133 :=
  ⟨(prob_mono (covered D m p)).trans
    (one_submission _ (transcript_rows m D.e D.nodes bch25_theorem_4_6 hf hg hm D.e.injective p)),
    (stark_terms .queries).2⟩

theorem bind_event {Ω : Type} [Fintype Ω] (P : Ω → Prop) (L : Finset Ω)
    (h : ∀ r, P r → r ∈ L) : prob (event P) ≤ prob L :=
  prob_mono (fun r hr => h r (occurs.mp hr))

theorem false_bound (P : Prover D m) (C : Codes D)
    (laws : ∀ r, Identities D A m (run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => FalseAcceptance D A m (run D m P r) r) ≤ R ∧
    R < unit133 := by
  have bound := model_bound D m p bch25_theorem_4_6 hf hg hm
  exact ⟨(bind_event (fun r => FalseAcceptance D A m (run D m P r) r) (modelFailure D m p)
    (fun r => false_implies_failure D A m (run D m P r) r p bits layout C (laws r))).trans
    bound.1,bound.2⟩

#print axioms core
#print axioms sound
#print axioms false_implies_failure
#print axioms false_bound
end V2.Sound.IOP
