import Sound.Failure
import Sound.ListCaps
import Mathlib.Algebra.Polynomial.OfFn

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

abbrev Lane := Fin 4
abbrev Col := Fin 30
abbrev Tail := Fin 64
abbrev Mid := Tail × Lane
abbrev Row := Mid × Lane
abbrev Block (I K : Type) := I × Lane → K
abbrev Tuple (E : Type) [Field E] := Col → E[X]
abbrev Trace (E : Type) := Col → Row → E
abbrev Answers (E : Type) := Fin 7 → Col → E
abbrev Short (K : Type) [Field K] (d : ℕ) := {f : K[X] // f.natDegree ≤ d}

variable {B E K I : Type} [Field B] [Field E] [Field K]

def dot [Fintype I] (u v : I → K) := ∑ i, u i * v i

def batch {V : Type} [AddCommMonoid V] [Module K V] (g : Coeff K) (v : Col → V) : V :=
  v 0 + ∑ j, g j • v j.succ

def fold (a : K) (u : Block I K) (i : I) :=
  ∑ j : Lane, a ^ j.val * u (i,j)

def dual (a : K) (w : Block I K) (i : I) :=
  (w (i,0) + a * w (i,3) + a^2 * w (i,2) + a^3 * w (i,1)) / 4

def boundary (p : K[X]) := p.eval 0 + p.eval 1

/-- Each sent polynomial includes the reconstructed coefficient. -/
structure Chain {n : ℕ} (s : Fin (n+1) → K[X]) (r : Fin (n+1) → K)
    (start finish : K) : Prop where
  first : boundary (s 0) = start
  step : ∀ i : Fin n, boundary (s i.succ) = (s i.castSucc).eval (r i.castSucc)
  last : (s (Fin.last n)).eval (r (Fin.last n)) = finish

/-- A fibre transform acts on four symbols at a time. Circle symbols in this
model include the rational denominator factor, absorbed into the inverse. -/
structure Basis (I K : Type) [Field K] where
  poly : (I → K) →ₗ[K] K[X]

structure Geometry (B E K : Type) [Field B] [Field E] [Field K] where
  b : B →+* E
  e : E →+* K
  t : Circle → B
  nodes : Nodes K
  circle : Basis Row K
  line : Basis Mid K
  last : Basis Tail K
  inv₀ : Line₁ → (Lane → K) ≃ (Lane → K)
  inv₁ : Line₂ → (Lane → K) ≃ (Lane → K)
  read : E[X] → Row → E
  baseRead : B[X] → Row → B
  parity : K[X] →ₗ[K] K

variable (D : Geometry B E K)

def channels {J : Type} (inv : J → (Lane → K) ≃ (Lane → K))
    (W : J × Lane → K) (j : Lane) (i : J) := inv i (fun k => W (i,k)) j

abbrev Challenges (E : Type) := (E × E) × E × E

/-- The public statement is a parameter of the row equations and selectors. -/
structure Air (E K : Type) [Field E] [Field K] where
  terminal : Challenges E → E → (Fin 10 → E) → E → E → (Fin 10 → E) →
    (Fin 4 → Col → E) → E
  weight : (Fin 10 → E) → Triple E → Fin 7 → Row → K
  inactive : Row → K
  finalEval : (Tail → K) → (Fin 6 → K) → K
  queryWeight : Line₂ → Tail → K
  rows : Challenges E → Trace E → Row → Fin 33 → E
  sums : Trace E → Fin 4 → E
  maskTotal : Trace E → E
  link : (Fin 27 → Row → E) → Fin 133 → E[X]

variable (A : Air E K) (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]

abbrev Game := stage m D.e D.nodes
abbrev Coins := Tape (Game D m)

/-- Full IOP messages in absorption order. The 27 base symbols and D belong
to C1, the other two symbols to C2. Indices 0 to 3 are semantic claims. -/
structure Messages (B E K : Type) [Field E] [Field K] where
  base : Circle → Fin 27 → B
  mask : Circle → E
  helpers : Circle → Fin 2 → E
  total : E
  semantic : Fin 10 → Short E 27
  answers : Answers E
  inactive : K
  first : Short K 6
  V : Line₁ → K
  second : Short K 6
  final : Tail → K
  certificate : Fin 6 → Short K 2

variable (T : Messages B E K) (w : Coins D m)

def word (i : Circle) (j : Col) : E :=
  if h : j.val < 27 then D.b (T.base i ⟨j.val,h⟩)
  else if k : j.val < 29 then T.helpers i ⟨j.val - 27, by omega⟩ else T.mask i

def points : Triple E :=
  let o : Triple (Outside m) := w .ood
  (o.1.val,o.2.1.val,o.2.2.val)

def Bword (i : Circle) : K :=
  batch (w .affineBatch : Coeff K) (fun j => D.e (word D T i j))

def U := channels D.inv₀ (Bword D m T w)
def Vchan := channels D.inv₁ T.V

def left (i : Line₁) := mix (U D m T w) (show K from w .fold₀) i - T.V i
def rightValue (i : Line₁) := mix (Vchan D T) (show K from w .fold₁) i.1
def right (i : Line₁) := rightValue D m T w i - (D.last.poly T.final).eval (D.nodes.z i.1)
def support := univ.filter fun i => left D m T w i = 0 ∧ right D m T w i = 0

/-- A fixed enumeration of the sampled set. -/
def enumSet {J : Type} [Fintype J] (q : ↥((univ : Finset J).powersetCard 21)) : Fin 21 ≃ ↥q.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe q.val).trans (mem_powersetCard.mp q.property).2)).symm

def order (q : Sample) := enumSet (J := Line₁) q

def index (i : Fin 21) := (order (w .queries) i).val
def residual (v : Line₁ → K) := ofFn 21 (fun i => v (index D m w i))
def rho := D.e (w .residual)
def query (i : Tail) := (residual D m w (fun u => A.queryWeight u.1 i)).eval (rho D m w)

def combined (v : Fin 7 → K) (c : K) := ofFn 8 (Fin.cons c v)
def weights (i : Row) :=
  (combined (fun j => A.weight (w .masked) (points D m w) j i) (A.inactive i)).eval (D.e (w .kappa))
def claimPoly :=
  combined (fun j => batch (w .affineBatch : Coeff K) (fun c => D.e (T.answers j c))) T.inactive
def claim := (claimPoly D m T w).eval (D.e (w .kappa))
def firstOut := T.first.val.eval (show K from w .fold₀)
def secondOut := T.second.val.eval (show K from w .fold₁)
def folded := dual (show K from w .fold₁) (dual (show K from w .fold₀) (weights D A m w))
def queryClaim := (residual D m w (rightValue D m T w)).eval (rho D m w)
def lastWeight := folded D A m w + D.e (w .finalBatch) • query D A m w
def lastClaim := secondOut D m T w + D.e (w .finalBatch) * queryClaim D m T w
def lastPoint (i : Fin 6) := D.e ((w .finalRounds : Fin 6 → E) i)

def terminal (v : Answers E) :=
  A.terminal (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) (w .masked)
    (fun i => v (Fin.castLE (by decide : 4 ≤ 7) i))

def foldIn (p : K[X]) := 4 * (p.coeff 0 + p.coeff 4)

/-- The verifier only reads the sampled fibres. The second residual enters
the last sumcheck through its weighted query claim. -/
structure Accept : Prop where
  semantic : Chain (fun i => (T.semantic i).val) (w .masked) T.total (terminal D A m w T.answers)
  distinct : let o := points D m w
             o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2
  first : foldIn T.first.val = claim D m T w
  second : foldIn T.second.val = firstOut D m T w
  check : (residual D m w (left D m T w)).eval (rho D m w) = 0
  final : Chain (fun i => (T.certificate i).val) (lastPoint D m w) (lastClaim D m T w)
    (A.finalEval T.final (lastPoint D m w) * A.finalEval (lastWeight D A m w) (lastPoint D m w))

/-- Prover access to the tape ends just before each indicated draw. -/
structure Prover where
  base : Circle → Fin 27 → B
  mask : Circle → E
  helpers : History (Game D m) .theta → Circle → Fin 2 → E
  total : History (Game D m) .eta → E
  semantic : History (Game D m) .masked → Fin 10 → (Fin 10 → E) → Short E 27
  claims : History (Game D m) .ood → Fin 4 → Col → E
  endpoints : History (Game D m) .affineBatch → Fin 3 → Col → E
  inactive : History (Game D m) .kappa → K
  first : History (Game D m) .fold₀ → Short K 6
  V : History (Game D m) .fold₁ → Line₁ → K
  second : History (Game D m) .fold₁ → Short K 6
  final : History (Game D m) .queries → Tail → K
  certificate : History (Game D m) .finalRounds → Fin 6 → (Fin 6 → E) → Short K 2

def run (P : Prover D m) (r : Coins D m) : Messages B E K where
  base := P.base
  mask := P.mask
  helpers := P.helpers (before _ .theta r)
  total := P.total (before _ .eta r)
  semantic i := P.semantic (before _ .masked r) i (prefixAt i (r .masked))
  answers j := if h : j.val < 4 then P.claims (before _ .ood r) ⟨j.val,h⟩
    else P.endpoints (before _ .affineBatch r) ⟨j.val-4,by omega⟩
  inactive := P.inactive (before _ .kappa r)
  first := P.first (before _ .fold₀ r)
  V := P.V (before _ .fold₁ r)
  second := P.second (before _ .fold₁ r)
  final := P.final (before _ .queries r)
  certificate i := P.certificate (before _ .finalRounds r) i (prefixAt i (r .finalRounds))

theorem reads_sample (i : Line₁) :
    i ∈ (w .queries : Sample).val ↔ ∃ j, index D m w j = i := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (order (w .queries)).surjective ⟨i,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (order (w .queries) j).property

#print axioms reads_sample
#print axioms Accept
#print axioms run
end V2.Sound.IOP
