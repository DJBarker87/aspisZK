import P5.Recovery

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP

variable {X : Type}

def recordedAt (i : Test) (path : List (Cell X)) :=
  path.find? fun c => match c.key with
    | .ask j 0 _ _ _ => decide (i = j)
    | _ => false

def fromRoot (layout : Layout M F G Bytes) (path : List (Cell X)) (i : Test)
    (bits : List Bool) :=
  match recordedAt i path with
  | some c =>
    match c.key with
    | .ask _ _ _ _ root => read c.pre root bits layout.zero
    | _ => layout.zero
  | none => layout.zero

variable (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (layout : Layout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)

def coin (path : List (Cell X)) (i : Test) : (S i).coins :=
  ((recordedAt i path).bind (fun c => pick i c.answer.2)).getD (Classical.arbitrary _)

def zeroPoly (K : Type) [Field K] (d : ℕ) : Short K d := ⟨0,by simp⟩

/-- Read the three frozen trees at their own absorption times. At
the query draw the current payload contains all 64 final coefficients.
The remaining message fields are unused in registration. -/
def folded (pre : Log Bytes X) (key : Key Bytes) (path : List (Cell X)) (bits : List Bool) :=
  match key with
  | .ask .fold₁ 0 _ _ root => read pre root bits layout.zero
  | _ => fromRoot layout path .fold₁ bits

def partialMessages (pre : Log Bytes X) (key : Key Bytes) (path : List (Cell X)) (final : Tail → G) : Messages M F G where
  base x := (layout.c1 (fromRoot layout path .copy (layout.path x.1)) x.2).1
  mask x := (layout.c1 (fromRoot layout path .copy (layout.path x.1)) x.2).2
  helpers x := layout.c2 (fromRoot layout path .theta (layout.path x.1)) x.2
  V x := layout.fold (folded layout pre key path (layout.foldedPath x.1)) x.2
  final := final
  total := 0
  semantic _ := zeroPoly _ _
  answers := 0
  inactive := 0
  first := zeroPoly _ _
  second := zeroPoly _ _
  certificate _ := zeroPoly _ _

abbrev Auxiliary (X : Type) := Log Bytes X → List (Cell X) → Key Bytes → ∀ i, (S i).message

def readPrefix (decode : Bytes → Tail → G) (aux : Auxiliary D X) : Reader D X :=
  fun pre path key => {
    T := partialMessages layout pre key path (decode ((serial key).drop 38))
    w := coin D pick path
    auxiliary := aux pre path key }

variable (e : Fin orderF ≃ F)
local notation "R₀" => Raw (v2 e)

theorem payment (user : User) (order : Scan)
    (packing : Packing (v2 e) S) (decode : Bytes → Tail → G) (aux : Auxiliary D R₀)
    (C : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ)
    (valid : Log Bytes R₀ → Submission D Bytes R₀ → Prop) (E : Exchange.Trace → Prop)
    (algebra : ∀ log u b, valid log u →
      Paths D Record.excluded u.w layout u.roots u.leaves log →
      Clean (fun _ _ _ => False) log →
      let sample := grouped (v2 e) S packing
      let reader := readPrefix D layout sample decode aux
      Decoded D sample reader b log (completed D layout u) u.w →
      RowLayout D u.A u.perm u.air ∧ ∃ bits perm,
        Tables D u.A Record.excluded (completed D layout u) u.w (combine D reader b) bits perm)
    (transfer : ∀ t l, Lift e user Q t l → Clean (fun _ _ _ => False) l → E t →
      let sample := grouped (v2 e) S packing
      let reader := readPrefix D layout sample decode aux
      win D layout order (parsed D sample reader layout valid) l) :
    prob (event fun y => E (byteRun user Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  let sample := grouped (v2 e) S packing
  let reader := readPrefix D layout sample decode aux
  exact ⟨transportWin e user D packing (book D C reader) layout order _ C
    (restoration D sample reader C layout valid algebra) bch Q E transfer,
    factor_small,factor_read⟩

#print axioms payment
end V2.Sound.RO.Exchange
