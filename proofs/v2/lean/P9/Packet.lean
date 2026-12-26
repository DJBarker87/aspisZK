import P9.Rounds
import P6.Payload

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP IOP.Sequential Polynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

abbrev Body := Test → ℕ → Bytes
def readF (x : Bytes) (i : ℕ) : F :=
  Payload.quinticBasis.symm fun k => (Payload.word x (20*i+4*k.val) : M)
def readG (x : Bytes) (i : ℕ) : G :=
  Payload.limbs.symm fun j k => (Payload.word x (40*i+20*j.val+4*k.val) : M)

def foldRound (x : Bytes) (b : G) : Short G 6 :=
  ⟨ofFn 7 (fun j => if j.val < 4 then readG x j.val
    else if j.val = 4 then b/4-readG x 0 else readG x (j.val-1)),
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)⟩

def sem (x : Bytes) := skip (d := 26) fun j => readF x j.val
def quad (x : Bytes) := skip (d := 1) fun j => readG x j.val
def readAnswers (x y : Bytes) : Answers F := fun i j =>
  if i.val < 4 then readF x (30*i.val+j.val)
  else readF y (30*(i.val-4)+j.val)

variable (D : Geometry M F G)
local notation "m" => Record.excluded

/-- Read history in units of absorptions. A sequence contributes a separate
payload and a separate prior challenge for each of its rounds. -/
structure Packet where
  body : Body
  leaves : Leaves Bytes
  w : Coins D Record.excluded

variable (layout : Layout M F G Bytes) (a : Packet D)

def firstClaim : G :=
  (combined (fun i => batch (a.w .affineBatch : Coeff G)
    (fun j => D.e (readAnswers (a.body .ood 0) (a.body .affineBatch 0) i j))) (readG (a.body .kappa 0) 0)).eval (D.e (a.w .kappa))

def firstPoly := foldRound (a.body .fold₀ 0) (firstClaim D a)
def secondPoly := foldRound ((a.body .fold₁ 0).drop 32)
  ((firstPoly D a).val.eval (a.w .fold₀ : G))

def startLast : G :=
  readG (a.body .finalBatch 0) 0 + D.e (a.w .finalBatch) * readG (a.body .finalBatch 0) 1

def messages : Messages M F G where
  base x := (layout.c1 (a.leaves.first x.1) x.2).1
  mask x := (layout.c1 (a.leaves.first x.1) x.2).2
  helpers x := layout.c2 (a.leaves.second x.1) x.2
  total := readF (a.body .eta 0) 0
  semantic := sent (fun j => sem (a.body .masked j.val)) (a.w .masked) (readF (a.body .eta 0) 0)
  answers := readAnswers (a.body .ood 0) (a.body .affineBatch 0)
  inactive := readG (a.body .kappa 0) 0
  first := firstPoly D a
  V x := layout.fold (a.leaves.folded x.1) x.2
  second := secondPoly D a
  final := Payload.decode (a.body .queries 0)
  certificate := sent (fun j => quad (a.body .finalRounds j.val)) (lastPoint D m a.w) (startLast D a)

def upto (i : Test) (k : ℕ) (j : Test) (n : ℕ) :=
  j.ctorIdx < i.ctorIdx ∨ j = i ∧ n ≤ k

/-- The prefix ends at the current absorption, before its answer. -/
structure Agrees (i : Test) (k : ℕ) (b : Packet D) : Prop where
  body : ∀ j n, upto i k j n → a.body j n = b.body j n
  first : a.leaves.first = b.leaves.first
  second : Test.theta.ctorIdx ≤ i.ctorIdx → a.leaves.second = b.leaves.second
  folded : Test.fold₁.ctorIdx ≤ i.ctorIdx → a.leaves.folded = b.leaves.folded
  past : ∀ j, j.ctorIdx < i.ctorIdx → a.w j = b.w j
  masked : i = .masked → ∀ j : Fin 10, j.val < k →
    (a.w .masked : Fin 10 → F) j = (b.w .masked : Fin 10 → F) j
  last : i = .finalRounds → ∀ j : Fin 6, j.val < k →
    (a.w .finalRounds : Fin 6 → F) j = (b.w .finalRounds : Fin 6 → F) j

variable {D a} {b : Packet D}

theorem semPrefix (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (messages D layout a).semantic i = (messages D layout b).semantic i :=
  by
    simp only [messages]
    apply IOP.Sequential.causal
    · rw [h.body .eta 0 (.inl (by decide))]
    · intro j hj
      exact congrArg sem (h.body _ _ (.inr ⟨rfl,hj⟩))
    · exact h.masked rfl

theorem lastPrefix (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (messages D layout a).certificate i = (messages D layout b).certificate i := by
  simp only [messages]
  apply IOP.Sequential.causal
  · unfold startLast
    rw [h.body .finalBatch 0 (.inl (by decide)),h.past .finalBatch (by decide)]
  · intro j hj
    exact congrArg quad (h.body _ _ (.inr ⟨rfl,hj⟩))
  · intro j hj
    exact congrArg D.e (h.last rfl j hj)

theorem prefixEq {n : ℕ} (i : Fin n) (r s : Fin n → F)
    (eq : ∀ j < i, r j = s j) : prefixAt i r = prefixAt i s := by
  funext j
  by_cases lt : j < i
  · simp only [prefixAt,Sound.earlier,dif_pos lt]
    exact eq j lt
  · simp only [prefixAt,Sound.earlier,dif_neg lt]

#print axioms semPrefix
#print axioms lastPrefix
#print axioms prefixEq
end V2.Sound.RO.Exchange.Strict.Sequential
