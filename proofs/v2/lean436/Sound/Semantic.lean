import Sound.Binding

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

abbrev Bits := Fin 10 → Bool

/-- Eliminate bits in increasing order. Each step replaces both entries of
a pair by the value of their affine interpolation at the next coordinate. -/
def contract (r : Fin 10 → E) (f : Bits → E) : ℕ → Bits → E
  | 0 => f
  | n+1 => fun x => if h : n < 10 then
      let j : Fin 10 := ⟨n,h⟩
      let a := contract r f n (Function.update x j false)
      let b := contract r f n (Function.update x j true)
      a + (b - a) * r j
    else 0

theorem tail_eq (r : Fin 10 → E) (f : Bits → E) (n : ℕ) (x y : Bits)
    (h : ∀ j : Fin 10, n ≤ j.val → x j = y j) : contract r f n x = contract r f n y := by
  induction n generalizing x y with
  | zero => rw [show x = y from funext fun j => h j (Nat.zero_le _)]
  | succ n ih =>
    simp only [contract]
    split
    · rename_i hn
      have e (b : Bool) : contract r f n (Function.update x ⟨n,hn⟩ b) =
          contract r f n (Function.update y ⟨n,hn⟩ b) := by
        apply ih
        intro j hj
        by_cases he : j = ⟨n,hn⟩
        · rw [he,Function.update_self,Function.update_self]
        rw [Function.update_of_ne he,Function.update_of_ne he]
        exact h j (Nat.lt_of_le_of_ne hj (fun e => he (Fin.ext e.symm)))
      rw [e,e]
    · rfl

def erasePoly (r : Fin 10 → E) (f : Bits → E) (i : Fin 10) (x : Bits) :=
  let a := contract r f i.val (Function.update x i false)
  let b := contract r f i.val (Function.update x i true)
  C a + C (b-a) * X

def ChecksRow {n d : ℕ} (s : Polys E n d) (f : I → E[X]) :=
  (∃ i, f i ≠ 0) → ∃ i, f i ≠ 0 ∧ Recorded s (f i)

theorem allZero {n d : ℕ} {s : Polys E n d} {f : I → E[X]} {x : E}
    (safe : ¬ cancel s x) (check : ChecksRow s f) (h : ∀ i, (f i).eval x = 0) :
    ∀ i, f i = 0 := by
  intro i
  by_contra bad
  obtain ⟨j,ne,reg⟩ := check ⟨i,bad⟩
  exact ne (keep safe reg (h j))

theorem uncontract [Fintype E] {r : Fin 10 → E} {f : Bits → E} {s : Sequence E E 10 469 1}
    (safe : ¬ erased id s r) (test : ∀ i, ChecksRow (s i (prefixAt i r)) (erasePoly r f i))
    (hz : contract r f 10 (fun _ => false) = 0) : ∀ i, f i = 0 := by
  have back (n : ℕ) (hn : n ≤ 10) (zero : ∀ x, contract r f n x = 0) : ∀ i, f i = 0 := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      let j : Fin 10 := ⟨n,hn⟩
      have step (x : Bits) : (erasePoly r f j x).eval (r j) = 0 := by
        have h := zero x
        simp only [contract,dif_pos (show n < 10 from hn)] at h
        simp only [erasePoly,eval_add,eval_C,eval_mul,eval_X]
        exact h
      have eq := allZero (x := r j) (fun bad => safe ⟨j,bad⟩) (test j) step
      apply ih (by omega)
      intro x
      have h := linear_pair _ _ (eq x)
      have a := h.1
      have b := (sub_eq_zero.mp h.2).trans a
      cases hx : x j with
      | false => simpa only [← hx,Function.update_eq_self] using a
      | true => simpa only [← hx,Function.update_eq_self] using b
  exact back 10 le_rfl fun x => (tail_eq r f 10 x _ fun j hj => by omega).trans hz

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

def rowPoly (v : Tuple E) (i : Row) := ofFn 33 (A.rows (w .copy) (data D v) i)
def table (bits : Bits ≃ Row) (v : Tuple E) (x : Bits) :=
  (rowPoly D A m w v (bits x)).eval (show E from w .theta)
def interp (bits : Bits ≃ Row) (v : Tuple E) :=
  contract (w .equality) (table D A m w bits v) 10 (fun _ => false)
def helperPoly (bits : Bits ≃ Row) (v : Tuple E) :=
  ofFn 5 (Fin.cons (interp D A m w bits v) (A.sums (data D v)))
def totalError (bits : Bits ≃ Row) (v : Tuple E) :=
  C (A.maskTotal (data D v) - T.total) + C ((helperPoly D A m w bits v).eval (show E from w .mu)) * X
def trueTotal (bits : Bits ≃ Row) (v : Tuple E) :=
  A.maskTotal (data D v) + (helperPoly D A m w bits v).eval (show E from w .mu) * (show E from w .eta)

def trueAnswers (v : Tuple E) (i : Fin 7) (j : Col) : E :=
  Function.invFun D.e (dot (fun r => D.e (data D v j r)) (forms D A m w i))

/-- These identities specify the semantic partial sums, independently of
the values sent by the prover. -/
structure SemanticTests (bits : Bits ≃ Row) (v : Tuple E) : Prop where
  row : ChecksRow (msg D m w p .theta : Polys E 469 32) (rowPoly D A m w v)
  eq : ∀ i, ChecksRow ((msg D m w p .equality : Sequence E E 10 469 1) i
    (prefixAt i (w .equality : Fin 10 → E)))
    (erasePoly (w .equality) (table D A m w bits v) i)
  sums : Recorded (msg D m w p .mu : Polys E 469 4) (helperPoly D A m w bits v)
  total : Recorded (msg D m w p .eta : Polys E 469 1) (totalError D A m T w bits v)
  sent : ∀ i, (msg D m w p .masked : Rounds E).sent i (prefixAt i (w .masked : Fin 10 → E)) =
    T.semantic i
  partialSums : ∃ j, Chain (fun i => ((msg D m w p .masked : Rounds E).truth i j
    (prefixAt i (w .masked : Fin 10 → E))).val) (w .masked) (trueTotal D A m w bits v)
      (terminal D A m w (trueAnswers D A m w v))

omit [Fintype E] in
theorem masked_total {s : Rounds E} {r : Fin 10 → E} {j : Fin 469} {x y z : E}
    (safe : ¬ falseSum s r)
    (sent : Chain (fun i => (s.sent i (prefixAt i r)).val) r x z)
    (truth : Chain (fun i => (s.truth i j (prefixAt i r)).val) r y z) : y = x := by
  by_contra ne
  apply safe
  refine ⟨j,fun h => ne (truth.first.symm.trans (h.symm.trans sent.first)),?_,
    sent.last.trans truth.last.symm⟩
  exact fun i hn h => hn ((sent.step i).symm.trans (h.trans (truth.step i)))

def ValidRows (v : Tuple E) :=
  (∀ i, rowPoly D A m w v i = 0) ∧ ∀ j, A.sums (data D v) j = 0

theorem actual_answers {v} (correct : ∀ i j, discrepancy D A m T w v i j = 0) :
    trueAnswers D A m w v = T.answers := by
  ext i j
  unfold trueAnswers
  rw [← sub_eq_zero.mp (correct i j), Function.leftInverse_invFun D.e.injective]

theorem constraints (safe : Safe D m w p) (acc : Accept D A m T w)
    {bits v} (tests : SemanticTests D A m T w p bits v)
    (correct : ∀ i j, discrepancy D A m T w v i j = 0) : ValidRows D A m w v := by
  obtain ⟨j,hj⟩ := tests.partialSums
  rw [actual_answers D A m T w correct] at hj
  have h := masked_total (safe .masked) (by
    simp only [tests.sent]
    exact acc.semantic) hj
  have hz := keep (safe .eta) tests.total (by
    let η : E := w .eta
    change (totalError D A m T w bits v).eval η = 0
    simp only [totalError,eval_add,eval_C,eval_mul,eval_X]
    unfold trueTotal at h
    rw [sub_add_eq_add_sub,h,sub_self])
  have he := unpack (keep (safe .mu) tests.sums (linear_pair _ _ hz).2)
  have zero := uncontract (safe .equality) tests.eq (by simpa only [Fin.cons_zero,interp] using he 0)
  refine ⟨allZero (safe .theta) tests.row ?_,fun i => ?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := bits.surjective i
    exact zero x
  · simpa only [Fin.cons_succ] using he i.succ

#print axioms uncontract
#print axioms constraints
end V2.Sound.IOP
