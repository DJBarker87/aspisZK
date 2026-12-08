import AspisRREnvCore

/-! Step (1): Generic inlining of `.prove` steps into `.ask` queries and
the corresponding fuel-bounded campaign class `CampBoundedOwn`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AspisRROwn

open HonestCall
open AspisRREnv (ProgReadsBounded CampBounded InClass)

section Generic

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- Inline a standalone oracle program into a campaign continuation using `.ask`. -/
def inlineProg {R : Type} :
    Program Q A R →
    (R → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | .done r, next => next r
  | .ask q cont, next => .ask q (fun a => inlineProg (cont a) next)

/-- Replace every `.prove x w next` step by the `.ask` queries of `E.ownProve c x w (own o)`
(when `P.relation x w` holds, else `.done none`) and continue with `next`. -/
def inlineOwn
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (own : Nat → Seed) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Nat →
      Campaign Public Witness Request Publication Q A Ctx
  | .stop b, _, _ => .stop b
  | .ask q next, c, o => .ask q (fun a => inlineOwn P E own (next a) c o)
  | .call r deliver next, c, o => .call r deliver (fun y => inlineOwn P E own (next y) c o)
  | .prove x w next, c, o =>
      let prog : Program Q A (Reply Publication) :=
        if @decide (P.relation x w) (P.relationDecidable x w) then E.ownProve c x w (own o) else .done none
      inlineProg prog (fun y => inlineOwn P E own (next y) c (o + 1))
  | .submit code next, c, o => .submit code (fun v => inlineOwn P E own (next v) c o)
  | .advance proposed next, c, o => .advance proposed (inlineOwn P E own next (E.contextStep c proposed) o)

/-- Structural all-path fuel bound allowing `.prove` steps whose own-prover programs
are read-bounded and charged to the requester work budget `q`. -/
def CampBoundedOwn
    (E : Environment Public Witness Publication Q A Ctx Seed) :
    Nat → Nat → Nat → Campaign Public Witness Request Publication Q A Ctx → Prop
  | _, _, _, .stop _ => True
  | 0, _, _, .ask _ _ => False
  | q + 1, k, n, .ask _ next => ∀ a, CampBoundedOwn E q k n (next a)
  | _, _, 0, .call _ _ _ => False
  | q, k, n + 1, .call _ _ next => ∀ y, CampBoundedOwn E q k n (next y)
  | q, k, n, .prove x w next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧
        (∀ c seed, ProgReadsBounded q1 (E.ownProve c x w seed)) ∧
        ∀ y, CampBoundedOwn E q2 k n (next y)
  | _, 0, _, .submit _ _ => False
  | q, k + 1, n, .submit code next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ ProgReadsBounded q1 code ∧ ∀ v, CampBoundedOwn E q2 k n (next v)
  | q, k, n, .advance _ next => CampBoundedOwn E q k n next

/-- Convenience alias parameterized by an `HonestCall.Budget`. -/
def InClassOwn
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  CampBoundedOwn E b.work b.submissions b.calls C

theorem campBounded_mono_q :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx) {q q' k n : Nat},
      q ≤ q' → CampBounded q k n C → CampBounded q' k n C
  | .stop _, _, _, _, _, _, _ => trivial
  | .ask _ next, q, q', k, n, hle, h => by
      cases q with
      | zero => exact False.elim h
      | succ q =>
        cases q' with
        | zero => omega
        | succ q' =>
          intro a
          exact campBounded_mono_q (next a) (by omega) (h a)
  | .call _ _ next, q, q', k, n, hle, h => by
      cases n with
      | zero => exact False.elim h
      | succ n =>
        intro y
        exact campBounded_mono_q (next y) hle (h y)
  | .prove _ _ _, _, _, _, _, _, h => False.elim h
  | .submit _ next, q, q', k, n, hle, h => by
      cases k with
      | zero => exact False.elim h
      | succ k =>
        rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
        exact ⟨q1, q2, le_trans hsum hle, hcode, hnext⟩
  | .advance _ next, q, q', k, n, hle, h =>
      campBounded_mono_q next hle h

theorem campBounded_inlineProg {R : Type} :
    ∀ (prog : Program Q A R) (q1 q2 q k n : Nat)
      (next : R → Campaign Public Witness Request Publication Q A Ctx),
      q1 + q2 ≤ q →
      ProgReadsBounded q1 prog →
      (∀ r, CampBounded q2 k n (next r)) →
      CampBounded q k n (inlineProg prog next)
  | .done r, q1, q2, q, k, n, next, hsum, _, hnext =>
      campBounded_mono_q (next r) (by omega) (hnext r)
  | .ask q0 cont, q1, q2, q, k, n, next, hsum, hprog, hnext => by
      cases q1 with
      | zero => exact False.elim hprog
      | succ q1 =>
        cases q with
        | zero => omega
        | succ q =>
          intro a
          exact campBounded_inlineProg (cont a) q1 q2 q k n next (by omega) (hprog a) hnext

/-- Inlining `.prove` steps maps `CampBoundedOwn E q k n` into `CampBounded q k n`. -/
theorem campBounded_inlineOwn
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (own : Nat → Seed) :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (q k n : Nat) (c : Ctx) (o : Nat),
      CampBoundedOwn E q k n C → CampBounded q k n (inlineOwn P E own C c o)
  | .stop _, _, _, _, _, _, _ => trivial
  | .ask _ next, q, k, n, c, o, h => by
      cases q with
      | zero => exact False.elim h
      | succ q =>
        intro a
        exact campBounded_inlineOwn P E own (next a) q k n c o (h a)
  | .call _ _ next, q, k, n, c, o, h => by
      cases n with
      | zero => exact False.elim h
      | succ n =>
        intro y
        exact campBounded_inlineOwn P E own (next y) q k n c o (h y)
  | .prove x w next, q, k, n, c, o, h => by
      rcases h with ⟨q1, q2, hsum, hown, hnext⟩
      dsimp only [inlineOwn]
      apply campBounded_inlineProg _ q1 q2 q k n _ hsum
      · split
        · exact hown c (own o)
        · simp [ProgReadsBounded]
      · intro y
        exact campBounded_inlineOwn P E own (next y) q2 k n c (o + 1) (hnext y)
  | .submit _ next, q, k, n, c, o, h => by
      cases k with
      | zero => exact False.elim h
      | succ k =>
        rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
        exact ⟨q1, q2, hsum, hcode, fun v => campBounded_inlineOwn P E own (next v) q2 k n c o (hnext v)⟩
  | .advance proposed next, q, k, n, c, o, h =>
      campBounded_inlineOwn P E own next q k n (E.contextStep c proposed) o h

theorem inClass_inlineOwn
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (own : Nat → Seed)
    (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (o : Nat)
    (hC : InClassOwn E b C) :
    InClass b (inlineOwn P E own C c o) :=
  campBounded_inlineOwn P E own C b.work b.submissions b.calls c o hC

/-- Every `.prove`-free campaign in `CampBounded` is also in `CampBoundedOwn` for any `E`. -/
theorem campBounded_to_campBoundedOwn
    (E : Environment Public Witness Publication Q A Ctx Seed) :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (q k n : Nat),
      CampBounded q k n C → CampBoundedOwn E q k n C
  | .stop _, _, _, _, _ => trivial
  | .ask _ next, q, k, n, h => by
      cases q with
      | zero => exact False.elim h
      | succ q => intro a; exact campBounded_to_campBoundedOwn E (next a) q k n (h a)
  | .call _ _ next, q, k, n, h => by
      cases n with
      | zero => exact False.elim h
      | succ n => intro y; exact campBounded_to_campBoundedOwn E (next y) q k n (h y)
  | .prove _ _ _, _, _, _, h => False.elim h
  | .submit _ next, q, k, n, h => by
      cases k with
      | zero => exact False.elim h
      | succ k =>
        rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
        exact ⟨q1, q2, hsum, hcode, fun v => campBounded_to_campBoundedOwn E (next v) q2 k n (hnext v)⟩
  | .advance _ next, q, k, n, h => campBounded_to_campBoundedOwn E next q k n h

/-- `inlineOwn` depends on the provider only through `P.relation`. -/
theorem inlineOwn_eq_of_relation
    {Secrets' Store' SimStore' Sample' SimSample' : Type}
    (P1 : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (P2 : Provider Secrets' Public Witness Request Publication Q A Ctx Store' SimStore' Seed Sample' SimSample')
    (hrel : ∀ x w, P1.relation x w ↔ P2.relation x w)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (own : Nat → Seed) :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (o : Nat),
      inlineOwn P1 E own C c o = inlineOwn P2 E own C c o
  | .stop _, _, _ => rfl
  | .ask _ next, c, o => by
      simp only [inlineOwn]
      congr 1; funext a
      exact inlineOwn_eq_of_relation P1 P2 hrel E own (next a) c o
  | .call _ _ next, c, o => by
      simp only [inlineOwn]
      congr 1; funext y
      exact inlineOwn_eq_of_relation P1 P2 hrel E own (next y) c o
  | .prove x w next, c, o => by
      simp only [inlineOwn]
      have hdec : @decide (P1.relation x w) (P1.relationDecidable x w) =
          @decide (P2.relation x w) (P2.relationDecidable x w) := by
        by_cases h1 : P1.relation x w
        · have h2 : P2.relation x w := (hrel x w).mp h1
          rw [@decide_eq_true _ (P1.relationDecidable x w) h1,
              @decide_eq_true _ (P2.relationDecidable x w) h2]
        · have h2 : ¬ P2.relation x w := fun h => h1 ((hrel x w).mpr h)
          rw [@decide_eq_false _ (P1.relationDecidable x w) h1,
              @decide_eq_false _ (P2.relationDecidable x w) h2]
      rw [hdec]
      congr 1
      funext y
      exact inlineOwn_eq_of_relation P1 P2 hrel E own (next y) c (o + 1)
  | .submit _ next, c, o => by
      simp only [inlineOwn]
      congr 1; funext v
      exact inlineOwn_eq_of_relation P1 P2 hrel E own (next v) c o
  | .advance proposed next, c, o => by
      simp only [inlineOwn]
      congr 1
      exact inlineOwn_eq_of_relation P1 P2 hrel E own next (E.contextStep c proposed) o

end Generic

#check @campBounded_inlineOwn
#print axioms campBounded_inlineOwn

end AspisRROwn
