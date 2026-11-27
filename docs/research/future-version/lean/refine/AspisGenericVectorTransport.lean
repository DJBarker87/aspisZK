import AspisRR128HiddenHistoryTransport

/-! Joint finite-vector transport. No protocol-specific carrier or event. -/
set_option autoImplicit false
noncomputable section
namespace AspisGeneric
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
variable {I A O V : Type}

theorem mean_vector_succ [Fintype V] {B : Nat}
    (f : (Fin (B+1) → V) → ℚ) :
    mean f = mean (fun a : V => mean (fun v : Fin B → V => f (Fin.cons a v))) := by
  let e : (V × (Fin B → V)) ≃ (Fin (B+1) → V) :=
    { toFun := fun v => Fin.cons v.1 v.2
      invFun := fun v => (v 0,fun j => v j.succ)
      left_inv := fun _ => rfl
      right_inv := fun v => by funext j; exact Fin.cases rfl (fun _ => rfl) j }
  exact (mean_equiv e f).symm.trans (mean_prod (fun a v => f (Fin.cons a v)))

/-- Explicit independent coordinate sampling, including the empty vector. -/
def productMean [Fintype V] : {B : Nat} → ((Fin B → V) → ℚ) → ℚ
  | 0, f => f (fun i => Fin.elim0 i)
  | _+1, f => mean (fun a => productMean (fun v => f (Fin.cons a v)))

theorem vector_uniform_product [Fintype V] (B : Nat) (f : (Fin B → V) → ℚ) :
    mean f = productMean f := by
  induction B with
  | zero =>
      have eq : f = fun _ => f (fun i => Fin.elim0 i) := by
        funext v; congr 1; funext i; exact Fin.elim0 i
      rw [eq,mean_const]; rfl
  | succ B ih =>
      rw [mean_vector_succ]
      exact mean_congr (fun a => ih (fun v => f (Fin.cons a v)))

/-- All coordinates are changed together in BOTH full histories. Baseline
answers are retained in every initial table; FreshCoverage permits no repair
of a cached baseline read. Publications and control are vector-oblivious.
The equality for every rational test is the joint law view × uniform^B. -/
theorem VectorHiddenHistoryTransport [Fintype A] [Fintype V] [Nonempty V]
    [DecidableEq I] (B : Nat)
    (D : (Fin B → V) → (Fin B → V) → I → I → (A ≃ A) → Prop)
    (p : (Fin B → V) → Program I A O) (t : (Fin B → V) → Table I A)
    (baseline : Table I A)
    (_baseline : ∀ v i a, baseline i = some a → t v i = some a)
    (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
    (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
    (f : O → (Fin B → V) → ℚ) :
    mean (fun v => lazyMean (p v) (t v) (fun r => f r.2 v)) =
    mean (fun v => productMean (fun w => lazyMean (p v) (t v) (fun r => f r.2 w))) := by
  rw [HiddenHistoryTransport D p t control coverage f]
  exact mean_congr (fun v => vector_uniform_product B _)

#print axioms mean_vector_succ
#print axioms vector_uniform_product
#print axioms VectorHiddenHistoryTransport
end AspisGeneric
