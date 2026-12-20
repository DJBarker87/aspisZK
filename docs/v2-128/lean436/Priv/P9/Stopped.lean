import Priv.P9.ForestLaw
import Priv.P8.Context

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical


def pick : Fin 80 ⊕ Outputs → Fin m := Sum.elim old out
theorem noOverlap : Function.Injective pick := by
  rintro (u|u) (v|v) e <;>
    simp only [pick,Sum.elim_inl,Sum.elim_inr,old,out,Equiv.apply_eq_iff_eq,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at e ⊢ <;> exact e

abbrev ForestTape := Outputs → Digest
variable {Z V : Type} {a : ℕ} (p : Public) (b : Payload) (h : History Bytes radix a)
  (k : Tape → PMF Z) (obs : ForestTape → Z → PMF V)

/-- The continuation may inspect the actual leaf salts, intermediate
digests and roots together with the stopped observation. -/
def seeded (w : Words) : PMF V :=
  let x := (compute p b h w).1
  (k (x ∘ old)).bind (obs (x ∘ out))

theorem restricted {n : ℕ} (u : Fin 80 ⊕ Outputs → Fin n) (hu : Function.Injective u)
    (f : (Fin 80 ⊕ Outputs → Digest) → PMF V) :
    experiment (fun w : Labels n radix => f (w ∘ u)) =
      (uniformOfFintype (Fin 80 ⊕ Outputs → Digest)).bind f := by
  let e := partition u hu
  rw [experiment,Lazy.split e]
  apply congrArg (PMF.bind _)
  funext t
  have eq (r) : e.symm (t,r) ∘ u = t := congrArg Prod.fst (e.apply_symm_apply (t,r))
  simp only [eq,PMF.bind_const]

theorem independent :
    experiment (fun x : Words => (k (x ∘ old)).bind (obs (x ∘ out))) =
    (experiment k).bind (fun z => (uniformOfFintype ForestTape).bind (fun y => obs y z)) := by
  let f := fun x : Fin 80 ⊕ Outputs → Digest =>
    (k (x ∘ Sum.inl)).bind (obs (x ∘ Sum.inr))
  change (uniformOfFintype Words).bind (fun x => f (x ∘ pick)) = _
  have eq := restricted pick noOverlap f
  refine eq.trans ?_
  rw [split (Equiv.sumArrowEquivProdArrow _ _ _),
    experiment,bind_bind]
  apply congrArg (PMF.bind _)
  funext t
  change ((uniformOfFintype ForestTape).bind fun y => (k t).bind (obs y)) = _
  rw [bind_comm]

theorem compareStopped {ε : ℝ} {sim : PMF Z} (law : Close (experiment k) sim ε) :
    Close (experiment (seeded p b h k obs))
      (sim.bind (fun z => (uniformOfFintype ForestTape).bind (fun y => obs y z)))
      ((m : ℝ) * (m + ((a : ℝ)+1)) / radix + ε) := by
  have cmp := coupledWords p b h (fun x : Words => (k (x ∘ old)).bind (obs (x ∘ out)))
  rw [independent] at cmp
  exact cmp.trans (post law _)

#print axioms noOverlap
#print axioms independent
#print axioms compareStopped
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
