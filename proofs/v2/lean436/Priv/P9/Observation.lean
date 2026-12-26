import Priv.P9.Cache

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open PMF Sound.RO Sound.RO.Exchange Observer
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {V Z : Type}

theorem restrict {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (u : I → Fin n)
    (hu : Function.Injective u) (f : (I → Digest) → PMF V) :
    experiment (fun w : Labels n radix => f (w ∘ u)) = (uniformOfFintype (I → Digest)).bind f := by
  let e := partition u hu
  rw [experiment,Lazy.split e]
  apply congrArg (PMF.bind _)
  funext t
  have eq (r) : e.symm (t,r) ∘ u = t := congrArg Prod.fst (e.apply_symm_apply (t,r))
  simp only [eq,PMF.bind_const]

variable (observe : Bundle → Z) (view : ForestTape → Z → PMF V)

def seen (x : AllWords) := view (x ∘ treeSlot) (observe (alloc x).1.1)

theorem joint :
    experiment (seen observe view) =
    ((uniformOfFintype Bundle).map observe).bind
      (fun z => (uniformOfFintype ForestTape).bind (fun t => view t z)) := by
  let f := fun x : Chosen ⊕ Outputs → Digest =>
    view (x ∘ Sum.inr) (observe (extract (x ∘ Sum.inl)).1)
  refine (restrict both disjoint f).trans ?_
  refine (Lazy.split (Equiv.sumArrowEquivProdArrow Chosen Outputs Digest) f).trans ?_
  refine (Lazy.split extract _).trans ?_
  rw [bind_map]
  apply congrArg (PMF.bind _)
  funext u
  let E := Equiv.sumArrowEquivProdArrow Chosen Outputs Digest
  have eq (y : Fin 8 → Unused) (t : ForestTape) :
      f (E.symm (extract.symm (u,y),t)) = view t (observe u) := by
    change view t (observe (extract (extract.symm (u,y))).1) = _
    rw [Equiv.apply_symm_apply]
  unfold E at eq
  simp only [eq,bind_const]
  rfl

variable (p : Public) (b : Payload) (f : Fin 8 → Frames) {a : ℕ}
  (h : History Bytes radix a)

def runView (x : AllWords) := seen observe view (real p b f h x).1

theorem jointCost {ε : ℝ} {sim : PMF Z} (law : Close ((uniformOfFintype Bundle).map observe) sim ε) :
    Close (experiment (runView observe view p b f h))
      (sim.bind (fun z => (uniformOfFintype ForestTape).bind (fun t => view t z))) (cost a + ε) := by
  have r := cached p b f h (seen observe view)
  rw [joint] at r
  exact r.trans (post law _)

#print axioms joint
#print axioms jointCost
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
