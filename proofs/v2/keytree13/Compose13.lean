import Digest13
import Order13

noncomputable section
namespace V2.KeysProof.R13
open V2.ZK Identity
open scoped Classical

variable {V Y : Type} {n q m : ℕ}
    (H : Bytes → Bytes → B32) (l : Fin n ⊕ Unit → Bytes)
    (r : Identity.Vector P31 n → Reader P31 V q) (short : PMF V)
    (cm : V → Fin m → Bytes) (tags : V → TagProgram m Y)

def observed (z : Out (Fin n ⊕ Unit)) : PMF Y :=
  (uniformOfFintype Raw).bind fun b =>
    (realRead r short (decoded b) (fun i => z.1 (.inl i))).bind fun v =>
      runTags (fun j => tag24 H (z.1 (.inr ())) (cm v j)) (tags v)

def simulated (v : V) : PMF Y :=
  (uniformOfFintype (Tags m)).bind fun table => runTags table (tags v)

def independent (r : Identity.Vector P31 n → Reader P31 V q) :=
  (uniformOfFintype (Oracle P31)).bind fun base =>
    (uniformOfFintype (Identity.Vector P31 n)).bind fun x => Reader.eval base (r x)

/-- The public reader determines the transcript before the first tag query.
Commitment choices may depend on that transcript and on earlier tags. -/
theorem privacy13 {W : Cls} {t u : ℕ} {c : Fin 7 → ℕ}
    (tests : Set (Y → PMF Bool)) (hk : HkdfPrf W H) (inj : Function.Injective l)
    (cl : TreeClosure H l W t c)
    (paid : ∀ k ∈ tests, (fun z => (observed H r short cm tags z).bind k) ∈ W t _)
    (distinct : ∀ v, Function.Injective (cm v))
    (queries : ∀ v, ∀ k ∈ tests,
      (fun w => (runTags (trunc24 w) (tags v)).bind k) ∈ W u (Fin m → B32))
    {sim : PMF V} {δ : ℝ} (transcript : Close (independent r) sim δ) :
    AdvLe tests ((realLaw H l).bind (observed H r short cm tags))
      (sim.bind (simulated tags))
      (epsTree t c (Fintype.card (Fin n ⊕ Unit)) + loss P31 n q + epsPrf u m + δ) := by
  let e : (Fin n ⊕ Unit → B32) ≃ Seeds n × B32 :=
    { toFun := fun s => (fun i => s (.inl i), s (.inr ()))
      invFun := fun z => Sum.elim z.1 (fun _ => z.2)
      left_inv := by intro s; funext i; cases i <;> rfl
      right_inv := by intro z; rfl }
  let D := fun v => (uniformOfFintype B32).bind fun k =>
    runTags (fun i => tag24 H k (cm v i)) (tags v)
  let F := fun z : Seeds n × B32 =>
    (uniformOfFintype Raw).bind fun b =>
      (realRead r short (decoded b) z.1).bind fun v =>
        runTags (fun i => tag24 H z.2 (cm v i)) (tags v)
  have tree := AdvLe.bind (T:=tests) (observed H r short cm tags) paid (tree_indist H l hk inj cl)
  have eq : (idealLaw (ι := Fin n ⊕ Unit)).bind (observed H r short cm tags) =
      ((uniformOfFintype Raw).bind fun b =>
        (uniformOfFintype (Seeds n)).bind (realRead r short (decoded b))).bind D := by
    have a : (idealLaw (ι := Fin n ⊕ Unit)).bind (observed H r short cm tags) =
        (uniformOfFintype (Fin n ⊕ Unit → B32)).bind (fun s => F (e s)) := by
      unfold idealLaw
      rw [PMF.bind_bind]
      apply congrArg (PMF.bind _)
      funext s
      rw [PMF.bind_map]
      exact PMF.bind_const (uniformOfFintype (Bool → B32)) (F (e s))
    rw [a,bind_uniform_equiv' e F,← uniform_prod_bind',PMF.bind_comm (uniformOfFintype Raw)]
    rw [PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext s
    unfold F
    rw [PMF.bind_comm,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext b
    rw [PMF.bind_comm]
  rw [eq] at tree
  have generator : AdvLe tests (( (uniformOfFintype Raw).bind fun b =>
      (uniformOfFintype (Seeds n)).bind (realRead r short (decoded b))).bind D) ((independent r).bind D) (loss P31 n q) := by
    exact advLe_of_close tests (fun k => by
      rw [PMF.bind_bind,PMF.bind_bind (independent r)]
      exact bytesLaw r short (fun v => (D v).bind k))
  have replace : AdvLe tests ((independent r).bind D) ((independent r).bind (simulated tags))
      (epsPrf u m) :=
    AdvLe.bind_support _ _ _ (epsPrf_nonneg _ _) fun v _ =>
      adaptiveTags H (cm v) (distinct v) (tags v) hk tests (queries v)
  apply ((tree.trans generator).trans replace).trans
  exact advLe_of_close tests (fun k => by
    rw [PMF.bind_bind,PMF.bind_bind sim]
    exact transcript (fun v => (simulated tags v).bind k))

#print axioms privacy13
end V2.KeysProof.R13
