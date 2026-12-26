import P5.Privacy
import Mathlib.Tactic.FinCases

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Tree
open scoped Classical
open PMF

inductive Tag (U : ℕ)
  | retry | state | salt (i : Bool) | leaf (payload : List UInt8) | parent (right : Fin U)
  | squeeze

abbrev Input (U : ℕ) := Fin U × Tag U
abbrev State (U : ℕ) := List (Fin U)
variable {U q a : ℕ} [NeZero U] (data : Bool → List UInt8)
  (ask : State U → Input U)

/-- A discarded chain, two salts under one seed, two leaves, a parent
and a public read at the parent. Equal payloads are allowed. -/
def key (i : Fin 9) (w : Labels 9 U) : Option (Input U) :=
  match i.val with
  | 0 => none
  | 1 => some (w 0,.retry)
  | 2 => some (w 1,.state)
  | 3 => some (w 0,.salt false)
  | 4 => some (w 0,.salt true)
  | 5 => some (w 3,.leaf (data false))
  | 6 => some (w 4,.leaf (data true))
  | 7 => some (w 5,.parent (w 6))
  | _ => some (w 7,.squeeze)

def circuit (q : ℕ) : Circuit (Input U) (State U) (Option (State U)) (Fin U) (Fin U) U 8 9 q where
  input := key data
  causal := by
    intro i x y he
    fin_cases i <;> simp [key] <;> try constructor
    all_goals (apply he; decide)
  split := (Fin.snocEquiv (fun _ : Fin 9 => Fin U)).symm
  observe := id
  publicView b := {
    hide := fun i => decide (i ≠ 7)
    saved := fun v k => if k = ((v 7).getD 0, .squeeze) then some b else none
    start := fun v => [b,(v 7).getD 0]
    ask := ask
    update := fun r y => y :: r
    finish := fun r => PMF.pure (some r)
    abort := PMF.pure none }
  start w := [w 8,w 7]

def wire (b : Fin U) : Wiring (circuit data ask q) b where
  pin i := match i.val with
    | 2 => 1
    | 5 => 3
    | 6 => 4
    | 7 => 5
    | 8 => 7
    | _ => 0
  field _ := Prod.fst
  separate := by
    intro x inj i j k ei ej
    let index : Input U → Fin 9 := fun (d,z) => match z with
      | .retry => 1
      | .state => 2
      | .salt false => 3
      | .salt true => 4
      | .leaf _ => if d = x 3 then 5 else 6
      | .parent _ => 7
      | .squeeze => 8
    have slot (l : Fin 9) (e : key data l ((circuit data ask q).split.symm (b,x)) = some k) :
        index k = l := by
      have ne : x 4 ≠ x 3 := inj.ne (by decide)
      fin_cases l <;> simp [key] at e <;> rw [← e] <;>
        simp [index,circuit,Fin.snocEquiv,Fin.snoc,ne]
    exact (slot i ei).symm.trans (slot j ej)
  protects := by
    intro x i k he
    fin_cases i <;> simp [circuit,key,Fin.snocEquiv,Fin.snoc] at he ⊢ <;> rw [← he]
  start := by
    intro x
    simp [circuit,visible,Fin.snocEquiv,Fin.snoc]
  publicEntry := by
    intro x k y he
    refine ⟨8,?_⟩
    simp [circuit,visible,Fin.snocEquiv,Fin.snoc,key] at he ⊢
    exact ⟨he.1.symm,he.2⟩
  hidden := by
    intro x i k he hn
    fin_cases i <;> first | rfl | skip
    simp [circuit,key,Fin.snocEquiv,Fin.snoc] at he
    rw [← he] at hn
    simp [circuit,visible] at hn

theorem tree (q : ℕ) (h : History (Input U) U a) :
    Close (experiment (execute h (circuit data ask q)))
      ((uniformOfFintype (Fin U)).bind (applyPublic h (circuit data ask q).publicView))
      (cost 8 9 a q / (U : ℝ)) := by
  have e := coupled h (circuit data ask q) (wire data ask)
  change Close _ (((uniformOfFintype (Fin U)).map id).bind _) _ at e
  simpa using e

#print axioms wire
#print axioms tree
end V2.ZK.Hybrid.Lazy.Tree
