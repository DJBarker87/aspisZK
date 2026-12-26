import keysproof.KeyTreePrf

noncomputable section
namespace V2.KeysProof.Correspondence
open V2.ZK
abbrev Tag := Fin 24 → Fin 256
abbrev Cm := Fin 40 → Fin 256
def wire (c : Cm) : Bytes := List.ofFn fun i => (c i).val

/-- A programme may stop early, repeat a lookup or change its next input
after any reply. Random coins can be supplied by the outer continuation. -/
inductive Calls (I V : Type) : Nat → Type
  | done {q} (result : V) : Calls I V q
  | ask {q} (i : I) (more : Tag → Calls I V q) : Calls I V (q+1)

variable {I V : Type} {q : Nat}

def run (table : I → Tag) : ∀ {m}, Calls I V m → V
  | _, .done v => v
  | _, .ask i more => run table (more (table i))

def truncate (table : I → B32) : I → Tag := fun i j => table i (Fin.castAdd 8 j)

def split : B32 ≃ Tag × (Fin 8 → Fin 256) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := 24) (n := 8)).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def splitAll (I : Type) : (I → B32) ≃ (I → Tag) × (I → Fin 8 → Fin 256) :=
  (Equiv.piCongrRight (fun _ => split)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

variable [Fintype I] [DecidableEq I]
theorem uniformPrefix (f : (I → Tag) → PMF V) :
    (uniformOfFintype (I → B32)).bind (fun b => f (truncate b)) =
    (uniformOfFintype (I → Tag)).bind f := by
  let g := fun z : (I → Tag) × (I → Fin 8 → Fin 256) => f z.1
  change (uniformOfFintype (I → B32)).bind (fun b => g (splitAll I b)) = _
  have e : (uniformOfFintype (I → B32)).bind (fun b => g (splitAll I b)) =
      (uniformOfFintype ((I → Tag) × (I → Fin 8 → Fin 256))).bind g := by
    ext v
    simp only [PMF.bind_apply, tsum_fintype, V2.ZK.uniformOfFintype_apply,
      Fintype.card_congr (splitAll I)]
    exact Fintype.sum_equiv (splitAll I) _ _ (by intros; rfl)
  rw [e, ← uniform_prod_bind']
  simp [g]

theorem adaptiveTags (W : Cls) (H : Bytes → Bytes → B32) (prf : HkdfPrf W H)
    (labels : I → Cm) (distinct : Function.Injective labels)
    (program : Calls I V q) (t : ℕ) (tests : Set (V → PMF Bool))
    (paid : ∀ k ∈ tests, (fun b : I → B32 => k (run (truncate b) program)) ∈ W t (I → B32)) :
    AdvLe tests
      ((uniformOfFintype B32).map fun key =>
        run (fun i => tag24 H key (wire (labels i))) program)
      ((uniformOfFintype (I → Tag)).map fun table => run table program)
      (epsPrf t (Fintype.card I)) := by
  have inj : Function.Injective (fun i => tagInfo (wire (labels i))) := by
    intro i j e
    apply distinct
    unfold tagInfo at e
    have h := List.ofFn_injective (List.append_cancel_left e)
    exact funext fun k => Fin.ext (congrFun h k)
  intro k hk
  have h := prf.prfN I _ inj t _ (paid k hk)
  rw [PMF.bind_map, uniformPrefix (fun a => k (run a program))] at h
  rw [PMF.bind_map, PMF.bind_map]
  exact h

#print axioms uniformPrefix
#print axioms adaptiveTags
end V2.KeysProof.Correspondence
