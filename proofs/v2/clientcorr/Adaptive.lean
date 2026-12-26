import Tags

noncomputable section
namespace V2.KeysProof.Correspondence
open V2.ZK
open scoped Classical
variable {V : Type} {q : ℕ}

/-- The union ranges over all replies, including replies off the realised path. -/
def possible : ∀ {m}, Calls Cm V m → Set Cm
  | _, .done _ => ∅
  | _, .ask c next => {x | x = c ∨ ∃ t, x ∈ possible (next t)}

def restrictCalls (s : Set Cm) :
    ∀ {m} (p : Calls Cm V m), possible p ⊆ s → Calls (↥s) V m
  | _, .done v,_ => .done v
  | _, .ask c next,h =>
    .ask ⟨c,h (by rw [possible]; exact Or.inl rfl)⟩ fun t =>
      restrictCalls s (next t) (by
        intro x hx
        apply h
        rw [possible]
        exact Or.inr ⟨t,hx⟩)

theorem sameTags (s : Set Cm) (p : Calls Cm V q) (h : possible p ⊆ s)
    (a : Cm → Tag) :
    run (fun i : ↥s => a i.val) (restrictCalls s p h) = run a p := by
  induction p with
  | done => rfl
  | ask c next ih =>
    rw [restrictCalls,run,run]
    apply ih

def indexed (p : Calls Cm V q) := restrictCalls (possible p) p (by exact fun _ h => h)

theorem chosenCommitments (W : Cls) (H : Bytes → Bytes → B32) (prf : HkdfPrf W H)
    (p : Calls Cm V q) (t : ℕ) (tests : Set (V → PMF Bool))
    (paid : ∀ k ∈ tests, (fun b => k (run (truncate b) (indexed p))) ∈ W t (↥(possible p) → B32)) :
    AdvLe tests
      ((uniformOfFintype B32).map fun key => run (fun cm => tag24 H key (wire cm)) p)
      ((uniformOfFintype (↥(possible p) → Tag)).map fun table => run table (indexed p))
      (epsPrf t (Fintype.card ↥(possible p))) := by
  have h := adaptiveTags W H prf (fun i : ↥(possible p) => i.val) Subtype.val_injective
    (indexed p) t tests paid
  have e (key : B32) :
      run (fun i : ↥(possible p) => tag24 H key (wire i.val)) (indexed p) =
      run (fun cm => tag24 H key (wire cm)) p :=
    sameTags _ p _ (fun cm => tag24 H key (wire cm))
  simp_rw [e] at h
  exact h

#print axioms sameTags
#print axioms chosenCommitments
end V2.KeysProof.Correspondence
