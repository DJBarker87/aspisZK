import P5.Privacy

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open scoped Classical
open PMF

variable {U m n q a : ℕ} [NeZero U] {K S V B Z : Type}
  (h : History K U a) (g : Program K U m) (w : Labels m U)

theorem stable (i : Fin m) (t : ℕ) (lo : i.val < t) (hi : t ≤ m) :
    (run h g w t).1 i = (run h g w (i.val+1)).1 i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : i.val = t
    · rw [e]
    have ne : i ≠ (⟨t,hi⟩ : Fin m) := fun he => e (congrArg Fin.val he)
    rw [run,dif_pos (show t < m from hi),step]
    split <;> simp only [Function.update_of_ne ne] <;> exact ih (by omega) (by omega)

theorem actualInput (i : Fin m) :
    g.input i (run h g w i.val).1 = g.input i (run h g w m).1 := by
  apply g.causal
  intro j hj
  exact (stable h g w j _ hj i.isLt.le).trans (stable h g w j _ j.isLt le_rfl).symm

theorem untouched (k : K) (t : ℕ) (hi : t ≤ m)
    (free : ∀ i : Fin m, i.val < t → g.input i (run h g w m).1 ≠ some k) :
    (run h g w t).2 k = initial h k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin m := ⟨t,hi⟩
    have old := ih (by omega) (fun j hj => free j (by omega))
    rw [run,dif_pos (show t < m from hi),step,actualInput h g w i]
    split
    · exact old
    · rename_i l e
      have ne : k ≠ l := by rintro rfl; exact free i (Nat.lt_succ_self _) e
      simp only [Function.update_of_ne ne,old]

/-- Detect the first conflict from the actual cache or from independent
offers. Later requests may differ once a conflict has occurred. -/
theorem sameGuard : Fresh h g (run h g w m).1 ↔ Fresh h g w := by
  constructor
  · intro ok
    have e : (run h g w m).1 = w := by
      funext i
      rw [stable h g w i _ i.isLt le_rfl,run,dif_pos i.isLt,step,actualInput h g w i]
      split
      · exact Function.update_self ..
      · rename_i k hk
        have old : (run h g w i.val).2 k = none := by
          rw [untouched h g w k _ i.isLt.le,initial,if_neg]
          · rintro ⟨j,rfl⟩
            exact ok.2 i j hk
          · intro j hj he
            exact (ne_of_lt (show j < i from hj)) (ok.1 _ _ _ he hk)
        simp only [old,Option.getD_none,Function.update_self]
    rwa [e] at ok
  · intro ok
    rwa [(replay h g w ok).1]

variable (c : Circuit K S V B Z U n m q)

def aborting :=
  let y := (run h c.toProgram w m).1
  if Fresh h c.toProgram y then execute h c w
  else (c.publicView (c.observe (c.split w).1)).abort

theorem shared (b : B) (d : Wiring c b) (x : Labels n U) :
    aborting h (c.split.symm (b,x)) c = independent h c b x := by
  unfold aborting independent
  dsimp only
  rw [sameGuard]
  split
  · rename_i ok
    obtain ⟨ans,table⟩ := replay h _ _ ok
    simp only [execute,ans,table,Equiv.apply_symm_apply,d.start]
  · rw [Equiv.apply_symm_apply]

/-- An adaptive external prefix. Include any ordinary public statement
read here before scheduling the private calls. -/
def preprocess (base : K → Fin U) (ask : ℕ → List (K × Fin U) → K) :
    ℕ → List (K × Fin U)
  | 0 => []
  | t+1 => let l := preprocess base ask t
           let k := ask t l
           (k,base k)::l

def history (base : K → Fin U) (ask : ℕ → List (K × Fin U) → K) (a : ℕ) :
    History K U a := ⟨base,fun i => ask i.val (preprocess base ask i.val)⟩

omit [NeZero U] in
theorem recorded (base : K → Fin U) (ask : ℕ → List (K × Fin U) → K)
    (k : K) (y : Fin U) (a : ℕ) :
    (k,y) ∈ preprocess base ask a ↔
      y = base k ∧ ∃ j, (history base ask a).prior j = k := by
  induction a with
  | zero => simp [preprocess]
  | succ a ih =>
    rw [preprocess,List.mem_cons,ih]
    constructor
    · rintro (e|⟨e,j,hj⟩)
      · cases e
        exact ⟨rfl,⟨a,by omega⟩,rfl⟩
      · exact ⟨e,j.castSucc,hj⟩
    · rintro ⟨rfl,⟨i,hi⟩,e⟩
      change ask i (preprocess base ask i) = k at e
      subst k
      by_cases eq : i = a
      · subst i; exact Or.inl rfl
      · exact Or.inr ⟨rfl,⟨i,by omega⟩,rfl⟩

#print axioms stable
#print axioms actualInput
#print axioms untouched
#print axioms sameGuard
#print axioms shared
#print axioms recorded
end V2.ZK.Hybrid.Lazy
