import PrivacyGame5
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PrivacyGame.Chain.Carrier
variable {A U B Z V : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

def lift (e : A → U) (f : Z → V) : {n : Nat} → Tree A B Z n → Tree U B V n
  | _, .done z => .done (f z)
  | _, .skip p => .skip (lift e f p)
  | _, .ask m a k => .ask m (e a) (fun b => lift e f (k b))

def pushCache (e : A → U) (c : Cache A B) (x : U) : Option B :=
  if hx : ∃ a, e a = x then c (Classical.choose hx) else none

@[simp] theorem push_apply (e : A → U) (he : Function.Injective e) (c : Cache A B) (a : A) :
    pushCache e c (e a) = c a := by
  have hx : ∃ b, e b = e a := ⟨a,rfl⟩
  have eq : Classical.choose hx = a := he (Classical.choose_spec hx)
  simp only [pushCache,dif_pos hx,eq]

@[simp] theorem push_none (e : A → U) : pushCache e (fun _ => (none : Option B)) = fun _ => none := by
  funext x
  simp only [pushCache]
  split <;> rfl

theorem push_outside (e : A → U) (c : Cache A B) (x : U) (hx : ¬ ∃ a, e a = x) :
    pushCache e c x = none := by simp only [pushCache,dif_neg hx]

theorem push_update (e : A → U) (he : Function.Injective e) (c : Cache A B) (a : A) (b : B) :
    pushCache e (Function.update c a (some b)) = Function.update (pushCache e c) (e a) (some b) := by
  funext x
  by_cases hx : ∃ z, e z = x
  · obtain ⟨z,rfl⟩ := hx
    by_cases hz : z = a
    · subst z; simp [push_apply e he]
    · have hza : e z ≠ e a := fun h => hz (he h)
      simp only [push_apply e he,Function.update_of_ne hz,Function.update_of_ne hza]
  · have hxa : x ≠ e a := fun h => hx ⟨a,h.symm⟩
    simp only [push_outside e _ x hx,Function.update_of_ne hxa]

@[simp] theorem image_mem (e : A → U) (he : Function.Injective e) (S : Finset A) (a : A) :
    e a ∈ S.image e ↔ a ∈ S := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,eq⟩; exact he eq ▸ hz
  · intro ha; exact ⟨a,ha,rfl⟩

def pullShared (e : A → U) (S : Finset A) (sigma : ↥(S.image e) → B) : ↥S → B :=
  fun a => sigma ⟨e a,Finset.mem_image.mpr ⟨a,a.property,rfl⟩⟩

def pushResult (e : A → U) (f : Z → V) (r : FreshResult A B Z) : FreshResult U B V :=
  ⟨f r.output,pushCache e r.cache,r.reads.image e,r.aliased⟩

theorem real_lift (e : A → U) (f : Z → V) {n} (p : Tree A B Z n) (h : U → B) :
    real (lift e f p) h = f (real p (h ∘ e)) := by
  induction p with
  | done z => rfl
  | skip p ih => exact ih
  | ask m a k ih => exact ih (h (e a))

theorem fresh_lift (e : A → U) (he : Function.Injective e) (f : Z → V)
    (S : Finset A) {n} (p : Tree A B Z n) (c : Cache A B) (u : Fin n → B)
    (sigma : ↥(S.image e) → B) :
    fresh (S.image e) (lift e f p) (pushCache e c) u sigma =
      pushResult e f (fresh S p c u (pullShared e S sigma)) := by
  induction p generalizing c with
  | done z => rfl
  | skip p ih => exact ih c (Fin.tail u)
  | ask m a k ih =>
    have hb : (if ha : e a ∈ S.image e then sigma ⟨e a,ha⟩ else
        if m = .renew then u 0 else (pushCache e c (e a)).getD (u 0)) =
        (if ha : a ∈ S then pullShared e S sigma ⟨a,ha⟩ else
        if m = .renew then u 0 else (c a).getD (u 0)) := by
      by_cases ha : a ∈ S
      · simp only [ha,image_mem e he,↓reduceDIte,pullShared]
      · simp only [ha,image_mem e he,↓reduceDIte,push_apply e he]
    simp only [lift,fresh,hb,← push_update e he,ih,pushResult,image_mem e he,push_apply e he]
    congr 1
    by_cases ha : a ∈ S <;> simp [ha,pullShared,Finset.image_insert]


theorem fresh_lift_table (e : A → U) (he : Function.Injective e) (f : Z → V)
    (S : Finset A) {n} (p : Tree A B Z n) (u : Fin n → B) (h : U → B) :
    fresh (S.image e) (lift e f p) (fun _ => none) u (sharedContext (S.image e) h) =
      pushResult e f (fresh S p (fun _ => none) u (sharedContext S (h ∘ e))) := by
  have hh := fresh_lift e he f S p (fun _ => none) u (sharedContext (S.image e) h)
  have hp : pullShared e S (sharedContext (S.image e) h) = sharedContext S (h ∘ e) := by
    funext a; rfl
  rw [hp,push_none] at hh
  exact hh


#print axioms real_lift
#print axioms fresh_lift
#print axioms fresh_lift_table
end PTOP.PrivacyGame.Chain.Carrier
