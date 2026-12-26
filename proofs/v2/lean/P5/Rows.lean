import P4.Composition
import Mathlib.Data.List.OfFn

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF LinearMap
open scoped Classical ENNReal

variable {X Y Z W : Type}

/-- Split a uniform tape without any independence premise. -/
theorem split [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (e : X ≃ Y × Z) (f : X → PMF W) :
    (uniformOfFintype X).bind f =
    (uniformOfFintype Y).bind fun y => (uniformOfFintype Z).bind fun z => f (e.symm (y,z)) := by
  apply PMF.ext
  intro w
  simp only [bind_apply,tsum_fintype,uniformOfFintype_apply,Finset.mul_sum,
    Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  simp [ENNReal.mul_inv,mul_assoc]

variable {F M A R T : Type} [Field F] [Field M] [Fintype F] [Fintype M]

theorem rows_pi (n : ℕ) (k : List (Option F) → PMF W) (xs : List (Option F)) :
    rows ((uniformOfFintype F).map some) k n xs =
      (uniformOfFintype (V F n)).bind fun y => k (List.ofFn (some ∘ y) ++ xs) := by
  induction n generalizing xs with
  | zero =>
    simp only [rows,List.ofFn_zero,List.nil_append,bind_const]
  | succ n ih =>
    rw [rows,bind_map,split (Fin.snocEquiv (fun _ : Fin (n+1) => F)).symm]
    apply congrArg (PMF.bind _)
    funext y
    rw [Function.comp_apply,ih]
    apply congrArg (PMF.bind _)
    funext z
    change _ = k (List.ofFn (some ∘ (Fin.snoc z y : V F (n+1))) ++ xs)
    rw [List.ofFn_succ']
    simp [List.concat_eq_append,Function.comp_def]

theorem through_retry (u : PMF X) (p : PMF A) (g : A → R ⊕ T)
    (k : X → List R → Option T → PMF W) (n : ℕ) (rs : List R) :
    (u.bind fun x => retry p g (k x) n rs) =
      retry p g (fun l t => u.bind fun x => k x l t) n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    simp only [retry]
    rw [bind_comm]
    apply congrArg (PMF.bind _)
    funext i
    cases g i with
    | inl => exact ih _
    | inr => rfl

variable (P : Public M F)

abbrev reserve := 8 * 3072

/-- The first 2658 coordinates suffice even before imposing the balances.
Project along any complement of the balance kernel. -/
def takeCoins : V F reserve →ₗ[F] (V F 2378 × V F 280) :=
  (LinearMap.pi fun i : Fin 2378 =>
    (LinearMap.proj (⟨i.val,by unfold reserve; omega⟩ : Fin reserve) :
      V F reserve →ₗ[F] F)).prod
  (LinearMap.pi fun i : Fin 280 =>
    LinearMap.proj (⟨2378+i.val,by unfold reserve; omega⟩ : Fin reserve))

omit [Fintype F] in
theorem take_onto : Function.Surjective (takeCoins (F := F)) := by
  rintro ⟨x,y⟩
  refine ⟨fun i => if h : i.val < 2378 then x ⟨_,h⟩ else
    if h' : i.val - 2378 < 280 then y ⟨_,h'⟩ else 0, ?_⟩
  apply Prod.ext <;> funext i <;> simp [takeCoins,i.isLt]

abbrev Balanced := P.O.balanced P.B

def project : V F reserve →ₗ[F] Balanced P :=
  ((Balanced P).subtype.leftInverse).comp takeCoins

omit [Fintype M] in
theorem projected :
    (uniformOfFintype (V F reserve)).map (project P) = uniformOfFintype (Balanced P) := by
  apply linear_uniform
  intro y
  obtain ⟨x,hx⟩ := take_onto (F := F) y.val
  refine ⟨x,?_⟩
  rw [project,LinearMap.comp_apply,hx]
  exact LinearMap.leftInverse_apply_of_inj (Balanced P).ker_subtype y

def fixed (D : Private P) (k : Decode M F W) (y : V F reserve) :=
  (uniformOfFintype (V M 8250)).bind fun x =>
    k (P.trace x + D.offset)
      (P.O.openings P.B (project P y) + D.batch x, D.linear x (project P y) + D.constant x)

theorem fixed_law (D : Private P) (k : Decode M F W) :
    ((uniformOfFintype (V F reserve)).bind fun y => fixed P D k y) = realTape P D k := by
  unfold fixed realTape
  rw [bind_comm, ← projected]
  simp only [bind_map,Function.comp_def]

variable (pub : T → Public M F) (priv : ∀ i, Private (pub i))
  (encode : List R → T → Decode M F W) (error : List R → Bool → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T)

def supply (failure : PMF W) (xs : List (Option F)) :=
  if h : ∃ y : V F reserve, xs = List.ofFn (some ∘ y) then
    retry p g (terminal error fun rs i => fixed (pub i) (priv i) (encode rs i) h.choose) 8 []
  else failure

theorem uniform (failure : PMF W) :
    rows ((uniformOfFintype F).map some) (supply pub priv encode error p g failure) reserve [] =
      retry p g (actual pub priv encode error) 8 [] := by
  rw [rows_pi]
  let k := fun y : V F reserve => terminal error fun rs i =>
    fixed (pub i) (priv i) (encode rs i) y
  have eq (y : V F reserve) : supply pub priv encode error p g failure
      (List.ofFn (some ∘ y) ++ []) = retry p g (k y) 8 [] := by
    rw [List.append_nil,supply]
    split
    · rename_i e
      have he : y = e.choose := by
        have he := List.ofFn_injective e.choose_spec
        exact funext fun i => Option.some.inj (congrFun he i)
      exact congrArg (fun z => retry p g (k z) 8 []) he.symm
    · rename_i e
      exact (e ⟨y,rfl⟩).elim
  simp only [eq]
  rw [through_retry]
  apply congrArg (fun f => retry p g f 8 [])
  funext rs t
  rcases t with _|(_|i)
  · exact bind_const _ _
  · exact bind_const _ _
  · exact fixed_law (pub i) (priv i) (encode rs i)

#print axioms split
#print axioms rows_pi
#print axioms through_retry
#print axioms take_onto
#print axioms projected
#print axioms fixed_law
#print axioms uniform
end V2.ZK.Hybrid.Lazy
