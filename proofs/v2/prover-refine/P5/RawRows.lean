import P5.Privacy

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF

variable {F M A R T W B X : Type} [Field M] [Fintype M]
  [Fintype A] [Nonempty A] {f U : ℕ} [NeZero U] [NeZero f] (e : Fin f ≃ F)

abbrev Pairs (U n : ℕ) := Fin n → Fin U × Fin U

def samplePair (x : Fin U × Fin U) :=
  let t := draw e x.1
  if t.isSome then t else draw e x.2

theorem pairLaw (k : Option F → PMF W) :
    (twice e U).bind k =
      (uniformOfFintype (Fin U × Fin U)).bind (fun x => k (samplePair e x)) := by
  rw [twice,sample,bind_bind,bind_map,split (Equiv.refl (Fin U × Fin U))]
  apply congrArg (PMF.bind _)
  funext x
  simp only [samplePair,Function.comp_apply,Equiv.refl_symm,Equiv.refl_apply]
  split_ifs with h <;> simp [h,bind_map,Function.comp_def,bind_const]

theorem pairRows (k : List (Option F) → PMF W) (n : ℕ) (xs : List (Option F)) :
    rows (twice e U) k n xs = (uniformOfFintype (Pairs U n)).bind fun y =>
      k (List.ofFn (samplePair e ∘ y) ++ xs) := by
  induction n generalizing xs with
  | zero => simp only [rows,List.ofFn_zero,List.nil_append,bind_const]
  | succ n ih =>
    rw [rows,pairLaw,split (Fin.snocEquiv (fun _ : Fin (n+1) => Fin U × Fin U)).symm]
    apply congrArg (PMF.bind _)
    funext y
    rw [ih]
    apply congrArg (PMF.bind _)
    funext z
    change _ = k (List.ofFn (samplePair e ∘ (Fin.snoc z y : Pairs U (n+1))) ++ xs)
    rw [List.ofFn_succ']
    simp [List.concat_eq_append,Function.comp_def]

variable (g : A → R ⊕ Option T)

def stop (finish : List R → Option (Option T) → PMF W) :
    (n : ℕ) → (Fin n → A) → List R → PMF W
  | 0,_,rs => finish rs none
  | n+1,x,rs => match g (x 0) with
    | .inl r => stop finish n (Fin.tail x) (rs ++ [r])
    | .inr t => finish rs (some t)

theorem attempts (finish : List R → Option (Option T) → PMF W)
    (n : ℕ) (rs : List R) :
    retry (uniformOfFintype A) g finish n rs =
      (uniformOfFintype (Fin n → A)).bind (fun x => stop g finish n x rs) := by
  induction n generalizing rs with
  | zero => simp only [retry,stop,bind_const]
  | succ n ih =>
    rw [retry,split (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm]
    apply congrArg (PMF.bind _)
    funext x
    simp only [stop,Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.tail_cons]
    cases g x <;> simp [ih]

variable [Field F] [Fintype F] (pub : T → Public M F) (priv : ∀ i, Private (pub i))
  (encode : List R → T → Decode M F W) (error : List R → Bool → PMF W) (failure : PMF W)

abbrev Bulk (U : ℕ) (A : Type) := Pairs U reserve × (Fin 8 → A)

def remaining (b : Bulk U A) : PMF W :=
  let xs := List.ofFn (samplePair e ∘ b.1)
  if h : ∃ y : V F reserve, xs = List.ofFn (some ∘ y) then
    stop g (terminal error fun rs i => fixed (pub i) (priv i) (encode rs i) h.choose) 8 b.2 []
  else failure

theorem bulkLaw :
    rows (twice e U)
      (supply pub priv encode error (uniformOfFintype A) g failure) reserve [] =
      (uniformOfFintype (Bulk U A)).bind (remaining e g pub priv encode error failure) := by
  rw [pairRows,split (Equiv.refl (Bulk U A))]
  apply congrArg (PMF.bind _)
  funext y
  simp only [List.append_nil,supply,remaining,Equiv.refl_symm,Equiv.refl_apply]
  by_cases h : ∃ z : V F reserve, List.ofFn (samplePair e ∘ y) = List.ofFn (some ∘ z)
  · simp only [h, ↓reduceDIte]
    exact attempts g (terminal error fun rs i => fixed (pub i) (priv i) (encode rs i) h.choose) 8 []
  · simp only [h, ↓reduceDIte]
    exact (PMF.bind_const (uniformOfFintype (Fin 8 → A)) failure).symm

/-- Condition on the field pairs and the challenge tape only. The
residual sampling error may vary with both. -/
theorem blocks [Fintype B] [Nonempty B] [Fintype X] [Nonempty X]
    (obs : B → W) (decomp : B ≃ Bulk U A × X) (loss : Bulk U A → ℝ)
    (small : avg (uniformOfFintype (Bulk U A)) loss ≤ tail U)
    (base : ∀ b, Close ((uniformOfFintype X).map fun x => obs (decomp.symm (b,x)))
      (remaining e g pub priv encode error failure b) (loss b)) :
    Close ((uniformOfFintype B).map obs)
      (rows (twice e U)
        (supply pub priv encode error (uniformOfFintype A) g failure) reserve []) (tail U) := by
  rw [bulkLaw,PMF.map,split decomp]
  exact (mixture _ _ _ _ base).mono small

#print axioms pairLaw
#print axioms pairRows
#print axioms attempts
#print axioms bulkLaw
#print axioms blocks
end V2.ZK.Hybrid.Lazy
