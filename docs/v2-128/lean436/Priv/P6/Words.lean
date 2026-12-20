import P4.Oracle
import Priv.P6.Stop

noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF Sound.RO
open scoped Classical V2.Sound.Concrete
variable {W X K : Type} [Fintype X] [Nonempty X]

def first (f : X → Option K) : (n : ℕ) → (Fin n → X) → Option K
  | 0,_ => none
  | n+1,x => if (f (x 0)).isSome then f (x 0) else first f n (Fin.tail x)

theorem firstLaw {f : ℕ} [NeZero f] (e : Fin f ≃ K) (U : ℕ) [NeZero U]
    (n : ℕ) (k : Option K → PMF W) :
    (limited e U n).bind k = (uniformOfFintype (Fin n → Fin U)).bind
      (fun x => k (first (draw e) n x)) := by
  induction n with
  | zero => simp only [limited,first,pure_bind,bind_const]
  | succ n ih =>
    rw [limited,bind_bind,sample,bind_map,split (Fin.consEquiv (fun _ : Fin (n+1) => Fin U)).symm]
    apply congrArg (PMF.bind _)
    funext x
    simp only [first,Function.comp_apply,Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,
      Fin.cons_zero,Fin.tail_cons]
    split <;> simp only [pure_bind,bind_const,ih]

abbrev Lows := Fin 16 → Fin (2^31)
abbrev Pair := Fin 2 → Digest

def limbs32 : Digest ≃ (Fin 8 → Fin (2^32)) := (finFunctionFinEquiv (m := 2^32) (n := 8)).symm

def unpack : Pair ≃ Lows × (Fin 16 → Fin 2) :=
  (Equiv.piCongrRight fun _ => limbs32).trans <|
    (Equiv.curry _ _ _).symm.trans <|
    (Equiv.arrowCongr (finProdFinEquiv (m := 2) (n := 8)) (Equiv.refl _)).trans <|
    (Equiv.piCongrRight fun _ => (finProdFinEquiv (m := 2) (n := 2^31)).symm.trans
      (Equiv.prodComm _ _)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

def baseWord (x : Pair) := first (draw baseEquiv) 16 (unpack x).1

theorem low (x : Pair) (i : Fin 2) (j : Fin 8) :
    ((unpack x).1 (finProdFinEquiv (i,j))).val =
    ((limbs32 (x i)) j).val % 2^31 := by
  change (limbs32 (x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2).val % 2^31 = _
  rw [Equiv.symm_apply_apply]

theorem wordLaw (k : Option Sound.M → PMF W) :
    (limited baseEquiv (2^31) 16).bind k =
      (uniformOfFintype Pair).bind (fun x => k (baseWord x)) := by
  rw [firstLaw,split unpack]
  simp only [baseWord,Equiv.apply_symm_apply,bind_const]

theorem stream (p : PMF (Option K)) (f : X → Option K)
    (h : ∀ k : Option K → PMF W, p.bind k =
      (uniformOfFintype X).bind (fun x => k (f x)))
    (n : ℕ) (k : List (Option K) → PMF W) (xs : List (Option K)) :
    rows p k n xs = (uniformOfFintype (Fin n → X)).bind
      (fun x => k (List.ofFn (f ∘ x) ++ xs)) := by
  induction n generalizing xs with
  | zero => simp only [rows,List.ofFn_zero,List.nil_append,bind_const]
  | succ n ih =>
    rw [rows,h,split (Fin.snocEquiv (fun _ : Fin (n+1) => X)).symm]
    apply congrArg (PMF.bind _)
    funext y
    rw [ih]
    apply congrArg (PMF.bind _)
    funext z
    change _ = k (List.ofFn (f ∘ (Fin.snoc z y : Fin (n+1) → X)) ++ xs)
    rw [List.ofFn_succ']
    simp [List.concat_eq_append,Function.comp_def]

#print axioms firstLaw
#print axioms low
#print axioms wordLaw
#print axioms stream
end V2.ZK.Hybrid.Lazy.PrivateDraws
