import Priv.P14.Match
import Priv.P14.Compare

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open Sound.RO.Exchange.Strict.Sequential

/-! ### Finite-set injection extension to a bijection -/

/-- Any function `f : A → A` that is injective on `{x | P x}` extends to a permutation
`π : Equiv.Perm A` agreeing with `f` on every `x` satisfying `P x`. -/
theorem extendInjection {A : Type} [Fintype A] (P : A → Prop) (f : A → A)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    ∃ π : Equiv.Perm A, ∀ x, P x → π x = f x := by
  let S : Finset A := Finset.univ.filter P
  let T : Finset A := S.image f
  have hS : ∀ x, x ∈ S ↔ P x := fun x => by simp [S]
  have hcard : S.card = T.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro x hx y hy hxy
    exact inj x y ((hS x).mp hx) ((hS y).mp hy) hxy
  have hcompl : Fintype.card {x : A // x ∉ S} = Fintype.card {y : A // y ∉ T} := by
    have h1 := Fintype.card_subtype_compl (fun x : A => x ∈ S)
    have h2 := Fintype.card_subtype_compl (fun y : A => y ∈ T)
    have hSc : Fintype.card {x : A // x ∈ S} = S.card := Fintype.card_coe S
    have hTc : Fintype.card {y : A // y ∈ T} = T.card := Fintype.card_coe T
    omega
  let eOut : {x : A // x ∉ S} ≃ {y : A // y ∉ T} := Fintype.equivOfCardEq hcompl
  have hmemT : ∀ y, y ∈ T → ∃ x, P x ∧ f x = y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,(hS x).mp hx,rfl⟩
  let toFun : A → A := fun x =>
    if h : x ∈ S then f x else (eOut ⟨x,h⟩).1
  let invFun : A → A := fun y =>
    if h : y ∈ T then (hmemT y h).choose else (eOut.symm ⟨y,h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun,invFun]
    by_cases hx : x ∈ S
    · rw [dif_pos hx]
      have hfx : f x ∈ T := Finset.mem_image_of_mem f hx
      rw [dif_pos hfx]
      have hspec := (hmemT (f x) hfx).choose_spec
      exact inj _ x hspec.1 ((hS x).mp hx) hspec.2
    · rw [dif_neg hx]
      have hout : (eOut ⟨x,hx⟩).1 ∉ T := (eOut ⟨x,hx⟩).2
      rw [dif_neg hout]
      have heq : (⟨(eOut ⟨x,hx⟩).1,hout⟩ : {y : A // y ∉ T}) = eOut ⟨x,hx⟩ := rfl
      rw [heq,Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    dsimp only [toFun,invFun]
    by_cases hy : y ∈ T
    · rw [dif_pos hy]
      have hspec := (hmemT y hy).choose_spec
      rw [dif_pos ((hS _).mpr hspec.1)]
      exact hspec.2
    · rw [dif_neg hy]
      have hout : (eOut.symm ⟨y,hy⟩).1 ∉ S := (eOut.symm ⟨y,hy⟩).2
      rw [dif_neg hout]
      have heq : (⟨(eOut.symm ⟨y,hy⟩).1,hout⟩ : {x : A // x ∉ S}) = eOut.symm ⟨y,hy⟩ := rfl
      rw [heq,Equiv.apply_symm_apply]
  refine ⟨⟨toFun,invFun,hleft,hright⟩,fun x hx => ?_⟩
  change toFun x = f x
  dsimp only [toFun]
  rw [dif_pos ((hS x).mpr hx)]

/-! ### Attempt-indexed view comparison against exact `Wire.real` and `Wire.interact` -/

/-- Real masked witness predicate for an online witness family: every payment uses
`realArith` on its coefficient-order base trace `coeffWitness (w i).2.1.1` (matching
`Sound/Extraction.lean`, where `ValidTrace (Payment.relation ...)` is in logical row
order and `IOP.unpermute Payment.perm` maps between logical row order and coefficient
order) with a normal, valid payment trace. -/
def RealWitnesses {I : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w : ∀ i, Online.Witness (statement (family i))) (actOf : ∀ _ : I, ActiveFn) : Prop :=
  ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1) (actOf i) (w i).2.2.2 ∧
       ValidPayment (statement (family i)) (coeffWitness (w i).2.1.1) (actOf i)

def witness8Of {I : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w : ∀ i, Online.Witness (statement (family i))) (actOf : ∀ _ : I, ActiveFn) :
    ∀ i, Witness8 (statement (family i)) :=
  fun i => ⟨(w i).1,toCoeffTrace (w i).2.1,realFamily e (statement (family i)) (w i).1 (actOf i)⟩

section View8
variable {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w : ∀ i, Online.Witness (a i)) (w8 : ∀ i, Witness8 (a i))

def payment8 (ideal : Bool) (i : I) (h : Store) (x : AllWords) : Outcome × Store :=
  if ideal then
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 x
    (o,publish h o)
  else runPayment R e (request (w i)) h x

def view8 (ideal : Bool) : {n r : ℕ} → Client I V n r → Store → CoinsFor n r → View
  | _,_,.done _,_,_ => []
  | _,_,.ask b k,h,x =>
    let y := response R h b (x.2 0)
    .inl y :: view8 ideal (k y) (save R h b (x.2 0)) (x.1,Fin.tail x.2)
  | _,_,.pay i k,h,x =>
    let z := payment8 R e a w w8 ideal i h (x.1 0)
    let o := serialise z.1
    .inr o :: view8 ideal (k o) z.2 (Fin.tail x.1,x.2)

def execute8 (ideal : Bool) (t : Client I V n r) (h : Store) :=
  (uniformOfFintype (CoinsFor n r)).bind fun x =>
    output t (view8 R e a w w8 ideal t h x)

theorem askLaw8 (ideal : Bool) (b : Bytes) (k : Digest → Client I V n r) (h : Store) :
    execute8 R e a w w8 ideal (.ask b k) h =
    (uniformOfFintype Digest).bind fun z =>
      execute8 R e a w w8 ideal (k (response R h b z)) (save R h b z) := by
  unfold execute8
  rw [split (askSplit n r)]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext x
  change output _ (view8 R e a w w8 ideal (.ask b k) h (x.1,Fin.cons z x.2)) = _
  simp only [view8,Fin.cons_zero,Fin.tail_cons,output]

theorem payLaw8 (ideal : Bool) (i : I) (k : Result → Client I V n r) (h : Store) :
    execute8 R e a w w8 ideal (.pay i k) h =
    (uniformOfFintype AllWords).bind fun z =>
      let y := payment8 R e a w w8 ideal i h z
      execute8 R e a w w8 ideal (k (serialise y.1)) y.2 := by
  unfold execute8
  rw [split (paySplit n r)]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext x
  change output _ (view8 R e a w w8 ideal (.pay i k) h (Fin.cons z x.1,x.2)) = _
  simp only [view8,Fin.cons_zero,Fin.tail_cons,output]

attribute [local irreducible] report8 runPayment

theorem onlineLaw8 (t : Client I V n r) (h : Store) :
    integrated R e (instantiate a w (client t)) h = execute8 R e a w w8 false t h := by
  induction t generalizing h with
  | done v =>
    simp only [execute8,output,client,instantiate,integrated,compile,Secret.ideal,Secret.dry,bind_const]
  | ask b k ih => simp only [client,instantiate,ask,askLaw8,ih]
  | pay i k ih =>
    rw [client,instantiate,pay,payLaw8]
    simp only [payment8,Bool.false_eq_true,if_false,ih]

theorem idealLaw8 (t : Client I V n r) (h : Store) :
    projected8Campaign e R a (renderPayment e) w8 (client t) h = execute8 R e a w w8 true t h := by
  induction t generalizing h with
  | done v => simp only [execute8,output,client,projected8Campaign,bind_const]
  | ask b k ih => simp only [client,projected8Campaign,askLaw8,ih]
  | pay i k ih =>
    rw [client,projected8Campaign,payLaw8]
    simp only [payment8,if_true,ih]

theorem compareViews8 (t : Client I V n r) (π : Equiv.Perm (CoinsFor n r)) :
    Close (execute8 R e a w w8 false t start) (execute8 R e a w w8 true t start)
      (chance (uniformOfFintype (CoinsFor n r))
        (fun y => view8 R e a w w8 false t start (π y) ≠ view8 R e a w w8 true t start y)) := by
  let μ := uniformOfFintype (CoinsFor n r)
  let A := view8 R e a w w8 false t start
  let B := view8 R e a w w8 true t start
  have eq := reindex π (A ∘ π) A (fun _ => rfl)
  have cmp : Close (μ.map A) (μ.map B) (chance μ (fun y => A (π y) ≠ B y)) := by
    rw [← eq,PMF.map,PMF.map]
    apply mixture
    intro y
    split
    · exact Close.one _ _
    next ok =>
      have same : A (π y) = B y := not_not.mp ok
      simp only [Function.comp_apply,same]
      exact Close.same _
  have last := post cmp (output t)
  rw [PMF.bind_map,PMF.bind_map] at last
  exact last

end View8

/-- Observable-only privacy bridge: given any enlarged universe `U ⊇ domain e family w t`,
any good event `Good` on ideal coins, and any map `φ : CoinsFor n r → CoinsFor n r`
that is injective on `Good` and preserves observable views `view8 false (φ y) = view8 true y`
on `Good`, the real campaign `Wire.real` and the simulator `Wire.interact` are close within
`n * (Secret.cost + Strict.loss) + Pr[¬ Good]`. -/
theorem observable8 {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (w8 : ∀ i, Witness8 (statement (family i)))
    (t : Client I V n r) (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2^28 * p)
    (U : Finset Bytes) (inc : domain e family w t ⊆ U)
    (Good : CoinsFor n r → Prop) (φ : CoinsFor n r → CoinsFor n r)
    (hmatch : ∀ y, Good y → view8 U e (statement ∘ family) w w8 false t start (φ y) =
      view8 U e (statement ∘ family) w w8 true t start y)
    (hinj : ∀ y₁ y₂, Good y₁ → Good y₂ → φ y₁ = φ y₂ → y₁ = y₂) :
    Close (real e family w t) (interact e family t start)
      (min 1 (n * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
        chance (uniformOfFintype (CoinsFor n r)) (fun y => ¬ Good y))) := by
  obtain ⟨π,hπ⟩ := extendInjection Good φ hinj
  have hreal_eq : real e family w t = campaign U e (statement ∘ family) w (client t) :=
    (enlarge e family w t U inc).symm
  have hleft := Online.many e (uniformOfFintype (Table U))
    (fun _ => instantiate (statement ∘ family) w (client t))
    (Deferred.oracle U start) q k p queries
  have hmid := compareViews8 U e (statement ∘ family) w w8 t π
  rw [← onlineLaw8,← idealLaw8] at hmid
  have hright := projected8Privacy e U (statement ∘ family) (renderPayment e) w8 (client t) start
  have hfoot : footprint t ⊆ U := Finset.subset_union_left.trans inc
  rw [consistent e family U t start hfoot] at hright
  have hbad : chance (uniformOfFintype (CoinsFor n r))
      (fun y => view8 U e (statement ∘ family) w w8 false t start (π y) ≠
        view8 U e (statement ∘ family) w w8 true t start y) ≤
      chance (uniformOfFintype (CoinsFor n r)) (fun y => ¬ Good y) := by
    apply meanMono
    intro y
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h1 (by rw [hπ y (not_not.mp h2)]; exact hmatch y (not_not.mp h2)))
    · norm_num
    · exact le_rfl
  rw [hreal_eq]
  have cmp := (hleft.trans hmid).trans hright
  intro test
  apply le_min (Close.one _ _ test)
  have hc := cmp test
  exact hc.trans (by
    have hsum : (n : ℝ) * Secret.cost internal 200 (Strict.limit n q k p) radix +
        chance (uniformOfFintype (CoinsFor n r)) (fun y => ¬ Good y) + (n : ℝ) * Strict.loss =
        (n : ℝ) * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
        chance (uniformOfFintype (CoinsFor n r)) (fun y => ¬ Good y) := by ring
    linarith only [hbad,hsum])

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
