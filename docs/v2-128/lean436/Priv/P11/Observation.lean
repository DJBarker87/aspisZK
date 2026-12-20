import Priv.P10.Split
import Priv.P11.Guard

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Checked
open PMF Honest PrivateDraws V2.Sound.IOP V2.Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

open Observer
variable {Z : Type}
variable (e : Fin orderF ≃ F) (node : Sound.Line₁ → M)
local notation "d" => Trial.model e node
variable (air : Relation M F) (c : Computation (Trial.model e node) air) (v : ValidTrace air)
  (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
  (error : List Reason → Bool → Z) (failure : List Reason → Z)

def observe : (n : ℕ) → (Fin n → Sample) → List Reason → Z
  | 0,_,rs => error rs false
  | n+1,t,rs =>
    let fail := failure rs
    let a := t 0
    if a.1 1 = 0 then fail else if a.1 2 = 0 then fail else if a.1 3 = 0 then fail else
    let b := Forest.tapes a.2.1
    readVec baseWord b.1 fail fun _ =>
    readVec baseWord b.2.1 fail fun x =>
    readVec (pairRead e) b.2.2 fail fun y =>
    match StrictRank.check e node a.2.2 with
    | .inl r => observe n (Fin.tail t) (rs ++ [r])
    | .inr none => error rs true
    | .inr (some i) =>
      let P := publicData d i
      let D := data d air c v i
      let z := coins (trialProjection e node i) y
      encode rs i (P.trace x + D.offset)
        (P.O.openings P.B z + D.batch x,D.linear x z + D.constant x)

local notation "obs" => observe e node air c v encode error failure
local notation "μ" => uniformOfFintype Trial.Pool
local notation "enc" => (fun rs i b z => PMF.pure (encode rs i b z))
local notation "err" => (fun rs a => PMF.pure (error rs a))
local notation "bad" => (fun rs => PMF.pure (failure rs))

attribute [local irreducible] Trial.model StrictRank.check Forest.tapes
theorem observation (n : ℕ) (rs : List Reason) :
    ((uniformOfFintype (Fin n → Sample)).bind fun t => PMF.pure (obs n t rs)) =
    hashed e (publicData d) (trialProjection e node) (data d air c v) enc err bad μ (StrictRank.check e node) n rs := by
  let proj : ∀ i, Projection (publicData d i) := trialProjection e node
  let priv : ∀ i, Private (publicData d i) := data d air c v
  change ((uniformOfFintype (Fin n → Sample)).bind fun t => PMF.pure (obs n t rs)) =
    hashed e (publicData d) proj priv enc err bad μ (StrictRank.check e node) n rs
  induction n generalizing rs with
  | zero => simp only [observe,hashed,bind_const]
  | succ n ih =>
    rw [split (Fin.consEquiv (fun _ : Fin (n+1) => Sample)).symm,split (Equiv.refl Sample)]
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,Equiv.refl_symm,Equiv.refl_apply,
      observe,Fin.cons_zero,Fin.tail_cons]
    rw [hashed,← gateLaw]
    apply congrArg (PMF.bind _)
    funext r
    rw [split (Equiv.refl (Expansion × Trial.Pool))]
    simp only [Equiv.refl_symm,Equiv.refl_apply,gate]
    split_ifs <;> try simp only [bind_const]
    unfold expanded
    apply congrArg (PMF.bind _)
    funext h
    simp only [decodeBlocks,readVec]
    split_ifs <;> try simp only [bind_const]
    apply congrArg (PMF.bind _)
    funext a
    cases StrictRank.check e node a with
    | inl r => exact ih _
    | inr t => cases t <;> simp only [bind_const,emit]
               rfl

theorem unchanged (n : ℕ) (t : Fin n → Sample) (rs : List Reason)
    (h : ∀ i j, (t i).1 j ≠ 0) :
    obs n t rs = obs n (sanitise t) rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    have one : (1 : Digest) ≠ 0 := by decide
    rw [observe,observe]
    simp only [sanitise,h,one,if_false]
    have tail (s : List Reason) :
        obs n (Fin.tail t) s = obs n (Fin.tail (sanitise t)) s :=
      ih _ _ (fun i j => h i.succ j)
    simp only [tail]


#print axioms observe
#print axioms observation
#print axioms unchanged
end V2.ZK.Hybrid.Lazy.Checked
