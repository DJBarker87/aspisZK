import Priv.P7.Privacy

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Observer
open PMF Honest PrivateDraws V2.Sound.IOP V2.Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

abbrev Expansion := Forest.Expanders → Digest
abbrev Sample := PrivateDraws.Row × Expansion × Trial.Pool
abbrev Bundle := Fin 8 → Sample

variable {Z : Type}
def readVec {X K : Type} {n : ℕ} (read : X → Option K)
    (t : Fin n → X) (fail : Z) (next : V K n → Z) :=
  if h : ∃ y : V K n, List.ofFn (read ∘ t) = List.ofFn (some ∘ y) then next h.choose
  else fail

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
    match guard d a.2.2 with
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

attribute [local irreducible] Trial.model Honest.guard Forest.tapes
theorem observation (n : ℕ) (rs : List Reason) :
    ((uniformOfFintype (Fin n → Sample)).bind fun t => PMF.pure (obs n t rs)) =
    hashed e (publicData d) (trialProjection e node) (data d air c v) enc err bad μ (guard d) n rs := by
  let proj : ∀ i, Projection (publicData d i) := trialProjection e node
  let priv : ∀ i, Private (publicData d i) := data d air c v
  change ((uniformOfFintype (Fin n → Sample)).bind fun t => PMF.pure (obs n t rs)) =
    hashed e (publicData d) proj priv enc err bad μ (guard d) n rs
  induction n generalizing rs with
  | zero => simp only [observe,hashed,bind_const]
  | succ n ih =>
    rw [split (Fin.consEquiv (fun _ : Fin (n+1) => Sample)).symm,split (Equiv.refl Sample)]
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,Equiv.refl_symm,Equiv.refl_apply,
      observe,Fin.cons_zero,Fin.tail_cons]
    rw [hashed, ← gateLaw]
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
    cases guard d a with
    | inl r => exact ih _
    | inr t => cases t <;> simp only [bind_const,emit]
               rfl

theorem law :
    (uniformOfFintype Bundle).map (fun t => obs 8 t []) =
    digests d (trialProjection e node) air c μ enc err e bad v := by
  let proj : ∀ i, Projection (publicData d i) := trialProjection e node
  let priv : ∀ i, Private (publicData d i) := data d air c v
  change (uniformOfFintype Bundle).map (fun t => obs 8 t []) =
    experiment (seeded e (publicData d) proj priv enc err bad μ (guard d))
  rw [seededLaw]
  exact observation e node air c v encode error failure 8 []

#print axioms observation
#print axioms law
end V2.ZK.Hybrid.Lazy.Observer
