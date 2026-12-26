import Priv.P8.SeedLaw
import Priv.P6.Schedule

noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => Sound.M
variable {F W A R T : Type} [Field F] [Fintype F] {f : ℕ} [NeZero f]
  (e : Fin f ≃ F) (pub : T → Public M F)
  (proj : ∀ i, Projection (pub i)) (priv : ∀ i, Private (pub i)) (encode : List R → T → Decode M F W)
  (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T)

abbrev Row := Fin 10 → Digest

def gate (t : Row) (fail next : PMF W) :=
  if t 1 = 0 then fail else if t 2 = 0 then fail else if t 3 = 0 then fail else next

theorem gateLaw (fail next : PMF W) :
    (uniformOfFintype Row).bind (fun t => gate t fail next) =
    fixture radix fail (fixture radix fail (fixture radix fail next)) := by
  rw [split (Fin.consEquiv (fun _ : Fin 10 => Digest)).symm]
  have h : ∀ t : Digest, (uniformOfFintype (Fin 9 → Digest)).bind
      (fun u => gate (Fin.cons t u) fail next) =
      fixture radix fail (fixture radix fail (fixture radix fail next)) := by
    intro t
    rw [split (Fin.consEquiv (fun _ : Fin 9 => Digest)).symm]
    unfold fixture
    apply congrArg (PMF.bind _)
    funext a
    rw [split (Fin.consEquiv (fun _ : Fin 8 => Digest)).symm]
    by_cases ha : a = 0
    · subst a
      change ((uniformOfFintype Digest).bind fun _ =>
        (uniformOfFintype (Fin 7 → Digest)).bind fun _ => fail) = fail
      simp
    rw [if_neg ha]
    apply congrArg (PMF.bind _)
    funext b
    rw [split (Fin.consEquiv (fun _ : Fin 7 => Digest)).symm]
    by_cases hb : b = 0
    · subst b
      change ((uniformOfFintype Digest).bind fun _ =>
        (uniformOfFintype (Fin 6 → Digest)).bind fun _ =>
          if a = 0 then fail else fail) = fail
      simp
    rw [if_neg hb]
    apply congrArg (PMF.bind _)
    funext c
    change ((uniformOfFintype (Fin 6 → Digest)).bind fun _ =>
      if a = 0 then fail else if b = 0 then fail else if c = 0 then fail else next) = _
    simp [ha,hb]
  simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk] at h ⊢
  simp only [h,bind_const]

theorem averageBlocks {B X K : Type} (u : PMF B) [Fintype X] [Nonempty X]
    (read : X → Option K) (n : ℕ) (fail : PMF W) (k : B → V K n → PMF W) :
    (u.bind fun b => fromBlocks read n fail (k b)) =
    fromBlocks read n fail (fun x => u.bind fun b => k b x) := by
  unfold fromBlocks
  rw [bind_comm]
  apply congrArg (PMF.bind _)
  funext t
  split <;> simp only [bind_const]

def runRows : (n : ℕ) → (Fin n → Row) → List R → PMF W
  | 0,_,rs => error rs false
  | n+1,t,rs =>
    let fail := failure rs
    gate (t 0) fail (expanded e fail fun x y =>
      p.bind fun a => match g a with
      | .inl r => runRows n (Fin.tail t) (rs ++ [r])
      | .inr none => error rs true
      | .inr (some i) => emit pub proj priv encode rs i x y)

local notation "go" => runRows e pub proj priv encode error failure p g
local notation "ideal" => hashed e pub proj priv encode error failure p g

omit [Fintype F] in
theorem rowLaw (n : ℕ) (rs : List R) :
    (uniformOfFintype (Fin n → Row)).bind (fun t => go n t rs) = ideal n rs := by
  induction n generalizing rs with
  | zero => simp only [runRows,hashed,bind_const]
  | succ n ih =>
    rw [split (Fin.consEquiv (fun _ : Fin (n+1) => Row)).symm]
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,runRows,Fin.cons_zero,Fin.tail_cons]
    rw [hashed,← gateLaw]
    apply congrArg (PMF.bind _)
    funext u
    unfold gate
    split_ifs <;> try exact PMF.bind_const _ _
    simp only [expansion,averageBlocks]
    apply congrArg (fromBlocks _ _ _)
    funext _
    apply congrArg (fromBlocks _ _ _)
    funext x
    apply congrArg (fromBlocks _ _ _)
    funext y
    rw [bind_comm]
    apply congrArg (PMF.bind _)
    funext a
    cases g a with
    | inl r => exact ih _
    | inr t => cases t <;> simp only [bind_const]

open Forest.Derivation Sound.RO.Exchange

def reshape : Tape ≃ (Fin 8 → Row) :=
  (Equiv.arrowCongr order.symm (Equiv.refl Digest)).trans (Equiv.curry _ _ _)

def seeded (t : Tape) := go 8 (reshape t) []

omit [Fintype F] in
theorem seededLaw :
    experiment (seeded e pub proj priv encode error failure p g) = ideal 8 [] := by
  rw [← rowLaw,experiment]
  apply PMF.ext
  intro w
  simp only [bind_apply,tsum_fintype,uniformOfFintype_apply,Fintype.card_congr reshape]
  exact Equiv.sum_comp reshape (fun t => (↑(Fintype.card (Fin 8 → Row)) : ENNReal)⁻¹ *
    go 8 t [] w)

omit [Fintype F] in
theorem seededCache {a : ℕ} (h : History Bytes radix a) (s : Forest.Derivation.Public) :
    Close (experiment (fun t : Tape => seeded e pub proj priv encode error failure p g
      (derive s h t).1)) (ideal 8 []) ((56 + 80 * ((a : ℝ)+1)) / radix) := by
  rw [← seededLaw]
  exact cached h s _

#print axioms gateLaw
#print axioms rowLaw
#print axioms seededLaw
#print axioms seededCache
end V2.ZK.Hybrid.Lazy.PrivateDraws
