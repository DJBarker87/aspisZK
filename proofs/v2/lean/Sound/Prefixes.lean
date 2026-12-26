import Sound.Guarantee

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

def direction (v : Circle → Col → K) (j : Fin 29) (g : Other K j)
    (k : Fin 2) (i : Circle) : K :=
  if k = 0 then v i 0 + ∑ l ∈ univ.erase j, (if h : l ≠ j then g ⟨l,h⟩ else 0) * v i l.succ
  else v i j.succ

theorem along (v : Circle → Col → K) (j : Fin 29) (g : Coeff K) :
    mix (direction v j (rest j g)) (g j) = fun i => batch g (v i) := by
  ext i
  have eq : (∑ l ∈ univ.erase j,
      (if h : l ≠ j then rest j g ⟨l,h⟩ else 0) * v i l.succ) =
      ∑ l ∈ univ.erase j, g l * v i l.succ := by
    refine sum_congr rfl ?_
    intro l hl
    rw [dif_pos (mem_erase.mp hl).1]
    rfl
  rw [mix,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,direction,if_true,
    one_ne_zero,if_false,eq,batch,smul_eq_mul,add_assoc]
  rw [sum_erase_add _ _ (mem_univ j)]

theorem matches_iff [Fintype I] {x : I → E} {v : I → J → E} {u : J → E[X]} {d t : ℕ} :
    u ∈ matching x v d t ↔ (∀ j, (u j).natDegree ≤ d) ∧ ∃ S : Finset I, t ≤ S.card ∧
      ∀ i ∈ S, ∀ j, (u j).eval (x i) = v i j := by
  constructor
  · intro h
    exact ⟨h.1,_,h.2,fun i hi => match_at hi⟩
  · rintro ⟨deg,S,sz,hit⟩
    exact ⟨deg,sz.trans (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,hit i hi⟩))⟩

def restrict {s : Test → Stage} {a b : Test} (h : a.ctorIdx < b.ctorIdx)
    (r : History s b) : History s a :=
  fun i => r ⟨i.val,lt_trans i.property h⟩

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)

variable (C : Codes D) (P : Prover D m) (p : Strategy (Game D m))

def received {i : Test} (hi : Test.theta.ctorIdx < i.ctorIdx) (h : History (Game D m) i)
    (x : Circle) (j : Col) :=
  if hj : j.val < 27 then D.b (P.base x ⟨j.val,hj⟩)
  else if hk : j.val < 29 then P.helpers (restrict hi h) x ⟨j.val-27,by omega⟩ else P.mask x

def coefficients {i : Test} (hi : Test.affineBatch.ctorIdx < i.ctorIdx)
    (h : History (Game D m) i) : Coeff K := h ⟨.affineBatch,hi⟩

def initialChannels {i : Test} (hi : Test.affineBatch.ctorIdx < i.ctorIdx)
    (h : History (Game D m) i) :=
  channels D.inv₀ (fun x => batch (coefficients D m hi h)
    (fun j => D.e (received D m P (lt_trans (by decide : Test.theta.ctorIdx < Test.affineBatch.ctorIdx)
      hi) h x j)))

def laterChannels (h : History (Game D m) .fold₁) := channels D.inv₁ (P.V h)

def successes (h : History (Game D m) .queries) : Finset Line₁ :=
  let α : K := h ⟨.fold₀,by decide⟩
  let β : K := h ⟨.fold₁,by decide⟩
  let f := D.last.poly (P.final h)
  let r := restrict (a := .fold₁) (by decide) h
  univ.filter fun i => mix (initialChannels D m P (by decide) h) α i - P.V r i = 0 ∧
    mix (laterChannels D m P r) β i.1 - f.eval (D.nodes.z i.1) = 0

/-- Construct every oracle-dependent component from the available history.
Keep only the auxiliary polynomial tables from p. -/
def register : Strategy (Game D m)
  | .copy => p .copy
  | .theta => p .theta
  | .equality => p .equality
  | .mu => p .mu
  | .eta => p .eta
  | .masked => p .masked
  | .ood => fun h => (circle_candidates _ (D.b.injective.comp (distinctNodes D C))
      (received D m P (by decide) h)).choose
  | .affineBatch => fun h => ⟨direction (fun x j => D.e (received D m P (by decide) h x j)),
      (p .affineBatch h : Batch K).checks⟩
  | .kappa => p .kappa
  | .fold₀ => fun h => ⟨initialChannels D m P (by decide) h,
      (p .fold₀ h : Fold Line₁ K).discrepancy⟩
  | .fold₁ => fun h => ⟨laterChannels D m P h,(p .fold₁ h : Fold Line₂ K).discrepancy⟩
  | .queries => successes D m P
  | .residual => p .residual
  | .finalBatch => p .finalBatch
  | .finalRounds => p .finalRounds

theorem actual_oracles :
    Oracles D m (run D m P w) w (register D m C P p) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro j
    ext i
    change direction (fun x k => D.e (word D (run D m P w) x k)) j
      (rest j (γ D m w)) 1 i = _
    rw [direction,if_neg one_ne_zero]
  · intro j
    exact along (fun x k => D.e (word D (run D m P w) x k)) j (γ D m w)

theorem full_candidates :
    let l : Candidates E := msg D m w (register D m C P p) .ood
    ∀ v, v ∈ l.list ↔ listed D (run D m P w) v := by
  intro l v
  have eq : (↑l.list : Set _) =
      matching (D.b ∘ D.t) (word D (run D m P w)) 1024 101951 :=
    (circle_candidates _ (D.b.injective.comp (distinctNodes D C)) (word D (run D m P w))).choose_spec
  change v ∈ (↑l.list : Set _) ↔ _
  rw [eq,matches_iff]
  rfl

#print axioms actual_oracles
#print axioms full_candidates
end V2.Sound.IOP
