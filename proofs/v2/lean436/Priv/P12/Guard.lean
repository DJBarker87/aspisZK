import Priv.P12.Join

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open Hybrid Hybrid.Lazy Sound.RO Sound.RO.Exchange Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable (R : Finset Bytes) (e : Fin orderF ≃ Sound.F) (w : Coins)
  (c d : Request) {l s : Log}

def Same (l s : Log) := ∀ i, replies l i = replies s i

theorem gates (a : Same l s) (i : Fin 8) (t : ℕ) :
    needed e w l i t = needed e w s i t := by
  simp only [needed,live,verdict,funext a]

theorem presence (a : Same l s) (i : Fin 8) (j : Fin 245) :
    (next e c w l (.inr (i,j))).isSome = (next e d w s (.inr (i,j))).isSome := by
  simp only [next, gates e w a]
  split
  · simp only [transcript, a i]
    cases operation (stops e (replies s i)) j.val <;>
      simp only [Option.isSome_some, Option.isSome_none, Option.isSome_map]
  · rfl

/-- Only a transcript read can invalidate this coupling. Tree reads may
repeat or hit earlier keys, even at different times in the two runs. -/
def clean : (m : ℕ) → (Fin m → Event) → Log → Store → Words m → Prop
  | 0,_,_,_,_ => True
  | m+1,p,l,h,y =>
    let u := next e c w l (p 0)
    let k := askKey c u
    let v := response R h k (y 0)
    ((p 0).isRight = true → u.isSome = true → k ∈ R ∧ h k = none) ∧
      clean m (Fin.tail p) (record l (p 0) u v) (if u.isSome then save R h k (y 0) else h) (Fin.tail y)

theorem update (a : Same l s) (j : Event) (u v : Option Bytes) (x y : Digest)
    (eq : ∀ i b, j = .inr (i,b) → u.isSome = v.isSome ∧ (u.isSome = true → x = y)) :
    Same (record l j u x) (record s j v y) := by
  intro i
  funext b
  by_cases h : j = .inr (i,b)
  · obtain ⟨h₁,h₂⟩ := eq i b h
    subst j
    cases u <;> cases v <;> simp_all only [Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,Bool.true_eq_false,forall_const,replies,answer,record,Function.update_self,
      Option.map_none,Option.map_some,Option.getD_some,Option.getD_none]
  · simp only [replies,answer,record,Function.update_of_ne (Ne.symm h)]
    exact congrFun (a i) b

attribute [local irreducible] next
theorem synchronised (m : ℕ) (p : Fin m → Event) (h g : Store) (y : Words m)
    (a : Same l s) (b : clean R e w c m p l h y) (f : clean R e w d m p s g y) :
    Same (replaySlots R e c w m p l h y).1 (replaySlots R e d w m p s g y).1 := by
  induction m generalizing l s h g with
  | zero => exact a
  | succ m ih =>
    rw [clean] at b f
    rw [replaySlots,replaySlots]
    refine ih _ _ _ _ (update a _ _ _ _ _ ?_) b.2 f.2
    intro i j he
    have eq := presence e w c d a i j
    rw [← he] at eq
    refine ⟨eq,fun u => ?_⟩
    have hr : (p 0).isRight = true := by rw [he]; rfl
    obtain ⟨mem,old⟩ := b.1 hr u
    obtain ⟨mem',old'⟩ := f.1 hr (eq ▸ u)
    simp only [Deferred.response,old,old',if_pos mem,if_pos mem']

theorem control (a : Same l s) (i : Fin 8) :
    live e w l i = live e w s i ∧ verdict e l i = verdict e s i := by
  simp only [live,verdict,funext a,and_self]

theorem guard (m : ℕ) (p : Fin m → Event) (h g : Store) (y : Words m)
    (b : clean R e w c m p (fun _ => none) h y)
    (f : clean R e w d m p (fun _ => none) g y) (i : Fin 8) :
    let u := (replaySlots R e c w m p (fun _ => none) h y).1
    let v := (replaySlots R e d w m p (fun _ => none) g y).1
    live e w u i = live e w v i ∧ verdict e u i = verdict e v i :=
  control e w (synchronised R e w c d m p h g y (l := fun _ => none)
    (s := fun _ => none) (fun _ => rfl) b f) i

#print axioms presence
#print axioms update
#print axioms synchronised
#print axioms guard
end V2.ZK.Campaign.Seeded.Online
