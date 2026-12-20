import Priv.P11.PublicReads

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable {a n r : ℕ} {View : Type}
abbrev CacheAt (a : ℕ) := Hybrid.Lazy.History Bytes radix a
abbrev Game (View : Type) := Strict.Play Coins View
def Kept (h : CacheAt a) (k : Bytes) (v : Digest) :=
  h.base k = v ∧ ∃ i, h.prior i = k
def Retains (h : CacheAt a) (l : Log) :=
  ∀ j k v, l j = some (k,v) → Kept h k v

variable (h : CacheAt a) (k : Bytes) (v : Digest)
def add (u : Bytes) : CacheAt (a+1) := ⟨h.base,Fin.cons u h.prior⟩

theorem laterRead (ok : Kept h k v) (u : Bytes) : Kept (add h u) k v := by
  obtain ⟨hv,i,hi⟩ := ok
  exact ⟨hv,i.succ,by simp only [add,Fin.cons_succ,hi]⟩

theorem still (ok : Kept h k v) (g : Program Bytes radix internal) (w : AllWords)
    (t : ℕ) : (Lazy.run h g w t).2 k = some v := by
  induction t with
  | zero => simp only [Lazy.run,initial,if_pos ok.2,ok.1]
  | succ t ih =>
    rw [Lazy.run]
    split
    · rw [Lazy.step]
      split
      · exact ih
      · rename_i u _
        by_cases e : k = u
        · subst u
          simp only [Function.update_self,ih,Option.getD_some]
        · simp only [Function.update_apply,if_neg e,ih]
    · exact ih

theorem laterPayment (ok : Kept h k v) (b : Secret.Batch Bytes Coins radix internal Group)
    (w : AllWords) : Kept (Secret.resume [] h b w) k v := by
  refine ⟨?_,?_⟩
  · simp only [Secret.resume,Secret.extended,Secret.answers,still h k v ok,Option.getD_some]
  · obtain ⟨i,hi⟩ := ok.2
    exact ⟨Fin.castAdd internal i,by simp only [Secret.resume,Fin.append_left,hi]⟩

variable (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)

/-- Count a skipped reservation as a repeated read of the public input,
which was already read before deriving any private seeds. -/
def askKey (u : Option Bytes) := u.getD (List.ofFn c.publicInput.bytes)

def drive (cont : Log → Game View n r) :
    (m : ℕ) → (Fin m → Event) → Log → Game View n (r+m)
  | 0,_,l => cont l
  | m+1,p,l =>
    let u := next e c w l (p 0)
    .ask (askKey c u) fun z => drive cont m (Fin.tail p) (record l (p 0) u z)

def fill (f : Bytes → Digest) : (m : ℕ) → (Fin m → Event) → Log → Log
  | 0,_,l => l
  | m+1,p,l =>
    let u := next e c w l (p 0)
    fill f m (Fin.tail p) (record l (p 0) u (f (askKey c u)))

attribute [local irreducible] next
theorem retainStep (l : Log) (hl : Retains h l) (j : Event) (u : Option Bytes) :
    Retains (add h (askKey c u)) (record l j u (h.base (askKey c u))) := by
  intro i key value hi
  by_cases eq : i = j
  · subst i
    rw [record,Function.update_self] at hi
    cases u with
    | none => contradiction
    | some b =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
      exact ⟨rfl,0,rfl⟩
  · rw [record,Function.update_of_ne eq] at hi
    exact laterRead _ _ _ (hl i key value hi) _

theorem recorded (cont : Log → Game View n r) (m : ℕ) (p : Fin m → Event)
    (l : Log) (hl : Retains h l) :
    ∃ (a' : ℕ) (h' : CacheAt a'), Retains h' (fill e c w h.base m p l) ∧
      (∀ u z, Kept h u z → Kept h' u z) ∧
      Secret.real [] (drive e c w cont m p l) h =
        Secret.real [] (cont (fill e c w h.base m p l)) h' := by
  induction m generalizing a l with
  | zero => exact ⟨_,h,hl,fun _ _ x => x,rfl⟩
  | succ m ih =>
    let u := next e c w l (p 0)
    obtain ⟨a',h',saved,old,eq⟩ := ih (add h (askKey c u)) (Fin.tail p) _
      (retainStep h c l hl (p 0) u)
    refine ⟨a',h',saved,fun b z t => old b z (laterRead _ _ _ t _),?_⟩
    rw [drive,Secret.real,fill]
    exact eq

#print axioms laterRead
#print axioms still
#print axioms laterPayment
#print axioms retainStep
#print axioms recorded
end V2.ZK.Campaign.Seeded.Online
