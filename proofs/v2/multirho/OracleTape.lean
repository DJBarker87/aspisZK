import Priv.P12.Owner

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

abbrev Hash := Bytes → Digest
abbrev Batch := Secret.Batch Bytes Coins radix internal Group
variable {a n r : ℕ} {V : Type} (R : Finset Bytes) (h : CacheAt a)
  (g : Program Bytes radix internal)

/-- Evaluate private slots against one immutable function. A local slot reads its own tape. -/
def direct (H : Hash) (w : AllWords) : ℕ → AllWords
  | 0 => fun _ => 0
  | t+1 =>
    let y := direct H w t
    if ht : t < internal then
      let i : Fin internal := ⟨t,ht⟩
      Function.update y i (((g.input i y).map H).getD (w i))
    else y

theorem earlierRun (w u : AllWords) (t : ℕ)
    (eq : ∀ i : Fin internal, i.val < t → w i = u i) :
    Lazy.run h g w t = Lazy.run h g u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lazy.run,Lazy.run,ih (fun i hi => eq i (by omega))]
    split
    · rename_i ht
      simp only [Lazy.step,eq ⟨t,ht⟩ (Nat.lt_succ_self t)]
    · rfl

theorem earlierDirect (H : Hash) (w u : AllWords) (t : ℕ)
    (eq : ∀ i : Fin internal, i.val < t → w i = u i) :
    direct g H w t = direct g H u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [direct,direct,ih (fun i hi => eq i (by omega))]
    split
    · rename_i ht
      simp only [eq ⟨t,ht⟩ (Nat.lt_succ_self t)]
    · rfl

theorem directPreserves (H : Hash) (w : AllWords) (i : Fin internal) (t : ℕ)
    (ht : i.val < t) : direct g H w t i = direct g H w (i.val+1) i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : i.val = t
    · rw [he]
    rw [direct]
    split
    · rename_i lt
      rw [Function.update_of_ne (show i ≠ ⟨t,lt⟩ from fun e => he (congrArg Fin.val e))]
      exact ih (by omega)
    · exact ih (by omega)

theorem directEq (H : Hash) (w : AllWords) (i : Fin internal) :
    let y := direct g H w internal
    y i = ((g.input i y).map H).getD (w i) := by
  dsimp only
  have same := g.causal i (direct g H w internal) (direct g H w i.val)
    (fun j hj => (directPreserves g H w j _ j.isLt).trans (directPreserves g H w j _ hj).symm)
  rw [same,directPreserves g H w i _ i.isLt,direct,dite_eq_left i.isLt,Function.update_self]

def Covered := ∀ i x k, g.input i x = some k → k ∈ R

/-- Defer the read at one private slot. On a hit both interpreters reuse the old value. -/
theorem oneRead (all : Covered R g) (i : Fin internal) (y : AllWords) (c : Store)
    (K : AllWords → Hash → PMF V) :
    ((uniformOfFintype Digest).bind fun z =>
      (uniformOfFintype (Table R)).bind fun t =>
        let H := Deferred.oracle R c t
        K (Function.update y i (((g.input i y).map H).getD z)) H) =
    ((uniformOfFintype Digest).bind fun z =>
      let a := Lazy.step g i (fun _ => z) y c
      (uniformOfFintype (Table R)).bind fun t => K a.1 (Deferred.oracle R a.2 t)) := by
  cases he : g.input i y with
  | none => simp only [Lazy.step,he,Option.map_none,Option.getD_none]
  | some k =>
    simp only [Lazy.step,he,Option.map_some,Option.getD_some,bind_const]
    have upd (v : Option Digest) :
        @Function.update Bytes (fun _ => Option Digest) (fun a b => Classical.propDecidable (a = b))
          c k v = Function.update c k v := by
      congr 1
      exact Subsingleton.elim _ _
    simpa only [upd,save,Deferred.response,ite_eq_left (all i y k he)] using
      Deferred.read R c k (fun z H => K (Function.update y i z) H)

/-- Deferred decisions for an adaptive private program, retaining the completed oracle
for an arbitrary continuation. No injectivity or freshness condition is needed. -/
theorem deferPrivate (all : Covered R g) (m : ℕ) (hm : m ≤ internal)
    (K : AllWords → Hash → PMF V) :
    ((uniformOfFintype AllWords).bind fun w =>
      (uniformOfFintype (Table R)).bind fun t =>
        let H := Deferred.oracle R (initial h) t
        K (direct g H w m) H) =
    ((uniformOfFintype AllWords).bind fun w =>
      let a := Lazy.run h g w m
      (uniformOfFintype (Table R)).bind fun t => K a.1 (Deferred.oracle R a.2 t)) := by
  induction m generalizing K with
  | zero => rfl
  | succ m ih =>
    let i : Fin internal := ⟨m,hm⟩
    rw [Deferred.replace i,Deferred.replace i (fun w =>
      let a := Lazy.run h g w (m+1)
      (uniformOfFintype (Table R)).bind fun t => K a.1 (Deferred.oracle R a.2 t))]
    have eq (w : AllWords) (z : Digest) (j : Fin internal) (hj : j.val < m) :
        Function.update w i z j = w j :=
      Function.update_of_ne (ne_of_lt (show j < i from hj)) ..
    have ed (H : Hash) (w : AllWords) (z : Digest) :=
      earlierDirect g H _ _ m (eq w z)
    have er (w : AllWords) (z : Digest) := earlierRun h g _ _ m (eq w z)
    have hs (w y : AllWords) (z : Digest) (c : Store) :
        Lazy.step g i (Function.update w i z) y c = Lazy.step g i (fun _ => z) y c := by
      simp only [Lazy.step,Function.update_self]
    simp only [direct,Lazy.run,dite_eq_left (show m < internal from hm),ed,er,
      show (⟨m,hm⟩ : Fin internal) = i from rfl,Function.update_self,hs]
    have aux (z : Digest) := ih (Nat.le_of_lt hm)
      (fun y H => K (Function.update y i (((g.input i y).map H).getD z)) H)
    simp only [aux]
    rw [bind_comm,bind_comm (uniformOfFintype Digest)]
    apply congrArg (PMF.bind _)
    funext w
    exact oneRead R g all i _ _ K

#print axioms deferPrivate
end V2.MultiRho
