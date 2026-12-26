import Priv.P12.Oracle
import Priv.P11.Online

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {V : Type} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)

/-- In execution order, allocate a digest even to a skipped reservation.
A skipped read has no observable effect on the log or future oracle.
The first active request for a key fixes its value for subsequent reads. -/
def replaySlots : (m : ℕ) → (Fin m → Event) → Log → Store → Words m → Log × Store
  | 0,_,l,h,_ => (l,h)
  | m+1,p,l,h,y =>
    let u := next e c w l (p 0)
    let k := askKey c u
    replaySlots m (Fin.tail p) (record l (p 0) u (response R h k (y 0)))
      (if u.isSome then save R h k (y 0) else h) (Fin.tail y)

attribute [local irreducible] next
theorem defer (k : Log → (Bytes → Digest) → PMF V)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) :
    ((uniformOfFintype (Table R)).bind fun t =>
      k (fill e c w (Deferred.oracle R h t) m p l) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words m)).bind fun y =>
      let z := replaySlots R e c w m p l h y
      (uniformOfFintype (Table R)).bind fun t => k z.1 (Deferred.oracle R z.2 t) := by
  induction m generalizing l h with
  | zero => simp only [fill,replaySlots,bind_const]
  | succ m ih =>
    let u := next e c w l (p 0)
    simp only [fill]
    have advance (v : Option Bytes) :
        ((uniformOfFintype (Table R)).bind fun t =>
          k (fill e c w (Deferred.oracle R h t) m (Fin.tail p)
            (record l (p 0) v (Deferred.oracle R h t (askKey c v)))) (Deferred.oracle R h t)) =
        (uniformOfFintype Digest).bind fun z =>
          (uniformOfFintype (Table R)).bind fun t =>
            let f := Deferred.oracle R (if v.isSome then save R h (askKey c v) z else h) t
            k (fill e c w f m (Fin.tail p)
              (record l (p 0) v (response R h (askKey c v) z))) f := by
      cases v with
      | none => simp only [record,Option.map_none,Option.isSome_none,Bool.false_eq_true,
          if_false,bind_const]
      | some key =>
        exact Deferred.read R h (askKey c (some key))
          (fun z f => k (fill e c w f m (Fin.tail p) (record l (p 0) (some key) z)) f)
    refine (advance u).trans ?_
    rw [split (Fin.consEquiv (fun _ : Fin (m+1) => Digest)).symm]
    apply congrArg (PMF.bind _)
    funext z
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,replaySlots,
      Fin.cons_zero,Fin.tail_cons]
    exact ih _ _ _

variable {n r : ℕ}
theorem dryDrive (k : Log → Game V n r) (m : ℕ) (p : Fin m → Event)
    (l : Log) (x : Fin n → AllWords) (f : Bytes → Digest) :
    Secret.dry (drive e c w k m p l) x f =
      Secret.dry (k (fill e c w f m p l)) x f := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [drive,Secret.dry,fill]
    exact ih _ _

attribute [local irreducible] drive fill replaySlots

def wholeAt (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) : Outcome × Store :=
  let z := replaySlots R e c w m p l h y
  (finish e w z.1,z.2)

theorem deferredDrive (k : Outcome → Game V n r) (h : Store)
    (m : ℕ) (p : Fin m → Event) (l : Log) :
    ((uniformOfFintype (Table R)).bind fun t =>
      Secret.ideal (drive e c w (fun z => k (finish e w z)) m p l) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words m)).bind fun y =>
      let z := wholeAt R e c w m p l h y
      (uniformOfFintype (Table R)).bind fun t => Secret.ideal (k z.1) (Deferred.oracle R z.2 t) := by
  simp only [Secret.ideal,dryDrive]
  exact defer R e c w (fun z f => Secret.ideal (k (finish e w z)) f) m p l h

def whole (h : Store) (y : Words (8*widthAttempt)) : Outcome × Store :=
  wholeAt R e c w _ order.symm (fun _ => none) h y

theorem deferredIssue (k : Outcome → Game V n r) (h : Store) :
    ((uniformOfFintype (Table R)).bind fun t =>
      Secret.ideal (issue e w c k) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words (8*widthAttempt))).bind fun y =>
      let z := whole R e c w h y
      (uniformOfFintype (Table R)).bind fun t => Secret.ideal (k z.1) (Deferred.oracle R z.2 t) := by
  exact deferredDrive R e c w k h _ order.symm (fun _ => none)

#print axioms deferredDrive
#print axioms replaySlots
#print axioms defer
#print axioms dryDrive
#print axioms whole
#print axioms deferredIssue
end V2.ZK.Campaign.Seeded.Online
