import MonitorFor

noncomputable section
namespace V2.Coupling
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local irreducible] gather

variable {I V W : Type} {n r : ℕ} (o : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)

private theorem domainDrive (c : Request) (a : Coins)
    (f : Online.Log → Game V n r) (g : Online.Log → Game W n r)
    (eq : ∀ l, scope (f l) = scope (g l))
    (m : ℕ) (p : Fin m → Event) (l : Online.Log) :
    scope (drive e c a f m p l) = scope (drive e c a g m p l) := by
  induction m generalizing l with
  | zero => exact eq _
  | succ m ih => simp only [drive,scope,ih]

private theorem castScope {s : ℕ} (eq : r = s) (t : Game V n s) :
    scope ((congrArg (Game V n) eq).mpr t) = scope t := by subst s; rfl

variable (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (t : Client I V n r)

private theorem markedFootprint (bad : Prop) : footprint (monitor t bad) = footprint t := by
  induction t generalizing bad with
  | done => rfl
  | ask b k ih => simp only [monitor,footprint,ih]
  | pay j k ih => simp only [monitor,footprint,ih]

private theorem emptyScope (x : PMF V) : scope ((show Game V 0 0 from .done x)) = ∅ := rfl

attribute [local irreducible] scope Online.drive

private theorem markedScope (bad : Prop) :
    scope (compileWith o e (calls family w (monitor t bad))) =
      scope (compileWith o e (calls family w t)) := by
  unfold calls
  induction t generalizing bad with
  | done => exact (emptyScope _).trans (emptyScope _).symm
  | @ask n r b k ih =>
    simp only [monitor,client,instantiate,compileWith]
    have eq : Online.charge n (r+1) = Online.charge n r + 1 := by unfold Online.charge; omega
    erw [castScope eq,castScope eq]
    simp only [scope,ih]
  | @pay n r j k ih =>
    simp only [monitor,client,instantiate,compileWith]
    refine (castScope (V := Option V) (n := n+1) (single n r) _).trans
      (Eq.trans ?_ (castScope (V := V) (n := n+1) (single n r) _).symm)
    simp only [scope,Online.issue]
    apply congrArg (insert _)
    apply congrArg gather
    funext u
    apply congrArg gather
    funext v
    apply congrArg (fun a => _ ∪ a)
    exact domainDrive e _ _ _ _ (fun _ => ih _ _) _ _ _

private theorem plainScope (bad : Prop) :
    scope (Online.compile e (calls family w (monitor t bad))) =
      scope (Online.compile e (calls family w t)) := by
  unfold calls
  induction t generalizing bad with
  | done => exact (emptyScope _).trans (emptyScope _).symm
  | @ask n r b k ih =>
    simp only [monitor,client,instantiate,Online.compile]
    have eq : Online.charge n (r+1) = Online.charge n r + 1 := by unfold Online.charge; omega
    erw [castScope eq,castScope eq]
    simp only [scope,ih]
  | @pay n r j k ih =>
    simp only [monitor,client,instantiate,Online.compile]
    refine (castScope (V := Option V) (n := n+1) (single n r) _).trans
      (Eq.trans ?_ (castScope (V := V) (n := n+1) (single n r) _).symm)
    simp only [scope,Online.issue]
    apply congrArg (insert _)
    apply congrArg gather
    funext u
    apply congrArg gather
    funext v
    apply congrArg (fun a => _ ∪ a)
    exact domainDrive e _ _ _ _ (fun _ => ih _ _) _ _ _

theorem sameDomain :
    universeFor o e family w (monitor t False) = universeFor o e family w t := by
  unfold universeFor
  rw [markedScope]
  unfold MultiRho3.keys domain
  rw [markedFootprint]
  exact congrArg (fun x => _ ∪ (_ ∪ x) ∪ _) (plainScope e family w t False)

#print axioms sameDomain
end V2.Coupling
