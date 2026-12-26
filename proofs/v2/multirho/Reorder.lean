import LazyCampaign
import Counter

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

open Forest Forest.Derivation Forest.Derivation.Extended Observer
variable (π : Equiv.Perm Expansion) (e : Fin orderF ≃ Sound.F)
  (p : Public) (d : Digest) (H : Hash) (s : Digest)

def perAttempt : Equiv.Perm Bundle :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr π (Equiv.refl _))

def readBundle := material e ∘ perAttempt π

def reordered : Batch :=
  batch p d (fun _ _ _ => 0) (fun _ => ⟨[],[],fun _ => 0,0⟩)
    (readBundle π e) privateCoins (fun x hx => sanitised e (perAttempt π x) hx)

theorem reorderedLaw :
    (uniformOfFintype AllWords).map (reordered π e p d).emit = freshCoins e := by
  have eq := reindex (perAttempt π) (readBundle π e) (material e) (fun _ => rfl)
  refine (Schedule.joint (readBundle π e) (fun y z => PMF.pure (privateCoins y z))).trans ?_
  rw [eq]
  rfl

def permSeed : Coins where
  expansion i := π (fun j => expansionWord H p d s (i,j))
  ok i :=
    let x := row H p d s i
    if x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0 ∧ usable e (π (fun j => expansionWord H p d s (i,j)))
      then true else false
  salt := saltWord H p d s

theorem permSeedOnly (w : AllWords) :
    (reordered π e p d).emit (direct (reordered π e p d).toProgram H w internal) =
      permSeed π e p d H (w rootSlot) := by
  let y := direct (Online.draw e p d).toProgram H w internal
  have rr (i : Fin 8) : ((alloc y).1.1 i).1 = row H p d (w rootSlot) i := by
    funext j
    rw [Schedule.rows,← rowAt,← oldEq e H p d w]
    rfl
  have bb (i : Fin 8) : ((alloc y).1.1 i).2.1 =
      fun j => expansionWord H p d (w rootSlot) (i,j) :=
    funext fun j => blockEq e H p d w (i,j)
  change privateCoins (y ∘ treeSlot) (readBundle π e (alloc y).1.1) = _
  have salts (t j) : y (treeSlot (t,.inl j)) = saltWord H p d (w rootSlot) t j :=
    saltEq e H p d w t j
  simp only [privateCoins,readBundle,Function.comp_apply,material,Online.supply,perAttempt,
    Equiv.piCongrRight_apply,Equiv.prodCongr_apply,Pi.map,Prod.map,Equiv.refl_apply,rr,bb,salts,permSeed]

variable {I V : Type} {n r : ℕ}

def compileWith : {n r : ℕ} → Online.Calls V n r → Game V n (Online.charge n r)
  | _,_,.done v => .done v
  | n,r+1,.ask b t => by
    rw [show Online.charge n (r+1) = Online.charge n r + 1 by unfold Online.charge; omega]
    exact .ask b fun z => compileWith (t z)
  | _,_,.pay c t => by
    rw [single]
    exact .ask (List.ofFn c.publicInput.bytes) fun u =>
      .pay (reordered π e c.publicInput u) (freshCoins e)
        (by rw [reorderedLaw]; exact (ZK.Close.same _).mono (by rw [Seeded.Strict.floorValue]; positivity))
        fun a => Online.issue e a c fun y => compileWith (t y)

def executeWith : {n r : ℕ} → Online.Calls V n r → (Fin n → Digest) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask k t,x => executeWith (t (H k)) x
  | _,_,.pay b t,x =>
    let a := permSeed π e b.publicInput (H (List.ofFn b.publicInput.bytes)) H (x 0)
    executeWith (t (visit e H b a 7 le_rfl)) (Fin.tail x)

theorem fixedWith (t : Online.Calls V n r) :
    fixed H (compileWith π e t) =
      (uniformOfFintype (Fin n → Digest)).bind (executeWith π e H t) := by
  induction t with
  | done v => simp only [compileWith,fixed,executeWith,bind_const]
  | @ask n r b t ih =>
    rw [compileWith]
    refine (castFixed H (show Online.charge n (r+1) = Online.charge n r + 1 by
      unfold Online.charge; omega) _).trans ?_
    rw [fixed,ih]
    rfl
  | @pay n r b t ih =>
    rw [compileWith]
    refine (castFixed H (single n r) _).trans ?_
    rw [fixed,fixed,Deferred.replace rootSlot,
      Hybrid.Lazy.split (Fin.consEquiv (fun _ : Fin (n+1) => Digest)).symm]
    apply congrArg (PMF.bind _)
    funext z
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,executeWith,Fin.cons_zero,Fin.tail_cons,
      permSeedOnly,Online.issue,fixedDrive,visitEq,Function.update_self,bind_const]
    exact ih _

theorem idealWith (t : Online.Calls V n r) :
    Secret.ideal (compileWith π e t) H = Secret.ideal (Online.compile e t) H := by
  induction t with
  | done => rfl
  | @ask n r b t ih =>
    rw [askIdeal,compileWith]
    refine (castIdeal (show Online.charge n (r+1) = Online.charge n r + 1 by
      unfold Online.charge; omega) _ H).trans ?_
    exact ih _
  | @pay n r b t ih =>
    rw [compileWith,Online.compile]
    refine (castIdeal (single n r) _ H).trans (Eq.trans ?_ (castIdeal (single n r) _ H).symm)
    rw [stepAsk,stepAsk,Secret.payIdeal,Secret.payIdeal]
    let K (a : Coins) := Secret.ideal (Online.compile e (t (resultOf e H b a))) H
    have eq := congrArg (fun p : PMF Coins => p.bind K)
      ((reorderedLaw π e b.publicInput (H (List.ofFn b.publicInput.bytes))).trans
        (drawLaw e b.publicInput (H (List.ofFn b.publicInput.bytes))).symm)
    simp only [bind_map] at eq
    have driveLaw (a : Coins) (k : Outcome → Game V n (Online.charge n r)) :
        Secret.ideal (Online.issue e a b k) H = Secret.ideal (k (resultOf e H b a)) H := by
      simp only [Online.issue,Secret.ideal,dryDrive,resultOf,logOf]
    simp only [experiment,driveLaw,ih]
    exact eq

#print axioms permSeedOnly
#print axioms fixedWith
#print axioms idealWith
end V2.MultiRho
