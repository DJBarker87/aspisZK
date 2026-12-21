import front.Cache

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}

open V2.ZK3.Campaign.Seeded.Online.Wire

def vector : {l : ℕ} → (Fin l → Program α) → Program (Fin l → α)
  | 0, _ => pure Fin.elim0
  | _+1, f => do
    let a ← f 0
    let t ← vector (Fin.tail f)
    return Fin.cons a t

theorem eval_vector {l : ℕ} (f : Fin l → Program α) (g : Fin l → α) (w : ℕ)
    (step : ∀ i, eval (f i) = (g i,w)) : eval (vector f) = (g,w*l) := by
  induction l with
  | zero =>
    rw [vector,eval_pure,Nat.mul_zero]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ l ih =>
    rw [vector,eval_bind,step,eval_bind,ih (Fin.tail f) (Fin.tail g) (fun i => step i.succ),eval_pure]
    simp [Fin.cons_self_tail, Nat.mul_succ, Nat.add_comm]

def tab [Fintype I] (f : I → Program α) : Program (I → α) := do
  let e := Fintype.equivFin I
  let t ← vector (fun i => f (e.symm i))
  return fun i => t (e i)

theorem eval_tab [Fintype I] (f : I → Program α) (g : I → α) (w : ℕ)
    (step : ∀ i, eval (f i) = (g i,w)) : eval (tab f) = (g,w*Fintype.card I) := by
  let e := Fintype.equivFin I
  rw [tab,eval_bind,eval_vector _ (g ∘ e.symm) w (fun i => step _),eval_pure]
  simp [e]

def commitNote (pk salt : Key) (value asset : M24) : Program Key := do
  let init : StateM := fun i => if i = 14 then 0x41530003 else if i = 15 then 22 else 0
  let a : StateM := fun i =>
    if hi : i < 10 then pk ⟨i,hi⟩ else if hi2 : i < 14 then salt ⟨i-10,by omega⟩ else 0
  let mid ← block init a
  let b : StateM := fun i =>
    if hi : i < 6 then salt ⟨i+4,by omega⟩ else if i = 6 then value else if i = 7 then asset else 0
  return firstTen (← block mid b)

theorem eval_commitNote (pk salt : Key) (v a : M24) :
    eval (commitNote pk salt v a) = (modelPoseidon24Ops.noteCommitment pk v a salt,2) := rfl

structure Outputs where
  changeOwner : Key
  recipientOwner : Key
  change : Fin (2^30)
  amount : Fin (2^30)

def truth (p : Prop) := decide p

structure Item where
  reply : Disclosure
  allowed : Bool

variable (g : Game d1 I V h n r k) (W : Wallet g)
    (outs : Keys h → I → Outputs) (x : Keys h)

/-- The public menu is supplied with openings for its enabled outputs. -/
def Matches :=
  ∀ x i, let b := g.spend x i
         let p := (g.wallet x i).data
         let o := outs x i
         let salt := b.path.salt d1 x
         p.change = modelPoseidon24Ops.noteCommitment o.changeOwner o.change.val p.asset
           (d1 false (x b.key) salt) ∧
         (p.transfer = true → p.recipient = modelPoseidon24Ops.noteCommitment
           o.recipientOwner o.amount.val p.asset (d1 true (x b.key) salt))

/-- Check the public fields against the openings and use the computed salt
in the delivery. Evaluate both roles even for a withdrawal. -/
def item (owners : Fin h → Key) (c : Cache h) (i : I) : Program Item := do
  let b := g.spend x i
  let p := g.wallet x i
  let a := p.data
  let o := outs x i
  let s := c.read b.path
  let inp ← commitNote (owners b.key) s (W.value x i).val a.asset
  let t ← serialState (joinInput (x b.key) s)
  let ch := packed (← block t (fun j => if j = 0 then domain false else 0))
  let recp := packed (← block t (fun j => if j = 0 then domain true else 0))
  let change ← commitNote o.changeOwner ch o.change.val a.asset
  let recipient ← commitNote o.recipientOwner recp o.amount.val a.asset
  let delivered := if g.recipient i && a.transfer then some (recp,g.plaintext x i) else none
  return ⟨⟨p,delivered⟩,truth (sentinels inp a.change a.recipient a.transfer ∧
    firstTen t = a.nullifier ∧ a.change = change ∧ (a.transfer = true → a.recipient = recipient))⟩

def safe (i : I) :=
  let b := g.spend x i
  let p := (g.wallet x i).data
  sentinels (Opening.mk (x b.key) (b.path.salt d1 x) (W.value x i) p.asset).digest
    p.change p.recipient p.transfer

def intended (i : I) : Item := ⟨answer g x i, truth (safe g W x i)⟩

theorem eval_item (agree : Matches g outs) (c : Cache h) (i : I)
    (hit : c.read (g.spend x i).path = (g.spend x i).path.salt d1 x) :
    eval (item g W outs x (owner ∘ x) c i) = (intended g W x i,10) := by
  let b := g.spend x i
  let a := (g.wallet x i).data
  let o := outs x i
  let s := b.path.salt d1 x
  let ch := modelPoseidon24Ops.noteCommitment o.changeOwner o.change.val a.asset (d1 false (x b.key) s)
  let recp := modelPoseidon24Ops.noteCommitment o.recipientOwner o.amount.val a.asset (d1 true (x b.key) s)
  have eq : (safe g W x i ∧ nf (b.input d1 x) = a.nullifier ∧ a.change = ch ∧
      (a.transfer = true → a.recipient = recp)) ↔ safe g W x i :=
    ⟨And.left,fun h => ⟨h,g.serial x i,agree x i⟩⟩
  simp only [item, hit]
  change (Item.mk (answer g x i) (truth (safe g W x i ∧ nf (b.input d1 x) = a.nullifier ∧
    a.change = ch ∧ (a.transfer = true → a.recipient = recp))),10) = _
  simp only [eq,intended]

variable [Fintype I]

def paths := ((Finset.univ : Finset I).toList.map fun i => (g.spend x i).path)

def menu : Program (Cache h × (Fin h → Key) × (I → Item)) := do
  let owners ← vector (fun j => account (x j))
  let c ← populate x empty (paths g x)
  return (c, owners, ← tab (item g W outs x owners c))

def initial := (eval (populate x empty (paths g x))).1

theorem eval_menu (agree : Matches g outs) :
    eval (menu g W outs x) =
      ((initial g x,owner ∘ x,intended g W x),h + work (forest (paths g x)) + 10 * Fintype.card I) := by
  obtain ⟨valid,keys,paid⟩ := build x (paths g x)
  have hit (i : I) : (initial g x).read (g.spend x i).path = (g.spend x i).path.salt d1 x := by
    apply valid
    rw [keys]
    exact root_mem (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  have tabulated := eval_tab _ _ _ (fun i => eval_item g W outs x agree (initial g x) i (hit i))
  have own := eval_vector (fun j => account (x j)) (owner ∘ x) 1 (fun _ => rfl)
  simp only [menu,eval_bind,own]
  simp only [initial] at tabulated
  simp only [eval_pure,paid,Nat.one_mul,Nat.add_zero,Nat.add_assoc]
  erw [tabulated]
  rfl

def allowed (t : I → Item) := decide (∀ i, (t i).allowed = true)

theorem allowed_eq : allowed (intended g W x) = decide (good g W x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowed,intended,truth,decide_eq_true_eq]
  exact Iff.rfl

#print axioms eval_vector
#print axioms eval_tab
#print axioms eval_item
#print axioms eval_menu
#print axioms allowed_eq
end V2Model.D1Route.Concrete
