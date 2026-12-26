import fgred.Privacy

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Chain
open Capacity Stage
set_option synthInstance.maxSize 4096

/-- The observer can interleave queries in both directions and stop on any
branch. Include public wallet computations in the same dialogue. -/
inductive Dialog (n : ℕ) where
  | finish (target : Fin n) (guess : Tail)
  | query (inverse : Bool) (x : W) (next : W → Dialog n)

variable {n : ℕ}

def exchange (π : Oracle) : Dialog n → (Fin n × Tail) × List (Row W)
  | .finish i a => ((i,a),[])
  | .query inv x next =>
    let y := if inv then π.symm x else π x
    let z := exchange π (next y)
    (z.1,(if inv then (y,x) else (x,y)) :: z.2)

theorem recorded (π : Oracle) (d : Dialog n) :
    ∀ e ∈ (exchange π d).2, agrees π e := by
  induction d with
  | finish => simp [exchange]
  | query inv x next ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · cases inv <;> simp [agrees]
    · exact ih _ _ m

theorem stable (π ρ : Oracle) (d : Dialog n)
    (h : ∀ e ∈ (exchange π d).2, agrees ρ e) :
    exchange ρ d = exchange π d := by
  induction d with
  | finish => rfl
  | query inv x next ih =>
    let y := if inv then π.symm x else π x
    have eq : (if inv then ρ.symm x else ρ x) = y := by
      have a := h (if inv then (y,x) else (x,y)) List.mem_cons_self
      cases inv
      · exact a
      · exact (ρ.symm_apply_eq.mpr a.symm)
    have k := ih y (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [exchange,eq,k]
    rfl

/-- A policy determines amounts from earlier visible replies. All keys may
be registered up front. The observer sees the digest of every owner,
nullifier and change commitment and the complete recipient salt. -/
structure Policy (n : ℕ) where
  amount : View n → Fin n → M
  early : ∀ v w i, (∀ j, order j < order (i,commit) → v j = w j) →
    amount v i = amount w i
  observer : View n → W → (Fin n → W) → Dialog n

variable (s : Setup n) (a : Policy n)
def bases (v : View n) (π : Oracle) := fun i => π (firstNote s v i)
def dialogue (v : View n) (π : Oracle) := a.observer v (π (as2d s)) (bases s v π)

def play (v : View n) (π : Oracle) : Public n :=
  let d := exchange π (dialogue s a v π)
  ⟨π (as2d s),bases s v π,a.amount v,d.1.1,d.1.2,
    (as2d s,π (as2d s)) :: ((List.finRange n).map
      (fun i => (firstNote s v i,bases s v π i)) ++ d.2)⟩

def client : Client s where
  play := play s a
  deposit _ _ := rfl
  first _ _ _ := rfl
  recorded v π e he := by
    rcases List.mem_cons.mp he with rfl|hm
    · rfl
    rcases List.mem_append.mp hm with base|tail
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp base
      rfl
    · exact recorded π _ e tail
  stable v π ρ h := by
    have dep : ρ (as2d s) = π (as2d s) := h (as2d s,π (as2d s)) List.mem_cons_self
    have b : bases s v ρ = bases s v π := by
      funext i
      exact h (firstNote s v i,bases s v π i) (List.mem_cons_of_mem _
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,by simp,rfl⟩))))
    have e : dialogue s a v ρ = dialogue s a v π := by rw [dialogue,dialogue,b,dep]
    have ok := stable π ρ (dialogue s a v π) (fun z hz =>
      h z (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hz))))
    simp only [play,e,ok,b,dep]
  amounts v w _ i := a.early v w i

theorem adaptive {k Q u : ℕ} (r : View n → Oracle → Work.Receipt k)
    (paid : ∀ v π, (exchange π (dialogue s a v π)).2.length + (r v π).total ≤ Q+u) :
    losses (game s (client s a)) * V2.Sound.p ^ 6 ≤
      exclusions (6*n) (Q+u+1+n) * Nat.card (Oracle × Key n) := by
  have total := d1Privacy s (client s a) (Q := Q) (u := u+1+7*n) r (by
    intro v π
    rw [meter]
    simp only [client,play,List.length_cons,List.length_append,List.length_map,List.length_finRange]
    have := paid v π
    omega)
  rw [show Q+(u+1+7*n)-6*n = Q+u+1+n by omega] at total
  exact total

/-- Compute the public commitment when the owner, salt and value are known. -/
def publish (pk : Visible) (salt : Head × Tail) (value asset : M) (next : W → Dialog n) :=
  Dialog.query false (note pk salt.1) fun t =>
    .query false (t.1 + salt.2,t.2.1,absorb t value asset) next

def received (v : View n) (i : Fin n) : Head × Tail :=
  ((v (i,recipient)).2.2.1,(v (i,recipient)).1)

/-- Deposit three units, transfer one unit twice to a known recipient with
zero fees. The observer computes the deposit and both recipient commitments
before choosing the target based on an inverse reply. -/
def examplePolicy (pk : Visible) (asset : M) : Policy 2 where
  amount _ i := if i = 0 then 2 else 1
  early _ _ _ _ := rfl
  observer v dep _ :=
    publish (v (0,owner)) (depositSalt dep) 3 asset fun z =>
    publish pk (received v 0) 1 asset fun x =>
    publish pk (received v 1) 1 asset fun w =>
    .query true (x.1,z.1,w.2.2) fun y =>
    .finish (if y.1 0 = 0 then 0 else 1) y.1

theorem exampleBound (setup : Setup 2) (pk : Visible) :
    losses (game setup (client setup (examplePolicy pk setup.asset))) * V2.Sound.p ^ 6 ≤
      529 * Nat.card (Oracle × Key 2) :=
  adaptive setup (examplePolicy pk setup.asset) (Q := 7) (u := 0) (k := 0) (fun _ _ => ⟨[],[],[]⟩)
    (fun _ _ => le_rfl)

#print axioms recorded
#print axioms stable
#print axioms client
#print axioms adaptive
#print axioms exampleBound
end Chain
end V2Model.FG
