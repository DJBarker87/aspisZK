import AspisRR197Kernel
import AspisRR207Reorder

/-! Round 208, item 1: separating the root coordinates of the `n`-tree carrier.

Two carriers describe `n` honest trees. Round 207's `Car T n` (one `FullTree T` per stage,
nested) is the carrier of the sampled chain; round 197's `XN n tree` holds the same trees as a
function `Fin n → FullTree tree` next to the seeds, salts and hidden labels. This module

* identifies the two (`carEquiv`, `mean_car_fun`): the average over `Car T n` of a function of
  the `n` trees is the average over `Fin n → FullTree T`, stage `j` using coordinate `j`
  (`carEquiv_zero`, `carEquiv_succ`);
* separates, for a node tree `T = .node l r`, the root coordinate of every tree from the rest
  (`rootsEquiv`, `mean_roots`, `mean_XN_roots`): the average over `XN n (.node l r)` is the
  average over the seeds, salts, labels and root-free children, then an independent average
  over the `n` roots;
* shows that no guard coordinate, no label, no seed and hence no `abstractDanger` event reads a
  root (`gdN_packN`, `danger_packN`): the root of a call is the only part of its tree that the
  public phase of the reference campaign may depend on;
* `kernel_XN_fixed_roots`: round 197's three-term estimate with the root vector frozen, for
  every program, so the program may depend on the roots.

Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round208
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197 AspisRR.Round207
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-! ### `Car T n` against `Fin n → FullTree T` -/

def carFun (T : Round176.HashTree) : (n : Nat) → Car T n → (Fin n → FullTree T)
  | 0 => fun _ => Fin.elim0
  | k + 1 => fun c => Fin.cons c.1 (carFun T k c.2)

def carInv (T : Round176.HashTree) : (n : Nat) → (Fin n → FullTree T) → Car T n
  | 0 => fun _ => ()
  | k + 1 => fun f => (f 0, carInv T k (fun i => f i.succ))

theorem carInv_carFun (T : Round176.HashTree) :
    ∀ (n : Nat) (c : Car T n), carInv T n (carFun T n c) = c
  | 0, c => rfl
  | k + 1, c => by
    show ((Fin.cons c.1 (carFun T k c.2) : Fin (k + 1) → FullTree T) 0,
      carInv T k (fun i => (Fin.cons c.1 (carFun T k c.2) : Fin (k + 1) → FullTree T) i.succ)) = c
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [carInv_carFun T k c.2]
    exact rfl

theorem carFun_carInv (T : Round176.HashTree) :
    ∀ (n : Nat) (f : Fin n → FullTree T), carFun T n (carInv T n f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | k + 1, f => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · show (Fin.cons (f 0) (carFun T k (carInv T k (fun i => f i.succ))) :
        Fin (k + 1) → FullTree T) j.succ = f j.succ
      rw [Fin.cons_succ, carFun_carInv T k]

def carEquiv (T : Round176.HashTree) (n : Nat) : Car T n ≃ (Fin n → FullTree T) :=
  ⟨carFun T n, carInv T n, carInv_carFun T n, carFun_carInv T n⟩

theorem carEquiv_succ_zero (T : Round176.HashTree) (k : Nat) (t : FullTree T) (c : Car T k) :
    carEquiv T (k + 1) (t, c) 0 = t := rfl

theorem carEquiv_succ_succ (T : Round176.HashTree) (k : Nat) (t : FullTree T) (c : Car T k)
    (i : Fin k) : carEquiv T (k + 1) (t, c) i.succ = carEquiv T k c i := rfl

theorem mean_car_fun (T : Round176.HashTree) (n : Nat) (f : (Fin n → FullTree T) → ℚ) :
    mean (fun c : Car T n => f (carEquiv T n c)) = mean f :=
  mean_equiv (carEquiv T n) f

/-! ### The root coordinate of a node tree -/

/-- The children of a node tree: everything but the root coordinate. -/
abbrev RChildren (l r : Round176.HashTree) : Type := FullTree l × FullTree r

def rPack {l r : Round176.HashTree} (y : RChildren l r) (ρ : State) : FullTree (.node l r) :=
  (y.1, y.2, ρ)

def rootEquiv (l r : Round176.HashTree) : FullTree (.node l r) ≃ RChildren l r × State where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun p := rPack p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

def rPackN {n : Nat} {l r : Round176.HashTree} (y : Fin n → RChildren l r) (ρ : Fin n → State) :
    Fin n → FullTree (.node l r) := fun a => rPack (y a) (ρ a)

def rootsEquiv (n : Nat) (l r : Round176.HashTree) :
    (Fin n → FullTree (.node l r)) ≃ (Fin n → RChildren l r) × (Fin n → State) where
  toFun f := (fun a => ((f a).1, (f a).2.1), fun a => (f a).2.2)
  invFun p := rPackN p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem rootsEquiv_symm (n : Nat) (l r : Round176.HashTree) (y : Fin n → RChildren l r)
    (ρ : Fin n → State) : (rootsEquiv n l r).symm (y, ρ) = rPackN y ρ := rfl

/-- The average over `n` node trees is the average over their root-free children, then over
the `n` roots. -/
theorem mean_roots {n : Nat} {l r : Round176.HashTree} (g : (Fin n → FullTree (.node l r)) → ℚ) :
    mean g = mean (fun y : Fin n → RChildren l r =>
      mean (fun ρ : Fin n → State => g (rPackN y ρ))) := by
  have h := mean_equiv (rootsEquiv n l r).symm g
  rw [← h, mean_prod (fun (y : Fin n → RChildren l r) (ρ : Fin n → State) =>
    g ((rootsEquiv n l r).symm (y, ρ)))]
  exact mean_congr fun y => mean_congr fun ρ => rfl

/-- The same on the carrier of round 197: seeds, salts, labels, then the root-free children
and independently the roots. -/
theorem mean_XN_roots {n : Nat} {l r : Round176.HashTree} (f : XN n (.node l r) → ℚ) :
    mean f = mean (fun a : Fin n → State =>
      mean (fun s : SaltN n =>
        mean (fun lab : Fin (Bc n) → State =>
          mean (fun y : Fin n → RChildren l r =>
            mean (fun ρ : Fin n → State => f (a, s, lab, rPackN y ρ)))))) := by
  have e1 := mean_prod (fun (a : Fin n → State)
    (q : SaltN n × ((Fin (Bc n) → State) × (Fin n → FullTree (.node l r)))) => f (a, q))
  have e2 := fun a : Fin n → State => mean_prod (fun (s : SaltN n)
    (q : (Fin (Bc n) → State) × (Fin n → FullTree (.node l r))) => f (a, s, q))
  have e3 := fun (a : Fin n → State) (s : SaltN n) => mean_prod (fun (lab : Fin (Bc n) → State)
    (d : Fin n → FullTree (.node l r)) => f (a, s, lab, d))
  refine e1.trans (mean_congr fun a => (e2 a).trans (mean_congr fun s => (e3 a s).trans
    (mean_congr fun lab => ?_)))
  exact mean_roots (fun d => f (a, s, lab, d))

/-! ### No guard, label, seed or danger event reads a root -/

theorem gdN_rPackN {n : Nat} {l r : Round176.HashTree} (a : Fin n → State) (s : SaltN n)
    (lab : Fin (Bc n) → State) (y : Fin n → RChildren l r) (ρ ρ' : Fin n → State)
    (g : Fin (Gc n)) :
    gdN (.node l r) (a, s, lab, rPackN y ρ) g = gdN (.node l r) (a, s, lab, rPackN y ρ') g := rfl

theorem danger_rPackN {n : Nat} {l r : Round176.HashTree} (a : Fin n → State) (s : SaltN n)
    (lab : Fin (Bc n) → State) (y : Fin n → RChildren l r) (ρ ρ' : Fin n → State)
    (seedDecode : Fin n → Bytes → Bytes) (guardDecode : Fin (Gc n) → Bytes → Bytes)
    (input : Bytes) :
    Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
      (fun j (x : XN n (.node l r)) => x.2.2.1 j) (fun i (x : XN n (.node l r)) => x.1 i)
      (fun g x => gdN (.node l r) x g) seedDecode guardDecode (a, s, lab, rPackN y ρ) input ↔
    Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
      (fun j (x : XN n (.node l r)) => x.2.2.1 j) (fun i (x : XN n (.node l r)) => x.1 i)
      (fun g x => gdN (.node l r) x g) seedDecode guardDecode (a, s, lab, rPackN y ρ') input :=
  Iff.rfl

/-- Round 197's three-term estimate with the root vector frozen at `ρ0`: the average over the
seeds, salts, labels and root-free children of the first-bad indicator for a program that may
be chosen after `ρ0`. `good` may not read the roots. -/
theorem kernel_XN_fixed_roots {O : Type} {n : Nat} {l r : Round176.HashTree}
    (hi : internal (.node l r) = 262143)
    (good : XN n (.node l r) → Prop)
    (goodRoot : ∀ (a : Fin n → State) (s : SaltN n) (lab : Fin (Bc n) → State)
      (y : Fin n → RChildren l r) (ρ ρ' : Fin n → State),
      good (a, s, lab, rPackN y ρ) ↔ good (a, s, lab, rPackN y ρ'))
    (W Q : Nat) (seedDecode : Fin n → Bytes → Bytes) (guardDecode : Fin (Gc n) → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) (ρ0 : Fin n → State) :
    mean (fun a : Fin n → State =>
      mean (fun s : SaltN n =>
        mean (fun lab : Fin (Bc n) → State =>
          mean (fun y : Fin n → RChildren l r =>
            lazyMean (Round182.budgetReference Q W [] p) base (fun z =>
              if good (a, s, lab, rPackN y ρ0) ∧ ∃ input answer, (input, answer) ∈ z.1 ∧
                Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
                  (fun j (x : XN n (.node l r)) => x.2.2.1 j)
                  (fun i (x : XN n (.node l r)) => x.1 i)
                  (fun g x => gdN (.node l r) x g) seedDecode guardDecode
                  (a, s, lab, rPackN y ρ0) input
              then (1 : ℚ) else 0))))) ≤ threeTermN n W Q := by
  have k := kernel_XN n (.node l r) hi good W Q seedDecode guardDecode p base
  rw [mean_XN_roots] at k
  refine le_trans (le_of_eq ?_) k
  refine mean_congr fun a => mean_congr fun s => mean_congr fun lab => mean_congr fun y => ?_
  rw [← mean_const (X := Fin n → State)
    (lazyMean (Round182.budgetReference Q W [] p) base (fun z =>
      if good (a, s, lab, rPackN y ρ0) ∧ ∃ input answer, (input, answer) ∈ z.1 ∧
        Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
          (fun j (x : XN n (.node l r)) => x.2.2.1 j) (fun i (x : XN n (.node l r)) => x.1 i)
          (fun g x => gdN (.node l r) x g) seedDecode guardDecode
          (a, s, lab, rPackN y ρ0) input
      then (1 : ℚ) else 0))]
  refine mean_congr fun ρ => ?_
  congr 1
  funext z
  simp only [goodRoot a s lab y ρ0 ρ, danger_rPackN a s lab y ρ0 ρ seedDecode guardDecode]

#print axioms mean_car_fun
#print axioms mean_roots
#print axioms mean_XN_roots
#print axioms kernel_XN_fixed_roots
end AspisRR.Round208
end
