import nkwallet.join.TraceNoiseFullNK
import Seeds

noncomputable section
namespace V2.MultiRho.NK
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open ProverRefine3.NK PrivateDraws

/-- Scan the first block before consulting the second. -/
theorem scanPair (p : Pair) : baseWord p =
    match first8Digest (p 0) with
    | some m => some m
    | none => first8Digest (p 1) := by
  have cut (m : ℕ) (v : Fin (m+8) → Fin (2^31)) :
      first (ZK.draw baseEquiv) (m+8) v =
        (first (ZK.draw baseEquiv) m (fun j => v ⟨j.val,by omega⟩)).or
          (first (ZK.draw baseEquiv) 8 (fun j => v ⟨m+j.val,by omega⟩)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have front : PrivateDraws.first (ZK.draw baseEquiv) (m+1) (fun j => v ⟨j.val,by omega⟩) =
          if (ZK.draw baseEquiv (v 0)).isSome then ZK.draw baseEquiv (v 0)
          else PrivateDraws.first (ZK.draw baseEquiv) m (fun j => Fin.tail v ⟨j.val,by omega⟩) := rfl
      rw [PrivateDraws.first,front]
      split
      · rename_i h
        cases he : ZK.draw baseEquiv (v 0) with
        | some => rfl
        | none => rw [he] at h; contradiction
      · rw [ih]
        have tail : (fun j : Fin 8 => Fin.tail v ⟨m+j.val,by omega⟩) =
            (fun j => v ⟨m+1+j.val,by omega⟩) := by
          funext j
          exact congrArg v (Fin.ext (show m+j.val+1 = m+1+j.val by omega))
        rw [tail]
  have a (i : Fin 2) :
      first (ZK.draw baseEquiv) 8 (fun j => (unpack p).1 (finProdFinEquiv (i,j))) =
        first8Digest (p i) :=
    congrArg (first (ZK.draw baseEquiv) 8) (funext fun j => Fin.ext (low p i j))
  unfold baseWord
  rw [cut 8]
  have a0 : first (ZK.draw baseEquiv) 8 (fun j => (unpack p).1 ⟨j.val,by omega⟩) =
      first8Digest (p 0) := by
    rw [← a]
    rfl
  have a1 : first (ZK.draw baseEquiv) 8 (fun j => (unpack p).1 ⟨8+j.val,by omega⟩) =
      first8Digest (p 1) := by
    rw [← a]
    congr 1
    funext j
    exact congrArg (unpack p).1 (Fin.ext (show 8+j.val = j.val + 8*1 by omega))
  rw [a0,a1]
  cases first8Digest (p 0) <;> rfl

/-- If the first block succeeds, keep the last unused block as the ignored
second member of the pair. Otherwise the next block belongs to this draw. -/
def pack : (n L : ℕ) → 2*n ≤ L → (Fin L → Digest) → Fin n → Pair
  | 0,_,_,_ => Fin.elim0
  | n+1,L,h,b =>
    let hit := (first8Digest (b ⟨0,by omega⟩)).isSome
    Fin.cons (α := fun _ => Pair)
      (fun i => if i = 0 then b ⟨0,by omega⟩ else
        if hit then b ⟨2*n+1,by omega⟩ else b ⟨1,by omega⟩)
      (if hit then pack n (L-1) (by omega) (fun j => b ⟨j.val+1,by omega⟩)
       else pack n (L-2) (by omega) (fun j => b ⟨j.val+2,by omega⟩))

def collect : (n : ℕ) → (Fin n → Pair) → Option (Fin n → Sound.M)
  | 0,_ => some Fin.elim0
  | n+1,x => (baseWord (x 0)).bind fun m =>
      (collect n (Fin.tail x)).map (Fin.cons (α := fun _ => Sound.M) m)

theorem running (n L : ℕ) (h : 2*n ≤ L) (b : Fin L → Digest) :
    collect n (pack n L h b) = rustRunningTape n L h b := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [pack,collect,rustRunningTape]
    simp only [Fin.cons_zero,Fin.tail_cons,scanPair,ite_true,show (1 : Fin 2) ≠ 0 by decide,
      ite_false]
    cases he : first8Digest (b ⟨0,by omega⟩) with
    | some => simp only [Option.isSome_some,ite_true,ih,Option.bind_some]
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,ih]
      cases first8Digest (b ⟨1,by omega⟩) <;> rfl

theorem recoverBlocks (n L : ℕ) (h : 2*n ≤ L) (b c : Fin L → Digest)
    (eq : pack n L h b = pack n L h c) :
    ∀ j : Fin L, j.val < 2*n → b j = c j := by
  induction n generalizing L with
  | zero => intro j hj; omega
  | succ n ih =>
    have head := congrFun (congrFun eq 0) 0
    have second := congrFun (congrFun eq 0) 1
    have tail := congrArg (Fin.tail (α := fun _ => Pair)) eq
    simp only [pack,Fin.cons_zero,ite_true] at head
    simp only [pack,Fin.cons_zero,Fin.tail_cons,show (1 : Fin 2) ≠ 0 by decide,
      ite_false,head] at second tail
    intro j hj
    by_cases zero : j.val = 0
    · exact (congrArg b (Fin.ext zero)).trans (head.trans (congrArg c (Fin.ext zero.symm)))
    cases he : (first8Digest (c ⟨0,by omega⟩)).isSome <;>
      simp only [he,Bool.false_eq_true,ite_false,ite_true] at second tail
    · by_cases one : j.val = 1
      · exact (congrArg b (Fin.ext one)).trans (second.trans (congrArg c (Fin.ext one.symm)))
      have restEq := ih _ _ _ _ tail ⟨j.val-2,by omega⟩ (by dsimp; omega)
      exact (congrArg b (Fin.ext (by dsimp; omega))).trans
        (restEq.trans (congrArg c (Fin.ext (by dsimp; omega))))
    · by_cases last : j.val = 2*n+1
      · exact (congrArg b (Fin.ext last)).trans (second.trans (congrArg c (Fin.ext last.symm)))
      have restEq := ih _ _ _ _ tail ⟨j.val-1,by omega⟩ (by dsimp; omega)
      exact (congrArg b (Fin.ext (by dsimp; omega))).trans
        (restEq.trans (congrArg c (Fin.ext (by dsimp; omega))))

def flattenPairs (n : ℕ) (x : Fin n → Pair) (i : Fin (n*2)) :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem counterIndex (n : ℕ) (x : Fin n → Pair) (j : Forest.Blocks n) :
    flattenPairs n x ⟨counter j,by unfold counter; omega⟩ = x j.1 j.2 := by
  have hi : (⟨counter j,by unfold counter; omega⟩ : Fin (n*2)) = finProdFinEquiv j :=
    Fin.ext (show 2*j.1.val+j.2.val = j.2.val+2*j.1.val by omega)
  rw [hi,flattenPairs,Equiv.symm_apply_apply]

def rolling (n : ℕ) : Equiv.Perm (Fin n → Pair) :=
  Equiv.ofBijective (fun x => pack n (n*2) (by omega) (flattenPairs n x))
    (Finite.injective_iff_bijective.mp (by
      intro x y eq
      have same := recoverBlocks n (n*2) (by omega) (flattenPairs n x) (flattenPairs n y) eq
      funext i j
      rw [← counterIndex n x (i,j),← counterIndex n y (i,j)]
      apply same
      dsimp only [counter]
      omega))

/-- The private expansion in each attempt may be rearranged independently. -/
def traceOrder : Equiv.Perm Observer.Expansion :=
  Forest.tapes.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (rolling 8250)
    (Equiv.refl _))).trans Forest.tapes.symm)

theorem traceOrderLaw (x : Observer.Expansion) :
    collect 8250 (Forest.tapes (traceOrder x)).2.1 =
      rustRunningTape 8250 (8250*2) (by decide) (flattenPairs 8250 (Forest.tapes x).2.1) := by
  simp only [traceOrder,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply]
  exact running _ _ _ _

#print axioms running
#print axioms traceOrderLaw
end V2.MultiRho.NK
