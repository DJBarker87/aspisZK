import Algebra11
namespace V2.Prover11.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2 V2.ProverRefine4
open V2.Prover10.Frames V2.Prover9
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def coord (a : FNat) (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2.1 | 3 => a.2.2.2.1 | _ => a.2.2.2.2

def packF (a : FNat) : Bytes := (List.ofFn (fun i => le32 (coord a i % pNat))).flatten
def packG (a : GNat) : Bytes := packF a.1 ++ packF a.2

theorem coords (a : FNat) (k : Fin 5) :
    (Payload.quinticBasis (evalF a) k).val = coord a k % pNat := by
  rw [← evalF_quinticBasis_symm, Equiv.apply_symm_apply]
  fin_cases k <;> exact ZMod.val_natCast _ _

theorem pack_ok (a : GNat) : encodeG (evalG a) = packG a := by
  have h : decicBasis (evalG a) = (evalF a.1, evalF a.2) := by
    apply decicBasis.symm.injective
    rw [Equiv.symm_apply_apply, decicBasis, Equiv.symm_trans_apply, V2.Refine.basis_value]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, evalG]
    dsimp only [Equiv.coe_fn_symm_mk]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  simp only [encodeG,h,coords,packG,packF]

abbrev Values := ℕ → GNat
def Represents (n : ℕ) (f : Series) (v : Values) := ∀ j < n, f j = evalG (v j)

def combine (c : FNat) (v : Values) (j : ℕ) :=
  gAdd (v (2*j)) (gMulF c (gSub (v (2*j+1)) (v (2*j))))

def term (v u : Values) (j : ℕ) :=
  (gMul (v (2*j)) (u (2*j)),
   gMul (gSub (v (2*j+1)) (v (2*j))) (gSub (u (2*j+1)) (u (2*j))))

def pairSum (v u : Values) : ℕ → GNat × GNat
  | 0 => (gZero,gZero)
  | n+1 => let prev := pairSum v u n
           let next := term v u n
           (gAdd prev.1 next.1,gAdd prev.2 next.2)

theorem pair_ok {f g : Series} {v u : Values} (n : ℕ)
    (hf : Represents (2*n) f v) (hg : Represents (2*n) g u) :
    evalG (pairSum v u n).1 = ∑ j ∈ Finset.range n, f (2*j) * g (2*j) ∧
    evalG (pairSum v u n).2 = ∑ j ∈ Finset.range n,
      (f (2*j+1) - f (2*j)) * (g (2*j+1) - g (2*j)) := by
  induction n with
  | zero => simp [pairSum,evalG_gZero]
  | succ n ih =>
    obtain ⟨l,r⟩ := ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega))
    simp only [pairSum,term,evalG_gAdd,l,r,Finset.sum_range_succ,evalG_gMul,evalG_gSub,
      hf (2*n) (by omega),hg (2*n) (by omega),hf (2*n+1) (by omega),hg (2*n+1) (by omega),and_self]

def Size (k : ℕ) := 64 / 2^k
def Total (k : ℕ) (v u : Values) : Bytes :=
  let s := pairSum v u (32 / 2^k)
  packG s.1 ++ packG s.2

theorem frame {k : ℕ} {f g : Series} {v u : Values}
    (sz : Size k = 2 * (32 / 2^k))
    (hf : Represents (Size k) f v) (hg : Represents (Size k) g u)
    (e : Total k v u = part k) : msg k f g = part k := by
  rw [sz] at hf hg
  obtain ⟨l,r⟩ := pair_ok _ hf hg
  unfold msg
  dsimp only
  rw [← l,← r,pack_ok,pack_ok]
  exact e

def coin (k : ℕ) := reduceFNat (value (fixture.coin (k+1))).val

theorem next {k : ℕ} {f : Series} {v w : Values} {c : FNat}
    (sz : Size k = 2 * Size (k+1))
    (hf : Represents (Size k) (folded fixture f k) v)
    (hc : coin k = c)
    (e : ∀ j : Fin (Size (k+1)), combine c v j.val = w j.val) :
    Represents (Size (k+1)) (folded fixture f (k+1)) w := by
  intro j hj
  have h : draw fixture (k+1) = evalF c := by
    rw [← hc]
    exact evalF_reduceFNat _
  rw [V2.Prover10.Frames.folded,fold,h,hf (2*j) (by omega),hf (2*j+1) (by omega),← show combine c v j = w j from e ⟨j,hj⟩,
    combine,evalG_gAdd,evalG_gMulF,evalG_gSub,mul_comm (algebraMap F G _)]

#print axioms pack_ok
#print axioms pair_ok
#print axioms frame
#print axioms next
end
end V2.Prover11.Arith
