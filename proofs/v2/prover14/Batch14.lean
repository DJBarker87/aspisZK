import Rows14
import Inject14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.IOP
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def coords (a : Decic) : Fin 2 → Fin 5 → M := fun j k =>
  absM31 (limb (if j = 0 then a.lo else a.hi) k.val)

theorem coords_eq (a : Decic) : Payload.limbs.symm (coords a) = absG a := by
  rw [basis2,basis5,basis5]
  rfl

theorem inject {x y : Decic} (hx : CanonG x) (hy : CanonG y) (h : absG x = absG y) :
    x = y := by
  rw [← coords_eq, ← coords_eq] at h
  have e := Payload.limbs.symm.injective h
  have lo := congrArg Payload.quinticBasis.symm (congrFun e 0)
  have hi := congrArg Payload.quinticBasis.symm (congrFun e 1)
  rw [basis5,basis5] at lo hi
  have l := absF_injective hx.1 hy.1 lo
  have r := absF_injective hx.2 hy.2 hi
  cases x; cases y
  simp only at l r
  rw [l,r]

def coeff (j : Fin 29) := Poly.limbs (batch.val[j.val+1]?.getD Decic.ZERO)
def affine (v : Col → FNat) :=
  gAdd (gOfF (v 0)) (Num.sumG fun j : Fin 29 => gMulF (v j.succ) (coeff j))

theorem sum_g {n : ℕ} (f : Fin n → GNat) : evalG (Num.sumG f) = ∑ i, evalG (f i) :=
  Num.evalSumG f

theorem eval_affine (v : Col → FNat) :
    evalG (affine v) = algebraMap F G (evalF (v 0)) +
      ∑ j : Fin 29, absG (batch.val[j.val+1]?.getD Decic.ZERO) *
        algebraMap F G (evalF (v j.succ)) := by
  rw [affine,evalG_gAdd,sum_g]
  congr 1
  · simp only [evalG,gOfF,evalF_fZero,map_zero,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [evalG_gMulF,mul_comm]
  rfl

def had (k : Fin 4) (a b c d : GNat) :=
  match k.val with
  | 0 => gAdd (gAdd (gAdd a b) c) d
  | 1 => gAdd (gSub (gSub a b) c) d
  | 2 => gSub (gSub (gAdd a b) c) d
  | _ => gSub (gAdd (gSub a b) c) d

theorem eval_had (k : Fin 4) (a b c d : GNat) :
    evalG (had k a b c d) = hadamardG k (evalG a) (evalG b) (evalG c) (evalG d) := by
  fin_cases k <;> simp [had,hadamardG,evalG_gAdd,evalG_gSub]

def scale (i : Fin 21) (k : Fin 4) :=
  let q := fMul (rpower i) (fOfM inv4Nat)
  let x := fOfM (hint i 0)
  let y := fOfM (hint i 1)
  match k.val with
  | 0 => q
  | 1 => fMul q y
  | 2 => fMul q x
  | _ => fMul q (fMul x y)

def rowMix (i : Fin 21) (l : Lane) := affine (cell i l)

def column (v : Fin 21 → Lane → GNat) (k : Fin 4) :=
  Num.sumG fun i : Fin 21 =>
    gMulF (scale i k) (had k (v i 0) (v i 1) (v i 2) (v i 3))

attribute [local irreducible] batch row V2.Prover12.recorded atLine openings9

theorem valid : Geo.Valid Poly.geo := Geo.checked.choose_spec.2

theorem project :
    Geo.CircleProjOK atLine Geo.w Poly.proj.circle 21 ∧
    Geo.LineProjOK atLine Geo.w Poly.proj.line 21 :=
  (Geo.projected _ valid).choose_spec.2

attribute [local irreducible] Poly.geo Poly.proj

theorem circle_row (k : Fin 4) (i : Fin 21) :
    ∃ ck q, Poly.proj.circle.val[k.val]? = some ck ∧ ck.val[i.val]? = some q ∧
      CanonF q ∧ absF q = evalF (scale i k) := by
  obtain ⟨w,a,b,c,d,r,s,t,u,hw,hr,ha,hs,hb,ht,hc,hu,hd,ca,cb,cc,cd,va,vb,vc,vd⟩ :=
    project.1 i i.isLt
  have ew := power_eq i
  rw [hw,Option.getD_some] at ew
  have eq : evalF (fMul (rpower i) (fOfM inv4Nat)) = absF w * (4 : F)⁻¹ := by
    rw [evalF_fMul,quarter14,ew]
  fin_cases k
  · exact ⟨r,a,hr,ha,ca,va.trans eq.symm⟩
  · refine ⟨s,b,hs,hb,cb,?_⟩
    change absF b = evalF (fMul (fMul (rpower i) (fOfM inv4Nat)) (fOfM (hint i 1)))
    rw [evalF_fMul,eq,embed,inv_cast,vb]
  · refine ⟨t,c,ht,hc,cc,?_⟩
    change absF c = evalF (fMul (fMul (rpower i) (fOfM inv4Nat)) (fOfM (hint i 0)))
    rw [evalF_fMul,eq,embed,inv_cast,vc]
  · refine ⟨u,d,hu,hd,cd,?_⟩
    change absF d = evalF (fMul (fMul (rpower i) (fOfM inv4Nat)) (fMul (fOfM (hint i 0)) (fOfM (hint i 1))))
    rw [evalF_fMul,eq,evalF_fMul,embed,embed,inv_cast,inv_cast,vd,map_mul]

theorem circle_ok :
    ∀ k < 4, ∃ ck, Poly.proj.circle.val[k]? = some ck ∧
      ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q := by
  intro k hk
  obtain ⟨ck,_,h,_⟩ := circle_row ⟨k,hk⟩ 0
  refine ⟨ck,h,?_⟩
  intro i hi
  obtain ⟨d,q,hd,hq,cq,_⟩ := circle_row ⟨k,hk⟩ ⟨i,hi⟩
  rw [Option.some.inj (h.symm.trans hd)]
  exact ⟨q,hq,cq⟩

theorem joint_of_columns
    (ok : ∀ k : Fin 4, column rowMix k = Poly.limbs
      (Poly.merged.val[k.val]?.getD Decic.ZERO)) :
    joint_base_g openings9 batch Poly.proj.circle = .ok (.Ok Poly.merged) := by
  obtain ⟨a,b,c,d,go,ca,cb,cc,cd,vals⟩ := joint_base_g_refines _ _ _
    open_length base_ok batch_ok circle_ok
  have h (k : Fin 4) : absG (([a,b,c,d] : List Decic)[k.val]?.getD Decic.ZERO) =
      absG (Poly.merged.val[k.val]?.getD Decic.ZERO) := by
    obtain ⟨ck,hk,hv⟩ := vals k
    rw [hv]
    change _ = evalG (Poly.limbs _)
    rw [← ok k,column,sum_g]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨e,q,he,hq,_,vq⟩ := circle_row k i
    rw [Option.some.inj (hk.symm.trans he),hq]
    simp only [vq,evalG_gMulF,eval_had,rowMix,eval_affine,← base_cell,buf]
  have ea := inject ca Poly.ca0 (h 0)
  have eb := inject cb Poly.ca1 (h 1)
  have ec := inject cc Poly.ca2 (h 2)
  have ed := inject cd Poly.ca3 (h 3)
  rw [ea,eb,ec,ed] at go
  exact go

#print axioms inject
#print axioms eval_affine
#print axioms circle_row
#print axioms joint_of_columns
end
end V2.Prover14.Opening
