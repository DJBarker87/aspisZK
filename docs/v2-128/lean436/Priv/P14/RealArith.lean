import Priv.P14.Masks
import Priv.P12.Result
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
attribute [local irreducible] Concrete.column

def defaultPoints : Points := ⟨0,0,0,0,0,0,0⟩

theorem balanceMatrixIndep (p q : Points) (j : Fin 3) (k : Fin 3072) :
    jointMatrix p ⟨92*j.val,by omega⟩ k = jointMatrix q ⟨92*j.val,by omega⟩ k := by
  simp only [jointMatrix,if_pos (show 92*j.val < 276 by omega),
    show 92*j.val%92 = 0 by omega,W,if_true]

theorem balanceRandomIndep (p q : Points) (v : V F 2378 × V F 280) :
    balance ((Concrete.blocks p).random v) = balance ((Concrete.blocks q).random v) := by
  funext j
  have ev (r : Points) : balance ((Concrete.blocks r).random v) j =
      (∑ k : Fin 2378, jointMatrix r ⟨92*j.val,by omega⟩ (spareCol k) * v.1 k) +
      (∑ k : Fin 280, jointMatrix r ⟨92*j.val,by omega⟩ (maskCol k) * v.2 k) := by
    simp only [Concrete.balance,LinearMap.pi_apply,LinearMap.proj_apply,Blocks.random,
      LinearMap.coprod_apply,Concrete.blocks,Pi.add_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,restrictCols]
  rw [ev p,ev q]
  refine congrArg₂ (· + ·) ?_ ?_ <;> (apply Finset.sum_congr rfl; intro k _; rw [balanceMatrixIndep p q])

theorem correctedValIndep (p q : Points) (v : V F 2378 × V F 280) :
    (Concrete.corrected p v).val = (Concrete.corrected q v).val := by
  change v - Concrete.adjust (balance ((Concrete.blocks p).random v)) =
    v - Concrete.adjust (balance ((Concrete.blocks q).random v))
  rw [balanceRandomIndep p q]

def balCoins (e : Fin orderF ≃ F) (d : Observer.Expansion) : V F 2378 × V F 280 :=
  (Concrete.corrected defaultPoints (PrivateDraws.take (Ydraw e d))).val

theorem balCoinsEq (e : Fin orderF ≃ F) (p : Points) (d : Observer.Expansion) :
    (Concrete.corrected p (PrivateDraws.take (Ydraw e d))).val = balCoins e d :=
  correctedValIndep p defaultPoints _

def jointVec (e : Fin orderF ≃ F) (d : Observer.Expansion) (act : V F 414) : V F 3072 :=
  scatter spareCol (balCoins e d).1 + scatter maskCol (balCoins e d).2 + scatter activeCol act

theorem jointVecEq (e : Fin orderF ≃ F) (p : Points) (d : Observer.Expansion) (act : V F 414) :
    together p (Concrete.corrected p (PrivateDraws.take (Ydraw e d))) act = jointVec e d act := by
  simp only [together,jointVec,balCoinsEq]

theorem activeColLt (k : Fin 414) : (activeCol k).val < 2048 := by
  have h := (column_spec (fun j => !Concrete.inactive j) (k.val % 207)).1
  have q : k.val / 207 < 2 := by omega
  change 1024 * (k.val / 207) + column (fun j => !Concrete.inactive j) (k.val % 207) < 2048
  omega

theorem faceBlock2Indep (e : Fin orderF ≃ F) (d : Observer.Expansion) (act : V F 414) (k : Fin 5) :
    face (jointVec e d act) 2 k = face (jointVec e d 0) 2 k := by
  funext c r
  simp only [face,jointVec,Pi.add_apply,scatter,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have zero : (∑ j : Fin 414, act j * (if atCol 2 (Payment.number r) = activeCol j then (1 : F) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ne : atCol 2 (Payment.number r) ≠ activeCol j := by
      intro eq
      have hv := congrArg Fin.val eq
      have lt := activeColLt j
      simp only [atCol] at hv
      omega
    rw [if_neg ne,mul_zero]
  rw [zero,add_zero]

def copyCh (e : Fin orderF ≃ F) (raw : Prefix) : IOP.Challenges F :=
  ((scalar e raw 2,scalar e raw 5),scalar e raw 8,scalar e raw 11)

def realTrace (t : IOP.Witness M) (x : V M 8250) (act : V F 414) : IOP.Trace F :=
  fun c r =>
    if h : c.val < 27 then algebraMap M F ((freeMap x + t) ⟨c.val,h⟩ r)
    else if c.val = 27 then scatter activeCol act (atCol 0 (Payment.number r))
    else if c.val = 28 then scatter activeCol act (atCol 1 (Payment.number r))
    else 0

def realFixed (e : Fin orderF ≃ F) (t : IOP.Witness M) (x : V M 8250)
    (raw : Prefix) (act : V F 414) : Trial.Fixed where
  batch := batchBase (mixers e raw) (freeMap x + t)
  active := act
  t := realTrace t x act
  z := copyCh e raw
  theta := scalar e raw 14
  y := fun i => scalar e raw (17+3*i.val)
  mu := scalar e raw 47

theorem weightsPtsEq (p : Points) (b : Fin 4) (j : ℕ) :
    W p (b.val+1) j = Concrete.weights (Payment.pts p.x) b.val j := by
  have lt : b.val < 4 := b.isLt
  simp only [W,show b.val+1 ≠ 0 by omega,show b.val+1 < 8 by omega,if_false,if_true,
    Nat.add_sub_cancel,Concrete.weights,Concrete.shifted,Payment.pts]
  by_cases h3 : b.val < 3
  · rw [if_pos h3,if_pos h3]
  · have hb3 : b.val = 3 := by omega
    rw [if_neg h3,if_neg h3,if_pos hb3,if_pos hb3]

theorem weightsPts0 (p : Points) (j : ℕ) :
    W p 1 j = Concrete.weights (Payment.pts p.x) 0 j :=
  weightsPtsEq p 0 j

theorem scatterAtBlock (f : Fin 414 → Fin 3072) (act : V F 414) (b : Fin 2) (j : Fin 1024) :
    scatter f act (atCol ⟨b.val,by omega⟩ j) =
      ∑ k : Fin 414, if f k = atCol ⟨b.val,by omega⟩ j then act k else 0 := by
  simp only [scatter,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : f k = atCol ⟨b.val,by omega⟩ j
  · rw [if_pos h.symm,if_pos h,mul_one]
  · rw [if_neg (Ne.symm h),if_neg h,mul_zero]

theorem openedBaseEq (t : IOP.Witness M) (ht : normal t) (x : V M 8250) (act : V F 414)
    (p : Points) (y1 : V F 600) (i : Fin 4) (c : Fin 27) :
    answerAt (Concrete.full p (freeMap x + t)) y1 i.val (IOP.baseCol c) =
      Payment.openedAt (realTrace t x act) p.x i (IOP.baseCol c) := by
  have bc : (IOP.baseCol c).val = c.val := rfl
  have lt : (IOP.baseCol c).val < 27 := c.isLt
  rw [answerAt,dif_pos lt,show (⟨(IOP.baseCol c).val,lt⟩ : Fin 27) = c from Fin.ext rfl,
    weightRecovered p (freeMap x + t) c _ (maskBalanced t ht x p c),weighted]
  have modEq : (Fin.ofNat 92 (i.val+1)).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
  rw [modEq,Payment.openedAt,← Equiv.sum_comp Payment.number.symm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [realTrace,bc,dif_pos c.isLt,Equiv.apply_symm_apply,coeffs,weightsPtsEq,mul_comm]

theorem maskColGe (k : Fin 280) : 2048 ≤ (maskCol k).val :=
  Nat.le_add_right 2048 _

theorem helperRowEq (p : Points) (u : (Concrete.blocks p).balanced balance) (act : V F 414)
    (b : Fin 2) :
    (jointMatrix p).mulVecLin (together p u act) ⟨92*b.val+1,by omega⟩ =
      Payment.openedAt (realTrace 0 0 act) p.x 0 ⟨27+b.val,by omega⟩ +
        Trial.padding p p.x b u := by
  rw [together,map_add,map_add,scattered,scattered,scattered]
  simp only [Pi.add_apply]
  have maskZ : ((restrictCols p maskCol).mulVecLin u.val.2) ⟨92*b.val+1,by omega⟩ = 0 := by
    rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    have gt := maskColGe k
    have lt := (maskCol k).isLt
    change jointMatrix p ⟨92*b.val+1,by omega⟩ (maskCol k) * u.val.2 k = 0
    simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),
      show (92*b.val+1)/92 = b.val by omega,show (maskCol k).val/1024 = 2 by omega,
      show b.val ≠ 2 by omega,if_false,zero_mul]
  rw [maskZ,add_zero,add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Payment.openedAt,
      ← Equiv.sum_comp Payment.number.symm]
    have step1 : ∑ k : Fin 414, restrictCols p activeCol ⟨92*b.val+1,by omega⟩ k * act k =
        ∑ j : Fin 1024, scatter activeCol act (atCol ⟨b.val,by omega⟩ j) *
          Concrete.weights (Payment.pts p.x) 0 j.val := by
      have eq (k : Fin 414) :
          restrictCols p activeCol ⟨92*b.val+1,by omega⟩ k * act k =
            ∑ j : Fin 1024, (if activeCol k = atCol ⟨b.val,by omega⟩ j then act k else 0) *
              Concrete.weights (Payment.pts p.x) 0 j.val := by
        by_cases hb : k.val / 207 = b.val
        · let j0 : Fin 1024 := ⟨column (fun m => !Concrete.inactive m) (k.val % 207),
            (column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1⟩
          have hit : activeCol k = atCol ⟨b.val,by omega⟩ j0 := by
            apply Fin.ext; simp only [activeCol,atCol,j0,hb]
          rw [Finset.sum_eq_single j0]
          · rw [if_pos hit,← weightsPts0 p j0.val]
            change jointMatrix p ⟨92*b.val+1,by omega⟩ (activeCol k) * act k = _
            rw [hit]
            simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),atCol,
              show (92*b.val+1)/92 = b.val by omega,show (92*b.val+1)%92 = 1 by omega,
              show (1024*b.val+j0.val)/1024 = b.val by omega,
              show (1024*b.val+j0.val)%1024 = j0.val by omega,if_true]
            rw [mul_comm]
          · intro j _ ne
            have nq : activeCol k ≠ atCol ⟨b.val,by omega⟩ j := by
              rw [hit]; intro h; apply ne; apply Fin.ext
              have hv := congrArg Fin.val h; simp only [atCol] at hv; omega
            rw [if_neg nq,zero_mul]
          · simp
        · have noneHit (j : Fin 1024) : activeCol k ≠ atCol ⟨b.val,by omega⟩ j := by
            intro h; apply hb
            have hv := congrArg Fin.val h
            have hc := (column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
            simp only [activeCol,atCol] at hv; omega
          have lhs0 : restrictCols p activeCol ⟨92*b.val+1,by omega⟩ k = 0 := by
            have hc := (column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
            change jointMatrix p ⟨92*b.val+1,by omega⟩ (activeCol k) = 0
            simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),activeCol,
              show (92*b.val+1)/92 = b.val by omega,
              show (1024*(k.val/207)+column (fun m => !Concrete.inactive m) (k.val%207))/1024 = k.val/207 by omega,
              if_neg (Ne.symm hb)]
          rw [lhs0,zero_mul,Finset.sum_eq_zero]
          intro j _; rw [if_neg (noneHit j),zero_mul]
      simp_rw [eq,scatterAtBlock,Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [step1]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.apply_symm_apply]
    obtain ⟨bv,hbv⟩ := b
    interval_cases bv <;> (rw [realTrace]; dsimp only)
    · rw [dif_neg (by decide : ¬27 < 27),if_pos rfl,Equiv.apply_symm_apply]; rfl
    · rw [dif_neg (by decide : ¬28 < 27),if_neg (by decide : 28 ≠ 27),if_pos rfl,Equiv.apply_symm_apply]; rfl
  · rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Trial.padding]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,LinearMap.fst_apply,Submodule.coe_subtype,smul_eq_mul]
    rw [← Finset.sum_subset (s₁ := Finset.image (fun j : Fin 817 => (⟨817*b.val+j.val,by omega⟩ : Fin 2378)) Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (by intro a _ c _ h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
      apply Finset.sum_congr rfl
      intro j _
      have lt : 817*b.val+j.val < 1634 := by omega
      have hc := (column_spec Concrete.inactive j.val).1
      change jointMatrix p ⟨92*b.val+1,by omega⟩ (spareCol ⟨817*b.val+j.val,by omega⟩) * _ = _
      simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),spareCol,dif_pos lt,
        show (817*b.val+j.val)%817 = j.val by omega,show (817*b.val+j.val)/817 = b.val by omega,
        show (92*b.val+1)/92 = b.val by omega,show (92*b.val+1)%92 = 1 by omega,
        show (1024*b.val+column Concrete.inactive j.val)/1024 = b.val by omega,
        show (1024*b.val+column Concrete.inactive j.val)%1024 = column Concrete.inactive j.val by omega,if_true]
      rw [weightsPts0 p]
    · intro k _ hk
      by_cases lt : k.val < 1634
      · have ne : k.val / 817 ≠ b.val := by
          intro eq; apply hk
          refine Finset.mem_image.mpr ⟨⟨k.val%817,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
          simp only; omega
        have hc := (column_spec Concrete.inactive (k.val % 817)).1
        change jointMatrix p ⟨92*b.val+1,by omega⟩ (spareCol k) * u.val.1 k = 0
        simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),spareCol,dif_pos lt,
          show (92*b.val+1)/92 = b.val by omega,
          show (1024*(k.val/817)+column Concrete.inactive (k.val%817))/1024 = k.val/817 by omega,
          if_neg (Ne.symm ne),zero_mul]
      · have hs := (spareIndex ⟨k.val-1634,by omega⟩).isLt
        change jointMatrix p ⟨92*b.val+1,by omega⟩ (spareCol k) * u.val.1 k = 0
        simp only [jointMatrix,if_pos (show 92*b.val+1 < 276 by omega),spareCol,dif_neg lt,
          show (92*b.val+1)/92 = b.val by omega,
          show (2048+(spareIndex ⟨k.val-1634,by omega⟩).val)/1024 = 2 by omega,
          show b.val ≠ 2 by omega,if_false,zero_mul]

theorem maskRowEq (p : Points) (u : (Concrete.blocks p).balanced balance) (act : V F 414) :
    (jointMatrix p).mulVecLin (together p u act) 188 = Payment.maskFunction u.val.2 p.x := by
  rw [together,map_add,map_add,scattered,scattered,scattered]
  simp only [Pi.add_apply]
  have actZ : ((restrictCols p activeCol).mulVecLin act) 188 = 0 := by
    rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    have lt := activeColLt k
    change jointMatrix p 188 (activeCol k) * act k = 0
    simp only [jointMatrix,if_pos (by decide : (188:Fin 600).val < 276),
      show (188:Fin 600).val/92 = 2 by decide,show (2:ℕ) ≠ (activeCol k).val/1024 by omega,
      if_false,zero_mul]
  have spareZ : ((restrictCols p spareCol).mulVecLin u.val.1) 188 = 0 := by
    rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    change jointMatrix p 188 (spareCol k) * u.val.1 k = 0
    by_cases lt : k.val < 1634
    · have hc := (column_spec Concrete.inactive (k.val % 817)).1
      simp only [jointMatrix,if_pos (by decide : (188:Fin 600).val < 276),spareCol,dif_pos lt,
        show (188:Fin 600).val/92 = 2 by decide,
        show (1024*(k.val/817)+column Concrete.inactive (k.val%817))/1024 = k.val/817 by omega,
        show (2 : ℕ) ≠ k.val/817 by omega,if_false,zero_mul]
    · have hs := (spareIndex ⟨k.val-1634,by omega⟩).isLt
      simp only [jointMatrix,if_pos (by decide : (188:Fin 600).val < 276),spareCol,dif_neg lt,
        show (188:Fin 600).val/92 = 2 by decide,show (188:Fin 600).val%92 = 4 by decide,
        show (2048+(spareIndex ⟨k.val-1634,by omega⟩).val)/1024 = 2 by omega,
        show (2048+(spareIndex ⟨k.val-1634,by omega⟩).val)%1024 = (spareIndex ⟨k.val-1634,by omega⟩).val by omega,
        if_true,zeroWeight,zero_mul]
  rw [actZ,spareZ,zero_add,add_zero,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  have split280 : ∑ k : Fin 280, restrictCols p maskCol 188 k * u.val.2 k =
      (∑ i : Fin 10, u.val.2 ⟨270+i.val,by omega⟩) +
        ∑ j : Fin 270, u.val.2 ⟨j.val,by omega⟩ * (p.x (Payment.roundAt j))^(j.val%27+1) := by
    have term (k : Fin 280) : restrictCols p maskCol 188 k =
        if h : k.val < 270 then (p.x ⟨k.val/27,by omega⟩)^(k.val%27+1) else 1 := by
      by_cases h : k.val < 270
      · let i : Fin 10 := ⟨k.val / 27,by omega⟩
        let j : Fin 28 := ⟨k.val % 27 + 1,by omega⟩
        have hm := (Concrete.position i j).2
        have mc : (maskCol k).val = 2048 + maskIndex i j := by
          simp only [maskCol,if_pos h]; rfl
        change jointMatrix p 188 (maskCol k) = _
        rw [dif_pos h]
        simp only [jointMatrix,if_pos (by decide : (188:Fin 600).val < 276),mc,
          show (188:Fin 600).val/92 = 2 by decide,show (188:Fin 600).val%92 = 4 by decide,
          show (2048+maskIndex i j)/1024 = 2 by omega,show (2048+maskIndex i j)%1024 = maskIndex i j by omega,
          if_true,onMask]
        rfl
      · let i : Fin 10 := ⟨k.val - 270,by omega⟩
        let j : Fin 28 := ⟨0,by decide⟩
        have hm := (Concrete.position i j).2
        have mc : (maskCol k).val = 2048 + maskIndex i j := by
          simp only [maskCol,if_neg h]; rfl
        change jointMatrix p 188 (maskCol k) = _
        rw [dif_neg h]
        simp only [jointMatrix,if_pos (by decide : (188:Fin 600).val < 276),mc,
          show (188:Fin 600).val/92 = 2 by decide,show (188:Fin 600).val%92 = 4 by decide,
          show (2048+maskIndex i j)/1024 = 2 by omega,show (2048+maskIndex i j)%1024 = maskIndex i j by omega,
          if_true]
        exact (onMask p i j).trans (pow_zero _)
    simp_rw [term]
    rw [Fin.sum_univ_add (a := 270) (b := 10),add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.natAdd,dif_neg (show ¬(⟨270+i.val,by omega⟩ : Fin 280).val < 270 by dsimp; omega),one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Fin.castAdd,dif_pos (show (Fin.castLE (Nat.le_add_right 270 10) j).val < 270 from j.isLt),mul_comm]
      rfl
  rw [split280,Payment.maskFunction]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Payment.mono]

theorem endValueEq (a : Online.Input) (e : Fin orderF ≃ F) (t : IOP.Witness M) (ht : normal t)
    (x : V M 8250) (raw : Prefix) (act : V F 414) (z : Trial.Pool)
    (hz : challenges raw = z) (d : Observer.Expansion) :
    let p := points e z
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let b := Concrete.full p (freeMap x + t)
    let y1 := (jointMatrix p).mulVecLin (together p u act)
    endValue a e raw p b y1 =
      Payment.terminalAt a.statement (realFixed e t x raw act).z
        (realFixed e t x raw act).theta (realFixed e t x raw act).y
        (realFixed e t x raw act).mu (value e 21 z.2) p.x
        (Trial.vary p (realFixed e t x raw act) u p.x) := by
  intro p u b y1
  have etaEq : scalar e raw 50 = value e 21 z.2 := by
    rw [← hz]; rfl
  have eqOpen (i : Fin 4) (c : Col)
      (h : c.val < 27 ∨ (i = 0 ∧ (c = 27 ∨ c = 28)) ∨ (i = 3 ∧ c = 29)) :
      answerAt b y1 i.val c = Trial.vary p (realFixed e t x raw act) u p.x i c := by
    rcases h with hc | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · let c0 : Fin 27 := ⟨c.val,hc⟩
      have eqc : c = IOP.baseCol c0 := Fin.ext rfl
      rw [eqc,openedBaseEq t ht x act p y1 i c0,Trial.vary]
      have ne27 : IOP.baseCol c0 ≠ 27 := fun e => by have := congrArg Fin.val e; simp [IOP.baseCol] at this; omega
      have ne28 : IOP.baseCol c0 ≠ 28 := fun e => by have := congrArg Fin.val e; simp [IOP.baseCol] at this; omega
      have ne29 : IOP.baseCol c0 ≠ 29 := fun e => by have := congrArg Fin.val e; simp [IOP.baseCol] at this; omega
      simp only [ne27,ne28,ne29,and_false,if_false,add_zero,realFixed]
    · have idx : Fin.ofNat 600 (92*((27:Col).val-27)+(0:Fin 4).val+1) = ⟨92*(0:Fin 2).val+1,by omega⟩ := by decide
      rw [answerAt,dif_neg (by decide : ¬(27:Col).val < 27),idx]
      simp only [Trial.vary,realFixed,and_self,if_true]
      have v0 : (Trial.variationAt p u p.x).1 = Trial.padding p p.x 0 u := by
        simp only [Trial.variationAt,LinearMap.pi_apply,LinearMap.prod_apply,Function.prod_apply]
      rw [v0]
      have c27 : (⟨27+(0:Fin 2).val,by omega⟩ : Col) = 27 := by decide
      have h0 := helperRowEq p u act 0
      rw [c27] at h0
      have trEq : Payment.openedAt (realTrace t x act) p.x 0 27 =
          Payment.openedAt (realTrace 0 0 act) p.x 0 27 := by
        unfold Payment.openedAt; apply Finset.sum_congr rfl; intro j _
        rw [realTrace,realTrace,dif_neg (by decide : ¬(27:Col).val < 27),dif_neg (by decide : ¬(27:Col).val < 27)]
      rw [trEq]; exact h0
    · have idx : Fin.ofNat 600 (92*((28:Col).val-27)+(0:Fin 4).val+1) = ⟨92*(1:Fin 2).val+1,by omega⟩ := by decide
      rw [answerAt,dif_neg (by decide : ¬(28:Col).val < 27),idx]
      simp only [Trial.vary,realFixed,show (28:Col) ≠ 27 by decide,and_false,and_self,if_false,if_true]
      have v1 : (Trial.variationAt p u p.x).2 = Trial.padding p p.x 1 u := by
        simp only [Trial.variationAt,LinearMap.pi_apply,LinearMap.prod_apply,Function.prod_apply]
      rw [v1]
      have c28 : (⟨27+(1:Fin 2).val,by omega⟩ : Col) = 28 := by decide
      have h1 := helperRowEq p u act 1
      rw [c28] at h1
      have trEq : Payment.openedAt (realTrace t x act) p.x 0 28 =
          Payment.openedAt (realTrace 0 0 act) p.x 0 28 := by
        unfold Payment.openedAt; apply Finset.sum_congr rfl; intro j _
        rw [realTrace,realTrace,dif_neg (by decide : ¬(28:Col).val < 27),dif_neg (by decide : ¬(28:Col).val < 27)]
      rw [trEq]; exact h1
    · have idx : Fin.ofNat 600 (92*((29:Col).val-27)+(3:Fin 4).val+1) = 188 := by decide
      rw [answerAt,dif_neg (by decide : ¬(29:Col).val < 27),idx]
      simp only [Trial.vary,realFixed,show (3:Fin 4) ≠ 0 by decide,false_and,and_self,if_false,if_true]
      have tr0 : Payment.openedAt (realTrace t x act) p.x 3 29 = 0 := by
        unfold Payment.openedAt; apply Finset.sum_eq_zero; intro j _
        rw [realTrace,dif_neg (by decide : ¬(29:Col).val < 27),
          if_neg (by decide : (29:Col).val ≠ 27),if_neg (by decide : (29:Col).val ≠ 28),zero_mul]
      rw [tr0,zero_add]; exact maskRowEq p u act
  have sameSlot (s0 : Payment.Edge → Payment.Endpoint) (j : ℕ) (ch : F × F) :
      Payment.atSlot a.statement p.x (fun i => answerAt b y1 i.val) s0 j ch =
        Payment.atSlot a.statement p.x (Trial.vary p (realFixed e t x raw act) u p.x) s0 j ch := by
    unfold Payment.atSlot
    dsimp only
    refine Prod.ext (congrArg (ch.2 - ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_)) rfl
    have hbase : (fun (c : Fin 27) (_ : IOP.Row) => answerAt b y1 (0:Fin 4).val (IOP.baseCol c)) =
        (fun (c : Fin 27) (_ : IOP.Row) => Trial.vary p (realFixed e t x raw act) u p.x 0 (IOP.baseCol c)) := by
      funext c _; exact eqOpen 0 (IOP.baseCol c) (.inl c.isLt)
    exact congrArg (fun fn => Polynomial.eval ch.1 (Payment.pattern fn i (s0 (Payment.edge i)))) hbase
  have samePoint : Payment.atPoint a.statement (realFixed e t x raw act).z p.x (fun i => answerAt b y1 i.val) =
      Payment.atPoint a.statement (realFixed e t x raw act).z p.x (Trial.vary p (realFixed e t x raw act) u p.x) := by
    funext j
    unfold Payment.atPoint
    have hstate (k : Fin 4) : (fun m => answerAt b y1 k.val (IOP.baseCol ⟨m%27,by omega⟩)) =
        (fun m => Trial.vary p (realFixed e t x raw act) u p.x k (IOP.baseCol ⟨m%27,by omega⟩)) := by
      funext m; exact eqOpen k _ (.inl (Nat.mod_lt _ (by decide)))
    dsimp only
    simp only [hstate]
    split_ifs
    · rfl
    · rfl
    · unfold Payment.helperAt
      rw [sameSlot,sameSlot,sameSlot,sameSlot,eqOpen 0 27 (.inr (.inl ⟨rfl,.inl rfl⟩))]
    · unfold Payment.helperAt
      rw [sameSlot,sameSlot,sameSlot,sameSlot,eqOpen 0 28 (.inr (.inl ⟨rfl,.inr rfl⟩))]
  unfold endValue
  dsimp only
  have hy : (fun i : Fin 10 => scalar e raw (2+3*(5+i.val))) = (realFixed e t x raw act).y := by
    funext i; simp only [realFixed,show 2+3*(5+i.val) = 17+3*i.val by omega]
  have h15 : scalar e raw (2+3*15) = (realFixed e t x raw act).mu := rfl
  have h16 : scalar e raw (2+3*16) = value e 21 z.2 := etaEq
  rw [hy,h15,h16]
  change Payment.terminalAt a.statement (realFixed e t x raw act).z (realFixed e t x raw act).theta
    (realFixed e t x raw act).y (realFixed e t x raw act).mu (value e 21 z.2) p.x (fun i => answerAt b y1 i.val) = _
  unfold Payment.terminalAt
  dsimp only
  rw [samePoint,eqOpen 3 29 (.inr (.inr ⟨rfl,rfl⟩)),
    eqOpen 0 27 (.inr (.inl ⟨rfl,.inl rfl⟩)),eqOpen 0 28 (.inr (.inl ⟨rfl,.inr rfl⟩))]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
