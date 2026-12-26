import Priv.P14.RealArith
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
attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full

abbrev ActiveFn := V M 8250 → IOP.Challenges F → V F 414

def realArith (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) : Online.Arithmetic where
  first d c :=
    if h : c.val < 27 then coeffs (freeMap (X d) + t) ⟨c.val,h⟩
    else coeffs (face (jointVec e d 0) 2 ⟨c.val-27,by omega⟩) 0
  second d raw c :=
    coeffs (face (jointVec e d (actOf (X d) (copyCh e raw))) ⟨c.val/5,by omega⟩ ⟨c.val%5,by omega⟩) 0
  folded d raw c :=
    let z := challenges raw
    let p := points e z
    let v := jointVec e d (actOf (X d) (copyCh e raw))
    fun k => limb c.val (reduced p (batchRest p v + batchBase (mixers e raw) (freeMap (X d) + t)) k)
  body d raw r k :=
    let z := challenges raw
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let v := jointVec e d act
    let b := Concrete.full p (freeMap (X d) + t)
    let y1 := (jointMatrix p).mulVecLin v
    let fix := realFixed e t (X d) raw act
    let y2 := Trial.message p a.statement fix (value e 21 z.2) u
    let last := Payment.terminalAt a.statement fix.z fix.theta fix.y fix.mu (value e 21 z.2) p.x
      (Trial.vary p fix u p.x)
    let vRest := (unrestricted p).mulVecLin (batchRest p v + batchBase (mixers e raw) (freeMap (X d) + t))
    if r ≤ 30 then
      let narrow :=
        if r = 16 then backward p y2 last 10
        else if r < 27 then sentAt p y2 last (Fin.ofNat 10 (r-17)) (Fin.ofNat 27 (k/5))
        else answerAt b y1 ((if r = 30 then 4 else 0)+(k/5)/30) (Fin.ofNat 30 (k/5))
      Base.proj (Fin.ofNat 5 k) narrow
    else limb k (wide p z e raw vRest r (k/10))

/-- Real masked payment arithmetic hypothesis for an online witness. -/
def IsRealMasked (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (arith : Online.Arithmetic) : Prop :=
  normal t ∧ arith = realArith e a t actOf

theorem realArith_isRealMasked (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (ht : normal t) (actOf : ActiveFn) :
    IsRealMasked e a t actOf (realArith e a t actOf) :=
  ⟨ht,rfl⟩

theorem realArith_baseColumns (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) : baseColumns t (realArith e a t actOf) := by
  intro d c
  simp only [realArith,dif_pos c.isLt]

section Correspondence
variable (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M) (ht : normal t)
  (actOf : ActiveFn) (d : Observer.Expansion) (raw : Prefix)

theorem obsJointLow (p : Points) (u : (Concrete.blocks p).balanced balance) (act : V F 414)
    (q : V G 1024) (i : Fin 600) (hi : i.val < 276) :
    ((Concrete.blocks p).openings balance u + displacement p q act) i =
      (jointMatrix p).mulVecLin (together p u act) i := by
  rw [displacement,add_comm (baseDelta p q),← add_assoc,columns,Pi.add_apply,baseDelta,dif_pos hi,add_zero]

theorem obsAnswerEq (p : Points) (u : (Concrete.blocks p).balanced balance) (act : V F 414)
    (q : V G 1024) (b : Base M) (r : ℕ) (hr : r < 91) (c : Col) :
    answerAt b ((Concrete.blocks p).openings balance u + displacement p q act) r c =
      answerAt b ((jointMatrix p).mulVecLin (together p u act)) r c := by
  unfold answerAt
  by_cases hc : c.val < 27
  · rw [dif_pos hc,dif_pos hc]
  · rw [dif_neg hc,dif_neg hc]
    have lt276 : (Fin.ofNat 600 (92*(c.val-27)+r+1)).val < 276 := by
      have c30 : c.val < 30 := c.isLt
      have h : 92*(c.val-27)+r+1 < 276 := by omega
      simp only [Fin.val_ofNat,Nat.mod_eq_of_lt (h.trans (by decide : 276 < 600))]
      exact h
    exact obsJointLow p u act q _ lt276

theorem obsLink (z : Trial.Pool) (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    Base.proj k (y1 (jointPos b i s)) =
      Concrete.full p (face (jointVec e d act) b k) 0 (position i s) := by
  intro p act u fix y1
  have hact : fix.active = act := rfl
  rw [← jointVecEq e p d act]
  change Base.proj k (((Concrete.blocks p).openings balance u + displacement p fix.batch fix.active) (jointPos b i s)) = _
  rw [hact]
  exact agreement p u act fix.batch i s b k

include ht in
theorem obsRestored (z : Trial.Pool) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p t
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    restore p (combine (mixers e raw) bObs) y1 =
      (unrestricted p).mulVecLin (batchRest p (jointVec e d act) + batchBase (mixers e raw) (freeMap (X d) + t)) := by
  intro p act u fix bObs y1
  have hb : bObs = Concrete.full p (freeMap (X d) + t) := (map_add _ _ _).symm
  have hbatch : fix.batch = batchBase (mixers e raw) (freeMap (X d) + t) := rfl
  have hact : fix.active = act := rfl
  rw [hb,← jointVecEq e p d act]
  change restore p (combine (mixers e raw) (Concrete.full p (freeMap (X d) + t)))
    ((Concrete.blocks p).openings balance u + displacement p (batchBase (mixers e raw) (freeMap (X d) + t)) act) = _
  exact batched p u act (freeMap (X d) + t) (mixers e raw) (maskBalanced t ht (X d) p)

theorem realArith_firstLeaf (z : Trial.Pool)
    (q : Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val) (r : ℕ) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p t
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (value e 21 z.2) u
    valueAt (Exchange.line j) ((realArith e a t actOf).first d (Fin.ofNat 32 r)) (r/32) =
      (decode e raw a z bObs (y1,y2)).leaf 0 (Exchange.line j) r := by
  intro p act u fix bObs y1 y2
  have dec0 : (decode e raw a z bObs (y1,y2)).leaf 0 (Exchange.line j) r =
      first e z bObs y1 (Exchange.line j) r := by
    simp only [decode,recover,if_true]
  have link : ∀ i s b k, Base.proj k (y1 (jointPos b i s)) =
      Concrete.full (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))
        (face (jointVec e d act) b k) 0 (position i s) := obsLink e t actOf d raw z
  have h1 := firstWord e z q hq j hj t (X d) y1 (jointVec e d act) link r
  rw [dec0]
  refine (congrArg (fun c => valueAt (Exchange.line j) c (r/32)) ?_).trans h1.symm
  dsimp only [realArith,firstCol]
  by_cases h : (Fin.ofNat 32 r).val < 27
  · rw [dif_pos h,dif_pos h]
  · rw [dif_neg h,dif_neg h,faceBlock2Indep e d act]

theorem realArith_secondLeaf (z : Trial.Pool)
    (q : Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val) (r : ℕ) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p t
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (value e 21 z.2) u
    valueAt (Exchange.line j) ((realArith e a t actOf).second d raw (Fin.ofNat 10 r)) (r/10) =
      (decode e raw a z bObs (y1,y2)).leaf 1 (Exchange.line j) r := by
  intro p act u fix bObs y1 y2
  have dec1 : (decode e raw a z bObs (y1,y2)).leaf 1 (Exchange.line j) r =
      second e z y1 (Exchange.line j) r := by
    simp only [decode,recover,show (1:Fin 3) ≠ 0 by decide,if_false,if_true]
  have link : ∀ i s b k, Base.proj k (y1 (jointPos b i s)) =
      Concrete.full (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))
        (face (jointVec e d act) b k) 0 (position i s) := obsLink e t actOf d raw z
  rw [dec1,secondWord e z q hq j hj y1 (jointVec e d act) link r]
  rfl

include ht in
theorem realArith_foldedLeaf (z : Trial.Pool) (hz : challenges raw = z)
    (q : Sound.Sample) (hq : chooseSet z.1.2 = some q) (j : Line₁) (hj : j ∈ q.val)
    (r : ℕ) (hr : r < 40) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p t
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (value e 21 z.2) u
    foldedAt (asLeaf j) ((realArith e a t actOf).folded d raw (Fin.ofNat 10 r)) (r/10) =
      (decode e raw a z bObs (y1,y2)).leaf 2 (asLeaf j) r := by
  intro p act u fix bObs y1 y2
  have dec2 : (decode e raw a z bObs (y1,y2)).leaf 2 (asLeaf j) r =
      limb r (atSibling q (asLeaf j) (restore p (combine (mixers e raw) bObs) y1) (Fin.ofNat 4 (r/10))) := by
    simp only [decode,recover,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
      if_false,hq]; rfl
  rw [dec2,obsRestored e t ht actOf d raw z]
  have hnodes (i : Fin 21) : p.node i = Trial.Domain.node (IOP.order q i).val := by
    simp only [p,points,Trial.pointsOf,Trial.remaining,hq,Option.map_some,Option.getD_some]
  have hf := opensFold q p hnodes j hj (batchRest p (jointVec e d act) + batchBase (mixers e raw) (freeMap (X d) + t))
    (Fin.ofNat 4 (r/10)) (limb r)
  have mod10 : limb (Fin.ofNat 10 r).val = limb r := by
    ext g
    simp only [limb,LinearMap.comp_apply,LinearMap.restrictScalars_apply,Fin.val_ofNat]
    have h5 : r % 10 % 5 = r % 5 := by omega
    have h2 : r % 10 / 5 % 2 = r / 5 % 2 := by omega
    simp only [h5,h2]
  have h4 : (Fin.ofNat 4 (r/10)).val = r/10 := Nat.mod_eq_of_lt (by omega)
  rw [hf,h4]
  change foldedAt (asLeaf j) (fun k => limb (Fin.ofNat 10 r).val
    (reduced (points e (challenges raw)) (batchRest (points e (challenges raw)) (jointVec e d act) +
      batchBase (mixers e raw) (freeMap (X d) + t)) k)) (r/10) = _
  rw [hz,mod10]

include ht in
theorem realArith_body (z : Trial.Pool) (hz : challenges raw = z) (r k : ℕ)
    (hk : r ≤ 30 → r ≠ 16 → ¬r < 27 → (k/5)/30 < 87) :
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p t
    let y1 := (Concrete.blocks p).openings balance u + displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (value e 21 z.2) u
    (realArith e a t actOf).body d raw r k = (decode e raw a z bObs (y1,y2)).row r k := by
  intro p act u fix bObs y1 y2
  have hb : bObs = Concrete.full p (freeMap (X d) + t) := (map_add _ _ _).symm
  have hend : endValue a e raw p bObs y1 =
      Payment.terminalAt a.statement fix.z fix.theta fix.y fix.mu (value e 21 z.2) p.x
        (Trial.vary p fix u p.x) := by
    have eqA : (fun i : Fin 4 => answerAt bObs y1 i.val) =
        (fun i : Fin 4 => answerAt (Concrete.full p (freeMap (X d) + t))
          ((jointMatrix p).mulVecLin (together p u act)) i.val) := by
      funext i c; rw [hb]; exact obsAnswerEq p u act fix.batch _ i.val (by omega) c
    have eqE : endValue a e raw p bObs y1 =
        endValue a e raw p (Concrete.full p (freeMap (X d) + t))
          ((jointMatrix p).mulVecLin (together p u act)) := by
      unfold endValue; dsimp only; rw [eqA]
    rw [eqE]
    exact endValueEq a e t ht (X d) raw act z hz d
  have hrest := obsRestored e t ht actOf d raw z
  have lhsEq : (realArith e a t actOf).body d raw r k =
      if r ≤ 30 then
        Base.proj (Fin.ofNat 5 k) (if r = 16 then backward p y2 (endValue a e raw p bObs y1) 10
          else if r < 27 then sentAt p y2 (endValue a e raw p bObs y1) (Fin.ofNat 10 (r-17)) (Fin.ofNat 27 (k/5))
          else answerAt (Concrete.full p (freeMap (X d) + t)) ((jointMatrix p).mulVecLin (jointVec e d act))
            ((if r = 30 then 4 else 0)+(k/5)/30) (Fin.ofNat 30 (k/5)))
      else limb k (wide p z e raw (restore p (combine (mixers e raw) bObs) y1) r (k/10)) := by
    have hbatch : fix.batch = batchBase (mixers e raw) (freeMap (X d) + t) := rfl
    have hact : fix.active = act := rfl
    change (if r ≤ 30 then _ else _) = _
    rw [hz,hend,← hrest]
  have rhsEq : (decode e raw a z bObs (y1,y2)).row r k =
      if r ≤ 30 then
        Base.proj (Fin.ofNat 5 k) (if r = 16 then backward p y2 (endValue a e raw p bObs y1) 10
          else if r < 27 then sentAt p y2 (endValue a e raw p bObs y1) (Fin.ofNat 10 (r-17)) (Fin.ofNat 27 (k/5))
          else answerAt bObs y1 ((if r = 30 then 4 else 0)+(k/5)/30) (Fin.ofNat 30 (k/5)))
      else limb k (wide p z e raw (restore p (combine (mixers e raw) bObs) y1) r (k/10)) := rfl
  rw [lhsEq,rhsEq]
  by_cases h30 : r ≤ 30
  · rw [if_pos h30,if_pos h30]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    by_cases h16 : r = 16
    · rw [if_pos h16,if_pos h16]
    · rw [if_neg h16,if_neg h16]
      by_cases h27 : r < 27
      · rw [if_pos h27,if_pos h27]
      · rw [if_neg h27,if_neg h27,hb,← jointVecEq e p d act]
        have lt91 : (if r = 30 then 4 else 0) + (k/5)/30 < 91 := by
          have := hk h30 h16 h27; split_ifs <;> omega
        exact (obsAnswerEq p u act fix.batch _ _ lt91 _).symm
  · rw [if_neg h30,if_neg h30]

end Correspondence

section LeakProbes

/-- The leaking arithmetic from the P12 referee probe: all columns zero,
body constantly returns `1` or `0` depending on a secret bit. -/
def leakArith (secret : Bool) : Online.Arithmetic where
  first _ _ _ := 0
  second _ _ _ _ := 0
  folded _ _ _ _ := 0
  body _ _ _ _ := if secret then 1 else 0

theorem freeMapNonzero : ∃ x : V M 8250, ∃ c : Fin 27, ∃ j : Fin 1024,
    coeffs (freeMap x) c j ≠ 0 := by
  let x0 : Concrete.Free := ⟨(0,0),⟨0,by decide⟩⟩
  have hcol : Concrete.col x0 = ⟨24,by decide⟩ := rfl
  have hcoeff : Concrete.coeff x0 = ⟨0,by decide⟩ := by decide
  refine ⟨Pi.single (Concrete.source x0) 1,⟨24,by decide⟩,⟨0,by decide⟩,?_⟩
  rw [Concrete.basisFree,Concrete.dir,hcol,hcoeff,coeffs]
  have h0 : Concrete.inactive (⟨0,by decide⟩ : Fin 1024).val = true := by decide
  rw [if_pos h0]
  simp only [Concrete.unit]
  exact one_ne_zero

/-- Both versions (`secret = true` and `secret = false`) of the P12 leaking
arithmetic provably fail the real masked payment arithmetic hypothesis. -/
theorem leakProbe_fails (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (secret : Bool) :
    ¬ IsRealMasked e a t actOf (leakArith secret) := by
  rintro ⟨_,heq⟩
  obtain ⟨x,c,j,hx⟩ := freeMapNonzero
  obtain ⟨d0,hd0⟩ := allX 0
  obtain ⟨dx,hdx⟩ := allX x
  have e0 : (leakArith secret).first d0 ⟨c.val,by omega⟩ j = 0 := rfl
  have ex : (leakArith secret).first dx ⟨c.val,by omega⟩ j = 0 := rfl
  rw [heq] at e0 ex
  simp only [realArith,dif_pos c.isLt,hd0,hdx,map_zero,zero_add] at e0 ex
  have hsum : coeffs (freeMap x + t) c j = coeffs (freeMap x) c j + coeffs t c j := rfl
  rw [hsum,e0,add_zero] at ex
  exact hx ex

/-- Even with honest columns, leaking a constant secret bit into `body`
provably fails `IsRealMasked`. -/
def bodyLeakArith (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (secret : Bool) : Online.Arithmetic where
  first := (realArith e a t actOf).first
  second := (realArith e a t actOf).second
  folded := (realArith e a t actOf).folded
  body _ _ _ _ := if secret then 1 else 0

theorem readBackPair (e : Fin orderF ≃ F) (z : F) :
    ∃ t, PrivateDraws.pairRead e t = some z := by
  let a := e.symm z
  have lt : a.val < radix - radix % orderF := by
    have h1 : a.val < orderF := a.isLt
    have h2 : orderF ≤ radix - radix % orderF := by
      have hm : radix % orderF < orderF := Nat.mod_lt _ Fintype.card_pos
      have hq : orderF * 2 ≤ radix := by
        have hc : orderF = Sound.p ^ 5 := (Nat.card_eq_fintype_card (α := F)).symm.trans Sound.card_f
        rw [hc]; unfold radix Sound.p; decide
      omega
    exact h1.trans_le h2
  let u : Digest := ⟨a.val,lt.trans_le (Nat.sub_le _ _)⟩
  have read : ZK.draw e u = some z := by
    rw [ZK.draw,if_pos lt]
    have eq : (⟨u.val % orderF,Nat.mod_lt _ Fintype.card_pos⟩ : Fin orderF) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [eq,Equiv.apply_symm_apply]
  refine ⟨fun _ => u,?_⟩
  have eqPair : (finTwoArrowEquiv Digest (fun _ => u)) = (u,u) := rfl
  rw [PrivateDraws.pairRead,eqPair,samplePair,read]
  rfl

theorem allY (e : Fin orderF ≃ F) : Function.Surjective (Ydraw e) := by
  intro y
  choose t ht using fun j => readBackPair e (y j)
  exact ⟨Forest.tapes.symm (0,0,t),by funext j; simp only [Ydraw,Equiv.apply_symm_apply,ht,Option.getD_some]⟩

theorem bodyLeakProbe_fails_any (e : Fin orderF ≃ F) (a : Online.Input) (t₁ t₂ : IOP.Witness M)
    (actOf : ActiveFn) (secret : Bool) :
    ¬ IsRealMasked e a t₁ actOf (bodyLeakArith e a t₂ actOf secret) := by
  rintro ⟨_,heq⟩
  have cEq : ∀ d raw r k, (realArith e a t₁ actOf).body d raw r k = if secret then 1 else 0 :=
    fun d raw r k => congrFun (congrFun (congrFun (congrFun (congrArg Online.Arithmetic.body heq.symm) d) raw) r) k
  let raw : Prefix := fun _ => 0
  let p := points e (challenges raw)
  obtain ⟨d0,hd0⟩ := allY e 0
  obtain ⟨d1,hd1⟩ := allY e (Pi.single ⟨2648,by decide⟩ 1)
  have sameProj (j : Fin 5) :
      Base.proj j (Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d0))).val.2 p.x) =
      Base.proj j (Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d1))).val.2 p.x) := by
    have bEq : (realArith e a t₁ actOf).body d0 raw 27 (595 + j.val) =
        (realArith e a t₁ actOf).body d1 raw 27 (595 + j.val) := by
      rw [cEq,cEq]
    have atRow (d : Observer.Expansion) :
        (realArith e a t₁ actOf).body d raw 27 (595 + j.val) =
        Base.proj j (Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d))).val.2 p.x) := by
      have hj : j.val < 5 := j.isLt
      have h1 : (595 + j.val) / 5 = 119 := by omega
      have h2 : Fin.ofNat 5 (595 + j.val) = j := Fin.ext (by simp only [Fin.val_ofNat]; omega)
      have h3 : (119 : ℕ) / 30 = 3 := by decide
      have h4 : Fin.ofNat 30 119 = 29 := by decide
      have h5 : Fin.ofNat 600 (92*((29:Col).val-27)+3+1) = 188 := by decide
      have hbody : (realArith e a t₁ actOf).body d raw 27 (595 + j.val) =
        Base.proj (Fin.ofNat 5 (595 + j.val))
          (answerAt (Concrete.full p (freeMap (X d) + t₁)) ((jointMatrix p).mulVecLin (jointVec e d (actOf (X d) (copyCh e raw))))
            ((if (27:ℕ) = 30 then 4 else 0) + (595 + j.val) / 5 / 30) (Fin.ofNat 30 ((595 + j.val) / 5))) := by
        unfold realArith; dsimp only
        rw [if_pos (by decide : 27 ≤ 30),if_neg (by decide : 27 ≠ 16),if_neg (by decide : ¬27 < 27)]
      rw [hbody,if_neg (by decide : (27:ℕ) ≠ 30),zero_add,h1,h2,h3,h4,answerAt,
        dif_neg (by decide : ¬(29:Col).val < 27),h5,← jointVecEq e p d,maskRowEq]
    rw [← atRow d0,← atRow d1,bEq]
  have sameF : Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d0))).val.2 p.x =
      Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d1))).val.2 p.x := by
    rw [← Base.unpack (Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d0))).val.2 p.x),
      ← Base.unpack (Payment.maskFunction (Concrete.corrected p (PrivateDraws.take (Ydraw e d1))).val.2 p.x)]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· • Base.basis j) (sameProj j)
  rw [Concrete.selectedUnchanged,Concrete.selectedUnchanged,hd0,hd1] at sameF
  have ev0 : Payment.maskFunction (PrivateDraws.take (0 : V F 3072)).2 p.x = 0 := by
    simp [Payment.maskFunction,PrivateDraws.take]
  have ev1 : Payment.maskFunction (PrivateDraws.take (Pi.single ⟨2648,by decide⟩ (1 : F) : V F 3072)).2 p.x = 1 := by
    unfold Payment.maskFunction
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,PrivateDraws.take]
    let e2648 : V F 3072 := Pi.single ⟨2648,by decide⟩ (1 : F)
    have s1 : (∑ i : Fin 10, e2648 ⟨2378 + (270 + i.val),by omega⟩) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp [e2648]
      · intro i _ hi
        have ne : (⟨2378 + (270 + i.val),by omega⟩ : Fin 3072) ≠ ⟨2648,by decide⟩ := by
          intro h; apply hi; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        exact Pi.single_eq_of_ne (M := fun _ : Fin 3072 => F) ne (1 : F)
      · simp
    have s2 : (∑ j : Fin 270, e2648 ⟨2378 + j.val,by omega⟩ *
        Payment.mono (Payment.roundAt j) (j.val % 27 + 1) p.x) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have ne : (⟨2378 + j.val,by omega⟩ : Fin 3072) ≠ ⟨2648,by decide⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [show e2648 ⟨2378 + j.val,by omega⟩ = 0 from Pi.single_eq_of_ne (M := fun _ : Fin 3072 => F) ne (1 : F),zero_mul]
    change (∑ i : Fin 10, e2648 ⟨2378 + (270 + i.val),by omega⟩) +
      (∑ j : Fin 270, e2648 ⟨2378 + j.val,by omega⟩ *
        Payment.mono (Payment.roundAt j) (j.val % 27 + 1) p.x) = 1
    rw [s1,s2,add_zero]
  rw [ev0,ev1] at sameF
  exact zero_ne_one sameF

theorem bodyLeakProbe_fails (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (secret : Bool) :
    ¬ IsRealMasked e a t actOf (bodyLeakArith e a t actOf secret) :=
  bodyLeakProbe_fails_any e a t t actOf secret

end LeakProbes
end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
