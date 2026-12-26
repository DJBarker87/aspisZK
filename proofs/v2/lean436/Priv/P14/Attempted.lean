import Priv.P14.Instance
import Priv.P12.Owner
import Priv.P11.Stopped
import Priv.P10.Split

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Deferred
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Attempted

/-- Coefficient-order payment relation: `a : IOP.Witness M` is indexed in coefficient
order (matching `Concrete.full`, `Concrete.freeMap`, `realArith`, and `ValidPayment`), so
`IOP.unpermute Payment.perm a` is in logical row order and satisfies `Payment.relation`. -/
def coeffRelation (s : Payment.Statement) (D : Geometry M F G) : Relation M F where
  lanes a := Payment.lanes s (Payment.ordered D (IOP.unpermute Payment.perm a))
  copies a := Payment.difference s (Payment.ordered D (IOP.unpermute Payment.perm a))

def coeffWitness (t : IOP.Witness M) : IOP.Witness M :=
  IOP.unpermute Payment.perm t

theorem unpermute_perm_invol (t : IOP.Witness M) :
    IOP.unpermute Payment.perm (IOP.unpermute Payment.perm t) = t := by
  funext c r
  simp only [IOP.unpermute, Payment.perm, Equiv.trans_apply, Equiv.apply_symm_apply]
  change t c (Payment.number.symm (Payment.swapDigits (Payment.swapDigits (Payment.number r)))) = t c r
  rw [Payment.involution, Equiv.symm_apply_apply]

def toCoeffTrace {s : Payment.Statement} {D : Geometry M F G}
    (v : ValidTrace (Payment.relation s D)) : ValidTrace (coeffRelation s D) :=
  ⟨coeffWitness v.1, by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [coeffRelation, coeffWitness, unpermute_perm_invol]; exact v.2.1 i j
    · simp only [coeffRelation, coeffWitness, unpermute_perm_invol]; exact v.2.2 i⟩

abbrev CoeffFamily (s : Payment.Statement) (D : Geometry M F G) :=
  ValidTrace (coeffRelation s D) → V M 8250 → Trial.Rest → Trial.Fixed

def coeffPayment (s : Payment.Statement) (e : Fin orderF ≃ F) (D : Geometry M F G)
    (f : CoeffFamily s D) : Computation (Trial.model e node) (coeffRelation s D) where
  batch v i x := let a := f v x (Trial.remaining i)
    Concrete.displacement (Trial.pointsOf e node (Trial.remaining i)) a.batch a.active
  linear v i x := let r := Trial.remaining i
    maskPart (Concrete.blocks (Trial.pointsOf e node r)) Concrete.balance +
      Honest.value e 21 i.2 • Trial.slope (Trial.pointsOf e node r) s (f v x r)
  constant v i x := let r := Trial.remaining i
    Trial.fixedPart (Trial.pointsOf e node r) s (f v x r) (Honest.value e 21 i.2)

theorem coeffGood (s : Payment.Statement) (e : Fin orderF ≃ F) (D : Geometry M F G)
    (f : CoeffFamily s D) (v : ValidTrace (coeffRelation s D))
    (i : Trial.Pool) (ok : StrictRank.basis e i) (test : StrictRank.four (Trial.model e node i).joint)
    (x : V M 8250) :
    Good (publicData (Trial.model e node) i)
      (data (Trial.model e node) (coeffRelation s D) (coeffPayment s e D f) v i) x := by
  let a := f v x (Trial.remaining i)
  let u := Trial.pointsOf e node (Trial.remaining i)
  obtain ⟨rep,bal⟩ := Concrete.offsetLaw u (Concrete.helperPairOnto e node i ok) a.batch a.active
  simp only [Good,publicData,Honest.data,coeffPayment,Trial.model,Concrete.attempt,Tape.pub]
  exact ⟨rep,bal,StrictRank.fullResponse s (Trial.pointsOf e node (Trial.remaining i))
    (f v x (Trial.remaining i)) (Honest.value e 21 i.2) test⟩

theorem coeffZeroLoss (s : Payment.Statement) (e : Fin orderF ≃ F) (D : Geometry M F G)
    (f : CoeffFamily s D) (v : ValidTrace (coeffRelation s D)) (i : Trial.Pool) :
    publicationLoss (publicData (Trial.model e node))
      (data (Trial.model e node) (coeffRelation s D) (coeffPayment s e D f) v)
      (StrictRank.check e node) i = 0 := by
  unfold publicationLoss
  cases h : StrictRank.check e node i with
  | inl => rfl
  | inr opt =>
    cases opt with
    | none => rfl
    | some j =>
      obtain ⟨_,ok,test,rfl⟩ := (StrictRank.publishes e node i j).mp h
      simp only [ZK.loss,avg,coeffGood s e D f v i ok test,if_true,mul_zero,Finset.sum_const_zero]

/-! ### Attempt-indexed masked observation and simulator bridge

In `P12/Report.lean`, `Online.Witness` holds a single `Schedule.Rest → Trial.Family`
shared across all 8 retry attempts. In a real execution, `renderPayment` reads
`replies (nodes (tape u z)) (Fin.ofNat 8 rs.length)`, whose non-challenge transcript
slots (`mixers`, `copyCh`, `theta`, `y`, `mu`) depend on the attempt index `rs.length`.
This module defines the attempt-indexed observation `observe8` / `report8` /
`projected8Campaign` and proves it satisfies the exact same `Strict.loss` privacy
bound against the exact same `Wire.simulator` / `Wire.interact`. -/

section Observe8
variable {Z : Type} (e : Fin orderF ≃ F)
local notation "d" => Trial.model e node
local notation "pub" => publicData d
local notation "μ" => uniformOfFintype Trial.Pool
local notation "g" => StrictRank.check e node

def observe8 (air : Relation M F) (c : Fin 8 → Computation d air) (v : ValidTrace air)
    (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
    (error : List Reason → Bool → Z) (failure : List Reason → Z) :
    (n : ℕ) → (Fin n → Observer.Sample) → List Reason → Z
  | 0,_,rs => error rs false
  | n+1,t,rs =>
    let fail := failure rs
    let a := t 0
    if a.1 1 = 0 then fail else if a.1 2 = 0 then fail else if a.1 3 = 0 then fail else
    let b := Forest.tapes a.2.1
    Observer.readVec PrivateDraws.baseWord b.1 fail fun _ =>
    Observer.readVec PrivateDraws.baseWord b.2.1 fail fun x =>
    Observer.readVec (PrivateDraws.pairRead e) b.2.2 fail fun y =>
    match g a.2.2 with
    | .inl r => observe8 air c v encode error failure n (Fin.tail t) (rs ++ [r])
    | .inr none => error rs true
    | .inr (some i) =>
      let P := pub i
      let D := data d air (c (Fin.ofNat 8 rs.length)) v i
      let z := PrivateDraws.coins (trialProjection e node i) y
      encode rs i (P.trace x + D.offset)
        (P.O.openings P.B z + D.batch x,D.linear x z + D.constant x)

def raw8 (priv : Fin 8 → ∀ i, Private (pub i))
    (encode : List Reason → Trial.Pool → Decode M F Z)
    (error : List Reason → Bool → PMF Z) (failure : List Reason → PMF Z) :
    ℕ → List Reason → PMF Z
  | 0,rs => error rs false
  | n+1,rs =>
    PrivateDraws.stage e radix (failure rs) fun x y =>
      PMF.bind μ fun a => match g a with
      | .inl r => raw8 priv encode error failure n (rs ++ [r])
      | .inr none => error rs true
      | .inr (some i) =>
        PrivateDraws.emit pub (trialProjection e node) (priv (Fin.ofNat 8 rs.length))
          encode rs i x y

def hashed8 (priv : Fin 8 → ∀ i, Private (pub i))
    (encode : List Reason → Trial.Pool → Decode M F Z)
    (error : List Reason → Bool → PMF Z) (failure : List Reason → PMF Z) :
    ℕ → List Reason → PMF Z
  | 0,rs => error rs false
  | n+1,rs =>
    let fail := failure rs
    PrivateDraws.fixture radix fail (PrivateDraws.fixture radix fail (PrivateDraws.fixture radix fail (
      PrivateDraws.expanded e fail fun x y =>
      PMF.bind μ fun a => match g a with
      | .inl r => hashed8 priv encode error failure n (rs ++ [r])
      | .inr none => error rs true
      | .inr (some i) =>
        PrivateDraws.emit pub (trialProjection e node) (priv (Fin.ofNat 8 rs.length))
          encode rs i x y)))

attribute [local irreducible] Trial.model StrictRank.check Forest.tapes
  PrivateDraws.vector PrivateDraws.fromBlocks

theorem observation8 (air : Relation M F) (c : Fin 8 → Computation d air) (v : ValidTrace air)
    (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
    (error : List Reason → Bool → Z) (failure : List Reason → Z)
    (n : ℕ) (rs : List Reason) :
    ((uniformOfFintype (Fin n → Observer.Sample)).bind fun t =>
      PMF.pure (observe8 e air c v encode error failure n t rs)) =
    hashed8 e (fun k => data d air (c k) v)
      (fun rs i b z => PMF.pure (encode rs i b z))
      (fun rs a => PMF.pure (error rs a)) (fun rs => PMF.pure (failure rs)) n rs := by
  let priv : Fin 8 → ∀ i, Private (pub i) := fun k => data d air (c k) v
  change ((uniformOfFintype (Fin n → Observer.Sample)).bind fun t =>
      PMF.pure (observe8 e air c v encode error failure n t rs)) =
    hashed8 e priv
      (fun rs i b z => PMF.pure (encode rs i b z))
      (fun rs a => PMF.pure (error rs a)) (fun rs => PMF.pure (failure rs)) n rs
  induction n generalizing rs with
  | zero => simp only [observe8,hashed8,bind_const]
  | succ n ih =>
    rw [split (Fin.consEquiv (fun _ : Fin (n+1) => Observer.Sample)).symm,
      split (Equiv.refl Observer.Sample)]
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,Equiv.refl_symm,Equiv.refl_apply,
      observe8,Fin.cons_zero,Fin.tail_cons]
    rw [hashed8,← PrivateDraws.gateLaw]
    apply congrArg (PMF.bind _)
    funext r
    rw [split (Equiv.refl (Observer.Expansion × Trial.Pool))]
    simp only [Equiv.refl_symm,Equiv.refl_apply,PrivateDraws.gate]
    split_ifs <;> try simp only [bind_const]
    unfold PrivateDraws.expanded
    apply congrArg (PMF.bind _)
    funext h
    simp only [PrivateDraws.decodeBlocks,Observer.readVec]
    split_ifs <;> try simp only [bind_const]
    apply congrArg (PMF.bind _)
    funext a
    cases g a with
    | inl r => exact ih _
    | inr t => cases t <;> simp only [bind_const,PrivateDraws.emit]; rfl

theorem schedule8 (priv : Fin 8 → ∀ i, Private (pub i))
    (encode : List Reason → Trial.Pool → Decode M F Z)
    (error : List Reason → Bool → PMF Z) (failure : List Reason → PMF Z)
    (n : ℕ) (rs : List Reason) :
    hashed8 e priv encode error failure n rs = raw8 e priv encode error failure n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    simp only [hashed8,raw8,PrivateDraws.stage,PrivateDraws.expansion,
      PrivateDraws.fromLaw _ _ PrivateDraws.wordLaw,
      PrivateDraws.fromLaw _ _ (PrivateDraws.pairReadLaw e),ih]

theorem stopped8 (s : Payment.Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamily s D) (v : ValidTrace (coeffRelation s D))
    (encode : List Reason → Trial.Pool → Decode M F Z)
    (error : List Reason → Bool → PMF Z) (failure : List Reason → PMF Z)
    (n : ℕ) (rs : List Reason) :
    Close (raw8 e (fun k => data d (coeffRelation s D) (coeffPayment s e D (f k)) v)
        encode error failure n rs)
      (retry μ g (simulated pub encode error) n rs)
      (n * PrivateDraws.charge radix orderF) := by
  have pos : 0 ≤ PrivateDraws.charge radix orderF := by unfold PrivateDraws.charge; positivity
  let priv : Fin 8 → ∀ i, Private (pub i) :=
    fun k => data d (coeffRelation s D) (coeffPayment s e D (f k)) v
  change Close (raw8 e priv encode error failure n rs)
    (retry μ g (simulated pub encode error) n rs)
    (n * PrivateDraws.charge radix orderF)
  induction n generalizing rs with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact Close.same _
  | succ n ih =>
    rw [raw8,retry,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (PrivateDraws.stageLaw _ _ _ _).trans
    simp only [bind_comm (uniformOfFintype (V F 3072)) μ,
      bind_comm (uniformOfFintype (V M 8250)) μ]
    apply PrivateDraws.constant
    intro a
    cases h : g a with
    | inl r =>
      simp only [bind_const]
      exact ih _
    | inr t =>
      cases t with
      | none =>
        simp only [bind_const]
        exact (Close.same _).mono (by positivity)
      | some i =>
        let priv : ∀ j, Private (pub j) :=
          data d (coeffRelation s D) (coeffPayment s e D (f (Fin.ofNat 8 rs.length))) v
        let proj : ∀ j, PrivateDraws.Projection (pub j) := trialProjection e node
        have z := coeffZeroLoss s e D (f (Fin.ofNat 8 rs.length)) v a
        unfold publicationLoss at z
        rw [h] at z
        obtain ⟨⟨_,_,rank,ok⟩,_,_,rfl⟩ := (StrictRank.publishes e node a i).mp h
        have sub : LinearMap.range (d a).pub.trace ≤ LinearMap.range (d a).full :=
          fun _ ⟨x,hx⟩ => ⟨(d a).free x,hx⟩
        have tr : (priv a).offset ∈ LinearMap.range (pub a).trace := by
          change (d a).full v.val ∈ LinearMap.range (d a).pub.trace
          rw [Submodule.eq_of_le_of_finrank_eq sub rank]
          exact ⟨_,rfl⟩
        have eq1 : ((uniformOfFintype (V M 8250)).bind fun x =>
            (uniformOfFintype (V F 3072)).bind fun y =>
              PrivateDraws.emit pub proj priv encode rs a x y) =
            V2.ZK.actual pub priv encode error rs (some (some a)) := by
          simp only [V2.ZK.actual,terminal,realTape,PrivateDraws.emit]
          apply congrArg (PMF.bind _)
          funext x
          rw [PMF.bind_map]
          have hc := PrivateDraws.coinsLaw (proj a)
          rw [← hc,PMF.bind_map]
          rfl
        change Close ((uniformOfFintype (V M 8250)).bind fun x =>
            (uniformOfFintype (V F 3072)).bind fun y =>
              PrivateDraws.emit pub proj priv encode rs a x y)
          (simulated pub encode error rs (some (some a))) _
        rw [eq1]
        have z0 : V2.ZK.loss (pub a) (priv a) = 0 := z
        exact ((tape_bound (pub a) (priv a) (encode rs a) tr ok).mono (le_of_eq z0)).mono
          (mul_nonneg (Nat.cast_nonneg n) pos)

end Observe8

section Report8
abbrev Family8 (a : Online.Input) (D : Geometry M F G) :=
  Schedule.Rest → Fin 8 → CoeffFamily a.statement D

attribute [local irreducible] Trial.model Trial.helpers StrictRank.check

variable (e : Fin orderF ≃ F)

def projected8 (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (f : Family8 a D)
    (u : Schedule.Rest) (t : Observer.Bundle) : Outcome :=
  observe8 e (coeffRelation a.statement D)
    (fun k => coeffPayment a.statement e D (f u k)) vt
    (render u) Online.failed (fun _ => .failedSeed) 8 t []

def report8 (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (f : Family8 a D)
    (x : AllWords) : Outcome :=
  let t := byQuery x
  projected8 e render D vt f t.2 t.1

theorem conditional8 (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (f : Family8 a D)
    (u : Schedule.Rest) :
    Close ((uniformOfFintype Observer.Bundle).map (projected8 e render D vt f u))
      (Online.generate e render u) Strict.loss := by
  change Close ((uniformOfFintype Observer.Bundle).bind fun t =>
    PMF.pure (projected8 e render D vt f u t)) _ _
  unfold projected8 Online.generate
  rw [observation8]
  let priv : Fin 8 → ∀ i, Private (publicData (Trial.model e node) i) :=
    fun k => data (Trial.model e node) (coeffRelation a.statement D) (coeffPayment a.statement e D (f u k)) vt
  change Close (hashed8 e priv _ _ _ 8 []) _ _
  rw [schedule8]
  have cmp := stopped8 e a.statement D (f u) vt
    (fun rs i b v => PMF.pure (render u rs i b v))
    (fun rs z => PMF.pure (Online.failed rs z))
    (fun _ => PMF.pure .failedSeed) 8 []
  apply cmp.mono
  rw [Strict.loss,samplingCost,PrivateDraws.charge,tail,mul_assoc (8 : ℝ) 3072,← mul_add,Nat.cast_ofNat]

theorem masked8 (render : Online.Renderer) {a : Online.Input} (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (f : Family8 a D) :
    Close ((uniformOfFintype AllWords).map (report8 e render D vt f))
      (Online.simulate e render) Strict.loss := by
  change Close ((uniformOfFintype AllWords).bind fun x =>
    PMF.pure (report8 e render D vt f x)) _ _
  rw [split byQuery,bind_comm]
  simp only [report8,Equiv.apply_symm_apply]
  exact Secret.mix _ (f := fun u => (uniformOfFintype Observer.Bundle).map
    (projected8 e render D vt f u)) (conditional8 e render D vt f)

end Report8

abbrev Witness8 (a : Online.Input) :=
  Σ D : Geometry M F G, ValidTrace (coeffRelation a.statement D) × Family8 a D

section Campaign8
variable (e : Fin orderF ≃ F)

def projected8Campaign {I V : Type} (R : Finset Bytes)
    (input : I → Online.Input) (render : Online.Input → Online.Renderer)
    (w : ∀ i, Witness8 (input i)) :
    {n r : ℕ} → Strategy I V n r → Store → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      projected8Campaign R input render w (k (response R h b z)) (save R h b z)
  | _,_,.pay i k,h => (uniformOfFintype AllWords).bind fun x =>
      let o := report8 e (render (input i)) (w i).1 (w i).2.1 (w i).2.2 x
      projected8Campaign R input render w (k o) (Online.publish h o)

theorem projected8Privacy {I V : Type} {n r : ℕ} (R : Finset Bytes)
    (input : I → Online.Input) (render : Online.Input → Online.Renderer)
    (w : ∀ i, Witness8 (input i)) (t : Strategy I V n r) (h : Store) :
    Close (projected8Campaign e R input render w t h)
      (simulator R e input render t h) (n * Strict.loss) := by
  induction t generalizing h with
  | done v =>
    rw [projected8Campaign,simulator,Nat.cast_zero,zero_mul]
    exact Close.same _
  | @ask n r b k ih =>
    rw [projected8Campaign,simulator]
    exact Secret.mix _ (fun z => ih _ _)
  | @pay n r i k ih =>
    let next := fun o => simulator R e input render (k o) (Online.publish h o)
    have last := post (masked8 e (render (input i)) (w i).1 (w i).2.1 (w i).2.2) next
    rw [bind_map] at last
    rw [projected8Campaign,simulator,Nat.cast_succ,add_mul,one_mul]
    refine Close.trans ?_ last
    apply Secret.mix
    exact fun _ => ih _ _

end Campaign8

/-! ### Exact agreement between `tape (byQuery x).2 z` and `x` -/

theorem treeSlot_not_selected (t : Forest.Tree) (b : Forest.Leaf ⊕ Forest.Vertex) :
    treeSlot (t,b) ∉ Set.range selected := by
  rintro ⟨⟨i,a|a|a⟩,h⟩ <;>
    simp only [selected,atRow,treeSlot,Schedule.prior,old,out,
      Equiv.apply_eq_iff_eq,Sum.inl.injEq,reduceCtorEq] at h

theorem byQuery_snd_snd (x : AllWords) (k : Fin internal) (hk : k ∉ Set.range selected) :
    (byQuery x).2.2 ⟨k,hk⟩ = x k := rfl

theorem byQuery_symm_not_selected (b : Observer.Bundle) (u : Schedule.Rest)
    (k : Fin internal) (hk : k ∉ Set.range selected) :
    byQuery.symm (b,u) k = u.2 ⟨k,hk⟩ := by
  rw [← byQuery_snd_snd (byQuery.symm (b,u)) k hk,byQuery.apply_symm_apply]

theorem tape_eq_rest (x : AllWords) (z : Trial.Pool)
    (k : Fin internal) (hk : k ∉ Set.range selected) :
    tape (byQuery x).2 z k = x k := by
  rw [tape,byQuery_symm_not_selected _ _ k hk,byQuery_snd_snd]

theorem tape_treeSlot (x : AllWords) (z : Trial.Pool)
    (t : Forest.Tree) (b : Forest.Leaf ⊕ Forest.Vertex) :
    tape (byQuery x).2 z (treeSlot (t,b)) = x (treeSlot (t,b)) :=
  tape_eq_rest x z _ (treeSlot_not_selected t b)

theorem byQuery_parts_fst (x : AllWords) (i : Fin 8) :
    ((byQuery x).1 i).2.2 = (parts (fun c : Challenge => x (hashAt (i,number c)))).1 := rfl

theorem byQuery_parts_snd (x : AllWords) (i : Fin 8) :
    (byQuery x).2.1 i = (parts (fun c : Challenge => x (hashAt (i,number c)))).2 := rfl

theorem tape_hashAt_same (x : AllWords) (i : Fin 8) (k : Fin 245) :
    tape (byQuery x).2 ((byQuery x).1 i).2.2 (hashAt (i,k)) = x (hashAt (i,k)) := by
  by_cases h : ∃ a : Challenge, number a = k
  · obtain ⟨a,rfl⟩ := h
    let y := tape (byQuery x).2 ((byQuery x).1 i).2.2
    have hy : byQuery y = (bundle ((byQuery x).1 i).2.2,(byQuery x).2) :=
      byQuery.apply_symm_apply _
    have h1 : (parts (fun c : Challenge => y (hashAt (i,number c)))).1 =
        (parts (fun c : Challenge => x (hashAt (i,number c)))).1 := by
      rw [← byQuery_parts_fst y i,← byQuery_parts_fst x i,hy]; rfl
    have h2 : (parts (fun c : Challenge => y (hashAt (i,number c)))).2 =
        (parts (fun c : Challenge => x (hashAt (i,number c)))).2 := by
      rw [← byQuery_parts_snd y i,← byQuery_parts_snd x i,hy]
    exact congrFun (parts.injective (Prod.ext h1 h2)) a
  · apply tape_eq_rest
    rintro ⟨⟨j,a|a|a⟩,eq⟩
    · simp only [selected,atRow,old,hashAt,Equiv.apply_eq_iff_eq,reduceCtorEq] at eq
    · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,reduceCtorEq] at eq
    · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq,
        Prod.mk.injEq] at eq
      exact h ⟨a,eq.2⟩

theorem nonChallenge_not_selected (i : Fin 8) (k : Fin 245)
    (hk : ∀ a : Challenge, number a ≠ k) :
    hashAt (i,k) ∉ Set.range selected := by
  rintro ⟨⟨j,a|a|a⟩,eq⟩
  · simp only [selected,atRow,old,hashAt,Equiv.apply_eq_iff_eq,reduceCtorEq] at eq
  · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,reduceCtorEq] at eq
  · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq,
      Prod.mk.injEq] at eq
    exact hk a eq.2

theorem tape_nonChallenge_indep (u : Schedule.Rest) (z₁ z₂ : Trial.Pool)
    (i : Fin 8) (k : Fin 245) (hk : ∀ a : Challenge, number a ≠ k) :
    tape u z₁ (hashAt (i,k)) = tape u z₂ (hashAt (i,k)) := by
  have hns := nonChallenge_not_selected i k hk
  rw [tape,tape,byQuery_symm_not_selected _ _ _ hns,byQuery_symm_not_selected _ _ _ hns]

theorem slot_r_not_challenge (k : ℕ) (hk : k ≤ 15) (a : Challenge) :
    number a ≠ Fin.ofNat 245 (2 + 3 * k) := by
  intro eq
  have hv := congrArg Fin.val eq
  have hv2 : (Fin.ofNat 245 (2 + 3 * k)).val = 2 + 3 * k := Nat.mod_eq_of_lt (by omega)
  rw [hv2] at hv
  rcases a with ⟨i,j⟩|i|i
  · simp only [number] at hv; omega
  · simp only [number] at hv; omega
  · simp only [number,Schedule.ordinary] at hv
    split_ifs at hv <;> omega

theorem slot_mixer_not_challenge (k : ℕ) (hk1 : 134 ≤ k) (hk2 : k ≤ 185) (a : Challenge) :
    number a ≠ Fin.ofNat 245 k := by
  intro eq
  have hv := congrArg Fin.val eq
  have hv2 : (Fin.ofNat 245 k).val = k := Nat.mod_eq_of_lt (by omega)
  rw [hv2] at hv
  rcases a with ⟨i,j⟩|i|i
  · simp only [number] at hv; omega
  · simp only [number] at hv; omega
  · simp only [number,Schedule.ordinary] at hv
    split_ifs at hv <;> omega

set_option maxRecDepth 4096 in
/-- `realFixed` on `replies (nodes (tape u z)) i` does not depend on `z : Trial.Pool`. -/
theorem realFixed_tape_indep (e : Fin orderF ≃ F) (t : IOP.Witness M) (x : V M 8250)
    (actOf : Joint.ActiveFn) (u : Schedule.Rest) (i : Fin 8) (z₁ z₂ : Trial.Pool) :
    let raw₁ := replies (nodes (tape u z₁)) i
    let raw₂ := replies (nodes (tape u z₂)) i
    Joint.realFixed e t x raw₁ (actOf x (Joint.copyCh e raw₁)) =
      Joint.realFixed e t x raw₂ (actOf x (Joint.copyCh e raw₂)) := by
  have hr : ∀ k ≤ 15, scalar e (replies (nodes (tape u z₁)) i) (2 + 3 * k) =
      scalar e (replies (nodes (tape u z₂)) i) (2 + 3 * k) := by
    intro k hk
    change reduce e (tape u z₁ (hashAt (i,Fin.ofNat 245 (2 + 3 * k)))) =
      reduce e (tape u z₂ (hashAt (i,Fin.ofNat 245 (2 + 3 * k))))
    rw [tape_nonChallenge_indep u z₁ z₂ i _ (slot_r_not_challenge k hk)]
  have hcopy : Joint.copyCh e (replies (nodes (tape u z₁)) i) =
      Joint.copyCh e (replies (nodes (tape u z₂)) i) := by
    unfold Joint.copyCh
    rw [hr 0 (by omega),hr 1 (by omega),hr 2 (by omega),hr 3 (by omega)]
  have hmix : mixers e (replies (nodes (tape u z₁)) i) =
      mixers e (replies (nodes (tape u z₂)) i) := by
    funext j
    unfold mixers
    split_ifs with h0
    · rfl
    · have hj1 : 134 ≤ 132 + 2 * j.val := by omega
      have hj2 : 132 + 2 * j.val ≤ 185 := by omega
      have hj3 : 134 ≤ 133 + 2 * j.val := by omega
      have hj4 : 133 + 2 * j.val ≤ 185 := by omega
      have e1 : scalar e (replies (nodes (tape u z₁)) i) (132 + 2 * j.val) =
          scalar e (replies (nodes (tape u z₂)) i) (132 + 2 * j.val) := by
        change reduce e (tape u z₁ (hashAt (i,Fin.ofNat 245 (132 + 2 * j.val)))) =
          reduce e (tape u z₂ (hashAt (i,Fin.ofNat 245 (132 + 2 * j.val))))
        rw [tape_nonChallenge_indep u z₁ z₂ i _ (slot_mixer_not_challenge _ hj1 hj2)]
      have e2 : scalar e (replies (nodes (tape u z₁)) i) (133 + 2 * j.val) =
          scalar e (replies (nodes (tape u z₂)) i) (133 + 2 * j.val) := by
        change reduce e (tape u z₁ (hashAt (i,Fin.ofNat 245 (133 + 2 * j.val)))) =
          reduce e (tape u z₂ (hashAt (i,Fin.ofNat 245 (133 + 2 * j.val))))
        rw [tape_nonChallenge_indep u z₁ z₂ i _ (slot_mixer_not_challenge _ hj3 hj4)]
      rw [e1,e2]
  dsimp only
  rw [hcopy]
  unfold Joint.realFixed
  rw [hmix,hcopy,hr 4 (by omega),hr 15 (by omega)]
  have hy : (fun j : Fin 10 => scalar e (replies (nodes (tape u z₁)) i) (17 + 3 * j.val)) =
      (fun j : Fin 10 => scalar e (replies (nodes (tape u z₂)) i) (17 + 3 * j.val)) := by
    funext j
    simpa only [show 17 + 3 * j.val = 2 + 3 * (5 + j.val) by omega] using hr (5 + j.val) (by omega)
  rw [hy]

def zeroPool : Trial.Pool := ((fun _ _ => 0,fun _ => 0),fun _ => 0)

def realFamily (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (actOf : Joint.ActiveFn) : Family8 a D := fun u i vt x _ =>
  let raw := replies (nodes (tape u zeroPool)) i
  Joint.realFixed e vt.1 x raw (actOf x (Joint.copyCh e raw))

theorem realFamily_eq (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (actOf : Joint.ActiveFn) (u : Schedule.Rest) (i : Fin 8)
    (vt : ValidTrace (coeffRelation a.statement D)) (x : V M 8250) (z : Trial.Pool) :
    let raw := replies (nodes (tape u z)) i
    realFamily e a D actOf u i vt x (Trial.remaining z) =
      Joint.realFixed e vt.1 x raw (actOf x (Joint.copyCh e raw)) :=
  realFixed_tape_indep e vt.1 x actOf u i zeroPool z

end Attempted
end V2.ZK.Campaign.Seeded.Online.Wire
