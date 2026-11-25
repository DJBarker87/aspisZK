import TypedCall

/-! Concrete finite source carriers for the typed specification. This is authored
mathematics; attachment to the implementation is a separate obligation. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ConcreteSources
open EarlyRows TypedSpec
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Product
variable {I : Type} [Fintype I] {T X : I → Type}
  [∀ i, Fintype (T i)]

/-- All coordinates must succeed, including the empty product. -/
def productSampler (o : ∀ i, T i → Option (X i)) (t : ∀ i, T i) :
    Option (∀ i, X i) :=
  if h : ∀ i, (o i (t i)).isSome then some (fun i => (o i (t i)).get (h i)) else none

theorem productSampler_some (o : ∀ i, T i → Option (X i))
    (t : ∀ i, T i) (x : ∀ i, X i) :
    productSampler o t = some x ↔ ∀ i, o i (t i) = some (x i) := by
  unfold productSampler
  split_ifs with h
  · constructor
    · intro hx
      have he := Option.some.inj hx
      intro i
      rw [← congrFun he i]
      exact (Option.some_get (h i)).symm
    · intro hx
      congr 1
      funext i
      simp [hx i]
  · constructor
    · simp
    · intro hx
      exact (h (fun i => by simp [hx i])).elim

/-- Success fibres factor before any cardinality arithmetic. -/
def productFibreEquiv (o : ∀ i, T i → Option (X i)) (x : ∀ i, X i) :
    _root_.Equiv {t // productSampler o t = some x} (∀ i, {t // o i t = some (x i)}) where
  toFun t i := ⟨t.val i, (productSampler_some o t.val x).mp t.property i⟩
  invFun t := ⟨fun i => (t i).val, (productSampler_some o _ x).mpr (fun i => (t i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_fibre_card (o : ∀ i, T i → Option (X i)) (x : ∀ i, X i) :
    Nat.card {t // productSampler o t = some x} =
      ∏ i, Nat.card {t // o i t = some (x i)} := by
  rw [Nat.card_congr (productFibreEquiv o x)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

/-- Equal coordinate success fibres imply equal product success fibres. -/
theorem product_balanced (o : ∀ i, T i → Option (X i))
    (balanced : ∀ i x y, Nat.card {t // o i t = some x} =
      Nat.card {t // o i t = some y}) (x y : ∀ i, X i) :
    Nat.card {t // productSampler o t = some x} =
      Nat.card {t // productSampler o t = some y} := by
  rw [product_fibre_card, product_fibre_card]
  exact Finset.prod_congr rfl (fun i _ => balanced i (x i) (y i))

theorem productSampler_isSome (o : ∀ i, T i → Option (X i)) (t : ∀ i, T i) :
    (productSampler o t).isSome ↔ ∀ i, (o i (t i)).isSome := by
  unfold productSampler
  split_ifs <;> simp_all

/-- S3: integer success-mass numerator; dividing by the product tape cardinality
produces the corresponding product of coordinate success probabilities. -/
theorem product_success_card (o : ∀ i, T i → Option (X i)) :
    Nat.card {t // (productSampler o t).isSome} =
      ∏ i, Nat.card {t // (o i t).isSome} := by
  let e : _root_.Equiv {t // (productSampler o t).isSome} (∀ i, {t // (o i t).isSome}) :=
    { toFun := fun t i => ⟨t.val i, (productSampler_isSome o t.val).mp t.property i⟩
      invFun := fun t => ⟨fun i => (t i).val,
        (productSampler_isSome o _).mpr (fun i => (t i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
end Product

section Sources
variable {F : Type} [Field F] (base : Subfield F) (n : ℕ)
abbrev Row := Fin n → Bool
abbrev A := (Fin 10 → Row n → base) × (Row n → F) × (Row n → F)
abbrev B (elig inact : Finset (Row n)) := (Fin 16 → elig → base) × (inact → F)

/-- Free M, G and D cells. Balancing is performed by the specification. -/
def aSource : A base n →+ Columns F n where
  toFun a l x := if h : 16 ≤ l.val ∧ l.val < 26 then
      (a.1 ⟨l.val - 16, by omega⟩ x : F)
    else if l.val = 27 then a.2.1 x else if l.val = 28 then a.2.2 x else 0
  map_zero' := by ext l x; dsimp; split_ifs <;> rfl
  map_add' a a' := by ext l x; dsimp; split_ifs <;> simp

/-- Eligible trace cells and inactive H1 padding; all other cells vanish. -/
def bSource (elig inact : Finset (Row n)) : B base n elig inact →+ Columns F n where
  toFun b l x := if h : l.val < 16 then
      if hx : x ∈ elig then (b.1 ⟨l.val, h⟩ ⟨x, hx⟩ : F) else 0
    else if l.val = 26 then if hx : x ∈ inact then b.2 ⟨x, hx⟩ else 0 else 0
  map_zero' := by ext l x; dsimp; split_ifs <;> rfl
  map_add' b b' := by ext l x; dsimp; split_ifs <;> simp

theorem aTyped_concrete (a : A base n) : aSource base n a ∈ typedColumns base := by
  intro l hl x
  change (if h : 16 ≤ l.val ∧ l.val < 26 then _ else _) ∈ base
  split_ifs with h h27 h28
  · exact (a.1 _ x).property
  · omega
  · omega
  · exact base.zero_mem

theorem bTyped_concrete (elig inact : Finset (Row n)) (b : B base n elig inact) :
    bSource base n elig inact b ∈ typedColumns base := by
  intro l hl x
  change (if h : l.val < 16 then _ else _) ∈ base
  split_ifs with h hx h26 hi
  · exact (b.1 _ _).property
  · exact base.zero_mem
  · omega
  · exact base.zero_mem
  · exact base.zero_mem
end Sources

section Samplers
variable {F : Type} [Field F] (base : Subfield F) (n d : ℕ)

/-- Ten base columns, followed by base coordinates of G and D. -/
abbrev ACoord := Sum (Fin 10 × Row n) (Bool × Row n × Fin d)
abbrev BCoord (elig inact : Finset (Row n)) :=
  Sum (Fin 16 × elig) (inact × Fin d)

/-- The additive basis is a parameter; no field construction is needed. -/
def aCoordinates (basis : F ≃+ (Fin d → base)) :
    _root_.Equiv (A base n) (ACoord n d → base) where
  toFun a i := match i with
    | .inl (j, x) => a.1 j x
    | .inr (b, x, j) => basis (if b then a.2.2 x else a.2.1 x) j
  invFun w := (fun j x => w (.inl (j,x)),
    (fun x => basis.symm (fun j => w (.inr (false,x,j)))),
    (fun x => basis.symm (fun j => w (.inr (true,x,j)))))
  left_inv a := by simp
  right_inv w := by
    funext i
    rcases i with ⟨j,x⟩ | ⟨b,x,j⟩
    · rfl
    · cases b <;> simp

def bCoordinates (elig inact : Finset (Row n)) (basis : F ≃+ (Fin d → base)) :
    _root_.Equiv (B base n elig inact) (BCoord n d elig inact → base) where
  toFun b i := match i with
    | .inl (j,x) => b.1 j x
    | .inr (x,j) => basis (b.2 x) j
  invFun w := (fun j x => w (.inl (j,x)),
    fun x => basis.symm (fun j => w (.inr (x,j))))
  left_inv b := by simp
  right_inv w := by
    funext i
    rcases i with ⟨j,x⟩ | ⟨x,j⟩
    · rfl
    · simp

/-- Retain the full first-accept tape, including its unused suffix. -/
def tapeEquiv {X R : Type} (k : ℕ) :
    _root_.Equiv (MaskSampler.Tape X R k) (Fin k → Sum X R) where
  toFun t i := t.val[i.val]'(by simp [t.property])
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv t := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [t.property]
    · intro i h₁ h₂; simp
  right_inv f := by funext i; simp

instance tapeFintype {X R : Type} [Fintype X] [Fintype R] (k : ℕ) :
    Fintype (MaskSampler.Tape X R k) := Fintype.ofEquiv _ (tapeEquiv k).symm
instance tapeNonempty {X R : Type} [Nonempty X] (k : ℕ) :
    Nonempty (MaskSampler.Tape X R k) :=
  ⟨(tapeEquiv k).symm (fun _ => Sum.inl (Classical.choice inferInstance))⟩

variable (R : Type) (k : ℕ)
abbrev TA := ACoord n d → MaskSampler.Tape base R k
abbrev TB (elig inact : Finset (Row n)) :=
  BCoord n d elig inact → MaskSampler.Tape base R k

/-- Product of first-accept draws, assembled by a coordinate equivalence. -/
def assemble {I X Y : Type} [Fintype I]
    (e : _root_.Equiv Y (I → X)) (t : I → MaskSampler.Tape X R k) : Option Y :=
  (productSampler (fun _ => MaskSampler.out) t).map e.symm

theorem assemble_some {I X Y : Type} [Fintype I]
    (e : _root_.Equiv Y (I → X)) (t : I → MaskSampler.Tape X R k) (y : Y) :
    assemble R k e t = some y ↔
      productSampler (fun _ => MaskSampler.out) t = some (e y) := by
  unfold assemble
  cases hp : productSampler (fun _ => MaskSampler.out) t with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    exact e.symm_apply_eq

/-- Assembly is bijective on outputs, so it preserves success fibre counts. -/
theorem assemble_fibre_card {I X Y : Type} [Fintype I] [Fintype X] [Fintype R]
    (e : _root_.Equiv Y (I → X)) (y : Y) :
    Nat.card {t // assemble R k e t = some y} =
      Nat.card {t : I → MaskSampler.Tape X R k //
        productSampler (fun _ => MaskSampler.out) t = some (e y)} := by
  exact Nat.card_congr
    { toFun := fun t => ⟨t.val, (assemble_some R k e t.val y).mp t.property⟩
      invFun := fun t => ⟨t.val, (assemble_some R k e t.val y).mpr t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem assemble_balanced {I X Y : Type} [Fintype I] [Fintype X] [Fintype R]
    (e : _root_.Equiv Y (I → X)) (x y : Y) :
    Nat.card {t // assemble R k e t = some x} =
      Nat.card {t // assemble R k e t = some y} := by
  rw [assemble_fibre_card, assemble_fibre_card]
  exact product_balanced _ (fun _ => T1Assembly.rejection_balanced) _ _

/-- S3 also applies after coordinate assembly. -/
theorem assemble_success_card {I X Y : Type} [Fintype I] [Fintype X] [Fintype R]
    (e : _root_.Equiv Y (I → X)) :
    Nat.card {t // (assemble R k e t).isSome} =
      ∏ _i : I, Nat.card {t : MaskSampler.Tape X R k // (MaskSampler.out t).isSome} := by
  have h : (fun t => (assemble R k e t).isSome = true) =
      (fun t => (productSampler (fun _ : I => MaskSampler.out) t).isSome = true) := by
    funext t
    simp [assemble]
  rw [congrArg Subtype h]
  exact product_success_card _

def aOf (basis : F ≃+ (Fin d → base)) : TA base n d R k → Option (A base n) :=
  assemble R k (aCoordinates base n d basis)
def bOf (elig inact : Finset (Row n)) (basis : F ≃+ (Fin d → base)) :
    TB base n d R k elig inact → Option (B base n elig inact) :=
  assemble R k (bCoordinates base n d elig inact basis)

variable [Fintype F] [Fintype R]
theorem aBalanced_concrete (basis : F ≃+ (Fin d → base)) (a a' : A base n) :
    Nat.card {t // aOf base n d R k basis t = some a} =
      Nat.card {t // aOf base n d R k basis t = some a'} :=
  assemble_balanced R k _ a a'
theorem bBalanced_concrete (elig inact : Finset (Row n))
    (basis : F ≃+ (Fin d → base)) (b b' : B base n elig inact) :
    Nat.card {t // bOf base n d R k elig inact basis t = some b} =
      Nat.card {t // bOf base n d R k elig inact basis t = some b'} :=
  assemble_balanced R k _ b b'

theorem a_success_card (basis : F ≃+ (Fin d → base)) :
    Nat.card {t // (aOf base n d R k basis t).isSome} =
      ∏ _i : ACoord n d, Nat.card {t : MaskSampler.Tape base R k // (MaskSampler.out t).isSome} :=
  assemble_success_card R k _
theorem b_success_card (elig inact : Finset (Row n)) (basis : F ≃+ (Fin d → base)) :
    Nat.card {t // (bOf base n d R k elig inact basis t).isSome} =
      ∏ _i : BCoord n d elig inact, Nat.card {t : MaskSampler.Tape base R k // (MaskSampler.out t).isSome} :=
  assemble_success_card R k _

/-- S4: source groups and all finite, nonempty carriers are inferred. Tape
carriers need no additive structure in the typed bound. -/
theorem carrier_instances (elig inact : Finset (Row n)) :
    Nonempty (A base n) ∧ Nonempty (B base n elig inact) ∧
    Nonempty (TA base n d R k) ∧ Nonempty (TB base n d R k elig inact) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
example : AddCommGroup (A base n) := inferInstance
example (elig inact : Finset (Row n)) : AddCommGroup (B base n elig inact) := inferInstance
example : Fintype (A base n) := inferInstance
example (elig inact : Finset (Row n)) : Fintype (B base n elig inact) := inferInstance
example : Fintype (TA base n d R k) := inferInstance
example (elig inact : Finset (Row n)) : Fintype (TB base n d R k elig inact) := inferInstance
end Samplers

section Instantiation
open SpecAttempt T1Assembly TypedAssembly
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (base : Subfield F) (n d : ℕ) (R : Type) [Fintype R] (k : ℕ)
  (elig inact : Finset (Row n)) (basis : F ≃+ (Fin d → base))
  {m nq : ℕ}
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (publishOut : C × (LateRows.URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)

/-- S5: the concrete sources and samplers discharge aTyped, bTyped,
aBalanced and bBalanced in `TypedAssembly.attempt_public_lawT`.
Remaining hypotheses: finite fields/carriers, the chosen additive basis (d=4
for the protocol), the public terminal-degree condition, typed witness
membership and boundary validity (`specValid`). Challenge sampling, issued
public parameters, publication and failure outputs remain arbitrary parameters.
This is an attempt-law instantiation, not a specPassT or implementation claim. -/
theorem instantiation_check
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : specValid (aSource base n) (bSource base n elig inact) terminal issued T) :
    push PrivacyGame.uniform (attemptT base (aSource base n) (bSource base n elig inact)
      terminal (bTyped_concrete base n elig inact) issued cOf
      (aOf base n d R k basis) (bOf base n d R k elig inact basis)
      publishOut failed refused T hT) =
    attemptLawT base (aSource base n) (bSource base n elig inact)
      terminal (bTyped_concrete base n elig inact) issued cOf
      (aOf base n d R k basis) (bOf base n d R k elig inact basis)
      publishOut failed refused := by
  exact attempt_public_lawT base (aSource base n) (bSource base n elig inact)
    terminal (bTyped_concrete base n elig inact) issued cOf
    (aOf base n d R k basis) (bOf base n d R k elig inact basis)
    publishOut failed refused (aTyped_concrete base n) degree
    (aBalanced_concrete base n d R k basis)
    (bBalanced_concrete base n d R k elig inact basis) T hT valid
end Instantiation

#print axioms productSampler_some
#print axioms product_fibre_card
#print axioms product_balanced
#print axioms productSampler_isSome
#print axioms product_success_card
#print axioms aTyped_concrete
#print axioms bTyped_concrete
#print axioms assemble_some
#print axioms assemble_fibre_card
#print axioms assemble_balanced
#print axioms assemble_success_card
#print axioms aBalanced_concrete
#print axioms bBalanced_concrete
#print axioms a_success_card
#print axioms b_success_card
#print axioms carrier_instances
#print axioms instantiation_check
end PTOP.ConcreteSources
