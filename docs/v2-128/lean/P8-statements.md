# Payment, privacy and rank statements

I used Lean 4.32.0 to print the types and axiom dependencies in [the audit](P8/Audit.lean). The [receipts](P8-receipts.tsv) identify the source revision and each input by SHA-256.

## Poseidon

```text
V2.Sound.IOP.Payment.localSelector : (Fin 10 → V2.Sound.F) → ℕ → V2.Sound.F
'V2.Sound.IOP.Payment.localSelector' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.blockSelector : (Fin 10 → V2.Sound.F) → ℕ → V2.Sound.F
'V2.Sound.IOP.Payment.blockSelector' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.block : (Fin 10 → V2.Sound.F) → V2.Sound.F
'V2.Sound.IOP.Payment.block' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.extRC : ℕ → ℕ → V2.Sound.F
'V2.Sound.IOP.Payment.extRC' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.intRC : ℕ → V2.Sound.F
'V2.Sound.IOP.Payment.intRC' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.fullRC : V2.Sound.IOP.Payment.State → ℕ → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.fullRC' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.quadRC : V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.quadRC' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.doubleRC : V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.doubleRC' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.externalRound : V2.Sound.IOP.Payment.State →
  V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.externalRound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.internalRound : V2.Sound.F → V2.Sound.IOP.Payment.State → V2.Sound.F → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.internalRound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.fourRounds : V2.Sound.IOP.Payment.State →
  V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State × V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.fourRounds' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.twoRounds : V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.twoRounds' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.evaluatePoseidon24Quad : V2.Sound.IOP.Payment.State →
  V2.Sound.F → V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State → V2.Sound.IOP.Payment.State → ℕ → V2.Sound.F
'V2.Sound.IOP.Payment.evaluatePoseidon24Quad' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.oneHot : ∀ r < 16,
  ∀ (b : V2.Sound.F) (z y x : V2.Sound.IOP.Payment.State) (g : ℕ),
    V2.Sound.IOP.Payment.evaluatePoseidon24Quad (fun i => if i = r then 1 else 0) b z y x g =
      if r < 11 then
        b *
          if g < 6 then V2.Sound.IOP.Payment.pack y g - V2.Sound.IOP.Payment.pack (V2.Sound.IOP.Payment.step r z x).1 g
          else V2.Sound.IOP.Payment.pack (V2.Sound.IOP.Payment.step r z x).2 0
      else 0
'V2.Sound.IOP.Payment.oneHot' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Agreement

```text
V2.Sound.IOP.Payment.probePoint : Fin 10 → V2.Sound.F
'V2.Sound.IOP.Payment.probePoint' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.readState : V2.Sound.IOP.Payment.Opening → Fin 4 → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.readState' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.poseidonAt : ∀ (s : V2.Sound.IOP.Payment.Statement) (z : V2.Sound.IOP.Challenges V2.Sound.F)
  (x : Fin 10 → V2.Sound.F) (a : V2.Sound.IOP.Payment.Opening) (j : Fin 33),
  ↑j < 7 →
    V2.Sound.IOP.Payment.atPoint s z x a j =
      V2.Sound.IOP.Payment.evaluatePoseidon24Quad (V2.Sound.IOP.Payment.localSelector x) (V2.Sound.IOP.Payment.block x)
        (V2.Sound.IOP.Payment.readState a 0) (V2.Sound.IOP.Payment.readState a 1) (V2.Sound.IOP.Payment.readState a 2)
        ↑j
'V2.Sound.IOP.Payment.poseidonAt' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.highZero : ∀ {x : Fin 10 → V2.Sound.F},
  (∀ (i : Fin 6), x ⟨↑i, ⋯⟩ = 0) → V2.Sound.IOP.Payment.block x = 1
'V2.Sound.IOP.Payment.highZero' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.firstResidual : ∀ (c : V2.Sound.IOP.Payment.State),
  (V2.Sound.IOP.Payment.fourRounds c 0).2 0 = c 0 ^ 5
'V2.Sound.IOP.Payment.firstResidual' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.f5_air_atPoint_poseidon_agreement : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (z : V2.Sound.IOP.Challenges V2.Sound.F),
  have c := fun i => -V2.Sound.IOP.Payment.intRC i + 2 * V2.Sound.IOP.Payment.intRC (4 + i);
  have u :=
    (-↑(V2.Sound.IOP.Payment.partialConstants[0]?.getD 0) + 2 * ↑(V2.Sound.IOP.Payment.partialConstants[4]?.getD 0)) ^
      5;
  V2.Sound.IOP.Payment.atPoint s z V2.Sound.IOP.Payment.probePoint 0 6 =
      V2.Sound.IOP.Payment.pack (V2.Sound.IOP.Payment.fourRounds c 0).2 0 ∧
    (V2.Sound.IOP.Payment.fourRounds c 0).2 0 = (algebraMap V2.Sound.M V2.Sound.F) u ∧ ZMod.val u = 1330905099
'V2.Sound.IOP.Payment.f5_air_atPoint_poseidon_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Partial

```text
V2.Sound.IOP.Payment.Point : Type
'V2.Sound.IOP.Payment.Point' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.bitPoint : V2.Sound.IOP.Bits → V2.Sound.IOP.Payment.Point
'V2.Sound.IOP.Payment.bitPoint' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.splice : ℕ → V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Bits → V2.Sound.IOP.Payment.Point
'V2.Sound.IOP.Payment.splice' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.remainingSum : (V2.Sound.IOP.Payment.Point → V2.Sound.F) →
  ℕ → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.remainingSum' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.flipAt : Fin 10 → V2.Sound.IOP.Bits → Fin 10 → Bool
'V2.Sound.IOP.Payment.flipAt' does not depend on any axioms

V2.Sound.IOP.Payment.flipped : ∀ (i : Fin 10), Function.Involutive (V2.Sound.IOP.Payment.flipAt i)
'V2.Sound.IOP.Payment.flipped' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.splitBit : ∀ (i : Fin 10) (g : V2.Sound.IOP.Bits → V2.Sound.F),
  ∑ b, g (Function.update b i false) + ∑ b, g (Function.update b i true) = 2 * ∑ b, g b
'V2.Sound.IOP.Payment.splitBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.spliceUpdate : ∀ (i : Fin 10) (r : V2.Sound.IOP.Payment.Point) (b : V2.Sound.IOP.Bits) (t : Bool),
  V2.Sound.IOP.Payment.splice (↑i + 1) (Function.update r i (if t = true then 1 else 0)) b =
    V2.Sound.IOP.Payment.splice (↑i) r (Function.update b i t)
'V2.Sound.IOP.Payment.spliceUpdate' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.sumBoundary : ∀ (i : Fin 10) (f : V2.Sound.IOP.Payment.Point → V2.Sound.F)
  (r : V2.Sound.IOP.Payment.Point),
  V2.Sound.IOP.Payment.remainingSum f (↑i + 1) (Function.update r i 0) +
      V2.Sound.IOP.Payment.remainingSum f (↑i + 1) (Function.update r i 1) =
    V2.Sound.IOP.Payment.remainingSum f (↑i) r
'V2.Sound.IOP.Payment.sumBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree : ℕ → (V2.Sound.F → V2.Sound.F) → Prop
'V2.Sound.IOP.Payment.Degree' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Individual : (V2.Sound.IOP.Payment.Point → V2.Sound.F) → Prop
'V2.Sound.IOP.Payment.Individual' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.sliceSum : ∀ {f : V2.Sound.IOP.Payment.Point → V2.Sound.F},
  V2.Sound.IOP.Payment.Individual f →
    ∀ (i : Fin 10) (r : V2.Sound.IOP.Payment.Point),
      V2.Sound.IOP.Payment.Degree 27 fun t => V2.Sound.IOP.Payment.remainingSum f (↑i + 1) (Function.update r i t)
'V2.Sound.IOP.Payment.sliceSum' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.partialPoly : {f : V2.Sound.IOP.Payment.Point → V2.Sound.F} →
  V2.Sound.IOP.Payment.Individual f → Fin 10 → V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Short V2.Sound.F 27
'V2.Sound.IOP.Payment.partialPoly' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.partialEval : ∀ {f : V2.Sound.IOP.Payment.Point → V2.Sound.F}
  (hf : V2.Sound.IOP.Payment.Individual f) (i : Fin 10) (r : V2.Sound.IOP.Payment.Point) (t : V2.Sound.F),
  Polynomial.eval t ↑(V2.Sound.IOP.Payment.partialPoly hf i (V2.Sound.prefixAt i r)) =
    V2.Sound.IOP.Payment.remainingSum f (↑i + 1) (Function.update r i t)
'V2.Sound.IOP.Payment.partialEval' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.partialChain : ∀ {f : V2.Sound.IOP.Payment.Point → V2.Sound.F}
  (hf : V2.Sound.IOP.Payment.Individual f) (r : V2.Sound.IOP.Payment.Point),
  V2.Sound.IOP.Chain (fun i => ↑(V2.Sound.IOP.Payment.partialPoly hf i (V2.Sound.prefixAt i r))) r
    (∑ b, f (V2.Sound.IOP.Payment.bitPoint b)) (f r)
'V2.Sound.IOP.Payment.partialChain' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Degree

```text
@V2.Sound.IOP.Payment.Degree.const : ∀ {n : ℕ} (x : V2.Sound.F), V2.Sound.IOP.Payment.Degree n fun x_1 => x
'V2.Sound.IOP.Payment.Degree.const' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.variableX : V2.Sound.IOP.Payment.Degree 1 fun x => x
'V2.Sound.IOP.Payment.Degree.variableX' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.weaken : ∀ {m n : ℕ} {f : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n f → n ≤ m → V2.Sound.IOP.Payment.Degree m f
'V2.Sound.IOP.Payment.Degree.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.add : ∀ {n : ℕ} {f g : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n f → V2.Sound.IOP.Payment.Degree n g → V2.Sound.IOP.Payment.Degree n fun x => f x + g x
'V2.Sound.IOP.Payment.Degree.add' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.sub : ∀ {n : ℕ} {f g : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n f → V2.Sound.IOP.Payment.Degree n g → V2.Sound.IOP.Payment.Degree n fun x => f x - g x
'V2.Sound.IOP.Payment.Degree.sub' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.mul : ∀ {m n : ℕ} {f g : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree m f →
    V2.Sound.IOP.Payment.Degree n g → V2.Sound.IOP.Payment.Degree (m + n) fun x => f x * g x
'V2.Sound.IOP.Payment.Degree.mul' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.scale : ∀ {n : ℕ} {f : V2.Sound.F → V2.Sound.F} (a : V2.Sound.F),
  V2.Sound.IOP.Payment.Degree n f → V2.Sound.IOP.Payment.Degree n fun x => a * f x
'V2.Sound.IOP.Payment.Degree.scale' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.right : ∀ {n : ℕ} {f : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n f → ∀ (a : V2.Sound.F), V2.Sound.IOP.Payment.Degree n fun x => f x * a
'V2.Sound.IOP.Payment.Degree.right' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.pow : ∀ {n : ℕ} {f : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n f → ∀ (k : ℕ), V2.Sound.IOP.Payment.Degree (n * k) fun x => f x ^ k
'V2.Sound.IOP.Payment.Degree.pow' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.sum : ∀ {n : ℕ} {I : Type} {u : V2.Sound.F → I → V2.Sound.F} (s : Finset I),
  (∀ (i : I), V2.Sound.IOP.Payment.Degree n fun x => u x i) → V2.Sound.IOP.Payment.Degree n fun x => ∑ i ∈ s, u x i
'V2.Sound.IOP.Payment.Degree.sum' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.prod : ∀ {n : ℕ} {I : Type} [inst : Fintype I] {u : V2.Sound.F → I → V2.Sound.F}
  (d : I → ℕ),
  (∀ (i : I), V2.Sound.IOP.Payment.Degree (d i) fun x => u x i) →
    ∑ i, d i ≤ n → V2.Sound.IOP.Payment.Degree n fun x => ∏ i, u x i
'V2.Sound.IOP.Payment.Degree.prod' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.oneVariable : ∀ {n : ℕ} {I : Type} [inst : Fintype I] {u : V2.Sound.F → I → V2.Sound.F}
  (a : I → Fin 10),
  Function.Injective a →
    ∀ (i : Fin 10),
      (∀ (j : I), V2.Sound.IOP.Payment.Degree (if a j = i then 1 else 0) fun x => u x j) →
        (∀ (j : I), a j = i → 1 ≤ n) → V2.Sound.IOP.Payment.Degree n fun x => ∏ j, u x j
'V2.Sound.IOP.Payment.Degree.oneVariable' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.atVar : ∀ (r : V2.Sound.IOP.Payment.Point) (i j : Fin 10),
  V2.Sound.IOP.Payment.Degree (if j = i then 1 else 0) fun t => Function.update r i t j
'V2.Sound.IOP.Payment.Degree.atVar' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.chooseSide : ∀ {n : ℕ} {f : V2.Sound.F → V2.Sound.F} (b : Bool),
  V2.Sound.IOP.Payment.Degree n f → V2.Sound.IOP.Payment.Degree n fun x => if b = true then f x else 1 - f x
'V2.Sound.IOP.Payment.Degree.chooseSide' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.sel : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (k : ℕ),
  V2.Sound.IOP.Payment.Degree 1 fun t => V2.Sound.IOP.Payment.selector (Function.update r i t) k
'V2.Sound.IOP.Payment.Degree.sel' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## RoundDegree

```text
V2.Sound.IOP.Payment.Degree.Vector : ℕ → (V2.Sound.F → V2.Sound.IOP.Payment.State) → Prop
'V2.Sound.IOP.Payment.Degree.Vector' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.packD : ∀ {v : V2.Sound.F → V2.Sound.IOP.Payment.State} {n : ℕ},
  V2.Sound.IOP.Payment.Degree.Vector n v →
    ∀ (g : ℕ), V2.Sound.IOP.Payment.Degree n fun t => V2.Sound.IOP.Payment.pack (v t) g
'V2.Sound.IOP.Payment.Degree.packD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.externalD : ∀ {v : V2.Sound.F → V2.Sound.IOP.Payment.State} {n : ℕ},
  V2.Sound.IOP.Payment.Degree.Vector n v →
    V2.Sound.IOP.Payment.Degree.Vector n fun t => V2.Sound.IOP.Payment.external (v t)
'V2.Sound.IOP.Payment.Degree.externalD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.extStep : ∀ {v c : V2.Sound.F → V2.Sound.IOP.Payment.State} {n : ℕ},
  V2.Sound.IOP.Payment.Degree.Vector n c →
    V2.Sound.IOP.Payment.Degree.Vector n v →
      V2.Sound.IOP.Payment.Degree.Vector (n * 5) fun t => V2.Sound.IOP.Payment.externalRound (c t) (v t)
'V2.Sound.IOP.Payment.Degree.extStep' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.intStep : ∀ {v : V2.Sound.F → V2.Sound.IOP.Payment.State} {n : ℕ}
  {a u : V2.Sound.F → V2.Sound.F},
  V2.Sound.IOP.Payment.Degree n a →
    V2.Sound.IOP.Payment.Degree n u →
      V2.Sound.IOP.Payment.Degree.Vector (n * 5) v →
        V2.Sound.IOP.Payment.Degree.Vector (n * 5) fun t => V2.Sound.IOP.Payment.internalRound (a t) (v t) (u t)
'V2.Sound.IOP.Payment.Degree.intStep' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.widen : ∀ {v : V2.Sound.F → V2.Sound.IOP.Payment.State} {n k : ℕ},
  V2.Sound.IOP.Payment.Degree.Vector n v → n ≤ k → V2.Sound.IOP.Payment.Degree.Vector k v
'V2.Sound.IOP.Payment.Degree.widen' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.quadD : ∀ {v c : V2.Sound.F → V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.Degree.Vector 1 c →
    V2.Sound.IOP.Payment.Degree.Vector 1 v →
      (V2.Sound.IOP.Payment.Degree.Vector 5 fun t => (V2.Sound.IOP.Payment.fourRounds (c t) (v t)).1) ∧
        V2.Sound.IOP.Payment.Degree.Vector 5 fun t => (V2.Sound.IOP.Payment.fourRounds (c t) (v t)).2
'V2.Sound.IOP.Payment.Degree.quadD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.localD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10),
  V2.Sound.IOP.Payment.Degree.Vector (if ↑i < 6 then 0 else 1) fun t =>
    V2.Sound.IOP.Payment.localSelector (Function.update r i t)
'V2.Sound.IOP.Payment.Degree.localD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.blockD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10),
  V2.Sound.IOP.Payment.Degree (if ↑i < 6 then 1 else 0) fun t => V2.Sound.IOP.Payment.block (Function.update r i t)
'V2.Sound.IOP.Payment.Degree.blockD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.roundD : ∀ {z y x : V2.Sound.F → V2.Sound.IOP.Payment.State}
  (r : V2.Sound.IOP.Payment.Point) (i : Fin 10),
  V2.Sound.IOP.Payment.Degree.Vector 1 z →
    V2.Sound.IOP.Payment.Degree.Vector 10 y →
      V2.Sound.IOP.Payment.Degree.Vector 1 x →
        ∀ (g : ℕ),
          V2.Sound.IOP.Payment.Degree 26 fun t =>
            V2.Sound.IOP.Payment.evaluatePoseidon24Quad (V2.Sound.IOP.Payment.localSelector (Function.update r i t))
              (V2.Sound.IOP.Payment.block (Function.update r i t)) (z t) (y t) (x t) g
'V2.Sound.IOP.Payment.Degree.roundD' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## PaymentDegree

```text
@V2.Sound.IOP.Payment.Degree.branch : ∀ {m : ℕ} {a b : V2.Sound.F → V2.Sound.F} (c : Prop) [inst : Decidable c],
  V2.Sound.IOP.Payment.Degree m a →
    V2.Sound.IOP.Payment.Degree m b → V2.Sound.IOP.Payment.Degree m fun t => if c then a t else b t
'V2.Sound.IOP.Payment.Degree.branch' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.binaryD : ∀ {z : V2.Sound.F → V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.Degree.Vector 10 z →
    V2.Sound.IOP.Payment.Degree 10 fun t => V2.Sound.IOP.Payment.binaryValue (z t)
'V2.Sound.IOP.Payment.Degree.binaryD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.bitsD : ∀ {z : V2.Sound.F → V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.Degree.Vector 10 z →
    ∀ (j : ℕ), V2.Sound.IOP.Payment.Degree 20 fun t => V2.Sound.IOP.Payment.bits (z t) j
'V2.Sound.IOP.Payment.Degree.bitsD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.amountD : ∀ {z y x : V2.Sound.F → V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.Degree.Vector 10 z →
    V2.Sound.IOP.Payment.Degree.Vector 10 y →
      V2.Sound.IOP.Payment.Degree.Vector 10 x →
        ∀ (j : ℕ), V2.Sound.IOP.Payment.Degree 20 fun t => V2.Sound.IOP.Payment.amount (z t) (y t) (x t) j
'V2.Sound.IOP.Payment.Degree.amountD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.conservationD : ∀ {z y : V2.Sound.F → V2.Sound.IOP.Payment.State}
  (s : V2.Sound.IOP.Payment.Statement),
  V2.Sound.IOP.Payment.Degree.Vector 10 z →
    V2.Sound.IOP.Payment.Degree.Vector 10 y →
      ∀ (j : ℕ), V2.Sound.IOP.Payment.Degree 20 fun t => V2.Sound.IOP.Payment.conservation s (z t) (y t) j
'V2.Sound.IOP.Payment.Degree.conservationD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.paymentD : ∀ {z y x : V2.Sound.F → V2.Sound.IOP.Payment.State}
  (s : V2.Sound.IOP.Payment.Statement) (r : ℕ),
  V2.Sound.IOP.Payment.Degree.Vector 10 z →
    V2.Sound.IOP.Payment.Degree.Vector 10 y →
      V2.Sound.IOP.Payment.Degree.Vector 10 x →
        V2.Sound.IOP.Payment.Degree.Vector 20 fun t => V2.Sound.IOP.Payment.payment s r (z t) (y t) (x t)
'V2.Sound.IOP.Payment.Degree.paymentD' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## TerminalDegree

```text
@V2.Sound.IOP.Payment.Degree.batched : ∀ {n m : ℕ} {u : V2.Sound.F → Fin n → V2.Sound.F} (a : V2.Sound.F),
  (∀ (j : Fin n), V2.Sound.IOP.Payment.Degree m fun t => u t j) →
    V2.Sound.IOP.Payment.Degree m fun t => Polynomial.eval a ((Polynomial.ofFn n) (u t))
'V2.Sound.IOP.Payment.Degree.batched' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.activeD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10),
  V2.Sound.IOP.Payment.Degree 1 fun t => V2.Sound.IOP.Payment.activeAt ((fun t => Function.update r i t) t)
'V2.Sound.IOP.Payment.Degree.activeD' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.Degree.patternD : ∀ {a : V2.Sound.F → V2.Sound.IOP.Payment.Opening},
  (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 0 j) →
    ∀ (j : V2.Sound.IOP.Link) (e : V2.Sound.IOP.Payment.Endpoint) (z : V2.Sound.F),
      V2.Sound.IOP.Payment.Degree 1 fun t =>
        Polynomial.eval z (V2.Sound.IOP.Payment.pattern (fun c x => a t 0 (V2.Sound.IOP.baseCol c)) j e)
'V2.Sound.IOP.Payment.Degree.patternD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.slotD : ∀ (s : V2.Sound.IOP.Payment.Statement) (r : V2.Sound.IOP.Payment.Point) (i : Fin 10)
  {a : V2.Sound.F → V2.Sound.IOP.Payment.Opening},
  (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 0 j) →
    ∀ (side : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint) (k : ℕ) (z : V2.Sound.F × V2.Sound.F),
      (V2.Sound.IOP.Payment.Degree 2 fun t =>
          (V2.Sound.IOP.Payment.atSlot s ((fun t => Function.update r i t) t) (a t) side k z).1) ∧
        V2.Sound.IOP.Payment.Degree 1 fun t =>
          (V2.Sound.IOP.Payment.atSlot s ((fun t => Function.update r i t) t) (a t) side k z).2
'V2.Sound.IOP.Payment.Degree.slotD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.helperD : ∀ (s : V2.Sound.IOP.Payment.Statement) (r : V2.Sound.IOP.Payment.Point)
  (i : Fin 10) {a : V2.Sound.F → V2.Sound.IOP.Payment.Opening},
  (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 0 j) →
    ∀ (z : V2.Sound.F × V2.Sound.F) (c : V2.Sound.IOP.Col),
      V2.Sound.IOP.Payment.Degree 18 fun t =>
        V2.Sound.IOP.Payment.helperAt s ((fun t => Function.update r i t) t) (a t) z (a t 0 c)
'V2.Sound.IOP.Payment.Degree.helperD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.laneD : ∀ (s : V2.Sound.IOP.Payment.Statement) (r : V2.Sound.IOP.Payment.Point) (i : Fin 10)
  {a : V2.Sound.F → V2.Sound.IOP.Payment.Opening},
  (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 0 j) →
    (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 10 fun t => a t 1 j) →
      (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 2 j) →
        ∀ (z : V2.Sound.IOP.Challenges V2.Sound.F) (j : Fin 33),
          V2.Sound.IOP.Payment.Degree 26 fun t =>
            V2.Sound.IOP.Payment.atPoint s z ((fun t => Function.update r i t) t) (a t) j
'V2.Sound.IOP.Payment.Degree.laneD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.terminalD : ∀ (s : V2.Sound.IOP.Payment.Statement) (r : V2.Sound.IOP.Payment.Point)
  (i : Fin 10) {a : V2.Sound.F → V2.Sound.IOP.Payment.Opening},
  (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 0 j) →
    (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 10 fun t => a t 1 j) →
      (∀ (j : V2.Sound.IOP.Col), V2.Sound.IOP.Payment.Degree 1 fun t => a t 2 j) →
        (V2.Sound.IOP.Payment.Degree 27 fun t => a t 3 29) →
          ∀ (z : V2.Sound.IOP.Challenges V2.Sound.F) (θ : V2.Sound.F) (y : V2.Sound.IOP.Payment.Point)
            (μ η : V2.Sound.F),
            V2.Sound.IOP.Payment.Degree 27 fun t =>
              V2.Sound.IOP.Payment.terminalAt s z θ y μ η ((fun t => Function.update r i t) t) (a t)
'V2.Sound.IOP.Payment.Degree.terminalD' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Opening

```text
V2.Sound.IOP.Payment.pts : V2.Sound.IOP.Payment.Point → V2.ZK.Concrete.Points
'V2.Sound.IOP.Payment.pts' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.openedAt : V2.Sound.IOP.Trace V2.Sound.F →
  V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening
'V2.Sound.IOP.Payment.openedAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.summand : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Trace V2.Sound.F →
    V2.Sound.IOP.Challenges V2.Sound.F →
      V2.Sound.F → V2.Sound.IOP.Payment.Point → V2.Sound.F → V2.Sound.F → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.summand' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.answersAt : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.terminal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
      (V2.Sound.IOP.trueAnswers D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v) =
    V2.Sound.IOP.Payment.summand s (V2.Sound.IOP.data D v) (w V2.Sound.Test.copy) (w V2.Sound.Test.theta)
      (w V2.Sound.Test.equality) (w V2.Sound.Test.mu) (w V2.Sound.Test.eta) (w V2.Sound.Test.masked)
'V2.Sound.IOP.Payment.answersAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.carryD : ∀ (r : V2.Sound.IOP.Payment.Point) (i j : Fin 10),
  V2.Sound.IOP.Payment.Degree (if j < i then 1 else 0) fun t =>
    ∏ k, if j < k then (fun t => Function.update r i t) t k else 1
'V2.Sound.IOP.Payment.Degree.carryD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.successorD : ∀ (r : V2.Sound.IOP.Payment.Point) (i j : Fin 10),
  V2.Sound.IOP.Payment.Degree 1 fun t =>
    V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts ((fun t => Function.update r i t) t)) 1 j
'V2.Sound.IOP.Payment.Degree.successorD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.shiftedD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (b : ℕ),
  b ≠ 1 →
    ∀ (j : Fin 10),
      V2.Sound.IOP.Payment.Degree (if j = i then 1 else 0) fun t =>
        V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts ((fun t => Function.update r i t) t)) b j
'V2.Sound.IOP.Payment.Degree.shiftedD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.stateD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (t : V2.Sound.IOP.Trace V2.Sound.F)
  (b : Fin 4),
  ↑b < 3 →
    ↑b ≠ 1 →
      ∀ (c : V2.Sound.IOP.Col),
        V2.Sound.IOP.Payment.Degree 1 fun u => V2.Sound.IOP.Payment.openedAt t ((fun t => Function.update r i t) u) b c
'V2.Sound.IOP.Payment.Degree.stateD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.nextD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (t : V2.Sound.IOP.Trace V2.Sound.F)
  (c : V2.Sound.IOP.Col),
  V2.Sound.IOP.Payment.Degree 10 fun u => V2.Sound.IOP.Payment.openedAt t ((fun t => Function.update r i t) u) 1 c
'V2.Sound.IOP.Payment.Degree.nextD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.Degree.maskD : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (t : V2.Sound.IOP.Trace V2.Sound.F),
  V2.Sound.IOP.Payment.Degree 27 fun u => V2.Sound.IOP.Payment.openedAt t ((fun t => Function.update r i t) u) 3 29
'V2.Sound.IOP.Payment.Degree.maskD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.individual : ∀ (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Trace V2.Sound.F)
  (z : V2.Sound.IOP.Challenges V2.Sound.F) (θ : V2.Sound.F) (y : V2.Sound.IOP.Payment.Point) (μ η : V2.Sound.F),
  V2.Sound.IOP.Payment.Individual (V2.Sound.IOP.Payment.summand s t z θ y μ η)
'V2.Sound.IOP.Payment.individual' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Boolean

```text
V2.Sound.IOP.Payment.binary : (n : ℕ) → ℕ → Fin n → Bool
'V2.Sound.IOP.Payment.binary' depends on axioms: [propext]

@V2.Sound.IOP.Payment.distinctBits : ∀ {n a b : ℕ},
  a < 2 ^ n → b < 2 ^ n → V2.Sound.IOP.Payment.binary n a = V2.Sound.IOP.Payment.binary n b → a = b
'V2.Sound.IOP.Payment.distinctBits' depends on axioms: [propext, Quot.sound]

V2.Sound.IOP.Payment.bitOrder : Fin 1024 ≃ V2.Sound.IOP.Bits
'V2.Sound.IOP.Payment.bitOrder' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.rowOrder : Fin 1024 ≃ V2.Sound.IOP.Row
'V2.Sound.IOP.Payment.rowOrder' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.booleanRows : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row
'V2.Sound.IOP.Payment.booleanRows' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.cubePt : Fin 1024 → V2.Sound.IOP.Payment.Point
'V2.Sound.IOP.Payment.cubePt' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Payment.indicator : ∀ {n a b : ℕ},
  a < 2 ^ n →
    b < 2 ^ n →
      (∏ i,
          if V2.Sound.IOP.Payment.binary n a i = true then if V2.Sound.IOP.Payment.binary n b i = true then 1 else 0
          else 1 - if V2.Sound.IOP.Payment.binary n b i = true then 1 else 0) =
        if a = b then 1 else 0
'V2.Sound.IOP.Payment.indicator' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.selBit : ∀ (r : Fin 1024),
  ∀ k < 1024, V2.Sound.IOP.Payment.selector (V2.Sound.IOP.Payment.cubePt r) k = if k = ↑r then 1 else 0
'V2.Sound.IOP.Payment.selBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.lowBit : ∀ (r : Fin 1024),
  ∀ k < 16, V2.Sound.IOP.Payment.localSelector (V2.Sound.IOP.Payment.cubePt r) k = if k = ↑r % 16 then 1 else 0
'V2.Sound.IOP.Payment.lowBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.blockBit : ∀ (r : Fin 1024),
  V2.Sound.IOP.Payment.block (V2.Sound.IOP.Payment.cubePt r) = if ↑r / 16 < 57 then 1 else 0
'V2.Sound.IOP.Payment.blockBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.poseidonBit : ∀ (r : Fin 1024) (z y x : V2.Sound.IOP.Payment.State) (g : ℕ),
  V2.Sound.IOP.Payment.evaluatePoseidon24Quad (V2.Sound.IOP.Payment.localSelector (V2.Sound.IOP.Payment.cubePt r))
      (V2.Sound.IOP.Payment.block (V2.Sound.IOP.Payment.cubePt r)) z y x g =
    V2.Sound.IOP.Payment.poseidon (↑r) z y x g
'V2.Sound.IOP.Payment.poseidonBit' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Shifts

```text
V2.Sound.IOP.Payment.wrap : ℕ → Fin 1024
'V2.Sound.IOP.Payment.wrap' depends on axioms: [propext, Quot.sound]

V2.Sound.IOP.Payment.bitWrap : ∀ (k : ℕ) (i : Fin 10),
  V2.Sound.IOP.Payment.cubePt (V2.Sound.IOP.Payment.wrap k) i = if k.testBit (9 - ↑i) = true then 1 else 0
'V2.Sound.IOP.Payment.bitWrap' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.carryBit : ∀ (r : Fin 1024) (i : Fin 10),
  (∏ j, if i < j then V2.Sound.IOP.Payment.cubePt r j else 1) = if ↑r % 2 ^ (9 - ↑i) = 2 ^ (9 - ↑i) - 1 then 1 else 0
'V2.Sound.IOP.Payment.carryBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.advanceBit : ∀ (r : Fin 1024) (i : Fin 10),
  V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts (V2.Sound.IOP.Payment.cubePt r)) 1 i =
    V2.Sound.IOP.Payment.cubePt (V2.Sound.IOP.Payment.wrap (↑r + 1)) i
'V2.Sound.IOP.Payment.advanceBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.flippedBit : ∀ (r : Fin 1024) (i : Fin 10),
  V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts (V2.Sound.IOP.Payment.cubePt r)) 2 i =
    V2.Sound.IOP.Payment.cubePt (V2.Sound.IOP.Payment.wrap (↑r ^^^ 12)) i
'V2.Sound.IOP.Payment.flippedBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.rowNumber : ∀ (r : Fin 1024),
  ↑(V2.Sound.IOP.Payment.number (V2.Sound.IOP.Payment.rowOrder r)) = V2.ZK.Concrete.row ↑r
'V2.Sound.IOP.Payment.rowNumber' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.onRow : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (b : Fin 4) (c : V2.Sound.IOP.Col) (r u : Fin 1024),
  ↑b < 3 →
    V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts (V2.Sound.IOP.Payment.cubePt r)) ↑b =
        V2.Sound.IOP.Payment.cubePt u →
      V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r) b c = t c (V2.Sound.IOP.Payment.rowOrder u)
'V2.Sound.IOP.Payment.onRow' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.here : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (r : Fin 1024) (c : V2.Sound.IOP.Col),
  V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r) 0 c = t c (V2.Sound.IOP.Payment.rowOrder r)
'V2.Sound.IOP.Payment.here' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## RowIdentity

```text
V2.Sound.IOP.Payment.selSum : ∀ (r : Fin 1024) (f : Fin 1024 → V2.Sound.F),
  ∑ k, V2.Sound.IOP.Payment.selector (V2.Sound.IOP.Payment.cubePt r) ↑k * f k = f r
'V2.Sound.IOP.Payment.selSum' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.actBit : ∀ (r : Fin 1024),
  V2.Sound.IOP.Payment.activeAt (V2.Sound.IOP.Payment.cubePt r) =
    if V2.ZK.Concrete.inactive ↑(V2.Sound.IOP.Payment.number (V2.Sound.IOP.Payment.rowOrder r)) = true then 0 else 1
'V2.Sound.IOP.Payment.actBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.patternBit : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (r : Fin 1024)
  (e : V2.Sound.IOP.Payment.Endpoint),
  e.r = ↑r →
    ∀ (j : V2.Sound.IOP.Link),
      V2.Sound.IOP.Payment.pattern
          (fun c x => V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r) 0 (V2.Sound.IOP.baseCol c)) j e =
        V2.Sound.IOP.Payment.pattern (V2.Sound.IOP.Payment.base t) j e
'V2.Sound.IOP.Payment.patternBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.slotBit : ∀ (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Trace V2.Sound.F) (r : Fin 1024)
  {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  V2.Sound.IOP.Payment.Side f →
    ∀ (j : ℕ) (z : V2.Sound.F × V2.Sound.F),
      V2.Sound.IOP.Payment.atSlot s (V2.Sound.IOP.Payment.cubePt r)
          (V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r)) f j z =
        V2.Sound.IOP.Payment.slots s (V2.Sound.IOP.Payment.base t) (↑r) f j z
'V2.Sound.IOP.Payment.slotBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.helperBit : ∀ (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Trace V2.Sound.F)
  (r : Fin 1024) (z : V2.Sound.F × V2.Sound.F) (c : V2.Sound.IOP.Col),
  V2.Sound.IOP.Payment.helperAt s (V2.Sound.IOP.Payment.cubePt r)
      (V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r)) z
      (V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r) 0 c) =
    if V2.ZK.Concrete.inactive ↑(V2.Sound.IOP.Payment.number (V2.Sound.IOP.Payment.rowOrder r)) = true then 0
    else V2.Sound.IOP.Payment.copyLane s (V2.Sound.IOP.Payment.base t) (↑r) z (t c (V2.Sound.IOP.Payment.rowOrder r))
'V2.Sound.IOP.Payment.helperBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.stateAt : V2.Sound.IOP.Payment.Opening → Fin 4 → V2.Sound.IOP.Payment.State
'V2.Sound.IOP.Payment.stateAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.stateBit : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (r : Fin 1024) (b : Fin 4) (k : ℕ),
  ↑b < 3 →
    V2.ZK.Concrete.shifted (V2.Sound.IOP.Payment.pts (V2.Sound.IOP.Payment.cubePt r)) ↑b =
        V2.Sound.IOP.Payment.cubePt (V2.Sound.IOP.Payment.wrap k) →
      V2.Sound.IOP.Payment.stateAt (V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r)) b =
        V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.base t) k
'V2.Sound.IOP.Payment.stateBit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.rowIdentity : ∀ (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Trace V2.Sound.F)
  (r : Fin 1024) (z : V2.Sound.IOP.Challenges V2.Sound.F) (j : Fin 33),
  V2.Sound.IOP.Payment.atPoint s z (V2.Sound.IOP.Payment.cubePt r)
      (V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.cubePt r)) j =
    V2.Sound.IOP.Payment.rows s z t (V2.Sound.IOP.Payment.rowOrder r) j
'V2.Sound.IOP.Payment.rowIdentity' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Mask

```text
V2.Sound.IOP.Payment.maskValue : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (x : V2.Sound.IOP.Payment.Point),
  V2.Sound.IOP.Payment.openedAt t x 3 29 =
    ∑ i,
      ∑ j,
        t 29 (V2.Sound.IOP.Payment.number.symm (V2.Sound.IOP.Payment.wrap (V2.ZK.Concrete.maskIndex ↑i ↑j))) * x i ^ ↑j
'V2.Sound.IOP.Payment.maskValue' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.powers : ∀ (i : Fin 10) (n : ℕ),
  ∑ b, V2.Sound.IOP.Payment.bitPoint b i ^ n = 512 * if n = 0 then 2 else 1
'V2.Sound.IOP.Payment.powers' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.maskSum : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F),
  ∑ b, V2.Sound.IOP.Payment.openedAt t (V2.Sound.IOP.Payment.bitPoint b) 3 29 = V2.Sound.IOP.Payment.maskTotal t
'V2.Sound.IOP.Payment.maskSum' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Interp

```text
V2.Sound.IOP.Payment.weightAt : V2.Sound.IOP.Payment.Point →
  ℕ → V2.Sound.IOP.Bits → V2.Sound.IOP.Bits → Fin 10 → V2.Sound.F
'V2.Sound.IOP.Payment.weightAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.expandContract : ∀ (y : V2.Sound.IOP.Payment.Point) (f : V2.Sound.IOP.Bits → V2.Sound.F),
  ∀ n ≤ 10,
    ∀ (x : V2.Sound.IOP.Bits), V2.Sound.IOP.contract y f n x = ∑ b, f b * ∏ j, V2.Sound.IOP.Payment.weightAt y n b x j
'V2.Sound.IOP.Payment.expandContract' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.interpolation : ∀ (y : V2.Sound.IOP.Payment.Point) (f : V2.Sound.IOP.Bits → V2.Sound.F)
  (x : V2.Sound.IOP.Bits),
  V2.Sound.IOP.contract y f 10 x =
    ∑ b, (∏ i, ((1 - y i) * (1 - V2.Sound.IOP.Payment.bitPoint b i) + y i * V2.Sound.IOP.Payment.bitPoint b i)) * f b
'V2.Sound.IOP.Payment.interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Total

```text
V2.Sound.IOP.Payment.helperTerm : V2.Sound.IOP.Trace V2.Sound.F → V2.Sound.F → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.helperTerm' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.helperSum : ∀ (t : V2.Sound.IOP.Trace V2.Sound.F) (μ : V2.Sound.F),
  ∑ b, V2.Sound.IOP.Payment.helperTerm t μ (V2.Sound.IOP.Payment.bitPoint b) =
    V2.Sound.IOP.Payment.sums t 0 * μ + V2.Sound.IOP.Payment.sums t 1 * μ ^ 2 + V2.Sound.IOP.Payment.sums t 2 * μ ^ 3 +
      V2.Sound.IOP.Payment.sums t 3 * μ ^ 4
'V2.Sound.IOP.Payment.helperSum' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.rowTerm : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Trace V2.Sound.F →
    V2.Sound.IOP.Challenges V2.Sound.F →
      V2.Sound.F → V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.rowTerm' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.rowSum : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  ∑ b,
      V2.Sound.IOP.Payment.rowTerm s (V2.Sound.IOP.data D v) (w V2.Sound.Test.copy) (w V2.Sound.Test.theta)
        (w V2.Sound.Test.equality) (V2.Sound.IOP.Payment.bitPoint b) =
    V2.Sound.IOP.interp D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
      V2.Sound.IOP.Payment.booleanRows v
'V2.Sound.IOP.Payment.rowSum' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.helperEval : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  Polynomial.eval
      (have this := w V2.Sound.Test.mu;
      this)
      (V2.Sound.IOP.helperPoly D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
        V2.Sound.IOP.Payment.booleanRows v) =
    V2.Sound.IOP.interp D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
        V2.Sound.IOP.Payment.booleanRows v +
      ∑ b,
        V2.Sound.IOP.Payment.helperTerm (V2.Sound.IOP.data D v) (w V2.Sound.Test.mu) (V2.Sound.IOP.Payment.bitPoint b)
'V2.Sound.IOP.Payment.helperEval' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.booleanTotal : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  ∑ b,
      V2.Sound.IOP.Payment.summand s (V2.Sound.IOP.data D v) (w V2.Sound.Test.copy) (w V2.Sound.Test.theta)
        (w V2.Sound.Test.equality) (w V2.Sound.Test.mu) (w V2.Sound.Test.eta) (V2.Sound.IOP.Payment.bitPoint b) =
    V2.Sound.IOP.trueTotal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
      V2.Sound.IOP.Payment.booleanRows v
'V2.Sound.IOP.Payment.booleanTotal' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Adaptive

```text
V2.Sound.IOP.Payment.adaptiveStrategy : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.IOP.Payment.Statement →
    V2.Sound.IOP.Codes D →
      V2.Sound.IOP.Prover D V2.Sound.Record.excluded →
        V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row →
          V2.Sound.IOP.Payment.Truth D → V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
'V2.Sound.IOP.Payment.adaptiveStrategy' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.earlierHistory : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (i j : V2.Sound.Test),
  i.ctorIdx ≤ j.ctorIdx →
    V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) i
        (V2.Sound.IOP.Payment.extend D j (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) j w)) =
      V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) i w
'V2.Sound.IOP.Payment.earlierHistory' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.earlierCoin : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (i j : V2.Sound.Test),
  i.ctorIdx < j.ctorIdx →
    V2.Sound.IOP.Payment.extend D j (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) j w) i = w i
'V2.Sound.IOP.Payment.earlierCoin' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.sameStage : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row) (truth : V2.Sound.IOP.Payment.Truth D)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (j : V2.Sound.Test),
  j ≠ V2.Sound.Test.masked →
    j ≠ V2.Sound.Test.finalRounds →
      V2.Sound.IOP.msg D V2.Sound.Record.excluded w (V2.Sound.IOP.Payment.adaptiveStrategy D s C₀ P bits truth) j =
        V2.Sound.IOP.msg D V2.Sound.Record.excluded w
          (V2.Sound.IOP.Payment.fixedStrategy D s C₀ (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) bits truth) j
'V2.Sound.IOP.Payment.sameStage' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.adaptiveFinal : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row) (truth : V2.Sound.IOP.Payment.Truth D)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  V2.Sound.IOP.FinalTests D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
      (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) w
      (V2.Sound.IOP.Payment.fixedStrategy D s C₀ (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) bits truth) →
    V2.Sound.IOP.FinalTests D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
      (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) w (V2.Sound.IOP.Payment.adaptiveStrategy D s C₀ P bits truth)
'V2.Sound.IOP.Payment.adaptiveFinal' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.adaptiveTables : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row) (truth : V2.Sound.IOP.Payment.Truth D)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  (∀ (v : V2.Sound.IOP.Tuple V2.Sound.F),
      V2.Sound.IOP.listed D (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) v →
        V2.Sound.IOP.InCode D v →
          ∃ j,
            V2.Sound.IOP.Chain
              (fun i =>
                ↑(truth (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) V2.Sound.Test.masked w) i j
                    (V2.Sound.prefixAt i (w V2.Sound.Test.masked))))
              (w V2.Sound.Test.masked)
              (V2.Sound.IOP.trueTotal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w bits v)
              (V2.Sound.IOP.terminal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
                (V2.Sound.IOP.trueAnswers D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v))) →
    V2.Sound.IOP.Tables D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
      (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) w (V2.Sound.IOP.Payment.adaptiveStrategy D s C₀ P bits truth)
      bits (V2.Sound.IOP.Payment.links s)
'V2.Sound.IOP.Payment.adaptiveTables' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Strategy

```text
V2.Sound.IOP.Payment.truthAt : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.IOP.Payment.Statement →
    V2.Sound.IOP.Codes D → V2.Sound.IOP.Prover D V2.Sound.Record.excluded → V2.Sound.IOP.Payment.Truth D
'V2.Sound.IOP.Payment.truthAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.strategy : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.IOP.Payment.Statement →
    V2.Sound.IOP.Codes D →
      V2.Sound.IOP.Prover D V2.Sound.Record.excluded → V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
'V2.Sound.IOP.Payment.strategy' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.sameList : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded), ⋯.choose = ⋯.choose
'V2.Sound.IOP.Payment.sameList' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.semanticChain : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.listed D (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) v →
    ∃ j,
      V2.Sound.IOP.Chain
        (fun i =>
          ↑(V2.Sound.IOP.Payment.truthAt D s C₀ P
              (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) V2.Sound.Test.masked w) i j
              (V2.Sound.prefixAt i (w V2.Sound.Test.masked))))
        (w V2.Sound.Test.masked)
        (V2.Sound.IOP.trueTotal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
          V2.Sound.IOP.Payment.booleanRows v)
        (V2.Sound.IOP.terminal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
          (V2.Sound.IOP.trueAnswers D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v))
'V2.Sound.IOP.Payment.semanticChain' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.registration : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  V2.Sound.IOP.Tables D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
    (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) w (V2.Sound.IOP.Payment.strategy D s C₀ P)
    V2.Sound.IOP.Payment.booleanRows (V2.Sound.IOP.Payment.links s)
'V2.Sound.IOP.Payment.registration' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Interactive

```text
V2.Sound.IOP.Payment.interactive : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement),
  V2.Sound.IOP.Codes D →
    ∀ (P : V2.Sound.IOP.Prover D V2.Sound.Record.excluded) (scan : V2.Sound.IOP.Scan),
      V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
        V2.Sound.prob
              (V2.Sound.event fun w =>
                V2.Sound.IOP.Unexplained D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
                  (V2.Sound.IOP.run D V2.Sound.Record.excluded P w) w scan V2.Sound.IOP.Payment.perm
                  (V2.Sound.IOP.Payment.relation s D)) ≤
            V2.Sound.R ∧
          V2.Sound.R < V2.Sound.unit133
'V2.Sound.IOP.Payment.interactive' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## ReaderGap

```text
V2.Sound.RO.Exchange.Strict.different : V2.Sound.IOP.Short V2.Sound.F 27 → V2.Sound.IOP.Short V2.Sound.F 27
'V2.Sound.RO.Exchange.Strict.different' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.differs : ∀ (p : V2.Sound.IOP.Short V2.Sound.F 27),
  V2.Sound.RO.Exchange.Strict.different p ≠ p
'V2.Sound.RO.Exchange.Strict.differs' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.changed : {X : Type} →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Exchange.Auxiliary D X →
      V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G → V2.Sound.RO.Exchange.Auxiliary D X
'V2.Sound.RO.Exchange.Strict.changed' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.unchanged : ∀ {X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (g : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X) (aux : V2.Sound.RO.Exchange.Auxiliary D X)
  (calls : V2.Sound.RO.Exchange.PathData X) (l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes X)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  V2.Sound.RO.Exchange.Decoded D g (V2.Sound.RO.Exchange.readPrefix D layout g V2.Sound.RO.Exchange.Payload.decode aux)
      calls l T w →
    V2.Sound.RO.Exchange.Decoded D g
      (V2.Sound.RO.Exchange.readPrefix D layout g V2.Sound.RO.Exchange.Payload.decode
        (V2.Sound.RO.Exchange.Strict.changed D aux T))
      calls l T w
'V2.Sound.RO.Exchange.Strict.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.incompatible : ∀ {X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (g : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X) (aux : V2.Sound.RO.Exchange.Auxiliary D X)
  (calls : V2.Sound.RO.Exchange.PathData X) (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (A : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.listed D T v →
    V2.Sound.IOP.InCode D v →
      ¬∃ bits links,
          V2.Sound.IOP.Tables D A V2.Sound.Record.excluded T w
            (V2.Sound.RO.Exchange.combine D
              (V2.Sound.RO.Exchange.readPrefix D layout g V2.Sound.RO.Exchange.Payload.decode
                (V2.Sound.RO.Exchange.Strict.changed D aux T))
              calls)
            bits links
'V2.Sound.RO.Exchange.Strict.incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Derivation

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot : Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape : Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Forest.Derivation.order : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot ≃ Fin 80
'V2.ZK.Hybrid.Lazy.Forest.Derivation.order' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.text : String → V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.text' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.retry : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.retry' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.nonce : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.nonce' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.entropy : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.entropy' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.secret : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.secret' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.pre : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.pre' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor : V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.values : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest → V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → V2.ZK.Hybrid.Lazy.Forest.Inputs
'V2.ZK.Hybrid.Lazy.Forest.Derivation.values' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.fixture : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Digest → V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.fixture' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.tree : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot → V2.ZK.Hybrid.Lazy.Forest.Tree
'V2.ZK.Hybrid.Lazy.Forest.Derivation.tree' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.request : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot → Option V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.request' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.position : ∀ (i : Fin 8) (j : Fin 10),
  ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.order (i, j)) = ↑j + 10 * ↑i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.position' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.causal : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (statement : V2.Sound.RO.Digest) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot)
  (x y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape),
  (∀ j < V2.ZK.Hybrid.Lazy.Forest.Derivation.order i, x j = y j) →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.request p statement x i =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.request p statement y i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.causal' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.program : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest → V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix 80
'V2.ZK.Hybrid.Lazy.Forest.Derivation.program' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.salts : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
  V2.ZK.Hybrid.Lazy.Forest.Tree → V2.Sound.RO.Digest
'V2.ZK.Hybrid.Lazy.Forest.Derivation.salts' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.accepts : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → Fin 8 → Prop
'V2.ZK.Hybrid.Lazy.Forest.Derivation.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.derive : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  {a : ℕ} →
    V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
        V2.ZK.Hybrid.Labels 80 V2.Sound.RO.radix × V2.ZK.Hybrid.Lazy.Cache V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.derive' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.prior : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.derive p h x =
    V2.ZK.Hybrid.Lazy.run (V2.ZK.Hybrid.Lazy.prefetch h (List.ofFn p.bytes)).2
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.program p (h.base (List.ofFn p.bytes))) x 80
'V2.ZK.Hybrid.Lazy.Forest.Derivation.prior' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Pin

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.size : Fin 10 → ℕ
'V2.ZK.Hybrid.Lazy.Forest.Derivation.size' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.positionInKey : Fin 10 → ℕ
'V2.ZK.Hybrid.Lazy.Forest.Derivation.positionInKey' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.source : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot → Fin 80
'V2.ZK.Hybrid.Lazy.Forest.Derivation.source' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.lengths : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot)
  (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i = some k →
    List.length k = V2.ZK.Hybrid.Lazy.Forest.Derivation.size i.2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.recoverNonce : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) (i : Fin 8)
  (b c : V2.Sound.RO.Exchange.Bytes),
  V2.Sound.RO.Exchange.digest (b ++ (V2.ZK.Hybrid.Lazy.Forest.context a i ++ c)) (List.length b + 33) = a.nonce i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.recoverNonce' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.protects : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot)
  (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i = some k →
    V2.Sound.RO.Exchange.digest k (V2.ZK.Hybrid.Lazy.Forest.Derivation.positionInKey i.2) =
      x (V2.ZK.Hybrid.Lazy.Forest.Derivation.source i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.protects' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.sameKind : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot) (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i = some k →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x j = some k → i.2 = j.2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.sameKind' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## SeedLaw

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.PairLt : Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.PairLt' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad : ℕ → Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.atAttempt : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
  Fin 2 → Fin 8 → Fin V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.atAttempt' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.hit : {a : ℕ} →
  V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad a → V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → Prop
'V2.ZK.Hybrid.Lazy.Forest.Derivation.hit' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.small : ∀ {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad a),
  (V2.ZK.avg (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) fun x =>
      if V2.ZK.Hybrid.Lazy.Forest.Derivation.hit h e x then 1 else 0) ≤
    1 / ↑V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.small' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.retryKey : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (i : Fin 8) (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x (i, 0) = some k → List.getLast? k = some (↑i).toUInt8
'V2.ZK.Hybrid.Lazy.Forest.Derivation.retryKey' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.uniqueRequest : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape),
  (∀ (j : Fin 2), Function.Injective (V2.ZK.Hybrid.Lazy.Forest.Derivation.atAttempt x j)) →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot) (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x j = some k → i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.uniqueRequest' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.fresh : ∀ {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (d : V2.Sound.RO.Digest)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape),
  (∀ (e : V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad a), ¬V2.ZK.Hybrid.Lazy.Forest.Derivation.hit h e x) →
    V2.ZK.Hybrid.Lazy.Fresh h (V2.ZK.Hybrid.Lazy.Forest.Derivation.program p d) x
'V2.ZK.Hybrid.Lazy.Forest.Derivation.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.cached : ∀ {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) {V : Type} (k : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → PMF V),
  V2.ZK.Close (V2.ZK.Hybrid.experiment fun w => k (V2.ZK.Hybrid.Lazy.Forest.Derivation.derive p h w).1)
    (V2.ZK.Hybrid.experiment k) ((56 + 80 * (↑a + 1)) / ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.cached' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## TreeInputs

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex : V2.ZK.Hybrid.Lazy.Forest.Tree → Fin 80
'V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndexInj : Function.Injective V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex
'V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndexInj' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.treeRequest : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (t : V2.ZK.Hybrid.Lazy.Forest.Tree),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.program p d).input (V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex t) x =
    some
      (V2.ZK.Hybrid.Lazy.Forest.seed (V2.ZK.Hybrid.Lazy.Forest.Derivation.values p d x)
        (x (V2.ZK.Hybrid.Lazy.Forest.Derivation.order (t.1, 6))) t)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.treeRequest' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.treeLaw : ∀ {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) {V : Type}
  (k : (V2.ZK.Hybrid.Lazy.Forest.Tree → V2.Sound.RO.Digest) → PMF V),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun w =>
      k (V2.ZK.Hybrid.Lazy.Forest.Derivation.salts (V2.ZK.Hybrid.Lazy.Forest.Derivation.derive p h w).1))
    ((PMF.uniformOfFintype (V2.ZK.Hybrid.Lazy.Forest.Tree → V2.Sound.RO.Digest)).bind k)
    ((56 + 80 * (↑a + 1)) / ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.treeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs : Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs' does not depend on any axioms

V2.ZK.Hybrid.Lazy.Forest.Derivation.label : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest) →
    V2.ZK.Hybrid.Lazy.Forest.Label → V2.Sound.RO.Digest
'V2.ZK.Hybrid.Lazy.Forest.Derivation.label' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.saltInput : ∀ (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest) (payload : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (t : V2.ZK.Hybrid.Lazy.Forest.Tree) (i : V2.ZK.Hybrid.Lazy.Forest.Leaf),
  V2.ZK.Hybrid.Lazy.Forest.key (V2.ZK.Hybrid.Lazy.Forest.Derivation.label x y) payload (t, Sum.inl i) =
    V2.Sound.RO.Exchange.octets (x (V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex t)) ++ V2.Sound.RO.Exchange.le32 ↑i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.saltInput' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.differentDomain : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot)
  (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i = some k →
    ∀ (y : V2.ZK.Hybrid.Lazy.Forest.Label → V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
      (j : V2.ZK.Hybrid.Lazy.Forest.Site), V2.ZK.Hybrid.Lazy.Forest.key y b j ≠ k
'V2.ZK.Hybrid.Lazy.Forest.Derivation.differentDomain' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.inputs : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape →
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest) →
        V2.ZK.Hybrid.Lazy.Forest.Payload →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot ⊕ V2.ZK.Hybrid.Lazy.Forest.Site → Option V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.inputs' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.jointSeparation : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload),
  Function.Injective x →
    Function.Injective (V2.ZK.Hybrid.Lazy.Forest.Derivation.label x y) →
      Function.Injective (V2.ZK.Hybrid.Lazy.Forest.Derivation.inputs p d x y b)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.jointSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## SeedSchedule

```text
V2.ZK.Hybrid.Lazy.PrivateDraws.Row : Type
'V2.ZK.Hybrid.Lazy.PrivateDraws.Row' depends on axioms: [propext]

@V2.ZK.Hybrid.Lazy.PrivateDraws.gate : {W : Type} → V2.ZK.Hybrid.Lazy.PrivateDraws.Row → PMF W → PMF W → PMF W
'V2.ZK.Hybrid.Lazy.PrivateDraws.gate' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.gateLaw : ∀ {W : Type} (fail next : PMF W),
  ((PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.PrivateDraws.Row).bind fun t =>
      V2.ZK.Hybrid.Lazy.PrivateDraws.gate t fail next) =
    V2.ZK.Hybrid.Lazy.PrivateDraws.fixture V2.Sound.RO.radix fail
      (V2.ZK.Hybrid.Lazy.PrivateDraws.fixture V2.Sound.RO.radix fail
        (V2.ZK.Hybrid.Lazy.PrivateDraws.fixture V2.Sound.RO.radix fail next))
'V2.ZK.Hybrid.Lazy.PrivateDraws.gateLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.averageBlocks : ∀ {W B X K : Type} (u : PMF B) [inst : Fintype X] [inst_1 : Nonempty X]
  (read : X → Option K) (n : ℕ) (fail : PMF W) (k : B → V2.ZK.V K n → PMF W),
  (u.bind fun b => V2.ZK.Hybrid.Lazy.PrivateDraws.fromBlocks read n fail (k b)) =
    V2.ZK.Hybrid.Lazy.PrivateDraws.fromBlocks read n fail fun x => u.bind fun b => k b x
'V2.ZK.Hybrid.Lazy.PrivateDraws.averageBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.runRows : {F W A R T : Type} →
  [inst : Field F] →
    {f : ℕ} →
      [NeZero f] →
        Fin f ≃ F →
          (pub : T → V2.ZK.Public V2.Sound.M F) →
            ((i : T) → V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (pub i)) →
              ((i : T) → V2.ZK.Private (pub i)) →
                (List R → T → V2.ZK.Decode V2.Sound.M F W) →
                  (List R → Bool → PMF W) →
                    (List R → PMF W) →
                      PMF A →
                        (A → R ⊕ Option T) → (n : ℕ) → (Fin n → V2.ZK.Hybrid.Lazy.PrivateDraws.Row) → List R → PMF W
'V2.ZK.Hybrid.Lazy.PrivateDraws.runRows' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.rowLaw : ∀ {F W A R T : Type} [inst : Field F] {f : ℕ} [inst_1 : NeZero f]
  (e : Fin f ≃ F) (pub : T → V2.ZK.Public V2.Sound.M F)
  (proj : (i : T) → V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (pub i)) (priv : (i : T) → V2.ZK.Private (pub i))
  (encode : List R → T → V2.ZK.Decode V2.Sound.M F W) (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T) (n : ℕ) (rs : List R),
  ((PMF.uniformOfFintype (Fin n → V2.ZK.Hybrid.Lazy.PrivateDraws.Row)).bind fun t =>
      V2.ZK.Hybrid.Lazy.PrivateDraws.runRows e pub proj priv encode error failure p g n t rs) =
    V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e pub proj priv encode error failure p g n rs
'V2.ZK.Hybrid.Lazy.PrivateDraws.rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.PrivateDraws.reshape : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape ≃
  (Fin 8 → V2.ZK.Hybrid.Lazy.PrivateDraws.Row)
'V2.ZK.Hybrid.Lazy.PrivateDraws.reshape' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.seeded : {F W A R T : Type} →
  [inst : Field F] →
    {f : ℕ} →
      [NeZero f] →
        Fin f ≃ F →
          (pub : T → V2.ZK.Public V2.Sound.M F) →
            ((i : T) → V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (pub i)) →
              ((i : T) → V2.ZK.Private (pub i)) →
                (List R → T → V2.ZK.Decode V2.Sound.M F W) →
                  (List R → Bool → PMF W) →
                    (List R → PMF W) → PMF A → (A → R ⊕ Option T) → V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → PMF W
'V2.ZK.Hybrid.Lazy.PrivateDraws.seeded' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.seededLaw : ∀ {F W A R T : Type} [inst : Field F] {f : ℕ} [inst_1 : NeZero f]
  (e : Fin f ≃ F) (pub : T → V2.ZK.Public V2.Sound.M F)
  (proj : (i : T) → V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (pub i)) (priv : (i : T) → V2.ZK.Private (pub i))
  (encode : List R → T → V2.ZK.Decode V2.Sound.M F W) (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T),
  V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.PrivateDraws.seeded e pub proj priv encode error failure p g) =
    V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e pub proj priv encode error failure p g 8 []
'V2.ZK.Hybrid.Lazy.PrivateDraws.seededLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.PrivateDraws.seededCache : ∀ {F W A R T : Type} [inst : Field F] {f : ℕ} [inst_1 : NeZero f]
  (e : Fin f ≃ F) (pub : T → V2.ZK.Public V2.Sound.M F)
  (proj : (i : T) → V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (pub i)) (priv : (i : T) → V2.ZK.Private (pub i))
  (encode : List R → T → V2.ZK.Decode V2.Sound.M F W) (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (s : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun t =>
      V2.ZK.Hybrid.Lazy.PrivateDraws.seeded e pub proj priv encode error failure p g
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.derive s h t).1)
    (V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e pub proj priv encode error failure p g 8 [])
    ((56 + 80 * (↑a + 1)) / ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.PrivateDraws.seededCache' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## SeedPrivacy

```text
@V2.ZK.Hybrid.Lazy.cachedStopped : ∀ {Z : Type} {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (pub : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (encode : List V2.ZK.Honest.Reason → V2.ZK.Honest.Trial.Pool → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
  (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (failure : List V2.ZK.Honest.Reason → PMF Z)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (L : V2.ZK.V V2.Sound.M 8250 → V2.ZK.Honest.Trial.Rest → Module.End V2.Sound.F (V2.ZK.V V2.Sound.F 270)),
  (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
      V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
        ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
          V2.ZK.Honest.Directions (V2.ZK.Honest.Trial.model e node) air c v i x (V2.ZK.Honest.value e 21 i.2)
            (L x (V2.ZK.Honest.Trial.remaining i))) →
    V2.ZK.Close
      (V2.ZK.Hybrid.experiment fun t =>
        V2.ZK.Hybrid.Lazy.PrivateDraws.seeded e (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node))
          (V2.ZK.Hybrid.Lazy.trialProjection e node) (V2.ZK.Honest.data (V2.ZK.Honest.Trial.model e node) air c v)
          encode error failure (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
          (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)) (V2.ZK.Hybrid.Lazy.Forest.Derivation.derive pub h t).1)
      (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node))
        (V2.ZK.simulated (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node)) encode error) 8 [])
      ((56 + 80 * (↑a + 1)) / ↑V2.Sound.RO.radix +
        (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF)))
'V2.ZK.Hybrid.Lazy.cachedStopped' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Affine

```text
V2.Sound.IOP.Payment.scaleAt : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening → V2.Sound.F × V2.Sound.F → V2.Sound.F
'V2.Sound.IOP.Payment.scaleAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.laneChange : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Challenges V2.Sound.F →
    V2.Sound.IOP.Payment.Point →
      V2.Sound.IOP.Payment.Opening → Fin 33 → V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.F
'V2.Sound.IOP.Payment.laneChange' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.changeAt : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Challenges V2.Sound.F →
    V2.Sound.F →
      V2.Sound.IOP.Payment.Point →
        V2.Sound.F →
          V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening → V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.F
'V2.Sound.IOP.Payment.changeAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.fixedBase : V2.Sound.IOP.Payment.Opening → V2.Sound.IOP.Payment.Opening → Prop
'V2.Sound.IOP.Payment.fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.diff : V2.Sound.IOP.Payment.Opening → V2.Sound.IOP.Payment.Opening → V2.Sound.F × V2.Sound.F
'V2.Sound.IOP.Payment.diff' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.helperChange : ∀ (s : V2.Sound.IOP.Payment.Statement) (x : V2.Sound.IOP.Payment.Point)
  {a b : V2.Sound.IOP.Payment.Opening},
  V2.Sound.IOP.Payment.fixedBase a b →
    ∀ (q : V2.Sound.F × V2.Sound.F) (u v : V2.Sound.F),
      V2.Sound.IOP.Payment.helperAt s x b q v =
        V2.Sound.IOP.Payment.helperAt s x a q u + V2.Sound.IOP.Payment.scaleAt s x a q * (v - u)
'V2.Sound.IOP.Payment.helperChange' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.laneDiff : ∀ (s : V2.Sound.IOP.Payment.Statement) (z : V2.Sound.IOP.Challenges V2.Sound.F)
  (x : V2.Sound.IOP.Payment.Point) {a b : V2.Sound.IOP.Payment.Opening},
  V2.Sound.IOP.Payment.fixedBase a b →
    ∀ (j : Fin 33),
      V2.Sound.IOP.Payment.atPoint s z x b j =
        V2.Sound.IOP.Payment.atPoint s z x a j +
          (V2.Sound.IOP.Payment.laneChange s z x a j) (V2.Sound.IOP.Payment.diff a b)
'V2.Sound.IOP.Payment.laneDiff' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.terminalDiff : ∀ (s : V2.Sound.IOP.Payment.Statement) (z : V2.Sound.IOP.Challenges V2.Sound.F)
  (θ : V2.Sound.F) (y : V2.Sound.IOP.Payment.Point) (μ : V2.Sound.F) (x : V2.Sound.IOP.Payment.Point)
  {a b : V2.Sound.IOP.Payment.Opening},
  V2.Sound.IOP.Payment.fixedBase a b →
    ∀ (η : V2.Sound.F),
      V2.Sound.IOP.Payment.terminalAt s z θ y μ η x b =
        V2.Sound.IOP.Payment.terminalAt s z θ y μ η x a + (b 3 29 - a 3 29) +
          η * (V2.Sound.IOP.Payment.changeAt s z θ y μ x a) (V2.Sound.IOP.Payment.diff a b)
'V2.Sound.IOP.Payment.terminalDiff' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Coefficients

```text
V2.Sound.IOP.Payment.node28 : Fin 28 → V2.Sound.F
'V2.Sound.IOP.Payment.node28' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.distinct28 : Function.Injective V2.Sound.IOP.Payment.node28
'V2.Sound.IOP.Payment.distinct28' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.samples : V2.Sound.IOP.Payment.Point →
  Fin 10 → (V2.Sound.IOP.Payment.Point → V2.Sound.F) →ₗ[V2.Sound.F] Fin 28 → V2.Sound.F
'V2.Sound.IOP.Payment.samples' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.roundAt : Fin 270 → Fin 10
'V2.Sound.IOP.Payment.roundAt' depends on axioms: [propext, Quot.sound]

V2.Sound.IOP.Payment.coefficients : V2.Sound.IOP.Payment.Point →
  (V2.Sound.IOP.Payment.Point → V2.Sound.F) →ₗ[V2.Sound.F] Fin 270 → V2.Sound.F
'V2.Sound.IOP.Payment.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.recovers : ∀ (r : V2.Sound.IOP.Payment.Point) {f : V2.Sound.IOP.Payment.Point → V2.Sound.F}
  (h : V2.Sound.IOP.Payment.Individual f) (j : Fin 270),
  (V2.Sound.IOP.Payment.coefficients r) f j =
    (↑(V2.Sound.IOP.Payment.partialPoly h (V2.Sound.IOP.Payment.roundAt j)
            (V2.Sound.prefixAt (V2.Sound.IOP.Payment.roundAt j) r))).coeff
      (↑j % 27 + 1)
'V2.Sound.IOP.Payment.recovers' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.response : V2.Sound.IOP.Payment.Point →
  V2.Sound.IOP.Payment.Statement →
    V2.Sound.IOP.Challenges V2.Sound.F →
      V2.Sound.F →
        V2.Sound.IOP.Payment.Point →
          V2.Sound.F →
            (V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening) →
              (V2.Sound.IOP.Payment.Point → V2.Sound.F × V2.Sound.F) →ₗ[V2.Sound.F] Fin 270 → V2.Sound.F
'V2.Sound.IOP.Payment.response' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.affineCoefficients : ∀ (r : V2.Sound.IOP.Payment.Point) (s : V2.Sound.IOP.Payment.Statement)
  (z : V2.Sound.IOP.Challenges V2.Sound.F) (θ : V2.Sound.F) (y : V2.Sound.IOP.Payment.Point) (μ : V2.Sound.F)
  (a b : V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening),
  (∀ (x : V2.Sound.IOP.Payment.Point), V2.Sound.IOP.Payment.fixedBase (a x) (b x)) →
    ∀ (η : V2.Sound.F),
      ((V2.Sound.IOP.Payment.coefficients r) fun x => V2.Sound.IOP.Payment.terminalAt s z θ y μ η x (b x)) =
        (((V2.Sound.IOP.Payment.coefficients r) fun x => V2.Sound.IOP.Payment.terminalAt s z θ y μ η x (a x)) +
            (V2.Sound.IOP.Payment.coefficients r) fun x => b x 3 29 - a x 3 29) +
          η • (V2.Sound.IOP.Payment.response r s z θ y μ a) fun x => V2.Sound.IOP.Payment.diff (a x) (b x)
'V2.Sound.IOP.Payment.affineCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## MaskResponse

```text
V2.Sound.IOP.Payment.mono : Fin 10 → ℕ → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.mono' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.constantSamples : ∀ (r : V2.Sound.IOP.Payment.Point) {f : V2.Sound.IOP.Payment.Point → V2.Sound.F}
  (j : Fin 270) (c : V2.Sound.F),
  (∀ (k : Fin 28), (V2.Sound.IOP.Payment.samples r (V2.Sound.IOP.Payment.roundAt j)) f k = c) →
    (V2.Sound.IOP.Payment.coefficients r) f j = 0
'V2.Sound.IOP.Payment.constantSamples' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.otherRound : ∀ (r : V2.Sound.IOP.Payment.Point) (i : Fin 10) (n : ℕ) (j : Fin 270),
  i ≠ V2.Sound.IOP.Payment.roundAt j → (V2.Sound.IOP.Payment.coefficients r) (V2.Sound.IOP.Payment.mono i n) j = 0
'V2.Sound.IOP.Payment.otherRound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.thisRound : ∀ (r : V2.Sound.IOP.Payment.Point) (j : Fin 270),
  ∀ n < 28,
    (V2.Sound.IOP.Payment.coefficients r) (V2.Sound.IOP.Payment.mono (V2.Sound.IOP.Payment.roundAt j) n) j =
      if n = ↑j % 27 + 1 then 2 ^ (9 - ↑j / 27) else 0
'V2.Sound.IOP.Payment.thisRound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.maskFunction : (Fin 280 → V2.Sound.F) → V2.Sound.IOP.Payment.Point → V2.Sound.F
'V2.Sound.IOP.Payment.maskFunction' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.maskResponse : ∀ (r : V2.Sound.IOP.Payment.Point) (u : Fin 280 → V2.Sound.F),
  (V2.Sound.IOP.Payment.coefficients r) (V2.Sound.IOP.Payment.maskFunction u) = V2.ZK.Honest.positive u
'V2.Sound.IOP.Payment.maskResponse' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Coordinates

```text
V2.ZK.Concrete.pb : PowerBasis V2.Sound.F (AdjoinRoot (V2.Sound.quadratic V2.Sound.F))
'V2.ZK.Concrete.pb' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.dimTwo : V2.ZK.Concrete.pb.dim = 2
'V2.ZK.Concrete.dimTwo' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.extension : Module.finrank V2.Sound.F V2.Sound.G = 2
'V2.ZK.Concrete.extension' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.pair : V2.Sound.G → V2.Sound.G → V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.G
'V2.ZK.Concrete.pair' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.unpack : V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.G
'V2.ZK.Concrete.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.recover : ∀ (z : V2.Sound.G),
  V2.ZK.Concrete.unpack (V2.ZK.Concrete.coord ⋯ z 0, V2.ZK.Concrete.coord ⋯ z 1) = z
'V2.ZK.Concrete.recover' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.pairInj : ∀ {u : V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.G},
  Function.Surjective ⇑u → Function.Injective ⇑u
'V2.ZK.Concrete.pairInj' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.unpackInj : Function.Injective ⇑V2.ZK.Concrete.unpack
'V2.ZK.Concrete.unpackInj' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.basisPair : V2.ZK.Concrete.Points → V2.Sound.F × V2.Sound.F →ₗ[V2.Sound.F] V2.Sound.G
'V2.ZK.Concrete.basisPair' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.helperPairOnto : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
  (i : V2.ZK.Honest.Trial.Pool),
  ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
    Function.Surjective
      ⇑(V2.ZK.Concrete.basisPair (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining i)))
'V2.ZK.Concrete.helperPairOnto' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Compression

```text
V2.ZK.Concrete.JointSpace : Type
'V2.ZK.Concrete.JointSpace' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.entry : (i : ℕ) → i < 600 → V2.ZK.Concrete.JointSpace →ₗ[V2.Sound.F] V2.Sound.F
'V2.ZK.Concrete.entry' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.collapse : V2.ZK.Concrete.Points → V2.ZK.Concrete.JointSpace →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.G 254
'V2.ZK.Concrete.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.third : V2.ZK.Concrete.JointSpace →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.F 92
'V2.ZK.Concrete.third' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.faithful : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    Function.Injective ⇑((V2.ZK.Concrete.collapse p).prod V2.ZK.Concrete.third)
'V2.ZK.Concrete.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.unrestricted : V2.ZK.Concrete.Points → Matrix (Fin 254) (Fin 1024) V2.Sound.G
'V2.ZK.Concrete.unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.groupOf : Fin 3072 → Fin 3
'V2.ZK.Concrete.groupOf' depends on axioms: [propext, Quot.sound]

V2.ZK.Concrete.withinCol : Fin 3072 → Fin 1024
'V2.ZK.Concrete.withinCol' depends on axioms: [propext, Quot.sound]

V2.ZK.Concrete.collapsed : ∀ (p : V2.ZK.Concrete.Points) (k : Fin 3072),
  (V2.ZK.Concrete.collapse p) ((V2.ZK.Concrete.jointMatrix p).col k) =
    p.g (V2.ZK.Concrete.groupOf k) • (V2.ZK.Concrete.unrestricted p).col (V2.ZK.Concrete.withinCol k)
'V2.ZK.Concrete.collapsed' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## RankBounds

```text
V2.ZK.Concrete.maskW : V2.ZK.Concrete.Points → Matrix (Fin 92) (Fin 744) V2.Sound.F
'V2.ZK.Concrete.maskW' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.thirdCol : ∀ (p : V2.ZK.Concrete.Points) (k : Fin 3072) (i : Fin 92),
  V2.ZK.Concrete.third ((V2.ZK.Concrete.jointMatrix p).col k) i =
    if 2048 ≤ ↑k then V2.ZK.Concrete.W p (↑i) (↑k % 1024) else 0
'V2.ZK.Concrete.thirdCol' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.S : V2.ZK.Concrete.Points → Submodule V2.Sound.F (V2.ZK.V V2.Sound.F 600)
'V2.ZK.Concrete.S' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.projectD : (p : V2.ZK.Concrete.Points) → ↥(V2.ZK.Concrete.S p) →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.F 92
'V2.ZK.Concrete.projectD' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.projectH : (p : V2.ZK.Concrete.Points) →
  ↥(V2.ZK.Concrete.projectD p).ker →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.G 254
'V2.ZK.Concrete.projectH' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.spareEntry : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 2378),
  (V2.ZK.Concrete.jointMatrix p).col (V2.ZK.Concrete.spareCol j) ∈ V2.ZK.Concrete.S p
'V2.ZK.Concrete.spareEntry' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.dImage : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.maskW p).mulVecLin.range ≤ (V2.ZK.Concrete.projectD p).range
'V2.ZK.Concrete.dImage' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.hCol : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 817) (b : Fin 3),
  ↑b < 2 → p.g b • (V2.ZK.Concrete.helperMatrix p).col j ∈ (V2.ZK.Concrete.projectH p).range
'V2.ZK.Concrete.hCol' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.hImage : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    Submodule.restrictScalars V2.Sound.F (V2.ZK.Concrete.helperMatrix p).mulVecLin.range ≤
      (V2.ZK.Concrete.projectH p).range
'V2.ZK.Concrete.hImage' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.spareLower : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    2 * (V2.ZK.Concrete.helperMatrix p).rank + (V2.ZK.Concrete.maskW p).rank ≤
      Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.S p)
'V2.ZK.Concrete.spareLower' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Upper

```text
V2.ZK.Concrete.U : V2.ZK.Concrete.Points → Submodule V2.Sound.G (Fin 254 → V2.Sound.G)
'V2.ZK.Concrete.U' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.J : V2.ZK.Concrete.Points → Submodule V2.Sound.F (Fin 600 → V2.Sound.F)
'V2.ZK.Concrete.J' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.inFull : ∀ (p : V2.ZK.Concrete.Points) (y : ↥(V2.ZK.Concrete.J p)),
  (V2.ZK.Concrete.collapse p) ↑y ∈ V2.ZK.Concrete.U p
'V2.ZK.Concrete.inFull' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.compressed : (p : V2.ZK.Concrete.Points) →
  ↥(V2.ZK.Concrete.J p) →ₗ[V2.Sound.F] ↥(V2.ZK.Concrete.U p) × V2.ZK.V V2.Sound.F 92
'V2.ZK.Concrete.compressed' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.jointUpper : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    (V2.ZK.Concrete.jointMatrix p).rank ≤ 2 * (V2.ZK.Concrete.unrestricted p).rank + 92
'V2.ZK.Concrete.jointUpper' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.rankInterval : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    209 ≤ (V2.ZK.Concrete.helperMatrix p).rank →
      91 ≤ (V2.ZK.Concrete.maskW p).rank →
        (V2.ZK.Concrete.unrestricted p).rank ≤ 209 →
          509 ≤ Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).spare.range ∧
            (V2.ZK.Concrete.jointMatrix p).rank ≤ 510 ∧ (V2.ZK.Concrete.blocks p).Pass
'V2.ZK.Concrete.rankInterval' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Publication

```text
V2.ZK.Honest.Trial.predictWords : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) {n : ℕ} (j : Fin n ↪ Fin 22),
  V2.ZK.Honest.Predict (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (fun i k => V2.ZK.Honest.value e (j k) i.2)
    ↑V2.Sound.atom
'V2.ZK.Honest.Trial.predictWords' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.ranks : V2.ZK.Concrete.Points → Prop
'V2.ZK.Honest.Trial.ranks' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.ready : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
  (i : V2.ZK.Honest.Trial.Pool),
  (V2.ZK.Honest.Trial.model e node i).circle ≠ none →
    (V2.ZK.Honest.Trial.model e node i).scan ≠ none →
      ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
        V2.ZK.Honest.Trial.ranks (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining i)) →
          V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i)
'V2.ZK.Honest.Trial.ready' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Honest.Trial.fromRanks : ∀ {E : Type} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M)
  (lines :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.M E 21 128520 (1 / (2097152 - 20)))
  (trace :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.M E 65 15870
      (↑V2.Sound.RO.Rate.density / ↑V2.Sound.base))
  (helper : V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.F E 18 47770 ↑V2.Sound.accepted)
  (mask : V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.F E 18 70386 ↑V2.Sound.accepted)
  (hl : V2.ZK.Honest.Chain lines) (ht : V2.ZK.Honest.Chain trace) (hh : V2.ZK.Honest.Chain helper)
  (hm : V2.ZK.Honest.Chain mask),
  (∀ (i : V2.ZK.Honest.Trial.Pool),
      (V2.ZK.Honest.Trial.model e node i).circle ≠ none →
        (V2.ZK.Honest.Trial.model e node i).scan ≠ none →
          ¬V2.ZK.Honest.Chain.fails lines i →
            ¬V2.ZK.Honest.Chain.fails trace i →
              ¬V2.ZK.Honest.Chain.fails helper i →
                ¬V2.ZK.Honest.Chain.fails mask i →
                  V2.ZK.Honest.Trial.ranks (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining i))) →
    (9387089 / 10000000 <
        V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
          V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node) i = Sum.inr (some i)) ∧
      V2.ZK.yes
          (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
            (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)) V2.ZK.Honest.noPublication 8 []) <
        1992 / 10 ^ 13
'V2.ZK.Honest.Trial.fromRanks' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Offset

```text
V2.ZK.Concrete.both : V2.ZK.Concrete.Points →
  V2.ZK.Concrete.JointSpace →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.G 254 × V2.ZK.V V2.Sound.F 92
'V2.ZK.Concrete.both' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.wholeCol : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024) (b : Fin 3),
  ↑b < 2 →
    (p.g b • (V2.ZK.Concrete.unrestricted p).col j, 0) ∈
      Submodule.map (V2.ZK.Concrete.both p) (V2.ZK.Concrete.blocks p).whole.range
'V2.ZK.Concrete.wholeCol' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.liftFull : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    ∀ (q : V2.ZK.V V2.Sound.G 1024),
      ((V2.ZK.Concrete.unrestricted p).mulVecLin q, 0) ∈
        Submodule.map (V2.ZK.Concrete.both p) (V2.ZK.Concrete.blocks p).whole.range
'V2.ZK.Concrete.liftFull' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.outputW : V2.ZK.Concrete.Points → V2.ZK.V V2.Sound.G 1024 → V2.ZK.V V2.Sound.G 92
'V2.ZK.Concrete.outputW' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.sectionW : V2.ZK.Concrete.Points → V2.ZK.V V2.Sound.G 92 → V2.ZK.V V2.Sound.G 1024
'V2.ZK.Concrete.sectionW' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.residual : V2.ZK.Concrete.Points → V2.ZK.V V2.Sound.G 1024 → V2.ZK.V V2.Sound.G 1024
'V2.ZK.Concrete.residual' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.residualZero : ∀ (p : V2.ZK.Concrete.Points) (q : V2.ZK.V V2.Sound.G 1024) (i : Fin 92),
  V2.ZK.Concrete.outputW p (V2.ZK.Concrete.residual p q) i = 0
'V2.ZK.Concrete.residualZero' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.baseDelta : V2.ZK.Concrete.Points → V2.ZK.V V2.Sound.G 1024 → V2.ZK.Concrete.JointSpace
'V2.ZK.Concrete.baseDelta' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.deltaValue : ∀ (p : V2.ZK.Concrete.Points) (q : V2.ZK.V V2.Sound.G 1024),
  (V2.ZK.Concrete.both p) (V2.ZK.Concrete.baseDelta p q) =
    ((V2.ZK.Concrete.unrestricted p).mulVecLin (V2.ZK.Concrete.residual p q), 0)
'V2.ZK.Concrete.deltaValue' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Batch

```text
V2.ZK.Concrete.activeOnly : ∀ (j : Fin 207),
  V2.ZK.Concrete.inactive (V2.ZK.Concrete.column (fun k => !V2.ZK.Concrete.inactive k) ↑j) = false
'V2.ZK.Concrete.activeOnly' depends on axioms: [propext]

V2.ZK.Concrete.activeBalanced : ∀ (p : V2.ZK.Concrete.Points) (a : V2.ZK.V V2.Sound.F 414),
  V2.ZK.Concrete.balance ((V2.ZK.Concrete.blocks p).active a) = 0
'V2.ZK.Concrete.activeBalanced' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.displacement : V2.ZK.Concrete.Points →
  V2.ZK.V V2.Sound.G 1024 → V2.ZK.V V2.Sound.F 414 → V2.ZK.Concrete.JointSpace
'V2.ZK.Concrete.displacement' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.offsetLaw : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    ∀ (q : V2.ZK.V V2.Sound.G 1024) (a : V2.ZK.V V2.Sound.F 414),
      V2.ZK.Concrete.displacement p q a ∈ (V2.ZK.Concrete.blocks p).whole.range ∧
        V2.ZK.Concrete.balance (V2.ZK.Concrete.displacement p q a) = 0
'V2.ZK.Concrete.offsetLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Computation

```text
V2.ZK.Honest.Trial.padding : (p : V2.ZK.Concrete.Points) →
  V2.Sound.IOP.Payment.Point →
    Fin 2 → ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance) →ₗ[V2.Sound.F] V2.Sound.F
'V2.ZK.Honest.Trial.padding' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.variationAt : (p : V2.ZK.Concrete.Points) →
  ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance) →ₗ[V2.Sound.F]
    V2.Sound.IOP.Payment.Point → V2.Sound.F × V2.Sound.F
'V2.ZK.Honest.Trial.variationAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.slope : (p : V2.ZK.Concrete.Points) →
  V2.Sound.IOP.Payment.Statement →
    V2.ZK.Honest.Trial.Fixed →
      ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance) →ₗ[V2.Sound.F] V2.ZK.V V2.Sound.F 270
'V2.ZK.Honest.Trial.slope' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.vary : (p : V2.ZK.Concrete.Points) →
  V2.ZK.Honest.Trial.Fixed →
    ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance) →
      V2.Sound.IOP.Payment.Point → V2.Sound.IOP.Payment.Opening
'V2.ZK.Honest.Trial.vary' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.message : (p : V2.ZK.Concrete.Points) →
  V2.Sound.IOP.Payment.Statement →
    V2.ZK.Honest.Trial.Fixed →
      V2.Sound.F → ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance) → Fin 270 → V2.Sound.F
'V2.ZK.Honest.Trial.message' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.fixedPart : V2.ZK.Concrete.Points →
  V2.Sound.IOP.Payment.Statement → V2.ZK.Honest.Trial.Fixed → V2.Sound.F → Fin 270 → V2.Sound.F
'V2.ZK.Honest.Trial.fixedPart' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.messageLaw : ∀ (p : V2.ZK.Concrete.Points) (s : V2.Sound.IOP.Payment.Statement)
  (a : V2.ZK.Honest.Trial.Fixed) (η : V2.Sound.F) (u : ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance)),
  V2.ZK.Honest.Trial.message p s a η u =
    (V2.ZK.Honest.maskPart (V2.ZK.Concrete.blocks p) V2.ZK.Concrete.balance + η • V2.ZK.Honest.Trial.slope p s a) u +
      V2.ZK.Honest.Trial.fixedPart p s a η
'V2.ZK.Honest.Trial.messageLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Family : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G → Type
'V2.ZK.Honest.Trial.Family' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.payment : (s : V2.Sound.IOP.Payment.Statement) →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (node : V2.Sound.Line₁ → V2.Sound.M) →
      (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
        V2.ZK.Honest.Trial.Family s D →
          V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) (V2.Sound.IOP.Payment.relation s D)
'V2.ZK.Honest.Trial.payment' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.paymentDirections : ∀ (s : V2.Sound.IOP.Payment.Statement) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (f : V2.ZK.Honest.Trial.Family s D) (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D)),
  ∃ L,
    ∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
      V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
        ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
          V2.ZK.Honest.Directions (V2.ZK.Honest.Trial.model e node) (V2.Sound.IOP.Payment.relation s D)
            (V2.ZK.Honest.Trial.payment s e node D f) v i x (V2.ZK.Honest.value e 21 i.2)
            (L x (V2.ZK.Honest.Trial.remaining i))
'V2.ZK.Honest.Trial.paymentDirections' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Observer

```text
V2.ZK.Hybrid.Lazy.Observer.Expansion : Type
'V2.ZK.Hybrid.Lazy.Observer.Expansion' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Observer.Sample : Type
'V2.ZK.Hybrid.Lazy.Observer.Sample' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Observer.Bundle : Type
'V2.ZK.Hybrid.Lazy.Observer.Bundle' depends on axioms: [propext]

@V2.ZK.Hybrid.Lazy.Observer.readVec : {Z X K : Type} →
  {n : ℕ} → (X → Option K) → (Fin n → X) → Z → (V2.ZK.V K n → Z) → Z
'V2.ZK.Hybrid.Lazy.Observer.readVec' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Observer.observe : {Z : Type} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (node : V2.Sound.Line₁ → V2.Sound.M) →
      (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F) →
        V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air →
          V2.ZK.Honest.ValidTrace air →
            (List V2.ZK.Honest.Reason →
                V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z) →
              (List V2.ZK.Honest.Reason → Bool → Z) →
                (List V2.ZK.Honest.Reason → Z) →
                  (n : ℕ) → (Fin n → V2.ZK.Hybrid.Lazy.Observer.Sample) → List V2.ZK.Honest.Reason → Z
'V2.ZK.Hybrid.Lazy.Observer.observe' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Observer.observation : ∀ {Z : Type} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z) (n : ℕ)
  (rs : List V2.ZK.Honest.Reason),
  ((PMF.uniformOfFintype (Fin n → V2.ZK.Hybrid.Lazy.Observer.Sample)).bind fun t =>
      PMF.pure (V2.ZK.Hybrid.Lazy.Observer.observe e node air c v encode error failure n t rs)) =
    V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node))
      (V2.ZK.Hybrid.Lazy.trialProjection e node) (V2.ZK.Honest.data (V2.ZK.Honest.Trial.model e node) air c v)
      (fun rs i b z => PMF.pure (encode rs i b z)) (fun rs a => PMF.pure (error rs a)) (fun rs => PMF.pure (failure rs))
      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)) n rs
'V2.ZK.Hybrid.Lazy.Observer.observation' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Observer.law : ∀ {Z : Type} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z),
  PMF.map (fun t => V2.ZK.Hybrid.Lazy.Observer.observe e node air c v encode error failure 8 t [])
      (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Observer.Bundle) =
    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node) (V2.ZK.Hybrid.Lazy.trialProjection e node) air c
      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (fun rs i b z => PMF.pure (encode rs i b z))
      (fun rs a => PMF.pure (error rs a)) e (fun rs => PMF.pure (failure rs)) v
'V2.ZK.Hybrid.Lazy.Observer.law' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Allocation

```text
V2.ZK.Hybrid.Lazy.Observer.High : Type
'V2.ZK.Hybrid.Lazy.Observer.High' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Observer.Draw : Type
'V2.ZK.Hybrid.Lazy.Observer.Draw' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Observer.remainingSlots : ℕ
'V2.ZK.Hybrid.Lazy.Observer.remainingSlots' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Observer.scanSize : Fintype.card V2.Sound.Line₁ = 2 ^ 21
'V2.ZK.Hybrid.Lazy.Observer.scanSize' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Observer.expanderCount : Fintype.card V2.ZK.Hybrid.Lazy.Forest.Expanders = 65334
'V2.ZK.Hybrid.Lazy.Observer.expanderCount' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Observer.allocation : Fintype.card (V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix) =
  Fintype.card
    (V2.ZK.Hybrid.Lazy.Observer.Draw × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Observer.allocation' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Observer.canAllocate : Nonempty
  (V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix ≃
    V2.ZK.Hybrid.Lazy.Observer.Draw × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Observer.canAllocate' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Context

```text
@V2.ZK.Campaign.paymentCircuit : {S View Z : Type} →
  {q : ℕ} →
    Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
      (V2.Sound.Line₁ → V2.Sound.M) →
        (s : V2.Sound.IOP.Payment.Statement) →
          (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
            V2.ZK.Honest.Trial.Family s D →
              V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D) →
                (List V2.ZK.Honest.Reason →
                    V2.ZK.Honest.Trial.Pool →
                      V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z) →
                  (List V2.ZK.Honest.Reason → Bool → Z) →
                    (List V2.ZK.Honest.Reason → Z) →
                      (Z →
                          V2.ZK.Hybrid.Lazy.Session V2.Sound.RO.Exchange.Bytes S View V2.Sound.RO.radix
                            V2.ZK.Hybrid.Lazy.Observer.remainingSlots q) →
                        V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix V2.ZK.Hybrid.internal →
                          V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix ≃
                              V2.ZK.Hybrid.Lazy.Observer.Draw ×
                                V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix →
                            (V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix → S) →
                              V2.ZK.Hybrid.Lazy.Circuit V2.Sound.RO.Exchange.Bytes S View
                                V2.ZK.Hybrid.Lazy.Observer.Draw Z V2.Sound.RO.radix
                                V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.ZK.Hybrid.internal q
'V2.ZK.Campaign.paymentCircuit' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.observeLaw : ∀ {S View Z : Type} {q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z)
  (session :
    Z →
      V2.ZK.Hybrid.Lazy.Session V2.Sound.RO.Exchange.Bytes S View V2.Sound.RO.radix
        V2.ZK.Hybrid.Lazy.Observer.remainingSlots q)
  (pg : V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix V2.ZK.Hybrid.internal)
  (alloc :
    V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix ≃
      V2.ZK.Hybrid.Lazy.Observer.Draw × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix)
  (start : V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix → S),
  PMF.map (V2.ZK.Campaign.paymentCircuit e node s D f v encode error failure session pg alloc start).observe
      (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Observer.Draw) =
    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node) (V2.ZK.Hybrid.Lazy.trialProjection e node)
      (V2.Sound.IOP.Payment.relation s D) (V2.ZK.Honest.Trial.payment s e node D f)
      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (fun rs i b z => PMF.pure (encode rs i b z))
      (fun rs a => PMF.pure (error rs a)) e (fun rs => PMF.pure (failure rs)) v
'V2.ZK.Campaign.observeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.paymentContext : ∀ {S View Z : Type} {a q Q : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z)
  (session :
    Z →
      V2.ZK.Hybrid.Lazy.Session V2.Sound.RO.Exchange.Bytes S View V2.Sound.RO.radix
        V2.ZK.Hybrid.Lazy.Observer.remainingSlots q)
  (pg : V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix V2.ZK.Hybrid.internal)
  (alloc :
    V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix ≃
      V2.ZK.Hybrid.Lazy.Observer.Draw × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix)
  (start : V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix → S),
  a + q ≤ Q + 1 →
    ∀
      (wired :
        (b : V2.ZK.Hybrid.Lazy.Observer.Draw) →
          V2.ZK.Hybrid.Lazy.Wiring
            (V2.ZK.Campaign.paymentCircuit e node s D f v encode error failure session pg alloc start) b),
      V2.ZK.Campaign.Context View Q
        (V2.ZK.Hybrid.experiment
          (V2.ZK.Hybrid.Lazy.execute h
            (V2.ZK.Campaign.paymentCircuit e node s D f v encode error failure session pg alloc start)))
        (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node) (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
          (fun rs i b z => PMF.pure (encode rs i b z)) (fun rs a => PMF.pure (error rs a)) session)
'V2.ZK.Campaign.paymentContext' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.seedComparison : ∀ {Z : Type} {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z)
  (pub : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun t =>
      V2.ZK.Hybrid.Lazy.PrivateDraws.seeded e (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node))
        (V2.ZK.Hybrid.Lazy.trialProjection e node)
        (V2.ZK.Honest.data (V2.ZK.Honest.Trial.model e node) (V2.Sound.IOP.Payment.relation s D)
          (V2.ZK.Honest.Trial.payment s e node D f) v)
        (fun rs i b z => PMF.pure (encode rs i b z)) (fun rs a => PMF.pure (error rs a))
        (fun rs => PMF.pure (failure rs)) (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
        (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)) (V2.ZK.Hybrid.Lazy.Forest.Derivation.derive pub h t).1)
    (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node))
      (V2.ZK.simulated (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node))
        (fun rs i b z => PMF.pure (encode rs i b z)) fun rs a => PMF.pure (error rs a))
      8 [])
    ((56 + 80 * (↑a + 1)) / ↑V2.Sound.RO.radix +
      (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF)))
'V2.ZK.Campaign.seedComparison' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Crossings

```text
V2.ZK.Campaign.fieldSize : V2.Sound.RO.orderF = (2 ^ 31 - 1) ^ 5
'V2.ZK.Campaign.fieldSize' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Campaign.ceiling : ⌈↑V2.Sound.RO.radix / ↑V2.Sound.RO.orderF⌉₊ = 2535301206359416914826800145153
'V2.ZK.Campaign.ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Campaign.remainder : V2.Sound.RO.radix % V2.Sound.RO.orderF = 381116250383543610507298442165971595567872
'V2.ZK.Campaign.remainder' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Campaign.exactBound : ℕ → ℕ → ℕ → ℕ → ℝ
'V2.ZK.Campaign.exactBound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Campaign.exactFormula : ∀ (n q k p : ℕ),
  V2.ZK.Campaign.bound n q k p V2.Sound.RO.radix V2.Sound.RO.orderF = V2.ZK.Campaign.exactBound n q k p
'V2.ZK.Campaign.exactFormula' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Campaign.crossings : V2.ZK.Campaign.bound 7 (2 ^ 96) 0 0 V2.Sound.RO.radix V2.Sound.RO.orderF < V2.ZK.dy 128 ∧
  V2.ZK.dy 128 < V2.ZK.Campaign.bound 8 (2 ^ 96) 0 0 V2.Sound.RO.radix V2.Sound.RO.orderF ∧
    V2.ZK.Campaign.bound 61680 0 0 0 V2.Sound.RO.radix V2.Sound.RO.orderF < V2.ZK.dy 128 ∧
      V2.ZK.dy 128 < V2.ZK.Campaign.bound 61681 0 0 0 V2.Sound.RO.radix V2.Sound.RO.orderF
'V2.ZK.Campaign.crossings' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Earlier interfaces

```text
V2.Sound.IOP.Payment.atPoint : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Challenges V2.Sound.F → (Fin 10 → V2.Sound.F) → V2.Sound.IOP.Payment.Opening → Fin 33 → V2.Sound.F
'V2.Sound.IOP.Payment.atPoint' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.completeAir : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G → V2.Sound.IOP.Air V2.Sound.F V2.Sound.G
'V2.Sound.IOP.Payment.completeAir' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.endpoint : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  {v : V2.Sound.IOP.Tuple V2.Sound.F},
  V2.Sound.IOP.InCode D v →
    V2.Sound.IOP.EndpointLaw D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v
'V2.Sound.IOP.Payment.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.IOP.Payment.tables : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row)
  (truth : V2.Sound.IOP.Payment.Truth D) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  (∀ (v : V2.Sound.IOP.Tuple V2.Sound.F),
      V2.Sound.IOP.listed D T v →
        V2.Sound.IOP.InCode D v →
          ∃ j,
            V2.Sound.IOP.Chain
              (fun i =>
                ↑(truth (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) V2.Sound.Test.masked w) i j
                    (V2.Sound.prefixAt i (w V2.Sound.Test.masked))))
              (w V2.Sound.Test.masked)
              (V2.Sound.IOP.trueTotal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w bits v)
              (V2.Sound.IOP.terminal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w
                (V2.Sound.IOP.trueAnswers D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v))) →
    V2.Sound.IOP.Tables D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded T w
      (V2.Sound.IOP.Payment.fixedStrategy D s C₀ T bits truth) bits (V2.Sound.IOP.Payment.links s)
'V2.Sound.IOP.Payment.tables' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.paymentBound : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes) (order : V2.Sound.IOP.Scan)
  (parseMessages :
    (V2.Sound.Test → ℕ → V2.Sound.RO.Exchange.Bytes) → Option (V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G))
  (p : V2.Sound.IOP.Payment.Public) (u : V2.Sound.RO.Exchange.User) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (pack : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (rest : V2.Sound.RO.Exchange.Auxiliary D (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))),
  V2.Sound.IOP.Codes D →
    V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
      ∀ (Q : ℕ),
        (∀ (z : V2.Sound.RO.Exchange.Trace)
            (log : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e)))
            (w : V2.Sound.RO.Exchange.Lift e u Q z log) (r : V2.Sound.RO.Exchange.Strict.Claim D Q)
            (data : V2.Sound.RO.Exchange.PathData (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))),
            have g := V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) pack;
            have rd := V2.Sound.RO.Exchange.readPrefix D layout g V2.Sound.RO.Exchange.Payload.decode rest;
            have f := V2.Sound.RO.Exchange.Strict.submission D r w p.toStatement;
            V2.Sound.RO.Exchange.Strict.submittedBytes e D pack parseMessages p z r →
              V2.Sound.RO.Paths D V2.Sound.Record.excluded f.w layout f.roots f.leaves log →
                V2.Sound.RO.Clean (fun x x_1 x_2 => False) log →
                  V2.Sound.RO.Exchange.Decoded D g rd data log (V2.Sound.RO.Exchange.completed D layout f) f.w →
                    ∃ bits perm,
                      V2.Sound.IOP.Tables D f.A V2.Sound.Record.excluded (V2.Sound.RO.Exchange.completed D layout f) f.w
                        (V2.Sound.RO.Exchange.combine D rd data) bits perm) →
          V2.Sound.prob
                (V2.Sound.event fun y =>
                  V2.Sound.RO.Exchange.Strict.failed e D pack layout order parseMessages p Q
                    (V2.Sound.RO.Exchange.byteRun u Q [] y)) ≤
              ↑Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q ∧
            V2.Sound.RO.factor - 1 < 1 / 2 ^ 95 ∧ V2.Sound.RO.factor * V2.Sound.readLimit < V2.Sound.R
'V2.Sound.RO.Exchange.Strict.paymentBound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.correctionSite : ∀ (i : Fin 3),
  ∃ j, ↑(V2.ZK.Concrete.spareCol j) = 1024 * ↑i + V2.ZK.Concrete.correctionRow i
'V2.ZK.Concrete.correctionSite' depends on axioms: [propext, Quot.sound]

V2.ZK.Concrete.balancedLaw : ∀ (p : V2.ZK.Concrete.Points),
  PMF.map (⇑(V2.ZK.Concrete.corrected p ∘ₗ V2.ZK.Hybrid.Lazy.PrivateDraws.take))
      (PMF.uniformOfFintype (V2.ZK.V V2.Sound.F 3072)) =
    PMF.uniformOfFintype ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance)
'V2.ZK.Concrete.balancedLaw' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.trialProjection : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (node : V2.Sound.Line₁ → V2.Sound.M) →
    (i : V2.ZK.Honest.Trial.Pool) →
      V2.ZK.Hybrid.Lazy.PrivateDraws.Projection (V2.ZK.Honest.Tape.pub (V2.ZK.Honest.Trial.model e node i))
'V2.ZK.Hybrid.Lazy.trialProjection' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.stoppedPrivacy : ∀ {m n a q Q : ℕ} {B K S Z View : Type} [inst : Fintype B] [inst_1 : Nonempty B]
  (h : V2.ZK.Hybrid.Lazy.History K V2.Sound.RO.radix a) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (encode : List V2.ZK.Honest.Reason → V2.ZK.Honest.Trial.Pool → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
  (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (failure : List V2.ZK.Honest.Reason → PMF Z)
  (s : Z → V2.ZK.Hybrid.Lazy.Session K S View V2.Sound.RO.radix n q)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (L : V2.ZK.V V2.Sound.M 8250 → V2.ZK.Honest.Trial.Rest → Module.End V2.Sound.F (V2.ZK.V V2.Sound.F 270)),
  (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
      V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
        ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
          V2.ZK.Honest.Directions (V2.ZK.Honest.Trial.model e node) air c v i x (V2.ZK.Honest.value e 21 i.2)
            (L x (V2.ZK.Honest.Trial.remaining i))) →
    n ≤ m →
      m ≤ V2.ZK.Hybrid.internal →
        a + q ≤ Q + 1 →
          ∀ (prover : V2.ZK.Hybrid.Lazy.Circuit K S View B Z V2.Sound.RO.radix n m q),
            prover.publicView = s →
              ∀ (d : (b : B) → V2.ZK.Hybrid.Lazy.Wiring prover b),
                PMF.map prover.observe (PMF.uniformOfFintype B) =
                    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node)
                      (V2.ZK.Hybrid.Lazy.trialProjection e node) air c (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                      encode error e failure v →
                  V2.ZK.Close (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.execute h prover))
                    (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node)
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error s)
                    (min 1 (V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Hybrid.Lazy.stoppedPrivacy' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.jointV2 : ∀ {m n a q Q : ℕ} {B K S Z View E : Type} [inst : Fintype B] [inst_1 : Nonempty B]
  (h : V2.ZK.Hybrid.Lazy.History K V2.Sound.RO.radix a) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M)
  (lines :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.M E 21 128520 (1 / (2097152 - 20)))
  (trace :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.M E 65 15870
      (↑V2.Sound.RO.Rate.density / ↑V2.Sound.base))
  (helper : V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.F E 18 47770 ↑V2.Sound.accepted)
  (mask : V2.ZK.Honest.Screen (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) V2.Sound.F E 18 70386 ↑V2.Sound.accepted)
  (hl : V2.ZK.Honest.Chain lines) (ht : V2.ZK.Honest.Chain trace) (hh : V2.ZK.Honest.Chain helper)
  (hm : V2.ZK.Honest.Chain mask)
  (minors :
    (i : V2.ZK.Honest.Trial.Pool) →
      (V2.ZK.Honest.Trial.model e node i).circle ≠ none →
        (V2.ZK.Honest.Trial.model e node i).scan ≠ none →
          ¬V2.ZK.Honest.Chain.fails lines i →
            ¬V2.ZK.Honest.Chain.fails trace i →
              ¬V2.ZK.Honest.Chain.fails helper i →
                ¬V2.ZK.Honest.Chain.fails mask i →
                  ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                        (V2.ZK.Honest.Trial.helpers e) i →
                    V2.ZK.Honest.Minors (V2.ZK.Honest.Trial.model e node i) V2.Sound.G)
  (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (slope :
    V2.ZK.V V2.Sound.M 8250 →
      (r : V2.ZK.Honest.Trial.Rest) →
        ↥((V2.ZK.Concrete.blocks (V2.ZK.Honest.Trial.pointsOf e node r)).balanced V2.ZK.Concrete.balance) →ₗ[V2.Sound.F]
          V2.ZK.V V2.Sound.F 270),
  (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
      V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
        ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
          c.batch v i x ∈ (V2.ZK.Honest.Trial.model e node i).joint.whole.range ∧
            V2.ZK.Concrete.balance (c.batch v i x) = 0) →
    (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
        V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
          ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e)
                i →
            c.linear v i x =
              V2.ZK.Honest.maskPart
                  (V2.ZK.Concrete.blocks (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining i)))
                  V2.ZK.Concrete.balance +
                V2.ZK.Honest.value e 21 i.2 • slope x (V2.ZK.Honest.Trial.remaining i)) →
      ∀ (encode : List V2.ZK.Honest.Reason → V2.ZK.Honest.Trial.Pool → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
        (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (failure : List V2.ZK.Honest.Reason → PMF Z)
        (s : Z → V2.ZK.Hybrid.Lazy.Session K S View V2.Sound.RO.radix n q),
        n ≤ m →
          m ≤ V2.ZK.Hybrid.internal →
            a + q ≤ Q + 1 →
              ∀ (prover : V2.ZK.Hybrid.Lazy.Circuit K S View B Z V2.Sound.RO.radix n m q),
                prover.publicView = s →
                  ∀ (wiring : (b : B) → V2.ZK.Hybrid.Lazy.Wiring prover b),
                    PMF.map prover.observe (PMF.uniformOfFintype B) =
                        V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node)
                          (V2.ZK.Hybrid.Lazy.trialProjection e node) air c
                          (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error e failure v →
                      (9387089 / 10000000 <
                          V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
                            V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node) i = Sum.inr (some i)) ∧
                        V2.ZK.yes
                              (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                                (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)) V2.ZK.Honest.noPublication 8
                                []) <
                            1992 / 10 ^ 13 ∧
                          V2.ZK.Close (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.execute h prover))
                            (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node)
                              (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error s)
                            (min 1 (V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Hybrid.Lazy.jointV2' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.Context.proof : ∀ {View : Type} {Q : ℕ} {B K S Z : Type} [inst : Fintype B] [inst_1 : Nonempty B]
  {a q n m : ℕ} (h : V2.ZK.Hybrid.Lazy.History K V2.Sound.RO.radix a) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (encode : List V2.ZK.Honest.Reason → V2.ZK.Honest.Trial.Pool → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
  (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (failure : List V2.ZK.Honest.Reason → PMF Z)
  (s : Z → V2.ZK.Hybrid.Lazy.Session K S View V2.Sound.RO.radix n q)
  (L : V2.ZK.V V2.Sound.M 8250 → V2.ZK.Honest.Trial.Rest → Module.End V2.Sound.F (V2.ZK.V V2.Sound.F 270)),
  (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
      V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
        ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e) i →
          V2.ZK.Honest.Directions (V2.ZK.Honest.Trial.model e node) air c v i x (V2.ZK.Honest.value e 21 i.2)
            (L x (V2.ZK.Honest.Trial.remaining i))) →
    n ≤ m →
      m ≤ V2.ZK.Hybrid.internal →
        a + q ≤ Q + 1 →
          ∀ (prover : V2.ZK.Hybrid.Lazy.Circuit K S View B Z V2.Sound.RO.radix n m q),
            prover.publicView = s →
              ∀ (wiring : (b : B) → V2.ZK.Hybrid.Lazy.Wiring prover b),
                PMF.map prover.observe (PMF.uniformOfFintype B) =
                    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node)
                      (V2.ZK.Hybrid.Lazy.trialProjection e node) air c (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                      encode error e failure v →
                  V2.ZK.Campaign.Context View Q (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.execute h prover))
                    (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node)
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error s)
'V2.ZK.Campaign.Context.proof' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.many : ∀ {View S I : Type} [Fintype S] (d : V2.ZK.Campaign.Plan S I View) (n q k p : ℕ) (start : PMF S),
  (∀ (j l : ℕ),
      j + l + 1 = n →
        ∀ (x : S),
          V2.ZK.Campaign.Context View (V2.ZK.Campaign.reads n q k p)
            ((V2.ZK.Campaign.step d d.real j x).bind (V2.ZK.Campaign.run d d.real l (j + 1)))
            ((V2.ZK.Campaign.step d d.sim j x).bind (V2.ZK.Campaign.run d d.real l (j + 1)))) →
    V2.ZK.Close (start.bind (V2.ZK.Campaign.run d d.real n 0)) (start.bind (V2.ZK.Campaign.run d d.sim n 0))
      (V2.ZK.Campaign.bound n q k p V2.Sound.RO.radix V2.Sound.RO.orderF)
'V2.ZK.Campaign.many' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Fixed.mk : V2.ZK.V V2.Sound.G 1024 →
  V2.ZK.V V2.Sound.F 414 →
    V2.Sound.IOP.Trace V2.Sound.F →
      V2.Sound.IOP.Challenges V2.Sound.F →
        V2.Sound.F → V2.Sound.IOP.Payment.Point → V2.Sound.F → V2.ZK.Honest.Trial.Fixed
'V2.ZK.Honest.Trial.Fixed.mk' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Public.mk : (Fin 2037 → UInt8) →
  (Fin 16 → UInt8) → V2.ZK.Hybrid.Lazy.Forest.Derivation.Public
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Public.mk' does not depend on any axioms

@V2.ZK.Hybrid.Lazy.Wiring.mk : {U n m q : ℕ} →
  {K S V B Z : Type} →
    {c : V2.ZK.Hybrid.Lazy.Circuit K S V B Z U n m q} →
      {b : B} →
        (pin : Fin m → Fin n) →
          (field : Fin m → K → Fin U) →
            (∀ (x : V2.ZK.Hybrid.Labels n U),
                Function.Injective x →
                  ∀ (i j : Fin m) (k : K),
                    c.input i ((fun x => c.split.symm (b, x)) x) = some k →
                      c.input j ((fun x => c.split.symm (b, x)) x) = some k → i = j) →
              (∀ (x : V2.ZK.Hybrid.Labels n U) (i : Fin m) (k : K),
                  c.input i ((fun x => c.split.symm (b, x)) x) = some k → field i k = x (pin i)) →
                (∀ (x : V2.ZK.Hybrid.Labels n U),
                    c.start ((fun x => c.split.symm (b, x)) x) =
                      (c.publicView (c.observe b)).start (V2.ZK.Hybrid.Lazy.visible (c.publicView (c.observe b)) x)) →
                  (∀ (x : V2.ZK.Hybrid.Labels n U) (k : K) (y : Fin U),
                      (c.publicView (c.observe b)).saved (V2.ZK.Hybrid.Lazy.visible (c.publicView (c.observe b)) x) k =
                          some y →
                        ∃ i,
                          c.input i ((fun x => c.split.symm (b, x)) x) = some k ∧
                            (fun x => c.split.symm (b, x)) x i = y) →
                    (∀ (x : V2.ZK.Hybrid.Labels n U) (i : Fin m) (k : K),
                        c.input i ((fun x => c.split.symm (b, x)) x) = some k →
                          (c.publicView (c.observe b)).saved (V2.ZK.Hybrid.Lazy.visible (c.publicView (c.observe b)) x)
                                k =
                              none →
                            (c.publicView (c.observe b)).hide (pin i) = true) →
                      V2.ZK.Hybrid.Lazy.Wiring c b
'V2.ZK.Hybrid.Lazy.Wiring.mk' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.SemanticTests.mk : ∀ {B E K : Type} [inst : Field B] [inst_1 : Field E] [inst_2 : Field K]
  {D : V2.Sound.IOP.Geometry B E K} {A : V2.Sound.IOP.Air E K} {m : Finset E} [inst_3 : Nonempty (V2.Sound.Outside m)]
  [inst_4 : Fintype E] [inst_5 : Fintype K] {T : V2.Sound.IOP.Messages B E K} {w : V2.Sound.IOP.Coins D m}
  {p : V2.Sound.Strategy (V2.Sound.IOP.Game D m)} {bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row}
  {v : V2.Sound.IOP.Tuple E},
  V2.Sound.IOP.ChecksRow (V2.Sound.IOP.msg D m w p V2.Sound.Test.theta) (V2.Sound.IOP.rowPoly D A m w v) →
    (∀ (i : Fin 10),
        V2.Sound.IOP.ChecksRow
          (V2.Sound.IOP.msg D m w p V2.Sound.Test.equality i (V2.Sound.prefixAt i (w V2.Sound.Test.equality)))
          (V2.Sound.IOP.erasePoly (w V2.Sound.Test.equality) (V2.Sound.IOP.table D A m w bits v) i)) →
      V2.Sound.IOP.Recorded (V2.Sound.IOP.msg D m w p V2.Sound.Test.mu) (V2.Sound.IOP.helperPoly D A m w bits v) →
        V2.Sound.IOP.Recorded (V2.Sound.IOP.msg D m w p V2.Sound.Test.eta) (V2.Sound.IOP.totalError D A m T w bits v) →
          (∀ (i : Fin 10),
              (V2.Sound.IOP.msg D m w p V2.Sound.Test.masked).sent i (V2.Sound.prefixAt i (w V2.Sound.Test.masked)) =
                T.semantic i) →
            (∃ j,
                V2.Sound.IOP.Chain
                  (fun i =>
                    ↑((V2.Sound.IOP.msg D m w p V2.Sound.Test.masked).truth i j
                        (V2.Sound.prefixAt i (w V2.Sound.Test.masked))))
                  (w V2.Sound.Test.masked) (V2.Sound.IOP.trueTotal D A m w bits v)
                  (V2.Sound.IOP.terminal D A m w (V2.Sound.IOP.trueAnswers D A m w v))) →
              V2.Sound.IOP.SemanticTests D A m T w p bits v
'V2.Sound.IOP.SemanticTests.mk' depends on axioms: [propext, Classical.choice, Quot.sound]

```
