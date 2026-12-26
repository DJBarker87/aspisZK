# Lean 4.32 model declarations and axioms

I checked these declarations at `e193d24d07e5526c441164ab12e420e31e0fa410` with [Audit.lean](P10/Audit.lean). The types include implicit parameters.

```text
V2.ZK.Hybrid.Lazy.Secret.Play : Type → Type → Type → Type → (U : ℕ) → ℕ → [NeZero U] → ℝ → ℕ → ℕ → Type
'V2.ZK.Hybrid.Lazy.Secret.Play' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.dry : {K Z V I : Type} →
  {U m : ℕ} →
    [inst : NeZero U] →
      {ε : ℝ} →
        {n q : ℕ} →
          V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q → (Fin n → V2.ZK.Hybrid.Labels m U) → (K → Fin U) → PMF V
'V2.ZK.Hybrid.Lazy.Secret.dry' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.keys : {K Z V I : Type} →
  {U m : ℕ} →
    [inst : NeZero U] →
      {ε : ℝ} →
        {n q : ℕ} →
          V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q → (Fin n → V2.ZK.Hybrid.Labels m U) → (K → Fin U) → Fin q → K
'V2.ZK.Hybrid.Lazy.Secret.keys' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.localised : ∀ {K Z V I : Type} {U m q n : ℕ} [inst : NeZero U] {ε : ℝ}
  (t : V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) (x : Fin n → V2.ZK.Hybrid.Labels m U) (f g : K → Fin U),
  (∀ (j : Fin q), g (V2.ZK.Hybrid.Lazy.Secret.keys t x f j) = f (V2.ZK.Hybrid.Lazy.Secret.keys t x f j)) →
    V2.ZK.Hybrid.Lazy.Secret.dry t x g = V2.ZK.Hybrid.Lazy.Secret.dry t x f
'V2.ZK.Hybrid.Lazy.Secret.localised' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.suffix : {K Z V I : Type} →
  {U m q n : ℕ} →
    [inst : NeZero U] →
      {ε : ℝ} →
        (Z → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) →
          (Fin n → V2.ZK.Hybrid.Labels m U) → V2.ZK.Hybrid.Lazy.Secret.Tail K Z V U q
'V2.ZK.Hybrid.Lazy.Secret.suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.ideal : {K Z V I : Type} →
  {U m q n : ℕ} → [inst : NeZero U] → {ε : ℝ} → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q → (K → Fin U) → PMF V
'V2.ZK.Hybrid.Lazy.Secret.ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.simulation : {K Z V I : Type} →
  {U m : ℕ} →
    [inst : NeZero U] → {ε : ℝ} → {n q : ℕ} → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q → (K → Fin U) → PMF V
'V2.ZK.Hybrid.Lazy.Secret.simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.payIdeal : ∀ {K Z V I : Type} {U m q n : ℕ} [inst : NeZero U] {ε : ℝ}
  (b : V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I) (sim : PMF Z)
  (law : V2.ZK.Close (PMF.map b.emit (PMF.uniformOfFintype (V2.ZK.Hybrid.Labels m U))) sim ε)
  (t : Z → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) (f : K → Fin U),
  V2.ZK.Hybrid.Lazy.Secret.ideal (V2.ZK.Hybrid.Lazy.Secret.Play.pay b sim law t) f =
    V2.ZK.Hybrid.experiment fun w => V2.ZK.Hybrid.Lazy.Secret.ideal (t (b.emit w)) f
'V2.ZK.Hybrid.Lazy.Secret.payIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.mix : ∀ {V A : Type} [Fintype A] (p : PMF A) {f g : A → PMF V} {δ : ℝ},
  (∀ (x : A), V2.ZK.Close (f x) (g x) δ) → V2.ZK.Close (p.bind f) (p.bind g) δ
'V2.ZK.Hybrid.Lazy.Secret.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.simulate : ∀ {K Z V I : Type} {U m q n : ℕ} [inst : NeZero U] {ε : ℝ}
  (t : V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) (f : K → Fin U),
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.Secret.ideal t f) (V2.ZK.Hybrid.Lazy.Secret.simulation t f) (↑n * ε)
'V2.ZK.Hybrid.Lazy.Secret.simulate' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Base.substitution : ∀ {K : Type} [inst : Field K] {n m : ℕ} (P : MvPolynomial (Fin n) K)
  (f : Fin n → MvPolynomial (Fin m) K),
  (∀ (i : Fin n), (f i).totalDegree ≤ 1) →
    ∃ Q,
      Q.totalDegree ≤ P.totalDegree ∧
        ∀ (x : Fin m → K), (MvPolynomial.eval x) Q = (MvPolynomial.eval fun i => (MvPolynomial.eval x) (f i)) P
'V2.ZK.Concrete.Fibre.Base.substitution' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.Vec : Type
'V2.ZK.Concrete.Fibre.Base.Vec' depends on axioms: [propext]
V2.ZK.Concrete.Fibre.Base.Pol : Type
'V2.ZK.Concrete.Fibre.Base.Pol' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.pb : PowerBasis V2.Sound.M (AdjoinRoot V2.Sound.quintic)
'V2.ZK.Concrete.Fibre.Base.pb' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.dim : V2.ZK.Concrete.Fibre.Base.pb.dim = 5
'V2.ZK.Concrete.Fibre.Base.dim' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.index : Fin 5 → Fin V2.ZK.Concrete.Fibre.Base.pb.dim
'V2.ZK.Concrete.Fibre.Base.index' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.basis : Fin 5 → AdjoinRoot V2.Sound.quintic
'V2.ZK.Concrete.Fibre.Base.basis' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.proj : Fin 5 → V2.Sound.F →ₗ[V2.Sound.M] V2.Sound.M
'V2.ZK.Concrete.Fibre.Base.proj' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.component : ∀ (z : V2.Sound.F) (i : Fin 5),
  (V2.ZK.Concrete.Fibre.Base.proj i) z = V2.Sound.RO.Exchange.Payload.quinticBasis z i
'V2.ZK.Concrete.Fibre.Base.component' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.unpack : ∀ (z : V2.Sound.F),
  ∑ i, V2.Sound.RO.Exchange.Payload.quinticBasis z i • V2.ZK.Concrete.Fibre.Base.basis i = z
'V2.ZK.Concrete.Fibre.Base.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.coefficient : ∀ (z : V2.Sound.F) (i : Fin 5),
  V2.ZK.Concrete.coord ⋯ z ↑i = (V2.ZK.Concrete.Fibre.Base.proj i) z
'V2.ZK.Concrete.Fibre.Base.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.variableAt : Fin 18 → V2.ZK.Concrete.Fibre.Base.Pol
'V2.ZK.Concrete.Fibre.Base.variableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.linear : ∀ (i : Fin 18), MvPolynomial.totalDegree (V2.ZK.Concrete.Fibre.Base.variableAt i) ≤ 1
'V2.ZK.Concrete.Fibre.Base.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.vector : V2.ZK.Concrete.Fibre.Base.Vec → Fin 18 → V2.Sound.F
'V2.ZK.Concrete.Fibre.Base.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.sample : V2.ZK.Concrete.Fibre.Base.Vec → V2.ZK.Concrete.Points
'V2.ZK.Concrete.Fibre.Base.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.valid : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Honest.Trial.Pool)
  (i : Fin 18),
  ↑i < 13 →
    V2.ZK.Concrete.Fibre.Base.vector (V2.ZK.Honest.Trial.Sampling.coords e w) i = V2.ZK.Honest.Trial.Sampling.draw e w i
'V2.ZK.Concrete.Fibre.Base.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.entry : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  r < 7 →
    ∀ (k : Fin 5),
      ∃ f,
        f.totalDegree ≤ V2.ZK.Concrete.Fibre.rowCost r ∧
          ∀ (x : Fin 65 → V2.Sound.M),
            (MvPolynomial.eval x) f =
              (V2.ZK.Concrete.Fibre.Base.proj k)
                (V2.ZK.Concrete.Fibre.scale (V2.ZK.Concrete.Fibre.Base.sample x) (r + 1) *
                  V2.ZK.Concrete.weights (V2.ZK.Concrete.Fibre.Base.sample x) r j)
'V2.ZK.Concrete.Fibre.Base.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.Request : Type → Type
'V2.ZK.Campaign.Seeded.Request' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.Calls : Type → Type → ℕ → ℕ → Type
'V2.ZK.Campaign.Seeded.Calls' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.issue : {Z View : Type} →
  {n r : ℕ} →
    V2.ZK.Campaign.Seeded.Request Z →
      (Z → V2.ZK.Campaign.Seeded.Play Z View n r) → V2.ZK.Campaign.Seeded.Play Z View (n + 1) (r + 1)
'V2.ZK.Campaign.Seeded.issue' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.compile : {Z View : Type} →
  {n r : ℕ} → V2.ZK.Campaign.Seeded.Calls Z View n r → V2.ZK.Campaign.Seeded.Play Z View n r
'V2.ZK.Campaign.Seeded.compile' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.emptyHistory : (V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Digest) →
  V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix 0
'V2.ZK.Campaign.Seeded.emptyHistory' depends on axioms: [propext]
@V2.ZK.Campaign.Seeded.many : ∀ {Z View : Type} {n r : ℕ} {A : Type} [Fintype A] (μ : PMF A)
  (t : A → V2.ZK.Campaign.Seeded.Calls Z View n r) (base : A → V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Digest)
  (q k p : ℕ),
  r ≤ q + 1369 * k + 2 ^ 28 * p + (2 ^ 28 - V2.ZK.Hybrid.internal) * n →
    V2.ZK.Close
      (μ.bind fun x =>
        V2.ZK.Hybrid.Lazy.Secret.real [] (V2.ZK.Campaign.Seeded.compile (t x))
          (V2.ZK.Campaign.Seeded.emptyHistory (base x)))
      (μ.bind fun x => V2.ZK.Hybrid.Lazy.Secret.simulation (V2.ZK.Campaign.Seeded.compile (t x)) (base x))
      (V2.ZK.Campaign.Seeded.total n q k p)
'V2.ZK.Campaign.Seeded.many' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.den : V2.Sound.F → V2.Sound.F
'V2.ZK.Concrete.Fibre.Circle.den' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.abscissa : V2.Sound.F → V2.Sound.F
'V2.ZK.Concrete.Fibre.Circle.abscissa' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.next : V2.Sound.F → V2.Sound.F
'V2.ZK.Concrete.Fibre.Circle.next' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.noPole : ∀ (z : V2.Sound.F), V2.ZK.Concrete.Fibre.Circle.den z ≠ 0
'V2.ZK.Concrete.Fibre.Circle.noPole' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.Input : ℕ → Type
'V2.ZK.Concrete.Fibre.Circle.Input' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has : {n : ℕ} → (V2.ZK.Concrete.Fibre.Circle.Input n → V2.Sound.F) → ℕ → Prop
'V2.ZK.Concrete.Fibre.Circle.Has' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has.const : ∀ {n : ℕ} (c : V2.Sound.F), V2.ZK.Concrete.Fibre.Circle.Has (fun x => c) 0
'V2.ZK.Concrete.Fibre.Circle.Has.const' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has.mono : ∀ {n a b : ℕ} {f : V2.ZK.Concrete.Fibre.Circle.Input n → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Circle.Has f a → a ≤ b → V2.ZK.Concrete.Fibre.Circle.Has f b
'V2.ZK.Concrete.Fibre.Circle.Has.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has.mul : ∀ {n a b : ℕ} {f g : V2.ZK.Concrete.Fibre.Circle.Input n → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Circle.Has f a →
    V2.ZK.Concrete.Fibre.Circle.Has g b → V2.ZK.Concrete.Fibre.Circle.Has (fun x => f x * g x) (a + b)
'V2.ZK.Concrete.Fibre.Circle.Has.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has.sub : ∀ {n a b : ℕ} {f g : V2.ZK.Concrete.Fibre.Circle.Input n → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Circle.Has f a →
    V2.ZK.Concrete.Fibre.Circle.Has g b → V2.ZK.Concrete.Fibre.Circle.Has (fun x => f x - g x) (Max.max a b)
'V2.ZK.Concrete.Fibre.Circle.Has.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.Has.pow : ∀ {n a : ℕ} {f : V2.ZK.Concrete.Fibre.Circle.Input n → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Circle.Has f a → ∀ (m : ℕ), V2.ZK.Concrete.Fibre.Circle.Has (fun x => f x ^ m) (a * m)
'V2.ZK.Concrete.Fibre.Circle.Has.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.coord : ∀ {n : ℕ} (i : Fin n), V2.ZK.Concrete.Fibre.Circle.Has (fun x => x i) 1
'V2.ZK.Concrete.Fibre.Circle.coord' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.denominator : ∀ {n : ℕ} (i : Fin n),
  V2.ZK.Concrete.Fibre.Circle.Has (fun x => V2.ZK.Concrete.Fibre.Circle.den (x i)) 2
'V2.ZK.Concrete.Fibre.Circle.denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.iterate : ∀ {n : ℕ} (i : Fin n) (k : ℕ),
  V2.ZK.Concrete.Fibre.Circle.Has
    (fun x =>
      V2.ZK.Concrete.Fibre.Circle.den (x i) ^ 2 ^ k *
        V2.ZK.Concrete.Fibre.Circle.next^[k] (V2.ZK.Concrete.Fibre.Circle.abscissa (x i)))
    (2 * 2 ^ k)
'V2.ZK.Concrete.Fibre.Circle.iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.product : ∀ {n : ℕ} (i : Fin n) (j m : ℕ),
  V2.ZK.Concrete.Fibre.Circle.Has
    (fun x =>
      V2.ZK.Concrete.Fibre.Circle.den (x i) ^ (2 ^ m - 1) *
        V2.ZK.Concrete.line (V2.ZK.Concrete.Fibre.Circle.abscissa (x i)) j m)
    (2 * (2 ^ m - 1))
'V2.ZK.Concrete.Fibre.Circle.product' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Circle.numerator : ∀ {n : ℕ} (i : Fin n) (j : ℕ),
  V2.ZK.Concrete.Fibre.Circle.Has
    (fun x =>
      V2.ZK.Concrete.Fibre.Circle.den (x i) ^ 512 *
        (V2.ZK.Concrete.line (V2.ZK.Concrete.Fibre.Circle.abscissa (x i)) (j / 2) 9 *
          if j % 2 = 0 then 1 else 2 * x i / V2.ZK.Concrete.Fibre.Circle.den (x i)))
    1024
'V2.ZK.Concrete.Fibre.Circle.numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Circle.weight : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  4 ≤ r →
    ∃ g,
      g.totalDegree ≤ 1024 ∧
        ∀ (w : V2.ZK.Honest.Trial.Pool),
          V2.ZK.Honest.Trial.circleOK e w →
            (MvPolynomial.eval (V2.ZK.Honest.Trial.Sampling.draw e w)) g =
              V2.ZK.Concrete.Fibre.Circle.den ((V2.ZK.Honest.Trial.fixedPoints e w).t ⟨(r - 4) % 3, ⋯⟩) ^ 512 *
                V2.ZK.Concrete.weights (V2.ZK.Honest.Trial.fixedPoints e w) r j
'V2.ZK.Concrete.Fibre.Circle.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.descend : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] [inst_2 : Algebra K E] {n : ℕ}
  (f : MvPolynomial (Fin n) E) (L : E →ₗ[K] K),
  ∃ g,
    g.totalDegree ≤ f.totalDegree ∧
      ∀ (x : Fin n → K), (MvPolynomial.eval x) g = L ((MvPolynomial.eval (⇑(Algebra.algebraMap K E) ∘ x)) f)
'V2.ZK.Concrete.Fibre.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Cleared : {K E : Type} →
  [inst : Field K] →
    [inst_1 : Field E] →
      [Algebra K E] →
        {n m l : ℕ} → {A : Type} → (A → Prop) → (A → Fin n → K) → (A → Matrix (Fin m) (Fin l) E) → ℕ → ℕ → Type
'V2.ZK.Concrete.Fibre.Cleared' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.testValue : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] [inst_2 : Algebra K E]
  {n m l r d : ℕ} {A : Type} {good : A → Prop} {x : A → Fin n → K} {B : A → Matrix (Fin m) (Fin l) E}
  (c : V2.ZK.Concrete.Fibre.Cleared good x B r d), (MvPolynomial.eval (⇑(Algebra.algebraMap K E) ∘ c.u)) c.P.det ≠ 0
'V2.ZK.Concrete.Fibre.testValue' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.screen : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] [inst_2 : Algebra K E] {n m l r d : ℕ}
  {A : Type} {good : A → Prop} {x : A → Fin n → K} {B : A → Matrix (Fin m) (Fin l) E}
  (c : V2.ZK.Concrete.Fibre.Cleared good x B r d),
  ∃ f,
    f ≠ 0 ∧
      f.totalDegree ≤ d ∧ ∀ (a : A), good a → (MvPolynomial.eval (x a)) f ≠ 0 → V2.ZK.Concrete.Dependence.Minor (B a) r
'V2.ZK.Concrete.Fibre.screen' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.tick : V2.Sound.Test → ℕ → ℕ
'V2.Sound.RO.Exchange.Strict.Run.tick' does not depend on any axioms
@V2.Sound.RO.Exchange.Strict.Run.earlier : ∀ {i j : V2.Sound.Test} {k n : ℕ},
  k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
    n < V2.Sound.RO.Exchange.Strict.Sequential.arity j →
      V2.Sound.RO.Exchange.Strict.Run.tick j n < V2.Sound.RO.Exchange.Strict.Run.tick i k →
        V2.Sound.RO.Exchange.Strict.Sequential.prior i k j n
'V2.Sound.RO.Exchange.Strict.Run.earlier' depends on axioms: [propext, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Steps : {Q : ℕ} →
  Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.Sound.RO.Exchange.Trace → ℕ → List (Fin Q) → Prop
'V2.Sound.RO.Exchange.Strict.Run.Steps' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.schedule : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : List (Fin Q)} {c : ℕ},
  V2.Sound.RO.Exchange.Strict.Run.Steps e t c l →
    V2.Sound.RO.Exchange.Strict.Run.replay e t l ∧
      List.Pairwise (V2.Sound.RO.Exchange.Strict.Run.descending t) l ∧
        ∀ a ∈ l,
          ∀ (i : V2.Sound.Test),
            ∀ k < V2.Sound.RO.Exchange.Strict.Sequential.arity i,
              V2.Sound.RO.Exchange.Strict.Sequential.label i k (V2.Sound.RO.Exchange.Strict.key t a) = Bool.true →
                V2.Sound.RO.Exchange.Strict.Run.tick i k ≤ c
'V2.Sound.RO.Exchange.Strict.Run.schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.findSlot : {Q : ℕ} →
  V2.Sound.RO.Exchange.Trace → V2.Sound.Test → ℕ → List (Fin Q) → Option (V2.Sound.RO.Exchange.Strict.SlotRecord Q)
'V2.Sound.RO.Exchange.Strict.Run.findSlot' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.found : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace) {l : List (Fin Q)}
  (i : V2.Sound.Test) (k : ℕ) {a : V2.Sound.RO.Exchange.Strict.SlotRecord Q},
  V2.Sound.RO.Exchange.Strict.Run.findSlot t i k l = Option.some a →
    V2.Sound.RO.Exchange.Strict.key t a.pos =
        V2.Sound.RO.Key.ask i k (V2.Sound.RO.Exchange.Strict.input t a.pos) a.prev a.root ∧
      ∃ pre, l = pre ++ a.pos :: a.path
'V2.Sound.RO.Exchange.Strict.Run.found' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Recorded : {Q : ℕ} →
  V2.Sound.RO.Exchange.Trace → Fin V2.Sound.RO.orderF ≃ V2.Sound.F → List (Fin Q) → Prop
'V2.Sound.RO.Exchange.Strict.Run.Recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.script : {Q : ℕ} →
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} →
    {t : V2.Sound.RO.Exchange.Trace} →
      {l : List (Fin Q)} → V2.Sound.RO.Exchange.Strict.Run.Recorded t e l → V2.Sound.RO.Exchange.Strict.Script Q
'V2.Sound.RO.Exchange.Strict.Run.script' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.ledger : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : List (Fin Q)} (h : V2.Sound.RO.Exchange.Strict.Run.Recorded t e l),
  V2.Sound.RO.Exchange.Strict.Run.Ledger e t (V2.Sound.RO.Exchange.Strict.Run.script h) l
'V2.Sound.RO.Exchange.Strict.Run.ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.weighted : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {I : Type} [inst : Fintype I]
  (u : V2.ZK.Concrete.Fibre.Inputs → I → V2.Sound.F) (a : I → ℕ),
  (∀ (i : I), V2.ZK.Concrete.Fibre.Form e (fun w => u w i) (a i)) →
    V2.ZK.Concrete.Fibre.Form e (fun w => ∏ i, u w i) (∑ i, a i)
'V2.ZK.Concrete.Fibre.Form.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.rowCost : ℕ → ℕ
'V2.ZK.Concrete.Fibre.rowCost' does not depend on any axioms
V2.ZK.Concrete.Fibre.successor : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 10),
  V2.ZK.Concrete.Fibre.Form e (fun w => V2.ZK.Concrete.shifted (V2.ZK.Concrete.Fibre.point e w) 1 i) (10 - ↑i)
'V2.ZK.Concrete.Fibre.successor' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.sharp : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  r < 7 →
    V2.ZK.Concrete.Fibre.Form e
      (fun w =>
        V2.ZK.Concrete.Fibre.scale (V2.ZK.Concrete.Fibre.point e w) (r + 1) *
          V2.ZK.Concrete.weights (V2.ZK.Concrete.Fibre.point e w) r j)
      (V2.ZK.Concrete.Fibre.rowCost r)
'V2.ZK.Concrete.Fibre.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.probe : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    V2.Sound.RO.Exchange.Trace →
      Fin Q →
        (i : V2.Sound.Test) →
          Fin (V2.Sound.RO.v2 e i).count → Fin (V2.Sound.RO.Exchange.width i) → Option V2.Sound.RO.Digest
'V2.Sound.RO.Exchange.Strict.Run.probe' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.get : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q) {i : V2.Sound.Test} {x : V2.Sound.RO.Raw (V2.Sound.RO.v2 e)}
  {d : V2.Sound.RO.Exchange.Pad e},
  V2.Sound.RO.Exchange.Strict.agrees e t pos i x d →
    ∀ (k : Fin (V2.Sound.RO.v2 e i).count) (j : Fin (V2.Sound.RO.Exchange.width i)) (y : V2.Sound.RO.Digest),
      V2.Sound.RO.Exchange.Strict.Run.probe e t pos i k j = Option.some y →
        y = (V2.Sound.RO.Exchange.expand e i) (x i k, d i k) j
'V2.Sound.RO.Exchange.Strict.Run.get' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.readStream : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    V2.Sound.RO.Exchange.Trace →
      Fin Q → (i : V2.Sound.Test) → (Fin (V2.Sound.RO.v2 e i).count → (V2.Sound.RO.v2 e i).Y) → Prop
'V2.Sound.RO.Exchange.Strict.Run.readStream' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.oodWord : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q) {x : V2.Sound.RO.Raw (V2.Sound.RO.v2 e)}
  {d : V2.Sound.RO.Exchange.Pad e},
  V2.Sound.RO.Exchange.Strict.agrees e t pos V2.Sound.Test.ood x d →
    ∀ (k : Fin 3) (j : Fin 16) (y : V2.Sound.RO.Digest),
      V2.Sound.RO.Exchange.Strict.Run.probe e t pos V2.Sound.Test.ood k j = Option.some y → y = x V2.Sound.Test.ood k j
'V2.Sound.RO.Exchange.Strict.Run.oodWord' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.complete : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q) {i : V2.Sound.Test} {x : V2.Sound.RO.Raw (V2.Sound.RO.v2 e)}
  {d : V2.Sound.RO.Exchange.Pad e},
  V2.Sound.RO.Exchange.Strict.agrees e t pos i x d →
    ∀ (v : Fin (V2.Sound.RO.v2 e i).count → (V2.Sound.RO.v2 e i).Y),
      V2.Sound.RO.Exchange.Strict.Run.readStream e t pos i v →
        ∀ (k : Fin (V2.Sound.RO.v2 e i).count), (V2.Sound.RO.v2 e i).draw (x i k) = Option.some (v k)
'V2.Sound.RO.Exchange.Strict.Run.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.packValue : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)) (i : V2.Sound.Test)
  (x : V2.Sound.RO.Raw (V2.Sound.RO.v2 e)) (v : Fin (V2.Sound.RO.v2 e i).count → (V2.Sound.RO.v2 e i).Y),
  (∀ (k : Fin (V2.Sound.RO.v2 e i).count), (V2.Sound.RO.v2 e i).draw (x i k) = Option.some (v k)) →
    V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing i x =
      Option.some ((packing i) v)
'V2.Sound.RO.Exchange.Strict.Run.packValue' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.whole : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q) (i : V2.Sound.Test)
  (w : (V2.Sound.IOP.Game D V2.Sound.Record.excluded i).coins),
  V2.Sound.RO.Exchange.Strict.Run.readStream e t pos i ((packing i).symm w) →
    V2.Sound.RO.Exchange.Strict.draw e D packing t pos i fun x => x = w
'V2.Sound.RO.Exchange.Strict.Run.whole' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.RoundOrder : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) → Prop
'V2.Sound.RO.Exchange.Strict.Run.RoundOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.semantic : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q),
  V2.Sound.RO.Exchange.Strict.Run.RoundOrder e D packing →
    ∀ (j : Fin 10) (u : V2.Sound.RO.Digest),
      V2.Sound.RO.Exchange.Strict.Run.probe e t pos V2.Sound.Test.masked j 0 = Option.some u →
        V2.Sound.RO.Exchange.Strict.draw e D packing t pos V2.Sound.Test.masked fun v => v j = V2.Sound.RO.reduce e u
'V2.Sound.RO.Exchange.Strict.Run.semantic' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.finalRound : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (t : V2.Sound.RO.Exchange.Trace) (pos : Fin Q),
  V2.Sound.RO.Exchange.Strict.Run.RoundOrder e D packing →
    ∀ (j : Fin 6) (u : V2.Sound.RO.Digest),
      V2.Sound.RO.Exchange.Strict.Run.probe e t pos V2.Sound.Test.finalRounds j 0 = Option.some u →
        V2.Sound.RO.Exchange.Strict.draw e D packing t pos V2.Sound.Test.finalRounds fun v =>
          v j = V2.Sound.RO.reduce e u
'V2.Sound.RO.Exchange.Strict.Run.finalRound' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.step : V2.ZK.Concrete.Fibre.Poly → MvPolynomial (Fin 21) V2.Sound.M
'V2.ZK.Concrete.Fibre.step' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.basis : Fin 21 → ℕ → ℕ → V2.ZK.Concrete.Fibre.Poly
'V2.ZK.Concrete.Fibre.basis' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.power : ∀ (i : Fin 21) (k : ℕ),
  MvPolynomial.totalDegree (V2.ZK.Concrete.Fibre.step^[k] (MvPolynomial.X i)) ≤ 2 ^ k
'V2.ZK.Concrete.Fibre.power' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.degree : ∀ (i : Fin 21) (j n : ℕ),
  MvPolynomial.totalDegree (V2.ZK.Concrete.Fibre.basis i j n) < 2 ^ n
'V2.ZK.Concrete.Fibre.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.value : ∀ (x : V2.ZK.Concrete.Fibre.Nodes) (i : Fin 21) (j : ℕ),
  (MvPolynomial.eval x) (V2.ZK.Concrete.Fibre.basis i j 8) = V2.ZK.Concrete.line (x i) j 8
'V2.ZK.Concrete.Fibre.value' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.atNodes : V2.ZK.Concrete.Points → V2.ZK.Concrete.Fibre.Nodes → V2.ZK.Concrete.Points
'V2.ZK.Concrete.Fibre.atNodes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.basisEntry : ∀ (i : Fin 21) (j : ℕ),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.line (x i) j 8
'V2.ZK.Concrete.Fibre.basisEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.leafEntry : ∀ (p : V2.ZK.Concrete.Points) (r j : ℕ),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.leaf (V2.ZK.Concrete.Fibre.atNodes p x) r j
'V2.ZK.Concrete.Fibre.leafEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.embedded : ∀ {f : V2.ZK.Concrete.Fibre.Nodes → V2.Sound.M},
  V2.ZK.Concrete.Fibre.Entry f → V2.ZK.Concrete.Fibre.Entry fun x => (Algebra.algebraMap V2.Sound.M V2.Sound.F) (f x)
'V2.ZK.Concrete.Fibre.embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.lifted : ∀ {f : V2.ZK.Concrete.Fibre.Nodes → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Entry f → V2.ZK.Concrete.Fibre.Entry fun x => (Algebra.algebraMap V2.Sound.F V2.Sound.G) (f x)
'V2.ZK.Concrete.Fibre.lifted' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.weightEntry : ∀ (p : V2.ZK.Concrete.Points) (r j : ℕ),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.W (V2.ZK.Concrete.Fibre.atNodes p x) r j
'V2.ZK.Concrete.Fibre.weightEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.dualSame : ∀ (p : V2.ZK.Concrete.Points) (x : V2.ZK.Concrete.Fibre.Nodes) (j : ℕ),
  V2.ZK.Concrete.dualWeight (V2.ZK.Concrete.Fibre.atNodes p x) j = V2.ZK.Concrete.dualWeight p j
'V2.ZK.Concrete.Fibre.dualSame' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.foldedEntry : ∀ (p : V2.ZK.Concrete.Points) (r j : ℕ),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.L (V2.ZK.Concrete.Fibre.atNodes p x) r j
'V2.ZK.Concrete.Fibre.foldedEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.trace : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 119) (j : Fin 221),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.traceMatrix (V2.ZK.Concrete.Fibre.atNodes p x) i j
'V2.ZK.Concrete.Fibre.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.helper : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 254) (j : Fin 817),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.atNodes p x) i j
'V2.ZK.Concrete.Fibre.helper' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.mask : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 92) (j : Fin 744),
  V2.ZK.Concrete.Fibre.Entry fun x => V2.ZK.Concrete.maskW (V2.ZK.Concrete.Fibre.atNodes p x) i j
'V2.ZK.Concrete.Fibre.mask' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.polynomial : ∀ (p : V2.ZK.Concrete.Points) (u : V2.ZK.Concrete.Fibre.Nodes),
  V2.ZK.Honest.Trial.minors (V2.ZK.Concrete.Fibre.atNodes p u) →
    ∃ f,
      f ≠ 0 ∧
        MvPolynomial.totalDegree f ≤ 106845 ∧
          ∀ (x : Fin 21 → V2.Sound.M),
            (MvPolynomial.eval x) f ≠ 0 → V2.ZK.Honest.Trial.minors (V2.ZK.Concrete.Fibre.atNodes p x)
'V2.ZK.Honest.Trial.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.replaceScan : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (y : V2.ZK.Honest.Trial.Lines.Other)
  (v w : V2.ZK.Honest.Trial.ScanWords),
  V2.ZK.Concrete.Fibre.atNodes
      ((fun i => V2.ZK.Honest.Trial.pointsOf e V2.ZK.Honest.Trial.Domain.node (V2.ZK.Honest.Trial.remaining i))
        (V2.ZK.Honest.Trial.Lines.apart.symm (v, y))) =
    V2.ZK.Concrete.Fibre.atNodes
      ((fun i => V2.ZK.Honest.Trial.pointsOf e V2.ZK.Honest.Trial.Domain.node (V2.ZK.Honest.Trial.remaining i))
        (V2.ZK.Honest.Trial.Lines.apart.symm (w, y)))
'V2.ZK.Honest.Trial.replaceScan' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.specialisation : Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
  MvPolynomial (Fin 65) V2.Sound.M → MvPolynomial (Fin 18) V2.Sound.F → MvPolynomial (Fin 18) V2.Sound.F → Prop
'V2.ZK.Honest.Trial.specialisation' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fibre : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (t : MvPolynomial (Fin 65) V2.Sound.M)
  (g b : MvPolynomial (Fin 18) V2.Sound.F),
  V2.ZK.Honest.Trial.specialisation e t g b →
    ∀ (y : V2.ZK.Honest.Trial.Lines.Other),
      ∃ f,
        f ≠ 0 ∧
          MvPolynomial.totalDegree f ≤ 106845 ∧
            ∀ (v : V2.ZK.Honest.Trial.ScanWords),
              V2.ZK.Honest.Trial.residual e t g b (V2.ZK.Honest.Trial.Lines.apart.symm (v, y)) →
                (MvPolynomial.eval (V2.ZK.Honest.Trial.Lines.values v)) f = 0
'V2.ZK.Honest.Trial.fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fromSpecialisation : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : MvPolynomial (Fin 65) V2.Sound.M) (g b : MvPolynomial (Fin 18) V2.Sound.F),
  t ≠ 0 →
    t.totalDegree ≤ 15870 →
      g ≠ 0 →
        g.totalDegree ≤ 47770 →
          b ≠ 0 →
            b.totalDegree ≤ 70386 →
              V2.ZK.Honest.Trial.specialisation e t g b →
                (9387089 / 10000000 <
                    V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
                      V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node) i =
                        Sum.inr (Option.some i)) ∧
                  V2.ZK.yes
                      (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                        (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node))
                        V2.ZK.Honest.noPublication 8 []) <
                    1992 / 10 ^ 13
'V2.ZK.Honest.Trial.fromSpecialisation' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.dualW : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (j : ℕ),
  V2.ZK.Concrete.Fibre.GForm e
    (fun w =>
      (fun w =>
            (Algebra.algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.Fibre.denom (V2.ZK.Concrete.Fibre.point e w)))
          w *
        V2.ZK.Concrete.dualWeight (V2.ZK.Concrete.Fibre.point e w) j)
    3189
'V2.ZK.Concrete.Fibre.dualW' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.dualL : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (j : ℕ),
  V2.ZK.Concrete.Fibre.GForm e
    (fun w =>
      (fun w =>
            (Algebra.algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.Fibre.denom (V2.ZK.Concrete.Fibre.point e w)))
          w *
        V2.ZK.Concrete.dual (V2.ZK.Concrete.Fibre.point e w) j)
    3192
'V2.ZK.Concrete.Fibre.dualL' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.factor : V2.ZK.Concrete.Points → ℕ → V2.Sound.G
'V2.ZK.Concrete.Fibre.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.factorNZ : ∀ (u : V2.ZK.Concrete.Points) (i : ℕ), V2.ZK.Concrete.Fibre.factor u i ≠ 0
'V2.ZK.Concrete.Fibre.factorNZ' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.foldDegree : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  r < 148 → V2.ZK.Concrete.Fibre.GForm e (fun w => V2.ZK.Concrete.L (V2.ZK.Concrete.Fibre.point e w) r j) 6
'V2.ZK.Concrete.Fibre.foldDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.foldLast : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  148 ≤ r →
    V2.ZK.Concrete.Fibre.GForm e
      (fun w =>
        (fun w =>
              (Algebra.algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.Fibre.denom (V2.ZK.Concrete.Fibre.point e w)))
            w *
          V2.ZK.Concrete.L (V2.ZK.Concrete.Fibre.point e w) r j)
      3195
'V2.ZK.Concrete.Fibre.foldLast' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.hdeg : Fin 254 → ℕ
'V2.ZK.Concrete.Fibre.hdeg' does not depend on any axioms
V2.ZK.Concrete.Fibre.helperEntry : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 254) (j : Fin 817),
  V2.ZK.Concrete.Fibre.GForm e
    (fun w =>
      V2.ZK.Concrete.Fibre.factor (V2.ZK.Concrete.Fibre.point e w) ↑i *
        V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.point e w) i j)
    (V2.ZK.Concrete.Fibre.hdeg i)
'V2.ZK.Concrete.Fibre.helperEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group : Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group' does not depend on any axioms
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.countGroups : Fintype.card
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group =
  200
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.countGroups' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group →
  Fin V2.ZK.Hybrid.internal
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField : V2.Sound.RO.Exchange.Bytes →
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group → V2.Sound.RO.Digest
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.checkWord : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group →
  Fin V2.ZK.Hybrid.internal
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.checkWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.concealed : ∀
  (g : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position g) =
    Bool.true
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.concealed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classify : ∀
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input) (k : V2.Sound.RO.Exchange.Bytes),
  ¬V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.savedSlot
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address i) →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.kind i ≠ 4 →
      ∃ g,
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceAt f i =
            V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position g ∧
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fieldAt f k i =
            V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField k g
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Payload →
      (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
        V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix V2.ZK.Hybrid.internal
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.protectedKey : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (w : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin V2.ZK.Hybrid.internal)
  (k : V2.Sound.RO.Exchange.Bytes),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart p d b f).input i w = Option.some k →
    ∃ j,
      w (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position j) =
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField k j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.protectedKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.separated : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (w : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective w →
    ∀ (i j : Fin V2.ZK.Hybrid.internal) (k : V2.Sound.RO.Exchange.Bytes),
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart p d b f).input i w = Option.some k →
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart p d b f).input j w = Option.some k → i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Concrete.Fibre.helperBudget : ∀ (r : Fin 209 → Fin 254),
  Function.Injective r → ∑ i, V2.ZK.Concrete.Fibre.hdeg (r i) ≤ 54176
'V2.ZK.Concrete.Fibre.helperBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.helperPolynomial : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Concrete.Fibre.Inputs),
  V2.ZK.Concrete.Fibre.good e w →
    V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.point e w)) 209 →
      ∃ b,
        b ≠ 0 ∧
          b.totalDegree ≤ 54176 ∧
            ∀ (u : V2.ZK.Concrete.Fibre.Inputs),
              V2.ZK.Concrete.Fibre.good e u →
                (MvPolynomial.eval (V2.ZK.Concrete.Fibre.draw e u)) b ≠ 0 →
                  V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.point e u)) 209
'V2.ZK.Concrete.Fibre.helperPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.GForm : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → (V2.ZK.Concrete.Fibre.Inputs → V2.Sound.G) → ℕ → Prop
'V2.ZK.Concrete.Fibre.GForm' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.const : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ} (z : V2.Sound.G),
  V2.ZK.Concrete.Fibre.GForm e (fun x => z) a
'V2.ZK.Concrete.Fibre.GForm.const' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.mono : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.G},
  V2.ZK.Concrete.Fibre.GForm e f a → a ≤ b → V2.ZK.Concrete.Fibre.GForm e f b
'V2.ZK.Concrete.Fibre.GForm.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.add : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f g : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.G},
  V2.ZK.Concrete.Fibre.GForm e f a →
    V2.ZK.Concrete.Fibre.GForm e g b → V2.ZK.Concrete.Fibre.GForm e (fun x => f x + g x) (Max.max a b)
'V2.ZK.Concrete.Fibre.GForm.add' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.mul : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f g : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.G},
  V2.ZK.Concrete.Fibre.GForm e f a →
    V2.ZK.Concrete.Fibre.GForm e g b → V2.ZK.Concrete.Fibre.GForm e (fun x => f x * g x) (a + b)
'V2.ZK.Concrete.Fibre.GForm.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.pow : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ}
  {f : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.G},
  V2.ZK.Concrete.Fibre.GForm e f a → ∀ (j : ℕ), V2.ZK.Concrete.Fibre.GForm e (fun x => f x ^ j) (j * a)
'V2.ZK.Concrete.Fibre.GForm.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.GForm.sum : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ} {I : Type} [inst : Fintype I]
  (u : V2.ZK.Concrete.Fibre.Inputs → I → V2.Sound.G),
  (∀ (i : I), V2.ZK.Concrete.Fibre.GForm e (fun w => u w i) a) → V2.ZK.Concrete.Fibre.GForm e (fun w => ∑ i, u w i) a
'V2.ZK.Concrete.Fibre.GForm.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.liftEval : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] (φ : K →+* E)
  (p : MvPolynomial (Fin 18) K) (x : Fin 18 → K),
  (MvPolynomial.eval (⇑φ ∘ x)) ((MvPolynomial.map φ) p) = φ ((MvPolynomial.eval x) p)
'V2.ZK.Concrete.Fibre.liftEval' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.baseChange : ∀ {a : ℕ} {K E A : Type} [inst : Field K] [inst_1 : Field E] (φ : K →+* E)
  (x : A → Fin 18 → K) (ok : A → Prop) (z : A → K),
  (∃ p, p.totalDegree ≤ a ∧ ∀ (w : A), ok w → (MvPolynomial.eval (x w)) p = z w) →
    ∃ p, p.totalDegree ≤ a ∧ ∀ (w : A), ok w → (MvPolynomial.eval (⇑φ ∘ x w)) p = φ (z w)
'V2.ZK.Concrete.Fibre.baseChange' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.extend : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ}
  {z : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e z a →
    V2.ZK.Concrete.Fibre.GForm e (fun x => (Algebra.algebraMap V2.Sound.F V2.Sound.G) (z x)) a
'V2.ZK.Concrete.Fibre.Form.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.denom : V2.ZK.Concrete.Points → V2.Sound.F
'V2.ZK.Concrete.Fibre.denom' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.denomNZ : ∀ (u : V2.ZK.Concrete.Points), V2.ZK.Concrete.Fibre.denom u ≠ 0
'V2.ZK.Concrete.Fibre.denomNZ' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.scaleForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (k : ℕ),
  V2.ZK.Concrete.Fibre.Form e (fun w => V2.ZK.Concrete.Fibre.scale (V2.ZK.Concrete.Fibre.point e w) k) 1024
'V2.ZK.Concrete.Fibre.scaleForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.uniformW : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (k j : ℕ),
  k < 8 →
    V2.ZK.Concrete.Fibre.Form e
      (fun w =>
        V2.ZK.Concrete.Fibre.denom (V2.ZK.Concrete.Fibre.point e w) *
          V2.ZK.Concrete.W (V2.ZK.Concrete.Fibre.point e w) k j)
      3182
'V2.ZK.Concrete.Fibre.uniformW' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.kappaForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Concrete.Fibre.Form e (fun w => (V2.ZK.Concrete.Fibre.point e w).kappa) 1
'V2.ZK.Concrete.Fibre.kappaForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.pairForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (j l : Fin 18),
  V2.ZK.Concrete.Fibre.GForm e
    (fun w =>
      (Algebra.algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.Fibre.draw e w j) +
        AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F) *
          (Algebra.algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.Fibre.draw e w l))
    1
'V2.ZK.Concrete.Fibre.pairForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.alphaForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Concrete.Fibre.GForm e (fun w => (V2.ZK.Concrete.Fibre.point e w).alpha) 1
'V2.ZK.Concrete.Fibre.alphaForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.betaForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Concrete.Fibre.GForm e (fun w => (V2.ZK.Concrete.Fibre.point e w).beta) 1
'V2.ZK.Concrete.Fibre.betaForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.deg : Fin 92 → ℕ
'V2.ZK.Concrete.Fibre.deg' does not depend on any axioms
V2.ZK.Concrete.Fibre.scale : V2.ZK.Concrete.Points → ℕ → V2.Sound.F
'V2.ZK.Concrete.Fibre.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.scaleNZ : ∀ (p : V2.ZK.Concrete.Points) (r : ℕ), V2.ZK.Concrete.Fibre.scale p r ≠ 0
'V2.ZK.Concrete.Fibre.scaleNZ' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.wEntry : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 92) (j : ℕ),
  V2.ZK.Concrete.Fibre.Form e
    (fun w =>
      V2.ZK.Concrete.Fibre.scale (V2.ZK.Concrete.Fibre.point e w) ↑i *
        V2.ZK.Concrete.W (V2.ZK.Concrete.Fibre.point e w) (↑i) j)
    (V2.ZK.Concrete.Fibre.deg i)
'V2.ZK.Concrete.Fibre.wEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.budget : ∀ (rows : Fin 91 → Fin 92),
  Function.Injective rows → ∑ i, V2.ZK.Concrete.Fibre.deg (rows i) ≤ 8192
'V2.ZK.Concrete.Fibre.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.maskPolynomial : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Concrete.Fibre.Inputs),
  V2.ZK.Concrete.Fibre.good e w →
    V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.maskW (V2.ZK.Concrete.Fibre.point e w)) 91 →
      ∃ b,
        b ≠ 0 ∧
          b.totalDegree ≤ 8192 ∧
            ∀ (u : V2.ZK.Concrete.Fibre.Inputs),
              V2.ZK.Concrete.Fibre.good e u →
                (MvPolynomial.eval (V2.ZK.Concrete.Fibre.draw e u)) b ≠ 0 →
                  V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.maskW (V2.ZK.Concrete.Fibre.point e u)) 91
'V2.ZK.Concrete.Fibre.maskPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.path : ℕ → ℕ → List Bool
'V2.Sound.RO.Exchange.Strict.Run.path' depends on axioms: [propext]
V2.Sound.RO.Exchange.Strict.Run.Locations : Type
'V2.Sound.RO.Exchange.Strict.Run.Locations' does not depend on any axioms
V2.Sound.RO.Exchange.Strict.Run.Layers : Type
'V2.Sound.RO.Exchange.Strict.Run.Layers' depends on axioms: [propext]
V2.Sound.RO.Exchange.Strict.Run.active : V2.Sound.RO.Exchange.Strict.Run.Locations → ℕ → Finset ℕ
'V2.Sound.RO.Exchange.Strict.Run.active' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.sibling : ℕ → ℕ
'V2.Sound.RO.Exchange.Strict.Run.sibling' does not depend on any axioms
V2.Sound.RO.Exchange.Strict.Run.siblings : V2.Sound.RO.Exchange.Strict.Run.Locations →
  V2.Sound.RO.Exchange.Strict.Run.Layers → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.siblings' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.area : V2.Sound.RO.Exchange.Bytes → ℕ → ℕ → V2.Sound.RO.Exchange.Bytes → Prop
'V2.Sound.RO.Exchange.Strict.Run.area' does not depend on any axioms
V2.Sound.RO.Exchange.Strict.Run.Merge : V2.Sound.RO.Exchange.Trace →
  V2.Sound.RO.Exchange.Strict.Run.Locations →
    (Fin 21 → V2.Sound.RO.Exchange.Bytes) → V2.Sound.RO.Digest → V2.Sound.RO.Exchange.Strict.Run.Layers → Prop
'V2.Sound.RO.Exchange.Strict.Run.Merge' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.ascend : ∀ {t : V2.Sound.RO.Exchange.Trace}
  {u : V2.Sound.RO.Exchange.Strict.Run.Locations} {data : Fin 21 → V2.Sound.RO.Exchange.Bytes}
  {root : V2.Sound.RO.Digest} {a : V2.Sound.RO.Exchange.Strict.Run.Layers},
  V2.Sound.RO.Exchange.Strict.Run.Merge t u data root a →
    ∀ (j : Fin 21),
      ∀ n ≤ 21,
        V2.Sound.RO.Exchange.Checked t (a n (u j / 2 ^ n)) (V2.Sound.RO.Exchange.Strict.Run.path (u j) n) (data j)
'V2.Sound.RO.Exchange.Strict.Run.ascend' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.authenticate : ∀ {t : V2.Sound.RO.Exchange.Trace}
  {u : V2.Sound.RO.Exchange.Strict.Run.Locations} {data : Fin 21 → V2.Sound.RO.Exchange.Bytes}
  {root : V2.Sound.RO.Digest} {a : V2.Sound.RO.Exchange.Strict.Run.Layers},
  V2.Sound.RO.Exchange.Strict.Run.Merge t u data root a →
    ∀ (j : Fin 21), V2.Sound.RO.Exchange.Checked t root (V2.Sound.RO.Exchange.Strict.Run.path (u j) 21) (data j)
'V2.Sound.RO.Exchange.Strict.Run.authenticate' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.divisor : V2.Sound.Line₁ → Fin 5 → V2.Sound.M
'V2.Sound.RO.Exchange.Strict.Run.divisor' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.hint : V2.Sound.RO.Exchange.Bytes → Fin 21 → Fin 5 → ℕ
'V2.Sound.RO.Exchange.Strict.Run.hint' depends on axioms: [propext]
V2.Sound.RO.Exchange.Strict.Run.hints : V2.Sound.RO.Exchange.Bytes → (Fin 21 → V2.Sound.Line₁) → Prop
'V2.Sound.RO.Exchange.Strict.Run.hints' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.inverse : ∀ {x : V2.Sound.RO.Exchange.Bytes} {is : Fin 21 → V2.Sound.Line₁},
  V2.Sound.RO.Exchange.Strict.Run.hints x is →
    ∀ (j : Fin 21) (k : Fin 5),
      V2.Sound.RO.Exchange.Strict.Run.divisor (is j) k ≠ 0 ∧
        V2.Sound.RO.Exchange.Strict.Run.hint x j k = ZMod.val (V2.Sound.RO.Exchange.Strict.Run.divisor (is j) k)⁻¹
'V2.Sound.RO.Exchange.Strict.Run.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.loss : ℝ
'V2.ZK.Campaign.Seeded.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.limit : ℕ → ℕ → ℕ → ℕ → ℕ
'V2.ZK.Campaign.Seeded.limit' depends on axioms: [propext]
V2.ZK.Campaign.Seeded.total : ℕ → ℕ → ℕ → ℕ → ℝ
'V2.ZK.Campaign.Seeded.total' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.floorValue : V2.ZK.Campaign.Seeded.loss =
  8 * (3 / 2 ^ 256 + 29595 / 2 ^ 496) + 24576 * (381116250383543610507298442165971595567872 / 2 ^ 256) ^ 2 +
    2176 * (2535301206359416914826800145153 / 2 ^ 256)
'V2.ZK.Campaign.Seeded.floorValue' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.monotone : ∀ (q k p : ℕ), Monotone fun n => V2.ZK.Campaign.Seeded.total n q k p
'V2.ZK.Campaign.Seeded.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.evaluation : V2.ZK.Campaign.Seeded.total (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) =
  1221920743741236125604462089850233627836313334777799044657396127057494009939076048059147396983787489976219 /
    24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392
'V2.ZK.Campaign.Seeded.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.boundary : V2.ZK.Campaign.Seeded.total 61504 (2 ^ 96) (2 ^ 20) (2 ^ 20) < V2.ZK.dy 128 ∧
  V2.ZK.dy 128 < V2.ZK.Campaign.Seeded.total 61505 (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    V2.ZK.Campaign.Seeded.total 61504 (2 ^ 96) 0 0 < V2.ZK.dy 128 ∧
      V2.ZK.dy 128 < V2.ZK.Campaign.Seeded.total 61505 (2 ^ 96) 0 0 ∧
        61680 * V2.ZK.Campaign.Seeded.loss < V2.ZK.dy 128 ∧ V2.ZK.dy 128 < 61681 * V2.ZK.Campaign.Seeded.loss
'V2.ZK.Campaign.Seeded.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.largest : ∀ (n : ℕ),
  V2.ZK.Campaign.Seeded.total n (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ V2.ZK.dy 128 ↔ n ≤ 61504
'V2.ZK.Campaign.Seeded.largest' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.oracleOnly : 2 ^ 20 *
      V2.ZK.Hybrid.Lazy.Secret.cost V2.ZK.Hybrid.internal 200
        (V2.ZK.Campaign.Seeded.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)) V2.Sound.RO.radix <
    V2.ZK.dy 132 ∧
  V2.ZK.dy 124 < 2 ^ 20 * V2.ZK.Campaign.Seeded.loss
'V2.ZK.Campaign.Seeded.oracleOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.replay : {Q : ℕ} →
  Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.Sound.RO.Exchange.Trace → List (Fin Q) → Prop
'V2.Sound.RO.Exchange.Strict.Run.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.prefixReplay : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : V2.Sound.RO.Exchange.Trace) (l r : List (Fin Q)),
  V2.Sound.RO.Exchange.Strict.Run.replay e t (l ++ r) → V2.Sound.RO.Exchange.Strict.Run.replay e t r
'V2.Sound.RO.Exchange.Strict.Run.prefixReplay' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.links : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (t : V2.Sound.RO.Exchange.Trace) (i : Fin Q) (path : List (Fin Q)),
  V2.Sound.RO.Exchange.Strict.Run.replay e t (i :: path) →
    V2.Sound.RO.Exchange.Strict.chain e t (V2.Sound.RO.Exchange.Strict.key t i) path
'V2.Sound.RO.Exchange.Strict.Run.links' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.descending : {Q : ℕ} → V2.Sound.RO.Exchange.Trace → Fin Q → Fin Q → Prop
'V2.Sound.RO.Exchange.Strict.Run.descending' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Ledger : {Q : ℕ} →
  Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
    V2.Sound.RO.Exchange.Trace → V2.Sound.RO.Exchange.Strict.Script Q → List (Fin Q) → Prop
'V2.Sound.RO.Exchange.Strict.Run.Ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.frame : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {b : V2.Sound.RO.Exchange.Strict.Script Q} {l : List (Fin Q)},
  V2.Sound.RO.Exchange.Strict.Run.Ledger e t b l →
    ∀ (i : V2.Sound.Test),
      ∀ k < V2.Sound.RO.Exchange.Strict.Sequential.arity i, V2.Sound.RO.Exchange.Strict.framedAt e t (b i k) i k
'V2.Sound.RO.Exchange.Strict.Run.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.priorPath : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {b : V2.Sound.RO.Exchange.Strict.Script Q} {l : List (Fin Q)},
  V2.Sound.RO.Exchange.Strict.Run.Ledger e t b l →
    ∀ (i : V2.Sound.Test),
      ∀ k < V2.Sound.RO.Exchange.Strict.Sequential.arity i,
        ∀ (j : V2.Sound.Test),
          ∀ n < V2.Sound.RO.Exchange.Strict.Sequential.arity j,
            V2.Sound.RO.Exchange.Strict.Sequential.prior i k j n ∨ i = j ∧ k = n →
              List.find?
                  (fun z => V2.Sound.RO.Exchange.Strict.Sequential.label j n (V2.Sound.RO.Exchange.Strict.key t z)) l =
                List.find?
                  (fun z => V2.Sound.RO.Exchange.Strict.Sequential.label j n (V2.Sound.RO.Exchange.Strict.key t z))
                  ((b i k).pos :: (b i k).path)
'V2.Sound.RO.Exchange.Strict.Run.priorPath' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.inOrder : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {b : V2.Sound.RO.Exchange.Strict.Script Q} {l : List (Fin Q)},
  V2.Sound.RO.Exchange.Strict.Run.Ledger e t b l → V2.Sound.RO.Exchange.Strict.Sequential.ordered t b
'V2.Sound.RO.Exchange.Strict.Run.inOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.precedesZero : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {b : V2.Sound.RO.Exchange.Strict.Script Q} {l : List (Fin Q)},
  V2.Sound.RO.Exchange.Strict.Run.Ledger e t b l →
    ∀ (i j : V2.Sound.Test),
      j.ctorIdx < i.ctorIdx → V2.Sound.RO.Exchange.Strict.select t j (b i 0).path = Option.some (b j 0).pos
'V2.Sound.RO.Exchange.Strict.Run.precedesZero' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.simulatedCall : {Z : Type} →
  Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
    (List V2.ZK.Honest.Reason →
        V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z) →
      (List V2.ZK.Honest.Reason → Bool → Z) → (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → Z) → PMF Z
'V2.ZK.Campaign.Seeded.simulatedCall' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.law : ∀ {Z : Type} (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (frames : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z)
  (view : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → Z) (digest : V2.Sound.RO.Digest),
  V2.ZK.Close
    (PMF.map
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.batch p digest b frames
          (V2.ZK.Campaign.observe e s D f v encode error failure) view ⋯).emit
      (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords))
    (V2.ZK.Campaign.Seeded.simulatedCall e encode error view) V2.ZK.Campaign.Seeded.loss
'V2.ZK.Campaign.Seeded.law' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Campaign.Seeded.Play : Type → Type → ℕ → ℕ → Type
'V2.ZK.Campaign.Seeded.Play' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.payment : {Z View : Type} →
  {n q : ℕ} →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
      V2.ZK.Hybrid.Lazy.Forest.Payload →
        (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
            (s : V2.Sound.IOP.Payment.Statement) →
              (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
                V2.ZK.Honest.Trial.Family s D →
                  V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D) →
                    (List V2.ZK.Honest.Reason →
                        V2.ZK.Honest.Trial.Pool →
                          V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z) →
                      (List V2.ZK.Honest.Reason → Bool → Z) →
                        (List V2.ZK.Honest.Reason → Z) →
                          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → Z) →
                            (Z → V2.ZK.Campaign.Seeded.Play Z View n q) →
                              V2.ZK.Campaign.Seeded.Play Z View (n + 1) (q + 1)
'V2.ZK.Campaign.Seeded.payment' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.Seeded.campaign : ∀ {Z View : Type} {n q : ℕ} (k p r : ℕ) (t : V2.ZK.Campaign.Seeded.Play Z View n r)
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix 0),
  r ≤ q + 1369 * k + 2 ^ 28 * p + (2 ^ 28 - V2.ZK.Hybrid.internal) * n →
    V2.ZK.Close (V2.ZK.Hybrid.Lazy.Secret.real [] t h) (V2.ZK.Hybrid.Lazy.Secret.simulation t h.base)
      (V2.ZK.Campaign.Seeded.total n q k p)
'V2.ZK.Campaign.Seeded.campaign' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.Lines.reorder : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (x : V2.ZK.Honest.Trial.Pool)
  (q : V2.Sound.RO.Picked V2.Sound.Line₁),
  V2.Sound.RO.chooseSet x.1.2 = Option.some q →
    ∃ π,
      ∀ (j : Fin 21),
        V2.ZK.Honest.Trial.Lines.nodes x j =
          (V2.ZK.Honest.Trial.pointsOf e V2.ZK.Honest.Trial.Domain.node (V2.ZK.Honest.Trial.remaining x)).node (π j)
'V2.ZK.Honest.Trial.Lines.reorder' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.lane : Equiv.Perm (Fin 21) → ℕ → ℕ
'V2.ZK.Concrete.Fibre.lane' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.bounds : ∀ (π : Equiv.Perm (Fin 21)) (n : ℕ),
  V2.ZK.Concrete.Fibre.lane π n < 84 ∧
    V2.ZK.Concrete.Fibre.lane π n % 4 = n % 4 ∧ ⟨V2.ZK.Concrete.Fibre.lane π n / 4 % 21, ⋯⟩ = π ⟨n / 4 % 21, ⋯⟩
'V2.ZK.Concrete.Fibre.bounds' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.moveLeaf : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points) (r j : ℕ),
  V2.ZK.Concrete.leaf (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) r j =
    V2.ZK.Concrete.leaf p (V2.ZK.Concrete.Fibre.lane π r) j
'V2.ZK.Concrete.Fibre.moveLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.shift : Equiv.Perm (Fin 21) → ℕ → ℕ → ℕ
'V2.ZK.Concrete.Fibre.shift' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.moveTrace : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points) (i : Fin 119) (j : ℕ),
  V2.ZK.Concrete.baseEntry (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) (↑i) j =
    V2.ZK.Concrete.baseEntry p (V2.ZK.Concrete.Fibre.shift π 35 ↑i) j
'V2.ZK.Concrete.Fibre.moveTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.moveW : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points) (i j : ℕ),
  i < 92 →
    V2.ZK.Concrete.W (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) i j =
      V2.ZK.Concrete.W p (V2.ZK.Concrete.Fibre.shift π 8 i) j
'V2.ZK.Concrete.Fibre.moveW' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.moveL : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points) (i j : ℕ),
  V2.ZK.Concrete.L (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) i j =
    V2.ZK.Concrete.L p (V2.ZK.Concrete.Fibre.shift π 64 i) j
'V2.ZK.Concrete.Fibre.moveL' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.rowBound : ∀ (π : Equiv.Perm (Fin 21)) (a i n : ℕ),
  a + 84 ≤ n → i < n → V2.ZK.Concrete.Fibre.shift π a i < n
'V2.ZK.Concrete.Fibre.rowBound' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.reindexH : Equiv.Perm (Fin 21) → Fin 254 → Fin 254
'V2.ZK.Concrete.Fibre.reindexH' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.moveHelper : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points) (i : Fin 254) (j : Fin 817),
  V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) i j =
    V2.ZK.Concrete.helperMatrix p (V2.ZK.Concrete.Fibre.reindexH π i) j
'V2.ZK.Concrete.Fibre.moveHelper' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.moveMinor : ∀ {K : Type} [inst : Field K] {n m r : ℕ} {A B : Matrix (Fin n) (Fin m) K}
  (u : Fin n → Fin n),
  (∀ (i : Fin n) (j : Fin m), A i j = B (u i) j) →
    V2.ZK.Concrete.Dependence.Minor A r → V2.ZK.Concrete.Dependence.Minor B r
'V2.ZK.Concrete.Fibre.moveMinor' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.transfer : ∀ (π : Equiv.Perm (Fin 21)) (p : V2.ZK.Concrete.Points),
  V2.ZK.Honest.Trial.minors (V2.ZK.Concrete.Fibre.atNodes p (p.node ∘ ⇑π)) → V2.ZK.Honest.Trial.minors p
'V2.ZK.Concrete.Fibre.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Partial.outside : {X Y : Type} →
  (s : Finset Y) → (X → Y) → (n : ℕ) → (Fin n → Option X) → Option (V2.Sound.Outside s)
'V2.Sound.RO.Exchange.Partial.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Partial.outside_ok : ∀ {X Y : Type} (s : Finset Y) (f : X → Y) (n : ℕ) (x : Fin n → Option X)
  (y : Fin n → X),
  (∀ (i : Fin n) (v : X), x i = Option.some v → v = y i) →
    ∀ (a : V2.Sound.Outside s),
      V2.Sound.RO.Exchange.Partial.outside s f n x = Option.some a → V2.Sound.RO.outsideDraw s f n y = Option.some a
'V2.Sound.RO.Exchange.Partial.outside_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Partial.scan : {J : Type} → (n : ℕ) → (Fin n → Option J) → Finset J → Option (Finset J)
'V2.Sound.RO.Exchange.Partial.scan' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Partial.scan_ok : ∀ {J : Type} (n : ℕ) (x : Fin n → Option J) (y : Fin n → J),
  (∀ (i : Fin n) (v : J), x i = Option.some v → v = y i) →
    ∀ (s a : Finset J), V2.Sound.RO.Exchange.Partial.scan n x s = Option.some a → V2.Sound.RO.collect n y s = a
'V2.Sound.RO.Exchange.Partial.scan_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Partial.unpack : (Fin 8 → Option V2.Sound.RO.Digest) → Fin 64 → Option V2.Sound.Line₁
'V2.Sound.RO.Exchange.Partial.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Partial.unpack_ok : ∀ (x : Fin 8 → Option V2.Sound.RO.Digest) (y : Fin 64 → V2.Sound.Line₁)
  (d : Fin 64 → Fin 2048),
  (∀ (i : Fin 8) (v : V2.Sound.RO.Digest), x i = Option.some v → v = V2.Sound.RO.Exchange.scanWords (y, d) i) →
    ∀ (i : Fin 64) (v : V2.Sound.Line₁), V2.Sound.RO.Exchange.Partial.unpack x i = Option.some v → v = y i
'V2.Sound.RO.Exchange.Partial.unpack_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Base.Products : {K : Type} → [Field K] → {m n : ℕ} → Matrix (Fin m) (Fin n) K → ℕ → Type
'V2.ZK.Concrete.Fibre.Base.Products' depends on axioms: [propext, Quot.sound]
@V2.ZK.Concrete.Fibre.Base.certified : ∀ {K : Type} [inst : Field K] {m n r : ℕ} {A : Matrix (Fin m) (Fin n) K}
  (c : V2.ZK.Concrete.Fibre.Base.Products A r), (A.submatrix c.rows c.columns).det ≠ 0
'V2.ZK.Concrete.Fibre.Base.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.products : ∀ (x : V2.ZK.Concrete.Fibre.Base.Vec)
  (t : V2.ZK.Concrete.Fibre.Base.Products (V2.ZK.Concrete.Fibre.Base.matrix (V2.ZK.Concrete.Fibre.Base.sample x)) 119),
  t.rows = id →
    ∀
      (g :
        V2.ZK.Concrete.Fibre.Base.Products
          (V2.ZK.Concrete.helperMatrix (V2.ZK.Concrete.Fibre.artificial V2.ZK.Honest.Trial.test)) 209)
      (b :
        V2.ZK.Concrete.Fibre.Base.Products
          (V2.ZK.Concrete.maskW (V2.ZK.Concrete.Fibre.artificial V2.ZK.Honest.Trial.test)) 91),
      V2.ZK.Concrete.Fibre.Base.passesTrace ∧ V2.ZK.Honest.Trial.passes
'V2.ZK.Concrete.Fibre.Base.products' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Nodes : Type
'V2.ZK.Concrete.Fibre.Nodes' depends on axioms: [propext]
V2.ZK.Concrete.Fibre.Poly : Type
'V2.ZK.Concrete.Fibre.Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Entry : {K : Type} →
  [inst : Field K] → [Algebra V2.Sound.M K] → (V2.ZK.Concrete.Fibre.Nodes → K) → Prop
'V2.ZK.Concrete.Fibre.Entry' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.constant : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra V2.Sound.M K] (z : K),
  V2.ZK.Concrete.Fibre.Entry fun x => z
'V2.ZK.Concrete.Fibre.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.projectDet : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra V2.Sound.M K] {r : ℕ}
  (A : V2.ZK.Concrete.Fibre.Nodes → Matrix (Fin r) (Fin r) K),
  (∀ (i j : Fin r), V2.ZK.Concrete.Fibre.Entry fun x => A x i j) →
    ∀ (L : K →ₗ[V2.Sound.M] V2.Sound.M),
      ∃ g, MvPolynomial.totalDegree g ≤ r * 255 ∧ ∀ (x : Fin 21 → V2.Sound.M), (MvPolynomial.eval x) g = L (A x).det
'V2.ZK.Concrete.Fibre.projectDet' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.witness : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra V2.Sound.M K] {n m r : ℕ}
  (A : V2.ZK.Concrete.Fibre.Nodes → Matrix (Fin n) (Fin m) K),
  (∀ (i : Fin n) (j : Fin m), V2.ZK.Concrete.Fibre.Entry fun x => A x i j) →
    ∀ (u : V2.ZK.Concrete.Fibre.Nodes),
      V2.ZK.Concrete.Dependence.Minor (A u) r →
        ∃ g,
          g ≠ 0 ∧
            MvPolynomial.totalDegree g ≤ r * 255 ∧
              ∀ (x : Fin 21 → V2.Sound.M), (MvPolynomial.eval x) g ≠ 0 → V2.ZK.Concrete.Dependence.Minor (A x) r
'V2.ZK.Concrete.Fibre.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Envelope : Type
'V2.Sound.RO.Exchange.Strict.Run.Envelope' depends on axioms: [propext]
V2.Sound.RO.Exchange.Strict.Run.addr : V2.Sound.IOP.Payment.Address → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.addr' does not depend on any axioms
V2.Sound.RO.Exchange.Strict.Run.u64 : ℕ → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.u64' depends on axioms: [propext]
@V2.Sound.RO.Exchange.Strict.Run.encodeWords : {n : ℕ} → (Fin n → V2.Sound.M) → List UInt8
'V2.Sound.RO.Exchange.Strict.Run.encodeWords' depends on axioms: [propext]
@V2.Sound.RO.Exchange.Strict.Run.encodedLength : ∀ {n : ℕ} (a : Fin n → V2.Sound.M),
  (V2.Sound.RO.Exchange.Strict.Run.encodeWords a).length = n * 4
'V2.Sound.RO.Exchange.Strict.Run.encodedLength' depends on axioms: [propext, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.state : ℕ →
  V2.Sound.IOP.Payment.Digest → (ℕ → V2.Sound.IOP.Payment.Digest) → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.state' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.payment : V2.Sound.IOP.Payment.Public →
  V2.Sound.RO.Exchange.Strict.Run.Envelope → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.payment' depends on axioms: [propext]
V2.Sound.RO.Exchange.Strict.Run.publicBytes : V2.Sound.IOP.Payment.Public →
  V2.Sound.RO.Exchange.Strict.Run.Envelope → V2.Sound.RO.Exchange.Bytes
'V2.Sound.RO.Exchange.Strict.Run.publicBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.sizes : ∀ (u : V2.Sound.IOP.Payment.Public)
  (v : V2.Sound.RO.Exchange.Strict.Run.Envelope),
  List.length (V2.Sound.RO.Exchange.Strict.Run.payment u v) = 316 ∧
    List.length (V2.Sound.RO.Exchange.Strict.Run.publicBytes u v) = 2037
'V2.Sound.RO.Exchange.Strict.Run.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fixedNodes : V2.ZK.Concrete.Fibre.Nodes
'V2.ZK.Honest.Trial.fixedNodes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.circleOK : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Honest.Trial.Pool → Prop
'V2.ZK.Honest.Trial.circleOK' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fixedPoints : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Honest.Trial.Pool → V2.ZK.Concrete.Points
'V2.ZK.Honest.Trial.fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.TraceData : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → Type
'V2.ZK.Honest.Trial.TraceData' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.HelperData : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → Type
'V2.ZK.Honest.Trial.HelperData' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.MaskData : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → Type
'V2.ZK.Honest.Trial.MaskData' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.certificates : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (T : V2.ZK.Honest.Trial.TraceData e)
  (H : V2.ZK.Honest.Trial.HelperData e) (B : V2.ZK.Honest.Trial.MaskData e),
  ∃ t g b,
    t ≠ 0 ∧
      t.totalDegree ≤ 15870 ∧
        g ≠ 0 ∧ g.totalDegree ≤ 47770 ∧ b ≠ 0 ∧ b.totalDegree ≤ 70386 ∧ V2.ZK.Honest.Trial.specialisation e t g b
'V2.ZK.Honest.Trial.certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fromRows : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (T : V2.ZK.Honest.Trial.TraceData e)
  (H : V2.ZK.Honest.Trial.HelperData e) (B : V2.ZK.Honest.Trial.MaskData e),
  (9387089 / 10000000 <
      V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
        V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node) i = Sum.inr (Option.some i)) ∧
    V2.ZK.yes
        (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
          (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node)) V2.ZK.Honest.noPublication 8
          []) <
      1992 / 10 ^ 13
'V2.ZK.Honest.Trial.fromRows' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.finalWords : ∀ {Q : ℕ} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (t : V2.Sound.RO.Exchange.Trace) (a : V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q)
  (x claims pub : V2.Sound.RO.Exchange.Bytes) (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (z : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.Strict.Sequential.parseProof t a.script x claims stops pub = Option.some z →
    V2.Sound.RO.Exchange.Payload.parseFinal
        (List.drop 38 (V2.Sound.RO.Exchange.Strict.input t (a.script V2.Sound.Test.queries 0).pos)) =
      Option.some (V2.Sound.RO.Exchange.Strict.Sequential.claim D layout t a).messages.final
'V2.Sound.RO.Exchange.Strict.Run.finalWords' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Execution : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
        V2.Sound.RO.Exchange.Trace → V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q → Prop
'V2.Sound.RO.Exchange.Strict.Run.Execution' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.read : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (t : V2.Sound.RO.Exchange.Trace) (a : V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q),
  V2.Sound.RO.Exchange.Strict.Run.RoundOrder e D packing →
    V2.Sound.RO.Exchange.Strict.Run.Execution e D packing t a →
      ∀ (x claims pub : V2.Sound.RO.Exchange.Bytes) (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
        (z : V2.Sound.RO.Digest),
        V2.Sound.RO.Exchange.Strict.Sequential.parseProof t a.script x claims stops pub = Option.some z →
          V2.Sound.RO.Exchange.Strict.Read e D packing t (V2.Sound.RO.Exchange.Strict.Sequential.claim D layout t a) ∧
            V2.Sound.RO.Exchange.Strict.Sequential.ordered t a.script
'V2.Sound.RO.Exchange.Strict.Run.read' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.compareSaved : ∀ {K S V : Type} {U m a q : ℕ} [NeZero U] (h : V2.ZK.Hybrid.Lazy.History K U a)
  (pg : V2.ZK.Hybrid.Lazy.Program K U m) (s : V2.ZK.Hybrid.Lazy.Session K S V U m q) (x : V2.ZK.Hybrid.Labels m U)
  (v : V2.ZK.Hybrid.Visible m U),
  v = V2.ZK.Hybrid.Lazy.visible s x →
    V2.ZK.Hybrid.Lazy.Fresh h pg x →
      (∀ (k : K) (y : Fin U), s.saved v k = Option.some y → ∃ i, pg.input i x = Option.some k ∧ x i = y) →
        (∀ (j : Fin q),
            s.saved v (V2.ZK.Hybrid.Lazy.query h s v j) = Option.none →
              ∀ (i : Fin m), pg.input i x ≠ Option.some (V2.ZK.Hybrid.Lazy.query h s v j)) →
          s.finish (V2.ZK.Hybrid.Lazy.walk s (V2.ZK.Hybrid.Lazy.lookup h pg x) (s.start v) q) =
            V2.ZK.Hybrid.Lazy.programmed h s x
'V2.ZK.Hybrid.Lazy.compareSaved' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events : ℕ → ℕ → Type
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events' depends on axioms: [propext]
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt : {S V : Type} →
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
    V2.Sound.RO.Digest →
      V2.ZK.Hybrid.Lazy.Forest.Payload →
        (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V →
            (q : ℕ) →
              {a : ℕ} →
                V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a →
                  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events a q →
                    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords → Prop
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventBound : ∀ {S V : Type}
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (r : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V) (q : ℕ) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events a q),
  (V2.ZK.avg (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) fun x =>
      if V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt p d b f r q h e x then 1 else 0) ≤
    1 / ↑V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retainedAgreement : ∀ {S V : Type}
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (r : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V) (q : ℕ) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  (∀ (e : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events a q),
      ¬V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt p d b f r q h e x) →
    V2.ZK.Hybrid.Lazy.execute h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full p d b f r q) x =
      V2.ZK.Hybrid.Lazy.programmed h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session p d b f r q) x
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retainedAgreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.groupedAfter : ∀ {S V : Type}
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (r : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V) (q : ℕ) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.execute h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full p d b f r q)))
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.programmed h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session p d b f r q)))
    (↑(V2.ZK.Hybrid.internal * (V2.ZK.Hybrid.internal + a) + 200 * q) / ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.groupedAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
V2.ZK.Hybrid.Lazy.Secret.Batch : Type → Type → (U : ℕ) → ℕ → [NeZero U] → Type → Type
'V2.ZK.Hybrid.Lazy.Secret.Batch' depends on axioms: [propext]
V2.ZK.Hybrid.Lazy.Secret.Tail : Type → Type → Type → ℕ → ℕ → Type
'V2.ZK.Hybrid.Lazy.Secret.Tail' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Secret.Risk : Type → ℕ → ℕ → ℕ → Type
'V2.ZK.Hybrid.Lazy.Secret.Risk' does not depend on any axioms
@V2.ZK.Hybrid.Lazy.Secret.hit : {K Z V : Type} →
  {U m a q : ℕ} →
    [inst : NeZero U] →
      {I : Type} →
        V2.ZK.Hybrid.Lazy.History K U a →
          V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I →
            V2.ZK.Hybrid.Lazy.Secret.Tail K Z V U q →
              V2.ZK.Hybrid.Lazy.Secret.Risk I m a q → V2.ZK.Hybrid.Labels m U → Prop
'V2.ZK.Hybrid.Lazy.Secret.hit' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.small : ∀ {K Z V : Type} {U m a q : ℕ} [inst : NeZero U] {I : Type}
  (h : V2.ZK.Hybrid.Lazy.History K U a) (b : V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I)
  (r : V2.ZK.Hybrid.Lazy.Secret.Tail K Z V U q) (e : V2.ZK.Hybrid.Lazy.Secret.Risk I m a q),
  (V2.ZK.avg (PMF.uniformOfFintype (V2.ZK.Hybrid.Labels m U)) fun w =>
      if V2.ZK.Hybrid.Lazy.Secret.hit h b r e w then 1 else 0) ≤
    1 / ↑U
'V2.ZK.Hybrid.Lazy.Secret.small' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.answers : {K Z : Type} →
  {U m a : ℕ} →
    [inst : NeZero U] →
      {I : Type} →
        V2.ZK.Hybrid.Lazy.History K U a →
          V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I →
            V2.ZK.Hybrid.Labels m U → V2.ZK.Hybrid.Labels m U × V2.ZK.Hybrid.Lazy.Cache K U
'V2.ZK.Hybrid.Lazy.Secret.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.extended : {K Z : Type} →
  {U m a : ℕ} →
    [inst : NeZero U] →
      {I : Type} →
        V2.ZK.Hybrid.Lazy.History K U a → V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I → V2.ZK.Hybrid.Labels m U → K → Fin U
'V2.ZK.Hybrid.Lazy.Secret.extended' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.agree : ∀ {K Z V : Type} {U m a q : ℕ} [inst : NeZero U] {I : Type}
  (h : V2.ZK.Hybrid.Lazy.History K U a) (b : V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I)
  (r : V2.ZK.Hybrid.Lazy.Secret.Tail K Z V U q) (w : V2.ZK.Hybrid.Labels m U),
  (∀ (i : V2.ZK.Hybrid.Lazy.Secret.Risk I m a q), ¬V2.ZK.Hybrid.Lazy.Secret.hit h b r i w) →
    r.result (b.emit (V2.ZK.Hybrid.Lazy.Secret.answers h b w).1) (V2.ZK.Hybrid.Lazy.Secret.extended h b w) =
      r.result (b.emit w) h.base
'V2.ZK.Hybrid.Lazy.Secret.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Secret.cost : ℕ → ℕ → ℕ → ℕ → ℝ
'V2.ZK.Hybrid.Lazy.Secret.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.one : ∀ {K Z V : Type} {U m a q : ℕ} [inst : NeZero U] {I : Type}
  (h : V2.ZK.Hybrid.Lazy.History K U a) (b : V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I)
  (r : V2.ZK.Hybrid.Lazy.Secret.Tail K Z V U q) [inst_1 : Fintype I],
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun w =>
      r.result (b.emit (V2.ZK.Hybrid.Lazy.Secret.answers h b w).1) (V2.ZK.Hybrid.Lazy.Secret.extended h b w))
    (V2.ZK.Hybrid.experiment fun w => r.result (b.emit w) h.base)
    (V2.ZK.Hybrid.Lazy.Secret.cost m (Fintype.card I) (a + q) U)
'V2.ZK.Hybrid.Lazy.Secret.one' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Online.collect : Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
  {n : ℕ} → (Fin n → Option V2.Sound.RO.Digest) → Option (Fin n → V2.Sound.F)
'V2.Sound.RO.Exchange.Strict.Run.Online.collect' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Online.collected : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) {n : ℕ}
  (v : Fin n → Option V2.Sound.RO.Digest) (w : Fin n → V2.Sound.F),
  V2.Sound.RO.Exchange.Strict.Run.Online.collect e v = Option.some w →
    ∀ (i : Fin n), ∃ u, v i = Option.some u ∧ V2.Sound.RO.reduce e u = w i
'V2.Sound.RO.Exchange.Strict.Run.Online.collected' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.issued : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
        (t : V2.Sound.RO.Exchange.Trace) →
          {l : List (Fin Q)} →
            V2.Sound.RO.Exchange.Strict.Run.Recorded t e l →
              (i : V2.Sound.Test) → Option (V2.Sound.IOP.Game D V2.Sound.Record.excluded i).coins
'V2.Sound.RO.Exchange.Strict.Run.Online.issued' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.readCoins : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
        (t : V2.Sound.RO.Exchange.Trace) →
          {l : List (Fin Q)} →
            V2.Sound.RO.Exchange.Strict.Run.Recorded t e l →
              (i : V2.Sound.Test) → Option (V2.Sound.IOP.Game D V2.Sound.Record.excluded i).coins
'V2.Sound.RO.Exchange.Strict.Run.Online.readCoins' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.attempt : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)) →
        (t : V2.Sound.RO.Exchange.Trace) →
          {l : List (Fin Q)} →
            (log : V2.Sound.RO.Exchange.Strict.Run.Recorded t e l) →
              (∀ (i : V2.Sound.Test),
                  (V2.Sound.RO.Exchange.Strict.Run.Online.readCoins e D packing t log i).isSome = Bool.true) →
                V2.Sound.RO.Leaves V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q
'V2.Sound.RO.Exchange.Strict.Run.Online.attempt' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.execution : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (t : V2.Sound.RO.Exchange.Trace) {l : List (Fin Q)} (log : V2.Sound.RO.Exchange.Strict.Run.Recorded t e l)
  (success :
    ∀ (i : V2.Sound.Test), (V2.Sound.RO.Exchange.Strict.Run.Online.readCoins e D packing t log i).isSome = Bool.true)
  (leaves : V2.Sound.RO.Leaves V2.Sound.RO.Exchange.Bytes),
  V2.Sound.RO.Exchange.Strict.Run.Execution e D (V2.Sound.RO.Exchange.Strict.Run.inRounds e D packing) t
    (V2.Sound.RO.Exchange.Strict.Run.Online.attempt e D packing t log success leaves)
'V2.Sound.RO.Exchange.Strict.Run.Online.execution' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.checked : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (t : V2.Sound.RO.Exchange.Trace) {l : List (Fin Q)} (log : V2.Sound.RO.Exchange.Strict.Run.Recorded t e l)
  (success :
    ∀ (i : V2.Sound.Test), (V2.Sound.RO.Exchange.Strict.Run.Online.readCoins e D packing t log i).isSome = Bool.true)
  (leaves : V2.Sound.RO.Leaves V2.Sound.RO.Exchange.Bytes) (x claims pub : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (d : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.Strict.Sequential.parseProof t (V2.Sound.RO.Exchange.Strict.Run.script log) x claims stops pub =
      Option.some d →
    V2.Sound.RO.Exchange.Strict.Read e D (V2.Sound.RO.Exchange.Strict.Run.inRounds e D packing) t
        (V2.Sound.RO.Exchange.Strict.Sequential.claim D layout t
          (V2.Sound.RO.Exchange.Strict.Run.Online.attempt e D packing t log success leaves)) ∧
      V2.Sound.RO.Exchange.Strict.Sequential.ordered t (V2.Sound.RO.Exchange.Strict.Run.script log)
'V2.Sound.RO.Exchange.Strict.Run.Online.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Online.accepted : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)) →
        V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
          (t : V2.Sound.RO.Exchange.Trace) →
            {l : List (Fin Q)} →
              (log : V2.Sound.RO.Exchange.Strict.Run.Recorded t e l) →
                (∀ (i : V2.Sound.Test),
                    (V2.Sound.RO.Exchange.Strict.Run.Online.readCoins e D packing t log i).isSome = Bool.true) →
                  V2.Sound.RO.Leaves V2.Sound.RO.Exchange.Bytes →
                    V2.Sound.IOP.Payment.Public →
                      V2.Sound.RO.Exchange.Strict.Run.Envelope →
                        V2.Sound.RO.Exchange.Bytes →
                          V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Exchange.Strict.Sequential.Stops → Prop
'V2.Sound.RO.Exchange.Strict.Run.Online.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Online.wireFailure : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
      V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
        V2.Sound.IOP.Payment.Public →
          V2.Sound.RO.Exchange.Strict.Run.Envelope → V2.Sound.IOP.Scan → ℕ → V2.Sound.RO.Exchange.Trace → Prop
'V2.Sound.RO.Exchange.Strict.Run.Online.wireFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (p : V2.Sound.IOP.Payment.Public) (env : V2.Sound.RO.Exchange.Strict.Run.Envelope) (scan : V2.Sound.IOP.Scan)
  (u : V2.Sound.RO.Exchange.User),
  V2.Sound.RO.Exchange.Strict.Run.Paths layout →
    V2.Sound.IOP.Codes D →
      V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
        ∀ (Q : ℕ),
          V2.Sound.prob
                (V2.Sound.event fun y =>
                  V2.Sound.RO.Exchange.Strict.Run.Online.wireFailure e D packing layout p env scan Q
                    (V2.Sound.RO.Exchange.byteRun u Q [] y)) ≤
              ↑Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q ∧
            V2.Sound.RO.factor - 1 < 1 / 2 ^ 95 ∧ V2.Sound.RO.factor * V2.Sound.readLimit < V2.Sound.R
'V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.resume : {K Z I : Type} →
  {U m a : ℕ} →
    [inst : NeZero U] →
      K →
        V2.ZK.Hybrid.Lazy.History K U a →
          V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I → V2.ZK.Hybrid.Labels m U → V2.ZK.Hybrid.Lazy.History K U (a + m)
'V2.ZK.Hybrid.Lazy.Secret.resume' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.real : {K Z V I : Type} →
  {U m : ℕ} →
    [inst : NeZero U] →
      {ε : ℝ} →
        K → {n q a : ℕ} → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q → V2.ZK.Hybrid.Lazy.History K U a → PMF V
'V2.ZK.Hybrid.Lazy.Secret.real' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.changeOne : ∀ {K Z V I : Type} {U m a q n : ℕ} [inst : NeZero U] {ε : ℝ} [inst_1 : Fintype I]
  (h : V2.ZK.Hybrid.Lazy.History K U a) (b : V2.ZK.Hybrid.Lazy.Secret.Batch K Z U m I) (sim : PMF Z)
  (law : V2.ZK.Close (PMF.map b.emit (PMF.uniformOfFintype (V2.ZK.Hybrid.Labels m U))) sim ε)
  (t : Z → V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun w =>
      V2.ZK.Hybrid.Lazy.Secret.ideal (t (b.emit (V2.ZK.Hybrid.Lazy.Secret.answers h b w).1))
        (V2.ZK.Hybrid.Lazy.Secret.extended h b w))
    (V2.ZK.Hybrid.Lazy.Secret.ideal (V2.ZK.Hybrid.Lazy.Secret.Play.pay b sim law t) h.base)
    (V2.ZK.Hybrid.Lazy.Secret.cost m (Fintype.card I) (a + q) U)
'V2.ZK.Hybrid.Lazy.Secret.changeOne' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Secret.cost_mono : ∀ (m g U : ℕ) {s t : ℕ},
  s ≤ t → V2.ZK.Hybrid.Lazy.Secret.cost m g s U ≤ V2.ZK.Hybrid.Lazy.Secret.cost m g t U
'V2.ZK.Hybrid.Lazy.Secret.cost_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.erase : ∀ {K Z V I : Type} {U m a q n : ℕ} [inst : NeZero U] {ε : ℝ} [inst_1 : Fintype I]
  (pad : K) (t : V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) (h : V2.ZK.Hybrid.Lazy.History K U a) (R : ℕ),
  a + q + (n - 1) * m ≤ R →
    V2.ZK.Close (V2.ZK.Hybrid.Lazy.Secret.real pad t h) (V2.ZK.Hybrid.Lazy.Secret.ideal t h.base)
      (↑n * V2.ZK.Hybrid.Lazy.Secret.cost m (Fintype.card I) R U)
'V2.ZK.Hybrid.Lazy.Secret.erase' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Secret.many : ∀ {K Z V I : Type} {U m a q n : ℕ} [inst : NeZero U] {ε : ℝ} [inst_1 : Fintype I]
  (pad : K) (t : V2.ZK.Hybrid.Lazy.Secret.Play K Z V I U m ε n q) (h : V2.ZK.Hybrid.Lazy.History K U a) (R : ℕ),
  a + q + (n - 1) * m ≤ R →
    V2.ZK.Close (V2.ZK.Hybrid.Lazy.Secret.real pad t h) (V2.ZK.Hybrid.Lazy.Secret.simulation t h.base)
      (Min.min 1 (↑n * (V2.ZK.Hybrid.Lazy.Secret.cost m (Fintype.card I) R U + ε)))
'V2.ZK.Hybrid.Lazy.Secret.many' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Observer.sanitise : {n : ℕ} →
  (Fin n → V2.ZK.Hybrid.Lazy.Observer.Sample) → Fin n → V2.ZK.Hybrid.Lazy.Observer.Sample
'V2.ZK.Hybrid.Lazy.Observer.sanitise' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Observer.unchanged : ∀ {Z : Type} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (node : V2.Sound.Line₁ → V2.Sound.M) (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F)
  (c : V2.ZK.Honest.Computation (V2.ZK.Honest.Trial.model e node) air) (v : V2.ZK.Honest.ValidTrace air)
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z) (n : ℕ)
  (t : Fin n → V2.ZK.Hybrid.Lazy.Observer.Sample) (rs : List V2.ZK.Honest.Reason),
  (∀ (i : Fin n) (j : Fin 10), (t i).1 j ≠ 0) →
    V2.ZK.Hybrid.Lazy.Observer.observe e node air c v encode error failure n t rs =
      V2.ZK.Hybrid.Lazy.Observer.observe e node air c v encode error failure n (V2.ZK.Hybrid.Lazy.Observer.sanitise t)
        rs
'V2.ZK.Hybrid.Lazy.Observer.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposedOnly : ∀
  (w y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  (∀ (i : Fin V2.ZK.Hybrid.internal), V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposed i → w i = y i) →
    V2.ZK.Hybrid.Lazy.Observer.sanitise (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc w).1.1 =
        V2.ZK.Hybrid.Lazy.Observer.sanitise (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc y).1.1 ∧
      w ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeSlot =
        y ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeSlot
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposedOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.batch : {Z : Type} →
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
    V2.Sound.RO.Digest →
      V2.ZK.Hybrid.Lazy.Forest.Payload →
        (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          (obs : V2.ZK.Hybrid.Lazy.Observer.Bundle → Z) →
            (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → Z) →
              (∀ (t : V2.ZK.Hybrid.Lazy.Observer.Bundle),
                  (∀ (i : Fin 8) (j : Fin 10), (t i).1 j ≠ 0) → obs t = obs (V2.ZK.Hybrid.Lazy.Observer.sanitise t)) →
                V2.ZK.Hybrid.Lazy.Secret.Batch V2.Sound.RO.Exchange.Bytes Z V2.Sound.RO.radix V2.ZK.Hybrid.internal
                  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.test : Fin 18 → V2.Sound.F
'V2.ZK.Honest.Trial.test' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.passes : Prop
'V2.ZK.Honest.Trial.passes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.twoTests : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Honest.Trial.passes →
    ∃ g b,
      g ≠ 0 ∧
        g.totalDegree ≤ 8192 ∧
          b ≠ 0 ∧
            b.totalDegree ≤ 54176 ∧
              ∀ (i : V2.ZK.Honest.Trial.Pool),
                V2.ZK.Honest.Trial.circleOK e i →
                  (MvPolynomial.eval (V2.ZK.Honest.Trial.Sampling.draw e i)) g ≠ 0 →
                    (MvPolynomial.eval (V2.ZK.Honest.Trial.Sampling.draw e i)) b ≠ 0 →
                      V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.helperMatrix (V2.ZK.Honest.Trial.fixedPoints e i))
                          209 ∧
                        V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.maskW (V2.ZK.Honest.Trial.fixedPoints e i)) 91
'V2.ZK.Honest.Trial.twoTests' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.fromTests : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (T : V2.ZK.Honest.Trial.TraceData e),
  V2.ZK.Honest.Trial.passes →
    have d := V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node;
    have μ := PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool;
    (9387089 / 10000000 < V2.ZK.Honest.chance μ fun i => V2.ZK.Honest.guard d i = Sum.inr (Option.some i)) ∧
      V2.ZK.yes (V2.ZK.retry μ (V2.ZK.Honest.guard d) V2.ZK.Honest.noPublication 8 []) < 1992 / 10 ^ 13
'V2.ZK.Honest.Trial.fromTests' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.degreeAt : ℕ → ℕ
'V2.ZK.Concrete.Fibre.Base.degreeAt' does not depend on any axioms
V2.ZK.Concrete.Fibre.Base.traceCost : ∑ i, V2.ZK.Concrete.Fibre.Base.degreeAt ↑i = 15870
'V2.ZK.Concrete.Fibre.Base.traceCost' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.clearedForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 119) (j : ℕ),
  ∃ f,
    f.totalDegree ≤ V2.ZK.Concrete.Fibre.Base.degreeAt ↑i ∧
      ∀ (x : Fin 65 → V2.Sound.M),
        (MvPolynomial.eval x) f = V2.ZK.Concrete.Fibre.Base.cleared (V2.ZK.Concrete.Fibre.Base.sample x) i j
'V2.ZK.Concrete.Fibre.Base.clearedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.matrixForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 119) (k : Fin 221),
  ∃ f,
    f.totalDegree ≤ V2.ZK.Concrete.Fibre.Base.degreeAt ↑i ∧
      ∀ (x : Fin 65 → V2.Sound.M),
        (MvPolynomial.eval x) f = V2.ZK.Concrete.Fibre.Base.matrix (V2.ZK.Concrete.Fibre.Base.sample x) i k
'V2.ZK.Concrete.Fibre.Base.matrixForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.passesTrace : Prop
'V2.ZK.Concrete.Fibre.Base.passesTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.tracePolynomial : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Concrete.Fibre.Base.passesTrace →
    ∃ t,
      t ≠ 0 ∧
        t.totalDegree ≤ 15870 ∧
          ∀ (i : V2.ZK.Honest.Trial.Pool),
            V2.ZK.Honest.Trial.circleOK e i →
              (MvPolynomial.eval (V2.ZK.Honest.Trial.Sampling.coords e i)) t ≠ 0 →
                V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.traceMatrix (V2.ZK.Honest.Trial.fixedPoints e i)) 119
'V2.ZK.Concrete.Fibre.Base.tracePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.fromThree : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Concrete.Fibre.Base.passesTrace →
    V2.ZK.Honest.Trial.passes →
      have d := V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node;
      have μ := PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool;
      (9387089 / 10000000 < V2.ZK.Honest.chance μ fun i => V2.ZK.Honest.guard d i = Sum.inr (Option.some i)) ∧
        V2.ZK.yes (V2.ZK.retry μ (V2.ZK.Honest.guard d) V2.ZK.Honest.noPublication 8 []) < 1992 / 10 ^ 13
'V2.ZK.Concrete.Fibre.Base.fromThree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.cleared : V2.ZK.Concrete.Points → Fin 119 → ℕ → V2.Sound.M
'V2.ZK.Concrete.Fibre.Base.cleared' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.matrix : V2.ZK.Concrete.Points → Matrix (Fin 119) (Fin 221) V2.Sound.M
'V2.ZK.Concrete.Fibre.Base.matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.pos : Fin 119 → Fin 5 → Fin 119
'V2.ZK.Concrete.Fibre.Base.pos' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.Fibre.Base.transform : V2.ZK.Concrete.Points → Matrix (Fin 119) (Fin 119) V2.Sound.M
'V2.ZK.Concrete.Fibre.Base.transform' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.recover : ∀ (z t : V2.Sound.F) (i : Fin 5),
  ∑ k,
      (V2.ZK.Concrete.Fibre.Base.proj i) (t * V2.ZK.Concrete.Fibre.Base.basis k) *
        (V2.ZK.Concrete.Fibre.Base.proj k) z =
    (V2.ZK.Concrete.Fibre.Base.proj i) (t * z)
'V2.ZK.Concrete.Fibre.Base.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.expansion : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 119) (j : ℕ),
  ∑ l, V2.ZK.Concrete.Fibre.Base.transform p i l * V2.ZK.Concrete.baseEntry p (↑l) j =
    V2.ZK.Concrete.Fibre.Base.cleared p i j
'V2.ZK.Concrete.Fibre.Base.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.identity : ∀ (p : V2.ZK.Concrete.Points),
  V2.ZK.Concrete.Fibre.Base.matrix p = V2.ZK.Concrete.Fibre.Base.transform p * V2.ZK.Concrete.traceMatrix p
'V2.ZK.Concrete.Fibre.Base.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.traceMinor : ∀ (p : V2.ZK.Concrete.Points) (c : Fin 119 → Fin 221),
  ((V2.ZK.Concrete.Fibre.Base.matrix p).submatrix id c).det ≠ 0 →
    V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.traceMatrix p) 119
'V2.ZK.Concrete.Fibre.Base.traceMinor' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Base.agrees : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Honest.Trial.Pool),
  V2.ZK.Honest.Trial.circleOK e w →
    V2.ZK.Concrete.Fibre.Base.matrix (V2.ZK.Concrete.Fibre.Base.sample (V2.ZK.Honest.Trial.Sampling.coords e w)) =
      V2.ZK.Concrete.Fibre.Base.matrix (V2.ZK.Honest.Trial.fixedPoints e w)
'V2.ZK.Concrete.Fibre.Base.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Inputs : Type
'V2.ZK.Concrete.Fibre.Inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.good : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Concrete.Fibre.Inputs → Prop
'V2.ZK.Concrete.Fibre.good' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.draw : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Concrete.Fibre.Inputs → Fin 18 → V2.Sound.F
'V2.ZK.Concrete.Fibre.draw' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.artificial : (Fin 18 → V2.Sound.F) → V2.ZK.Concrete.Points
'V2.ZK.Concrete.Fibre.artificial' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.point : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Concrete.Fibre.Inputs → V2.ZK.Concrete.Points
'V2.ZK.Concrete.Fibre.point' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.Form : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → (V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F) → ℕ → Prop
'V2.ZK.Concrete.Fibre.Form' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.const : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ} (z : V2.Sound.F),
  V2.ZK.Concrete.Fibre.Form e (fun x => z) a
'V2.ZK.Concrete.Fibre.Form.const' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.mono : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e f a → a ≤ b → V2.ZK.Concrete.Fibre.Form e f b
'V2.ZK.Concrete.Fibre.Form.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.add : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f g : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e f a →
    V2.ZK.Concrete.Fibre.Form e g b → V2.ZK.Concrete.Fibre.Form e (fun x => f x + g x) (Max.max a b)
'V2.ZK.Concrete.Fibre.Form.add' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.sub : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f g : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e f a →
    V2.ZK.Concrete.Fibre.Form e g b → V2.ZK.Concrete.Fibre.Form e (fun x => f x - g x) (Max.max a b)
'V2.ZK.Concrete.Fibre.Form.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.mul : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a b : ℕ}
  {f g : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e f a →
    V2.ZK.Concrete.Fibre.Form e g b → V2.ZK.Concrete.Fibre.Form e (fun x => f x * g x) (a + b)
'V2.ZK.Concrete.Fibre.Form.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.pow : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ}
  {f : V2.ZK.Concrete.Fibre.Inputs → V2.Sound.F},
  V2.ZK.Concrete.Fibre.Form e f a → ∀ (j : ℕ), V2.ZK.Concrete.Fibre.Form e (fun x => f x ^ j) (j * a)
'V2.ZK.Concrete.Fibre.Form.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.sum : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ} {I : Type} [inst : Fintype I]
  (u : V2.ZK.Concrete.Fibre.Inputs → I → V2.Sound.F),
  (∀ (i : I), V2.ZK.Concrete.Fibre.Form e (fun w => u w i) a) → V2.ZK.Concrete.Fibre.Form e (fun w => ∑ i, u w i) a
'V2.ZK.Concrete.Fibre.Form.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Concrete.Fibre.Form.prod : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {a : ℕ} {I : Type} [inst : Fintype I]
  (u : V2.ZK.Concrete.Fibre.Inputs → I → V2.Sound.F),
  (∀ (i : I), V2.ZK.Concrete.Fibre.Form e (fun w => u w i) a) →
    V2.ZK.Concrete.Fibre.Form e (fun w => ∏ i, u w i) (Fintype.card I * a)
'V2.ZK.Concrete.Fibre.Form.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.coordinate : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (i : Fin 10),
  V2.ZK.Concrete.Fibre.Form e (fun w => (V2.ZK.Concrete.Fibre.point e w).x i) 1
'V2.ZK.Concrete.Fibre.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.circleForm : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  4 ≤ r →
    V2.ZK.Concrete.Fibre.Form e
      (fun w =>
        V2.ZK.Concrete.Fibre.Circle.den ((V2.ZK.Concrete.Fibre.point e w).t ⟨(r - 4) % 3, ⋯⟩) ^ 512 *
          V2.ZK.Concrete.weights (V2.ZK.Concrete.Fibre.point e w) r j)
      1024
'V2.ZK.Concrete.Fibre.circleForm' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.nodeFixed : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Concrete.Fibre.Inputs),
  (V2.ZK.Concrete.Fibre.point e w).node = V2.ZK.Honest.Trial.fixedNodes
'V2.ZK.Concrete.Fibre.nodeFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.shiftDegree : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r : ℕ) (i : Fin 10),
  V2.ZK.Concrete.Fibre.Form e (fun w => V2.ZK.Concrete.shifted (V2.ZK.Concrete.Fibre.point e w) r i) 11
'V2.ZK.Concrete.Fibre.shiftDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.Fibre.smallWeights : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (r j : ℕ),
  r < 4 → V2.ZK.Concrete.Fibre.Form e (fun w => V2.ZK.Concrete.weights (V2.ZK.Concrete.Fibre.point e w) r j) 110
'V2.ZK.Concrete.Fibre.smallWeights' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.inRounds : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
'V2.Sound.RO.Exchange.Strict.Run.inRounds' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.orderSpec : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)),
  V2.Sound.RO.Exchange.Strict.Run.RoundOrder e D (V2.Sound.RO.Exchange.Strict.Run.inRounds e D packing)
'V2.Sound.RO.Exchange.Strict.Run.orderSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.rowIndex : {Q : ℕ} →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q → Fin 21 ≃ Fin 21 → Fin 21 → V2.Sound.Line₁
'V2.Sound.RO.Exchange.Strict.Run.rowIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.loc : {Q : ℕ} →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q → Fin 21 → ℕ
'V2.Sound.RO.Exchange.Strict.Run.loc' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.foldedLoc : {Q : ℕ} →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q → Fin 21 → ℕ
'V2.Sound.RO.Exchange.Strict.Run.foldedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.Nodes : {Q : ℕ} →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Exchange.Trace →
      V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q →
        V2.Sound.RO.Exchange.Bytes →
          Fin 21 ≃ Fin 21 →
            V2.Sound.RO.Exchange.Strict.Run.Layers →
              V2.Sound.RO.Exchange.Strict.Run.Layers → V2.Sound.RO.Exchange.Strict.Run.Layers → Prop
'V2.Sound.RO.Exchange.Strict.Run.Nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.Paths : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
  Prop
'V2.Sound.RO.Exchange.Strict.Run.Paths' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.openings : ∀ {Q : ℕ} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (t : V2.Sound.RO.Exchange.Trace) (a : V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q),
  V2.Sound.RO.Exchange.Strict.Run.Paths layout →
    ∀ {x : V2.Sound.RO.Exchange.Bytes} {perm : Fin 21 ≃ Fin 21} {c₁ c₂ v : V2.Sound.RO.Exchange.Strict.Run.Layers},
      V2.Sound.RO.Exchange.Strict.Run.Nodes D t a x perm c₁ c₂ v →
        V2.Sound.RO.Exchange.Strict.opened D layout t (V2.Sound.RO.Exchange.Strict.Sequential.claim D layout t a)
'V2.Sound.RO.Exchange.Strict.Run.openings' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Run.accepts : {Q : ℕ} →
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
    (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
        V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
          V2.Sound.RO.Exchange.Trace →
            V2.Sound.RO.Exchange.Strict.Sequential.Attempt D Q →
              V2.Sound.IOP.Payment.Public →
                V2.Sound.RO.Exchange.Strict.Run.Envelope →
                  V2.Sound.RO.Exchange.Bytes →
                    V2.Sound.RO.Exchange.Bytes → V2.Sound.RO.Exchange.Strict.Sequential.Stops → Prop
'V2.Sound.RO.Exchange.Strict.Run.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.wireFailure : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
      V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
        V2.Sound.IOP.Payment.Public →
          V2.Sound.RO.Exchange.Strict.Run.Envelope → V2.Sound.IOP.Scan → ℕ → V2.Sound.RO.Exchange.Trace → Prop
'V2.Sound.RO.Exchange.Strict.Run.wireFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.RO.Exchange.Strict.Run.byteOracle : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (p : V2.Sound.IOP.Payment.Public) (env : V2.Sound.RO.Exchange.Strict.Run.Envelope) (scan : V2.Sound.IOP.Scan)
  (u : V2.Sound.RO.Exchange.User),
  V2.Sound.RO.Exchange.Strict.Run.Paths layout →
    V2.Sound.IOP.Codes D →
      V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
        ∀ (Q : ℕ),
          V2.Sound.prob
                (V2.Sound.event fun y =>
                  V2.Sound.RO.Exchange.Strict.Run.wireFailure e D packing layout p env scan Q
                    (V2.Sound.RO.Exchange.byteRun u Q [] y)) ≤
              ↑Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q ∧
            V2.Sound.RO.factor - 1 < 1 / 2 ^ 95 ∧ V2.Sound.RO.factor * V2.Sound.readLimit < V2.Sound.R
'V2.Sound.RO.Exchange.Strict.Run.byteOracle' depends on axioms: [propext, Classical.choice, Quot.sound]
```
