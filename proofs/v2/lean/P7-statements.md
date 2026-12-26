# Statements and axiom dependencies

Lean 4.32.0 printed the types and axiom dependencies of 106 declarations in [the audit](P7/Audit.lean).

```text
@V2.Sound.RO.Exchange.oracleOffer : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (u : V2.Sound.RO.Exchange.User)
  (d : V2.Sound.RO.Exchange.Noise e Q) (w : V2.Sound.RO.Exchange.Group e Q) (i : Fin Q),
  V2.Sound.RO.Exchange.exposed e u d w i =
    (V2.Sound.RO.Exchange.once (V2.Sound.RO.Exchange.proposed e u) i
          (V2.Sound.RO.Exchange.past i (V2.Sound.RO.Exchange.exposed e u d w))).elim
      (w i).1 fun j => (V2.Sound.RO.Exchange.bundle e) ((w j.1).2, d j.1) j.2
'V2.Sound.RO.Exchange.oracleOffer' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.responseLaw : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (u : V2.Sound.RO.Exchange.User)
  (d : V2.Sound.RO.Exchange.Noise e Q) (w : V2.Sound.RO.Exchange.Group e Q) (i : Fin Q) (y : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.response e u d w i = some y ↔
    (V2.Sound.RO.Exchange.once (V2.Sound.RO.Exchange.proposed e u) i
            (V2.Sound.RO.Exchange.past i (V2.Sound.RO.Exchange.exposed e u d w))).isSome =
        true ∧
      V2.Sound.RO.Exchange.exposed e u d w i = y
'V2.Sound.RO.Exchange.responseLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.realisation : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (u : V2.Sound.RO.Exchange.User)
  (d : V2.Sound.RO.Exchange.Noise e Q) (w : V2.Sound.RO.Exchange.Group e Q),
  Nonempty
    (V2.Sound.RO.Exchange.Lift e u Q
      (V2.Sound.RO.Exchange.transcript e u (V2.Sound.RO.Exchange.once (V2.Sound.RO.Exchange.proposed e u)) (w, d))
      (V2.Sound.RO.Exchange.liftLog e u d w))
'V2.Sound.RO.Exchange.realisation' depends on axioms: [propext, Classical.choice, Quot.sound]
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
                        V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node) air c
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
@V2.Sound.IOP.Payment.basisDot : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (b : V2.Sound.IOP.Basis I V2.Sound.G) (x : V2.Sound.G) (v : I → V2.Sound.G),
  V2.Sound.IOP.dot v (V2.Sound.IOP.Payment.basisWeight b x) = Polynomial.eval x (b.poly v)
'V2.Sound.IOP.Payment.basisDot' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.validatedLayout : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (u : V2.Sound.IOP.Payment.Public) (A : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G),
  V2.Sound.IOP.Payment.checkedAir D u = some A →
    V2.Sound.IOP.Payment.validPublic u ∧
      V2.Sound.IOP.RowLayout D A V2.Sound.IOP.Payment.perm (V2.Sound.IOP.Payment.relation u.toStatement D)
'V2.Sound.IOP.Payment.validatedLayout' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.denominator : ∀ (t : V2.Sound.F), (1 + t ^ 2) ^ 512 ≠ 0
'V2.Sound.IOP.Payment.denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.clearedEndpoint : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  {v : V2.Sound.IOP.Tuple V2.Sound.F},
  V2.Sound.IOP.InCode D v →
    ∀ (j : V2.Sound.IOP.Col) (t : V2.Sound.F),
      Polynomial.eval t (v j) =
        (1 + t ^ 2) ^ 512 *
          Function.invFun (⇑D.e)
            (V2.Sound.IOP.dot (fun i => D.e (V2.Sound.IOP.data D v j i)) (V2.Sound.IOP.Payment.oodWeight D t))
'V2.Sound.IOP.Payment.clearedEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.endpoint : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  {v : V2.Sound.IOP.Tuple V2.Sound.F},
  V2.Sound.IOP.InCode D v →
    V2.Sound.IOP.EndpointLaw D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded w v
'V2.Sound.IOP.Payment.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.lastInactive : V2.ZK.Concrete.inactive 1023 = true
'V2.ZK.Concrete.lastInactive' depends on axioms: [propext]
V2.ZK.Concrete.available : ∀ (i : Fin 3), ∃ j, ↑(V2.ZK.Concrete.spareCol j) = 1024 * ↑i + 1023
'V2.ZK.Concrete.available' depends on axioms: [propext, Quot.sound]
V2.ZK.Concrete.unitColumn : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 3),
  V2.ZK.Concrete.balance ((V2.ZK.Concrete.blocks p).spare (Pi.single (V2.ZK.Concrete.lastSlot i) 1)) = Pi.single i 1
'V2.ZK.Concrete.unitColumn' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.adjusted : ∀ (p : V2.ZK.Concrete.Points) (y : V2.ZK.V V2.Sound.F 3),
  V2.ZK.Concrete.balance ((V2.ZK.Concrete.blocks p).random (V2.ZK.Concrete.adjust y)) = y
'V2.ZK.Concrete.adjusted' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.selectedUnchanged : ∀ (p : V2.ZK.Concrete.Points) (x : V2.ZK.V V2.Sound.F 2378 × V2.ZK.V V2.Sound.F 280),
  (↑((V2.ZK.Concrete.corrected p) x)).2 = x.2
'V2.ZK.Concrete.selectedUnchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Concrete.balancedLaw : ∀ (p : V2.ZK.Concrete.Points),
  PMF.map (⇑(V2.ZK.Concrete.corrected p ∘ₗ V2.ZK.Hybrid.Lazy.PrivateDraws.take))
      (PMF.uniformOfFintype (V2.ZK.V V2.Sound.F 3072)) =
    PMF.uniformOfFintype ↥((V2.ZK.Concrete.blocks p).balanced V2.ZK.Concrete.balance)
'V2.ZK.Concrete.balancedLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.hybrid : ∀ {S I View : Type} (d : V2.ZK.Campaign.Plan S I View) [Fintype S] (n i : ℕ) (ε : ℝ),
  (∀ (j l : ℕ),
      i ≤ j →
        j + l + 1 = i + n →
          ∀ (x : S),
            V2.ZK.Close ((V2.ZK.Campaign.step d d.real j x).bind (V2.ZK.Campaign.run d d.real l (j + 1)))
              ((V2.ZK.Campaign.step d d.sim j x).bind (V2.ZK.Campaign.run d d.real l (j + 1))) ε) →
    ∀ (x : S), V2.ZK.Close (V2.ZK.Campaign.run d d.real n i x) (V2.ZK.Campaign.run d d.sim n i x) (↑n * ε)
'V2.ZK.Campaign.hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.campaign : ∀ {S I View : Type} (d : V2.ZK.Campaign.Plan S I View) [Fintype S] (n q k p U f : ℕ)
  (start : PMF S),
  (∀ (j l : ℕ),
      j + l + 1 = n →
        ∀ (x : S),
          V2.ZK.Close ((V2.ZK.Campaign.step d d.real j x).bind (V2.ZK.Campaign.run d d.real l (j + 1)))
            ((V2.ZK.Campaign.step d d.sim j x).bind (V2.ZK.Campaign.run d d.real l (j + 1)))
            (min 1 (V2.ZK.charge (V2.ZK.Campaign.reads n q k p) U f))) →
    V2.ZK.Close (start.bind (V2.ZK.Campaign.run d d.real n 0)) (start.bind (V2.ZK.Campaign.run d d.sim n 0))
      (V2.ZK.Campaign.bound n q k p U f)
'V2.ZK.Campaign.campaign' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.appendTest : ∀ {A K E : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d D : ℕ} {a : ℝ}
  (s : V2.ZK.Honest.Screen p K E n d a) (c : V2.ZK.Honest.Chain s) (other : A → E) (point : A → K)
  (test : E → Polynomial K) (r : ℕ),
  (∀ (z : E), (test z).natDegree ≤ r) →
    d + r ≤ D →
      (∀ (g : E → K), (V2.ZK.Honest.chance p fun i => g (other i) = point i) ≤ a) →
        (∀ (i : A), (test (other i)).coeff r = c.state (Fin.last n) i) →
          ∃ t b, ∀ (i : A), b.state (Fin.last (n + 1)) i = Polynomial.eval (point i) (test (other i))
'V2.ZK.Honest.appendTest' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.specialise : ∀ {K : Type} [inst : Field K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K)
  (x : Fin (n + 1) → K),
  Polynomial.eval (x 0) (Polynomial.map (MvPolynomial.eval (Fin.tail x)) ((MvPolynomial.finSuccEquiv K n) f)) =
    (MvPolynomial.eval x) f
'V2.ZK.Honest.specialise' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.logged : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (n : ℕ) (hn : n ≤ Q) (x : V2.Sound.RO.Exchange.Bytes)
  {d : V2.Sound.RO.Digest},
  (x, d) ∈ V2.Sound.RO.Exchange.prefixLog u v.offers n hn →
    ∃ y,
      (V2.Sound.RO.Exchange.parse x, y) ∈
        V2.Sound.RO.Exchange.logAt (fun x j => V2.Sound.RO.Exchange.parse (V2.Sound.RO.Exchange.keyAt u v.offers j))
          v.calls n
'V2.Sound.RO.Exchange.Strict.logged' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.backwards : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (n : ℕ) (hn : n ≤ Q) {k : V2.Sound.RO.Key V2.Sound.RO.Exchange.Bytes}
  {y : V2.Sound.RO.Answer (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))},
  (k, y) ∈
      V2.Sound.RO.Exchange.logAt (fun x j => V2.Sound.RO.Exchange.parse (V2.Sound.RO.Exchange.keyAt u v.offers j))
        v.calls n →
    V2.Sound.RO.Exchange.parse (V2.Sound.RO.Exchange.serial k) = k ∧
      (36 ≤ List.length (V2.Sound.RO.Exchange.serial k) →
        (V2.Sound.RO.Exchange.serial k, y.1) ∈ V2.Sound.RO.Exchange.prefixLog u v.offers n hn)
'V2.Sound.RO.Exchange.Strict.backwards' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.fromLog : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {k : V2.Sound.RO.Key V2.Sound.RO.Exchange.Bytes}
  {y : V2.Sound.RO.Answer (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))},
  (k, y) ∈ l →
    V2.Sound.RO.Exchange.parse (V2.Sound.RO.Exchange.serial k) = k ∧
      (36 ≤ List.length (V2.Sound.RO.Exchange.serial k) → (V2.Sound.RO.Exchange.serial k, y.1) ∈ t)
'V2.Sound.RO.Exchange.Strict.fromLog' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.checked : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {r : V2.Sound.RO.Digest} {bs : List Bool} {x : V2.Sound.RO.Exchange.Bytes},
  V2.Sound.RO.Opens l r bs x → V2.Sound.RO.Exchange.Checked t r bs x
'V2.Sound.RO.Exchange.Strict.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.sameValue : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Clean (fun x x_1 x_2 => False) l →
    ∀ {i : V2.Sound.Test} {r : V2.Sound.RO.Root V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))},
      r.absorbed l i →
        ∀ (bs : List Bool) (zero : V2.Sound.RO.Exchange.Bytes),
          r.value bs zero = V2.Sound.RO.Exchange.Strict.bytesAt t r.digest bs zero
'V2.Sound.RO.Exchange.Strict.sameValue' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Campaign.one : ∀ {View : Type} {Q : ℕ} {real sim : PMF View},
  V2.ZK.Campaign.Context View Q real sim →
    V2.ZK.Close real sim (min 1 (V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Campaign.one' depends on axioms: [propext, Classical.choice, Quot.sound]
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
@V2.Sound.IOP.Payment.testDirection : ∀ {K I : Type} [inst : Field K] [inst_1 : Nonempty I] (a : V2.Sound.Batch K)
  (g : V2.Sound.Coeff K) (v : I → V2.Sound.IOP.Col → K) (k : Fin 2 × Fin 469),
  a.checks k = V2.Sound.IOP.Payment.slice (v (V2.Sound.IOP.Payment.selectRow v)) → V2.Sound.IOP.DirectionTest a g v
'V2.Sound.IOP.Payment.testDirection' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.candidates : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G),
  V2.Sound.IOP.Codes D →
    ∀ (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G),
      ∃ f, ∀ (v : V2.Sound.IOP.Tuple V2.Sound.F), V2.Sound.IOP.listed D T v → ∃ j, f j = v
'V2.Sound.IOP.Payment.candidates' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.directions : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (C₀ : V2.Sound.IOP.Codes D) (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G)
  (A : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.listed D T v →
    have a := V2.Sound.IOP.Payment.tests D T A w (V2.Sound.IOP.Payment.candidates D C₀ T).choose;
    V2.Sound.IOP.DirectionTest a (V2.Sound.IOP.γ D V2.Sound.Record.excluded w) (V2.Sound.IOP.parityVec D v) ∧
      V2.Sound.IOP.DirectionTest a (V2.Sound.IOP.γ D V2.Sound.Record.excluded w)
        (V2.Sound.IOP.discrepancy D A V2.Sound.Record.excluded T w v)
'V2.Sound.IOP.Payment.directions' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.productBound : ∀ {K : Type} [inst : Field K] {J : Type} [inst_1 : Fintype J]
  (u v : V2.Sound.IOP.Block J K), (V2.Sound.IOP.productPoly u v).natDegree ≤ 6
'V2.Sound.IOP.Payment.productBound' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.recordedErrors : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (C₀ : V2.Sound.IOP.Codes D) (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G)
  (A : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.listed D T v →
    have f := (V2.Sound.IOP.Payment.candidates D C₀ T).choose;
    V2.Sound.IOP.Recorded (V2.Sound.IOP.Payment.kappaTests D T A w f)
        (V2.Sound.IOP.claimPoly D V2.Sound.Record.excluded T w -
          V2.Sound.IOP.truePoly D A V2.Sound.Record.excluded w v) ∧
      V2.Sound.IOP.Recorded (V2.Sound.IOP.Payment.firstTests D T A w f).discrepancy
          (V2.Sound.IOP.firstError D A V2.Sound.Record.excluded T w v) ∧
        V2.Sound.IOP.Recorded (V2.Sound.IOP.Payment.secondTests D T A w f).discrepancy
          (V2.Sound.IOP.secondError D A V2.Sound.Record.excluded T w v)
'V2.Sound.IOP.Payment.recordedErrors' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.finalTests : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (p : V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)),
  V2.Sound.IOP.msg D V2.Sound.Record.excluded w p V2.Sound.Test.residual = V2.Sound.IOP.Payment.residualTests D T w →
    V2.Sound.IOP.msg D V2.Sound.Record.excluded w p V2.Sound.Test.finalBatch = V2.Sound.IOP.Payment.pairTest D s T w →
      V2.Sound.IOP.msg D V2.Sound.Record.excluded w p V2.Sound.Test.finalRounds =
          V2.Sound.IOP.Payment.quadratics D s T w →
        V2.Sound.IOP.FinalTests D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded T w p
'V2.Sound.IOP.Payment.finalTests' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.requestAt : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q),
  V2.Sound.RO.Exchange.Strict.input t i = V2.Sound.RO.Exchange.keyAt u v.offers i
'V2.Sound.RO.Exchange.Strict.requestAt' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.record : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : Fin Q},
  V2.Sound.RO.Exchange.Strict.producerAt e t i →
    V2.Sound.RO.At l (V2.Sound.RO.Exchange.Strict.cellAt v i).pre (V2.Sound.RO.Exchange.Strict.key t i) (v.calls i) ∧
      V2.Sound.RO.Exchange.Strict.output t i = (v.calls i).1
'V2.Sound.RO.Exchange.Strict.record' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.linked : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {k : V2.Sound.RO.Key V2.Sound.RO.Exchange.Bytes} {is : List (Fin Q)},
  V2.Sound.RO.Exchange.Strict.chain e t k is →
    V2.Sound.RO.Exchange.Linked l k (List.map (V2.Sound.RO.Exchange.Strict.cellAt v) is)
'V2.Sound.RO.Exchange.Strict.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.present : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {a : V2.Sound.RO.Exchange.Strict.SlotRecord Q} {i : V2.Sound.Test} {j : ℕ},
  V2.Sound.RO.Exchange.Strict.framedAt e t a i j →
    V2.Sound.RO.Exchange.Present l (V2.Sound.RO.Exchange.Strict.call v a) i j
'V2.Sound.RO.Exchange.Strict.present' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.selected : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : V2.Sound.Test) (is : List (Fin Q)),
  V2.Sound.RO.Exchange.recordedAt i (List.map (V2.Sound.RO.Exchange.Strict.cellAt v) is) =
    Option.map (V2.Sound.RO.Exchange.Strict.cellAt v) (V2.Sound.RO.Exchange.Strict.select t i is)
'V2.Sound.RO.Exchange.Strict.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.earlier : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : V2.Sound.Test} {a b : V2.Sound.RO.Exchange.Strict.SlotRecord Q},
  V2.Sound.RO.Exchange.Strict.framedAt e t b i 0 →
    V2.Sound.RO.Exchange.Strict.select t i a.path = some b.pos →
      V2.Sound.RO.Exchange.recordedAt i (V2.Sound.RO.Exchange.Strict.call v a).path =
        some (V2.Sound.RO.Exchange.rootCell (V2.Sound.RO.Exchange.Strict.tree v b) i)
'V2.Sound.RO.Exchange.Strict.earlier' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.coordinates : ∀ {I K X : Type} [inst : Fintype I] [inst_1 : Fintype K] (f : I → K),
  Function.Injective f →
    ∀ (k : (I → V2.Sound.RO.Digest) → PMF X),
      ((PMF.uniformOfFintype (K → V2.Sound.RO.Digest)).bind fun h => k (h ∘ f)) =
        (PMF.uniformOfFintype (I → V2.Sound.RO.Digest)).bind k
'V2.ZK.Hybrid.Lazy.Forest.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.adaptive : ∀ {I J K X : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : Fintype K]
  (f : I → K) (g : (I → V2.Sound.RO.Digest) → J → K),
  Function.Injective f →
    (∀ (x : I → V2.Sound.RO.Digest), Function.Injective (g x)) →
      (∀ (x : I → V2.Sound.RO.Digest) (j : J), g x j ∉ Set.range f) →
        ∀ (k : (I → V2.Sound.RO.Digest) → (J → V2.Sound.RO.Digest) → PMF X),
          ((PMF.uniformOfFintype (K → V2.Sound.RO.Digest)).bind fun h => k (h ∘ f) (h ∘ g (h ∘ f))) =
            (PMF.uniformOfFintype (I → V2.Sound.RO.Digest)).bind fun x =>
              (PMF.uniformOfFintype (J → V2.Sound.RO.Digest)).bind (k x)
'V2.ZK.Hybrid.Lazy.Forest.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.right : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
  (r : V2.ZK.Honest.Trial.Rest),
  (V2.ZK.Concrete.blocks (V2.ZK.Honest.Trial.pointsOf e node r)).Pass →
    have O := V2.ZK.Concrete.blocks (V2.ZK.Honest.Trial.pointsOf e node r);
    ∃ D,
      (∀ (u : V2.ZK.V V2.Sound.F 270), (O.openings V2.ZK.Concrete.balance) (D u) = 0) ∧
        V2.ZK.Honest.maskPart O V2.ZK.Concrete.balance ∘ₗ D = LinearMap.id
'V2.ZK.Honest.Trial.right' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.pencils : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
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
      ∃ L,
        ∀ (x : V2.ZK.V V2.Sound.M 8250) (i : V2.ZK.Honest.Trial.Pool),
          V2.ZK.Honest.Tape.ready (V2.ZK.Honest.Trial.model e node i) →
            ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.helpers e)
                  i →
              V2.ZK.Honest.Directions (V2.ZK.Honest.Trial.model e node) air c v i x (V2.ZK.Honest.value e 21 i.2)
                (L x (V2.ZK.Honest.Trial.remaining i))
'V2.ZK.Honest.Trial.pencils' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.Trial.sections : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Nonempty X] [inst_2 : Fintype Y]
  [inst_3 : Nonempty Y] (P : X × Y → Prop) {b : ℝ},
  (∀ (x : X), (V2.ZK.Honest.chance (PMF.uniformOfFintype Y) fun y => P (x, y)) ≤ b) →
    V2.ZK.Honest.chance (PMF.uniformOfFintype (X × Y)) P ≤ b
'V2.ZK.Honest.Trial.sections' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.eta : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (g : V2.ZK.Honest.Trial.Rest → V2.Sound.F),
  (V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
      g (V2.ZK.Honest.Trial.remaining i) = V2.ZK.Honest.value e 21 i.2) ≤
    V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF
'V2.ZK.Honest.Trial.eta' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.etaHidden : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
  (a b : V2.ZK.Honest.Trial.Pool),
  V2.ZK.Honest.Trial.remaining a = V2.ZK.Honest.Trial.remaining b →
    V2.ZK.Honest.Trial.model e node a = V2.ZK.Honest.Trial.model e node b
'V2.ZK.Honest.Trial.etaHidden' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.helperPair : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M)
  (w : V2.ZK.Honest.Trial.Pool),
  (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining w)).g 0 =
      (algebraMap V2.Sound.F V2.Sound.G) ((V2.ZK.Honest.Trial.helpers e).x w) +
        AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F) *
          (algebraMap V2.Sound.F V2.Sound.G) ((V2.ZK.Honest.Trial.helpers e).y w) ∧
    (V2.ZK.Honest.Trial.pointsOf e node (V2.ZK.Honest.Trial.remaining w)).g 1 =
      (algebraMap V2.Sound.F V2.Sound.G) ((V2.ZK.Honest.Trial.helpers e).z w) +
        AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F) *
          (algebraMap V2.Sound.F V2.Sound.G) ((V2.ZK.Honest.Trial.helpers e).w w)
'V2.ZK.Honest.Trial.helperPair' depends on axioms: [propext, Classical.choice, Quot.sound]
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
                    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node) air c
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error e failure v →
                  V2.ZK.Close (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.execute h prover))
                    (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node)
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error s)
                    (min 1 (V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Hybrid.Lazy.stoppedPrivacy' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Cube.linear : ∀ {K : Type} [inst : Field K] (a b : K),
  (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1
'V2.Sound.IOP.Cube.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Cube.start : ∀ {K : Type} [inst : Field K] {n : ℕ} (u v : V2.Sound.IOP.Cube.Vector K (n + 1)),
  V2.Sound.IOP.boundary ↑(V2.Sound.IOP.Cube.round u v) = V2.Sound.IOP.dot u v
'V2.Sound.IOP.Cube.start' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Cube.advance : ∀ {K : Type} [inst : Field K] {n : ℕ} (u v : V2.Sound.IOP.Cube.Vector K (n + 1)) (x : K),
  Polynomial.eval x ↑(V2.Sound.IOP.Cube.round u v) =
    V2.Sound.IOP.dot (V2.Sound.IOP.Cube.lower u x) (V2.Sound.IOP.Cube.lower v x)
'V2.Sound.IOP.Cube.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Cube.causal : ∀ {K : Type} [inst : Field K] (n : ℕ) (u v : V2.Sound.IOP.Cube.Vector K (n + 1))
  (r s : Fin (n + 1) → K) (i : Fin (n + 1)),
  (∀ j < i, r j = s j) → V2.Sound.IOP.Cube.steps n u v r i = V2.Sound.IOP.Cube.steps n u v s i
'V2.Sound.IOP.Cube.causal' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Cube.chain : ∀ {K : Type} [inst : Field K] (n : ℕ) (u v : V2.Sound.IOP.Cube.Vector K (n + 1))
  (r : Fin (n + 1) → K),
  V2.Sound.IOP.Chain (fun i => ↑(V2.Sound.IOP.Cube.steps n u v r i)) r (V2.Sound.IOP.dot u v)
    (V2.Sound.IOP.Cube.evaluate (n + 1) u r * V2.Sound.IOP.Cube.evaluate (n + 1) v r)
'V2.Sound.IOP.Cube.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.degreeRows : ∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : DecidableEq I] {n : ℕ}
  (P : Matrix I I (MvPolynomial (Fin n) K)) (r : I → ℕ),
  (∀ (i j : I), (P i j).totalDegree ≤ r i) → P.det.totalDegree ≤ ∑ i, r i
'V2.ZK.Honest.degreeRows' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.rankScreen : ∀ {A K I : Type} [inst : Fintype A] [inst_1 : Field K] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] {p : PMF A} {n d : ℕ} {a : ℝ} {x : A → Fin n → K},
  V2.ZK.Honest.Predict p x a →
    ∀ (P : Matrix I I (MvPolynomial (Fin n) K)) (r : I → ℕ),
      (∀ (i j : I), (P i j).totalDegree ≤ r i) →
        ∑ i, r i ≤ d →
          ∀ (witness : Fin n → K),
            (P.map ⇑(MvPolynomial.eval witness)).det ≠ 0 →
              ∃ s,
                Nonempty (V2.ZK.Honest.Chain s) ∧
                  ∀ (i : A), ¬V2.ZK.Honest.Chain.fails s i → (P.map ⇑(MvPolynomial.eval (x i))).rank = Fintype.card I
'V2.ZK.Honest.rankScreen' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.budgets : have w := 10 + 55 + 10 + 27 + 3 * 1024;
have v := 3 * 1024 + 55 + 7 + 6;
5 * w = 15870 ∧
  w + 64 * 6 + 84 * 3 + 14 * v = 47770 ∧ w + 128 * 6 + 168 * 3 + 21 * v = 70386 ∧ (4 + 8 + 12) * 21 * 255 = 128520
'V2.ZK.Honest.budgets' does not depend on any axioms
@V2.Sound.RO.Exchange.Strict.drawn : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : V2.Sound.Test) (pos : Fin Q)
  {P : (V2.Sound.IOP.Game D V2.Sound.Record.excluded i).coins → Prop},
  V2.Sound.RO.Exchange.Strict.draw e D packing t pos i P →
    ∃ w,
      V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing i (v.calls pos).2 =
          some w ∧
        P w
'V2.Sound.RO.Exchange.Strict.drawn' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.wiring : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  {t : V2.Sound.RO.Exchange.Trace} (c : V2.Sound.RO.Exchange.Strict.Claim D Q)
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (s : V2.Sound.IOP.Payment.Statement),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Wire D
      (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
      V2.Sound.RO.Exchange.Payload.decode l (V2.Sound.RO.Exchange.Strict.submission D c v s)
      (V2.Sound.RO.Exchange.Strict.calls D c v)
'V2.Sound.RO.Exchange.Strict.wiring' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.stopped : ∀ {A E Z : Type} [inst : Fintype A]
  (draw : A → V2.ZK.Honest.Tape V2.Sound.M V2.Sound.F V2.Sound.Record.excluded)
  (air : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F) (c : V2.ZK.Honest.Computation draw air) (p : PMF A)
  (other : A → E) (eta : A → V2.Sound.F) (fail : A → Prop)
  (encode : List V2.ZK.Honest.Reason → A → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
  (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (failure : List V2.ZK.Honest.Reason → PMF Z) (v : V2.ZK.Honest.ValidTrace air),
  (V2.ZK.avg p fun i => if fail i then 1 else 0) ≤ 2 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF →
    (∀ (g : E → V2.Sound.F),
        (V2.ZK.avg p fun i => if g (other i) = eta i then 1 else 0) ≤ V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF) →
      ∀ (L : V2.ZK.V V2.Sound.M 8250 → E → Module.End V2.Sound.F (V2.ZK.V V2.Sound.F 270)),
        (∀ (x : V2.ZK.V V2.Sound.M 8250) (i : A),
            (draw i).ready → ¬fail i → V2.ZK.Honest.Directions draw air c v i x (eta i) (L x (other i))) →
          V2.ZK.Close (V2.ZK.Hybrid.Lazy.digests draw air c p encode error e failure v)
            (V2.ZK.retry p (V2.ZK.Honest.guard draw) (V2.ZK.simulated (V2.ZK.Honest.publicData draw) encode error) 8 [])
            (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Hybrid.Lazy.stopped' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.later : ∀ {A K : Type} [inst : Fintype A] {p : PMF A} {n : ℕ} {a : ℝ} {x : A → Fin (n + 1) → K},
  V2.ZK.Honest.Predict p x a → V2.ZK.Honest.Predict p (Fin.tail ∘ x) a
'V2.ZK.Honest.later' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.saved : ∀ {A K : Type} [inst : Fintype A] [inst_1 : Field K] {n : ℕ} (y : A → Fin n → K) (u : A),
  V2.ZK.Honest.recoverPoint y (V2.ZK.Honest.fibre y u) = y u
'V2.ZK.Honest.saved' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Honest.construct : ∀ {A K : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {x : A → Fin n → K},
  V2.ZK.Honest.Predict p x a →
    ∀ (f : MvPolynomial (Fin n) K),
      f ≠ 0 → f.totalDegree ≤ d → ∃ s c, ∀ (i : A), c.state (Fin.last n) i = (MvPolynomial.eval (x i)) f
'V2.ZK.Honest.construct' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.nonceMaster : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) (i : Fin 8),
  V2.Sound.RO.Exchange.digest (V2.ZK.Hybrid.Lazy.Forest.master a i) (V2.ZK.Hybrid.Lazy.Forest.domain.length + 32) =
    a.nonce i
'V2.ZK.Hybrid.Lazy.Forest.nonceMaster' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.nonceTree : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) (d : V2.Sound.RO.Digest)
  (i : V2.ZK.Hybrid.Lazy.Forest.Tree),
  V2.Sound.RO.Exchange.digest (V2.ZK.Hybrid.Lazy.Forest.seed a d i) (V2.ZK.Hybrid.Lazy.Forest.leafDomain.length + 65) =
    a.nonce i.1
'V2.ZK.Hybrid.Lazy.Forest.nonceTree' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.tagDistinct : ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Tree),
  i.1 = j.1 → V2.ZK.Hybrid.Lazy.Forest.tag i = V2.ZK.Hybrid.Lazy.Forest.tag j → i = j
'V2.ZK.Hybrid.Lazy.Forest.tagDistinct' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.different : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) (x : Fin 8 → V2.Sound.RO.Digest)
  (j : V2.ZK.Hybrid.Lazy.Forest.Tree),
  V2.ZK.Hybrid.Lazy.Forest.secondKey a x j ∉ Set.range (V2.ZK.Hybrid.Lazy.Forest.firstKey a)
'V2.ZK.Hybrid.Lazy.Forest.different' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.masters : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs),
  Function.Injective a.nonce → Function.Injective (V2.ZK.Hybrid.Lazy.Forest.firstKey a)
'V2.ZK.Hybrid.Lazy.Forest.masters' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.treeKeys : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs),
  Function.Injective a.nonce →
    ∀ (x : Fin 8 → V2.Sound.RO.Digest), Function.Injective (V2.ZK.Hybrid.Lazy.Forest.secondKey a x)
'V2.ZK.Hybrid.Lazy.Forest.treeKeys' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.seeds : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) {X : Type},
  Function.Injective a.nonce →
    ∀ (k : (Fin 8 → V2.Sound.RO.Digest) → (V2.ZK.Hybrid.Lazy.Forest.Tree → V2.Sound.RO.Digest) → PMF X),
      V2.ZK.Hybrid.Lazy.Forest.ProductLaw (V2.ZK.Hybrid.Lazy.Forest.firstKey a) (V2.ZK.Hybrid.Lazy.Forest.secondKey a) k
'V2.ZK.Hybrid.Lazy.Forest.seeds' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Hybrid.Lazy.Forest.seedSiteInj : Function.Injective V2.ZK.Hybrid.Lazy.Forest.seedSite
'V2.ZK.Hybrid.Lazy.Forest.seedSiteInj' depends on axioms: [propext]
V2.ZK.Hybrid.Lazy.Forest.countOther : Fintype.card V2.ZK.Hybrid.Lazy.Forest.NonTree = 525144 ∧
  Fintype.card V2.ZK.Hybrid.Lazy.Forest.All = 151520064 ∧ Fintype.card V2.ZK.Hybrid.Lazy.Forest.All < 2 ^ 28
'V2.ZK.Hybrid.Lazy.Forest.countOther' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.ZK.Hybrid.Lazy.Forest.tapesLaw : ∀ {W : Type}
  (k :
    (Fin 21345 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair) →
      (Fin 8250 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair) → (Fin 3072 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair) → PMF W),
  ((PMF.uniformOfFintype (V2.ZK.Hybrid.Lazy.Forest.Expanders → V2.Sound.RO.Digest)).bind fun h =>
      k (V2.ZK.Hybrid.Lazy.Forest.tapes h).1 (V2.ZK.Hybrid.Lazy.Forest.tapes h).2.1
        (V2.ZK.Hybrid.Lazy.Forest.tapes h).2.2) =
    (PMF.uniformOfFintype (Fin 21345 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair)).bind fun x =>
      (PMF.uniformOfFintype (Fin 8250 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair)).bind fun y =>
        (PMF.uniformOfFintype (Fin 3072 → V2.ZK.Hybrid.Lazy.PrivateDraws.Pair)).bind fun z => k x y z
'V2.ZK.Hybrid.Lazy.Forest.tapesLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.valueAt : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    ∀ (r : ℕ),
      r = 1008 ∨ r = 1010 ∨ r = 1012 →
        V2.Sound.IOP.Payment.bounded (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) r 10)
'V2.Sound.IOP.Payment.valueAt' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.equations : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    ∀ i < 36,
      V2.Sound.IOP.Payment.conservation s (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1014)
          (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1015) i =
        0
'V2.Sound.IOP.Payment.equations' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.linksAt : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 44 6 =
        V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1008 10 ∧
      (s.transfer = true →
          V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 460 6 =
            V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1010 10) ∧
        V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 508 6 =
            V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1012 10 ∧
          V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1008 10 =
              V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1014 0 ∧
            V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1010 10 =
                V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1014 1 ∧
              V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1012 10 =
                  V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1015 1 ∧
                V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1014 2 =
                  V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1015 0
'V2.Sound.IOP.Payment.linksAt' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.payout : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    s.transfer = false →
      V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 1010 10 = (algebraMap V2.Sound.M V2.Sound.F) s.amount
'V2.Sound.IOP.Payment.payout' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.spend : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M)
  (u : V2.Sound.IOP.Payment.Public),
  V2.Sound.IOP.Payment.validate u = some s →
    V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
      ∃ input paid change,
        ZMod.val input < 2 ^ 30 ∧
          ZMod.val paid < 2 ^ 30 ∧
            ZMod.val change < 2 ^ 30 ∧
              V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 44 6 =
                  (algebraMap V2.Sound.M V2.Sound.F) input ∧
                V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 508 6 =
                    (algebraMap V2.Sound.M V2.Sound.F) change ∧
                  (s.transfer = true →
                      V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) 460 6 =
                        (algebraMap V2.Sound.M V2.Sound.F) paid) ∧
                    (s.transfer = false → paid = s.amount ∧ 0 < ZMod.val paid) ∧
                      ZMod.val input = ZMod.val paid + ZMod.val change + ZMod.val s.fee
'V2.Sound.IOP.Payment.spend' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.selectedTest : ∀ {K I : Type} [inst : Field K] [inst_1 : Nonempty I] {d : ℕ}
  (f : I → Polynomial K) (h : ∀ (i : I), (f i).natDegree ≤ d) (t : V2.Sound.Polys K 469 d) (j : Fin 469),
  t j = V2.Sound.IOP.Payment.singleTest f h → V2.Sound.IOP.ChecksRow t f
'V2.Sound.IOP.Payment.selectedTest' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.contractPrefix : ∀ {K : Type} [inst : Field K] (f : V2.Sound.IOP.Bits → K) (r s : Fin 10 → K)
  (n : ℕ), (∀ (j : Fin 10), ↑j < n → r j = s j) → V2.Sound.IOP.contract r f n = V2.Sound.IOP.contract s f n
'V2.Sound.IOP.Payment.contractPrefix' depends on axioms: [propext, Quot.sound]
@V2.Sound.IOP.Payment.erasePrefix : ∀ {K : Type} [inst : Field K] (f : V2.Sound.IOP.Bits → K) (r : Fin 10 → K)
  (i : Fin 10), V2.Sound.IOP.erasePoly (V2.Sound.prefixAt i r) f i = V2.Sound.IOP.erasePoly r f i
'V2.Sound.IOP.Payment.erasePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.firstTable : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row)
  (truth : V2.Sound.IOP.Payment.Truth D) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (j : Fin 469),
  ↑((V2.Sound.IOP.msg D V2.Sound.Record.excluded w (V2.Sound.IOP.Payment.strategy D s C₀ T bits truth)
            V2.Sound.Test.fold₀).discrepancy
        j) =
    V2.Sound.IOP.firstError D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded T w
      (Classical.choose (V2.Sound.IOP.Payment.candidates D C₀ T) j)
'V2.Sound.IOP.Payment.firstTable' depends on axioms: [propext, Classical.choice, Quot.sound]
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
      (V2.Sound.IOP.Payment.strategy D s C₀ T bits truth) bits (V2.Sound.IOP.Payment.links s)
'V2.Sound.IOP.Payment.tables' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.paths : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (p : V2.Sound.IOP.Payment.Public) {t : V2.Sound.RO.Exchange.Trace} (c : V2.Sound.RO.Exchange.Strict.Claim D Q)
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.opened D layout t c →
      V2.Sound.RO.Paths D V2.Sound.Record.excluded c.w layout
        (V2.Sound.RO.Exchange.Strict.submission D c v p.toStatement).roots c.leaves l
'V2.Sound.RO.Exchange.Strict.paths' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.completeBytes : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (p : V2.Sound.IOP.Payment.Public) {t : V2.Sound.RO.Exchange.Trace} (c : V2.Sound.RO.Exchange.Strict.Claim D Q)
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Clean (fun x x_1 x_2 => False) l →
    V2.Sound.RO.Paths D V2.Sound.Record.excluded c.w layout
        (V2.Sound.RO.Exchange.Strict.submission D c v p.toStatement).roots c.leaves l →
      V2.Sound.RO.complete layout (V2.Sound.RO.Exchange.Strict.submission D c v p.toStatement).roots =
        V2.Sound.RO.Exchange.Strict.allLeaves D layout t c
'V2.Sound.RO.Exchange.Strict.completeBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.transfer : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes) (order : V2.Sound.IOP.Scan)
  (parseMessages :
    (V2.Sound.Test → ℕ → V2.Sound.RO.Exchange.Bytes) → Option (V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G))
  (aux : V2.Sound.RO.Exchange.Auxiliary D (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))) (p : V2.Sound.IOP.Payment.Public)
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Clean (fun x x_1 x_2 => False) l →
    V2.Sound.RO.Exchange.Strict.failed e D packing layout order parseMessages p Q t →
      V2.Sound.RO.win D layout order
        (V2.Sound.RO.Exchange.parsed D
          (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
          (V2.Sound.RO.Exchange.readPrefix D layout
            (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
            V2.Sound.RO.Exchange.Payload.decode aux)
          layout (V2.Sound.RO.Exchange.Strict.registered u e D packing parseMessages p Q))
        l
'V2.Sound.RO.Exchange.Strict.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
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
V2.Sound.IOP.Payment.unpack : ∀ (f : V2.Sound.IOP.Payment.State) (g : ℕ),
  (∀ (i : Fin 4), f (4 * g + ↑i) ∈ V2.Sound.IOP.Payment.small) →
    V2.Sound.IOP.Payment.pack f g = 0 → ∀ (j : Fin 4), f (4 * g + ↑j) = 0
'V2.Sound.IOP.Payment.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.binaryRange : ∀ (v : V2.Sound.IOP.Payment.State),
  (∀ i < 30, V2.Sound.IOP.Payment.bits v i = 0) → ∃ n < 2 ^ 30, V2.Sound.IOP.Payment.binaryValue v = ↑n
'V2.Sound.IOP.Payment.binaryRange' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.coefficient : ∀ (a : V2.Sound.IOP.Payment.BaseTrace) (i : V2.Sound.IOP.Link)
  (e : V2.Sound.IOP.Payment.Endpoint),
  ∀ k < e.width, (V2.Sound.IOP.Payment.pattern a i e).coeff (k + 1) = V2.Sound.IOP.Payment.cell a e.r (e.start + k)
'V2.Sound.IOP.Payment.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.connected : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (i : V2.Sound.IOP.Link),
  V2.Sound.IOP.Payment.difference s a i = 0 →
    V2.Sound.IOP.Payment.enabled s i = true →
      ∀ k < (V2.Sound.IOP.Payment.edge i).src.width,
        k < (V2.Sound.IOP.Payment.edge i).dst.width →
          V2.Sound.IOP.Payment.cell a (V2.Sound.IOP.Payment.edge i).src.r
              ((V2.Sound.IOP.Payment.edge i).src.start + k) =
            V2.Sound.IOP.Payment.cell a (V2.Sound.IOP.Payment.edge i).dst.r
              ((V2.Sound.IOP.Payment.edge i).dst.start + k)
'V2.Sound.IOP.Payment.connected' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.validated : ∀ (u : V2.Sound.IOP.Payment.Public) (s : V2.Sound.IOP.Payment.Statement),
  V2.Sound.IOP.Payment.validate u = some s ↔ V2.Sound.IOP.Payment.validPublic u ∧ u.toStatement = s
'V2.Sound.IOP.Payment.validated' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.withdrawal : ∀ (u : V2.Sound.IOP.Payment.Public) {s : V2.Sound.IOP.Payment.Statement},
  V2.Sound.IOP.Payment.validate u = some s →
    s.transfer = false →
      0 < ZMod.val s.amount ∧
        ZMod.val s.amount < 2 ^ 30 ∧ u.destination ≠ 0 ∧ s.appendIndex < 2 ^ 20 ∧ u.next = s.appendIndex + 1
'V2.Sound.IOP.Payment.withdrawal' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.frontier : ∀ (u : V2.Sound.IOP.Payment.Public) {s : V2.Sound.IOP.Payment.Statement},
  V2.Sound.IOP.Payment.validate u = some s →
    ∀ (digest : V2.Sound.IOP.Payment.Digest),
      (V2.Sound.IOP.Payment.carry s < 20 → s.after (V2.Sound.IOP.Payment.carry s) = digest) →
        ∀ j < 20,
          s.after j =
            if j = V2.Sound.IOP.Payment.carry s then digest
            else
              if j < V2.Sound.IOP.Payment.carry s ∨ s.appendIndex.testBit j = false then V2.Sound.IOP.Payment.emptyAt j
              else s.frontier j
'V2.Sound.IOP.Payment.frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.noWrap : ∀ {a b d : V2.Sound.M},
  ZMod.val a < 2 ^ 30 →
    ZMod.val b < 2 ^ 30 →
      (algebraMap V2.Sound.M V2.Sound.F) d - (algebraMap V2.Sound.M V2.Sound.F) a -
            (algebraMap V2.Sound.M V2.Sound.F) b =
          0 →
        ZMod.val d = ZMod.val a + ZMod.val b
'V2.Sound.IOP.Payment.noWrap' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.conservationNat : ∀ (u : V2.Sound.IOP.Payment.Public) {s : V2.Sound.IOP.Payment.Statement},
  V2.Sound.IOP.Payment.validate u = some s →
    ∀ {input paid change rest : V2.Sound.M},
      ZMod.val paid < 2 ^ 30 →
        ZMod.val change < 2 ^ 30 →
          ZMod.val rest < 2 ^ 30 →
            V2.Sound.IOP.Payment.conservation s
                  (fun i => (algebraMap V2.Sound.M V2.Sound.F) (if i = 0 then input else if i = 1 then paid else rest))
                  (fun i => (algebraMap V2.Sound.M V2.Sound.F) (if i = 0 then rest else change)) 33 =
                0 →
              V2.Sound.IOP.Payment.conservation s
                    (fun i =>
                      (algebraMap V2.Sound.M V2.Sound.F) (if i = 0 then input else if i = 1 then paid else rest))
                    (fun i => (algebraMap V2.Sound.M V2.Sound.F) (if i = 0 then rest else change)) 34 =
                  0 →
                ZMod.val input = ZMod.val paid + ZMod.val change + ZMod.val s.fee
'V2.Sound.IOP.Payment.conservationNat' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.binaryLow : ∀ {v : V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.low v → V2.Sound.IOP.Payment.binaryValue v ∈ V2.Sound.IOP.Payment.small
'V2.Sound.IOP.Payment.binaryLow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.bitsLow : ∀ {v : V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.low v → V2.Sound.IOP.Payment.low (V2.Sound.IOP.Payment.bits v)
'V2.Sound.IOP.Payment.bitsLow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.amountLow : ∀ {z y x : V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.low z →
    V2.Sound.IOP.Payment.low y →
      V2.Sound.IOP.Payment.low x → V2.Sound.IOP.Payment.low (V2.Sound.IOP.Payment.amount z y x)
'V2.Sound.IOP.Payment.amountLow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.consLow : ∀ {s : V2.Sound.IOP.Payment.Statement} {z y : V2.Sound.IOP.Payment.State},
  V2.Sound.IOP.Payment.low z →
    V2.Sound.IOP.Payment.low y → V2.Sound.IOP.Payment.low (V2.Sound.IOP.Payment.conservation s z y)
'V2.Sound.IOP.Payment.consLow' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.rangeOfBits : ∀ {f : V2.Sound.IOP.Payment.State} {a : V2.Sound.F},
  (∀ i < 30, V2.Sound.IOP.Payment.bits f i = 0) →
    a - V2.Sound.IOP.Payment.binaryValue f = 0 → V2.Sound.IOP.Payment.bounded a
'V2.Sound.IOP.Payment.rangeOfBits' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.amountBound : ∀ {z y x : V2.Sound.IOP.Payment.State},
  (∀ i < 36, V2.Sound.IOP.Payment.amount z y x i = 0) → V2.Sound.IOP.Payment.bounded (z 10)
'V2.Sound.IOP.Payment.amountBound' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.restBound : ∀ {s : V2.Sound.IOP.Payment.Statement} {z y : V2.Sound.IOP.Payment.State},
  (∀ i < 36, V2.Sound.IOP.Payment.conservation s z y i = 0) → V2.Sound.IOP.Payment.bounded (z 2)
'V2.Sound.IOP.Payment.restBound' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.Sound.IOP.Payment.smallCells : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (a : V2.Sound.IOP.Witness V2.Sound.M) (r : ℕ),
  V2.Sound.IOP.Payment.low (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) r)
'V2.Sound.IOP.Payment.smallCells' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.packed : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    ∀ r < 1024,
      ∀ g < 24,
        V2.Sound.IOP.Payment.pack
            (V2.Sound.IOP.Payment.payment s r (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) r)
              (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) (r + 1))
              (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) (r ^^^ 12)))
            g =
          0
'V2.Sound.IOP.Payment.packed' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.IOP.Payment.extract : ∀ {s : V2.Sound.IOP.Payment.Statement}
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a →
    ∀ r < 1024,
      ∀ (f : V2.Sound.IOP.Payment.State),
        V2.Sound.IOP.Payment.low f →
          (∀ (i : ℕ),
              48 ≤ i →
                i < 84 →
                  V2.Sound.IOP.Payment.payment s r (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) r)
                      (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) (r + 1))
                      (V2.Sound.IOP.Payment.cell (V2.Sound.IOP.Payment.ordered D a) (r ^^^ 12)) i =
                    f (i - 48)) →
            ∀ j < 36, f j = 0
'V2.Sound.IOP.Payment.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
@V2.Sound.RO.Exchange.Strict.Read.mk : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {t : V2.Sound.RO.Exchange.Trace} {c : V2.Sound.RO.Exchange.Strict.Claim D Q},
  (∀ (i : V2.Sound.Test),
      i ≠ V2.Sound.Test.masked →
        i ≠ V2.Sound.Test.finalRounds →
          V2.Sound.RO.Exchange.Strict.framedAt e t (c.script i 0) i 0 ∧
            V2.Sound.RO.Exchange.Strict.draw e D packing t (c.script i 0).pos i fun x => x = c.w i) →
    (∀ (j : Fin 10),
        V2.Sound.RO.Exchange.Strict.framedAt e t (c.script V2.Sound.Test.masked ↑j) V2.Sound.Test.masked ↑j ∧
          V2.Sound.RO.Exchange.Strict.draw e D packing t (c.script V2.Sound.Test.masked ↑j).pos V2.Sound.Test.masked
            fun y => y j = c.w V2.Sound.Test.masked j) →
      (∀ (j : Fin 6),
          V2.Sound.RO.Exchange.Strict.framedAt e t (c.script V2.Sound.Test.finalRounds ↑j) V2.Sound.Test.finalRounds
              ↑j ∧
            V2.Sound.RO.Exchange.Strict.draw e D packing t (c.script V2.Sound.Test.finalRounds ↑j).pos
              V2.Sound.Test.finalRounds fun y => y j = c.w V2.Sound.Test.finalRounds j) →
        (∀ (i : V2.Sound.Test),
            i = V2.Sound.Test.ood ∨
                i = V2.Sound.Test.affineBatch ∨ i = V2.Sound.Test.fold₀ ∨ i = V2.Sound.Test.queries →
              V2.Sound.RO.Exchange.Strict.precedes D t c i V2.Sound.Test.copy ∧
                V2.Sound.RO.Exchange.Strict.precedes D t c i V2.Sound.Test.theta) →
          V2.Sound.RO.Exchange.Strict.precedes D t c V2.Sound.Test.queries V2.Sound.Test.fold₁ →
            V2.Sound.RO.Exchange.Strict.precedes D t c V2.Sound.Test.fold₀ V2.Sound.Test.affineBatch →
              V2.Sound.RO.Exchange.Strict.precedes D t c V2.Sound.Test.queries V2.Sound.Test.affineBatch ∧
                  V2.Sound.RO.Exchange.Strict.precedes D t c V2.Sound.Test.queries V2.Sound.Test.fold₀ →
                V2.Sound.RO.Exchange.Payload.parseFinal
                      (List.drop 38 (V2.Sound.RO.Exchange.Strict.input t (c.script V2.Sound.Test.queries 0).pos)) =
                    some c.messages.final →
                  V2.Sound.RO.Exchange.Strict.Read e D packing t c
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
                    V2.ZK.Hybrid.Lazy.digests (V2.ZK.Honest.Trial.model e node) air c
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error e failure v →
                  V2.ZK.Campaign.Context View Q (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.execute h prover))
                    (V2.ZK.Hybrid.Lazy.simulator h (V2.ZK.Honest.Trial.model e node)
                      (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) encode error s)
V2.Sound.IOP.Payment.completeAir : V2.Sound.IOP.Payment.Statement →
  V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G → V2.Sound.IOP.Air V2.Sound.F V2.Sound.G
'V2.Sound.IOP.Payment.completeAir' depends on axioms: [propext, Classical.choice, Quot.sound]
V2.ZK.Honest.Trial.pointsOf : Fin V2.Sound.RO.orderF ≃ V2.Sound.F →
  (V2.Sound.Line₁ → V2.Sound.M) → V2.ZK.Honest.Trial.Rest → V2.ZK.Concrete.Points
'V2.ZK.Honest.Trial.pointsOf' depends on axioms: [propext, Classical.choice, Quot.sound]
```
