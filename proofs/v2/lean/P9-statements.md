# Pass 9 Lean statements and axiom dependencies

I ran [Audit.lean](P9/Audit.lean) at `bf1e1e86335ed996e7cc8dde820a13c4cc9850a5`. Each declaration has its inferred type followed by the result of `#print axioms`.

I suppressed proof terms when printing types. For `sameListAt`, the two suppressed arguments of `choose` are the candidate existence proofs. The full equality in [Guide.lean](P9/Guide.lean) is

```lean
(candidates D C₀ (messages D layout a)).choose = (candidates D C₀ (messages D layout b)).choose
```

## [Absorption.lean](P9/Absorption.lean)

```text
@V2.Sound.RO.Exchange.Strict.Sequential.cutAt : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace)
  (b : V2.Sound.RO.Exchange.Strict.Script Q) (x claims : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (pre post : List ℕ) (r : ℕ) (a z : V2.Sound.RO.Digest),
  List.foldlM (V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops) a (pre ++ r :: post) = some z →
    ∃ d u,
      List.foldlM (V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops) a pre = some d ∧
        V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops d r = some u ∧
          List.foldlM (V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops) u post = some z
'V2.Sound.RO.Exchange.Strict.Sequential.cutAt' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.allFrames : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace)
  (b : V2.Sound.RO.Exchange.Strict.Script Q) (x claims : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (pubBytes : V2.Sound.RO.Exchange.Bytes)
  (z : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.Strict.Sequential.parseProof t b x claims stops pubBytes = some z →
    ∃ a,
      List.lookup (V2.Sound.RO.Exchange.header ++ pubBytes ++ V2.Sound.RO.Exchange.Strict.Sequential.slice x 16 32) t =
          some a ∧
        ∀ (pre : List ℕ) (r : ℕ) (post : List ℕ),
          V2.Sound.RO.Exchange.Strict.Sequential.rows = pre ++ r :: post →
            ∃ d f v u,
              List.foldlM (V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops) a pre = some d ∧
                V2.Sound.RO.Exchange.Strict.Sequential.frameBytes x claims r = some f ∧
                  V2.Sound.RO.Exchange.Strict.input t
                        (b (V2.Sound.RO.Exchange.stageOf r).1 (V2.Sound.RO.Exchange.stageOf r).2).pos =
                      V2.Sound.RO.Exchange.octets d ++ f ∧
                    List.lookup (V2.Sound.RO.Exchange.octets d ++ f) t = some v ∧
                      V2.Sound.RO.Exchange.Strict.Sequential.squeezeRow t stops r v = some u ∧
                        List.foldlM (V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops) u post = some z
'V2.Sound.RO.Exchange.Strict.Sequential.allFrames' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.fourth : 4 ≠ 0 →
  ∀ (data : V2.Sound.RO.Exchange.Bytes) (y : V2.Sound.G),
    V2.Sound.IOP.foldIn ↑(V2.Sound.RO.Exchange.Strict.Sequential.foldRound data y) = y
'V2.Sound.RO.Exchange.Strict.Sequential.fourth' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.folds : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (a : V2.Sound.RO.Exchange.Strict.Sequential.Packet D),
  V2.Sound.IOP.Codes D →
    V2.Sound.IOP.foldIn ↑(V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).first =
        V2.Sound.IOP.claim D V2.Sound.Record.excluded (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a) a.w ∧
      V2.Sound.IOP.foldIn ↑(V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).second =
        V2.Sound.IOP.firstOut D V2.Sound.Record.excluded (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a)
          a.w
'V2.Sound.RO.Exchange.Strict.Sequential.folds' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.semantic : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (a : V2.Sound.RO.Exchange.Strict.Sequential.Packet D),
  V2.Sound.IOP.Chain (fun i => ↑((V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).semantic i))
    (a.w V2.Sound.Test.masked) (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).total
    (V2.Sound.IOP.Sequential.running
      (fun j => V2.Sound.RO.Exchange.Strict.Sequential.sem (a.body V2.Sound.Test.masked ↑j)) (a.w V2.Sound.Test.masked)
      (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).total 10)
'V2.Sound.RO.Exchange.Strict.Sequential.semantic' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.certificate : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (a : V2.Sound.RO.Exchange.Strict.Sequential.Packet D),
  V2.Sound.RO.Exchange.Strict.Sequential.readG (a.body V2.Sound.Test.finalBatch 0) 0 =
      V2.Sound.IOP.secondOut D V2.Sound.Record.excluded (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a)
        a.w →
    V2.Sound.RO.Exchange.Strict.Sequential.readG (a.body V2.Sound.Test.finalBatch 0) 1 =
        V2.Sound.IOP.queryClaim D V2.Sound.Record.excluded (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a)
          a.w →
      V2.Sound.IOP.Chain (fun i => ↑((V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).certificate i))
        (V2.Sound.IOP.lastPoint D V2.Sound.Record.excluded a.w)
        (V2.Sound.IOP.lastClaim D V2.Sound.Record.excluded (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a)
          a.w)
        (V2.Sound.IOP.Sequential.running
          (fun j => V2.Sound.RO.Exchange.Strict.Sequential.quad (a.body V2.Sound.Test.finalRounds ↑j))
          (V2.Sound.IOP.lastPoint D V2.Sound.Record.excluded a.w) (V2.Sound.RO.Exchange.Strict.Sequential.startLast D a)
          6)
'V2.Sound.RO.Exchange.Strict.Sequential.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Agreement.lean](P9/Agreement.lean)

```text
@V2.Sound.RO.Exchange.Strict.Sequential.remembered : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
    ∀ {i : V2.Sound.Test} {k : ℕ},
      k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
        ∀ (j : V2.Sound.Test),
          ∀ n < V2.Sound.RO.Exchange.Strict.Sequential.arity j,
            V2.Sound.RO.Exchange.Strict.Sequential.prior i k j n →
              ∀ (y : (V2.Sound.IOP.Game D V2.Sound.Record.excluded j).coins),
                V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing j
                      (v.calls (c.script j n).pos).2 =
                    some y →
                  V2.Sound.RO.Exchange.Strict.Sequential.drawAt D
                      (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
                      (V2.Sound.RO.Exchange.Strict.calls D c v i k).path j n =
                    y
'V2.Sound.RO.Exchange.Strict.Sequential.remembered' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.semCoin : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      ∀ {i : V2.Sound.Test} {k : ℕ},
        k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
          ∀ (j : Fin 10),
            V2.Sound.RO.Exchange.Strict.Sequential.prior i k V2.Sound.Test.masked ↑j →
              V2.Sound.RO.Exchange.Strict.Sequential.previous D
                  (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
                  (V2.Sound.RO.Exchange.Strict.calls D c v i k).path V2.Sound.Test.masked j =
                c.w V2.Sound.Test.masked j
'V2.Sound.RO.Exchange.Strict.Sequential.semCoin' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.lastCoin : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      ∀ {i : V2.Sound.Test} {k : ℕ},
        k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
          ∀ (j : Fin 6),
            V2.Sound.RO.Exchange.Strict.Sequential.prior i k V2.Sound.Test.finalRounds ↑j →
              V2.Sound.RO.Exchange.Strict.Sequential.previous D
                  (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
                  (V2.Sound.RO.Exchange.Strict.calls D c v i k).path V2.Sound.Test.finalRounds j =
                c.w V2.Sound.Test.finalRounds j
'V2.Sound.RO.Exchange.Strict.Sequential.lastCoin' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.pastCoin : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      ∀ {i : V2.Sound.Test} {k : ℕ},
        k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
          ∀ (j : V2.Sound.Test),
            j.ctorIdx < i.ctorIdx →
              V2.Sound.RO.Exchange.Strict.Sequential.previous D
                  (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
                  (V2.Sound.RO.Exchange.Strict.calls D c v i k).path j =
                c.w j
'V2.Sound.RO.Exchange.Strict.Sequential.pastCoin' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.agreement : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      ∀ {i : V2.Sound.Test} {k : ℕ},
        k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
          ∀ (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes),
            V2.Sound.RO.Exchange.Strict.Sequential.Agrees D
              (V2.Sound.RO.Exchange.Strict.Sequential.view layout D packing c v i k) i k
              (V2.Sound.RO.Exchange.Strict.Sequential.whole layout D c v)
'V2.Sound.RO.Exchange.Strict.Sequential.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Allocation.lean](P9/Allocation.lean)

```text
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cancel : ∀ {A B C D : Type} [inst : Fintype A]
  [inst_1 : Fintype B] [inst_2 : Fintype C] [inst_3 : Fintype D] [Nonempty A],
  Fintype.card (A × B) = Fintype.card ((A × C) × D) → Fintype.card B = Fintype.card (C × D)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.surplus : Fintype.card
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Rest =
  Fintype.card
    (V2.ZK.Hybrid.Lazy.Observer.High × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.surplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rows : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin 8) (j : Fin 10),
  ((V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc x).1.1 i).1 j =
    x
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old (V2.ZK.Hybrid.Lazy.Forest.Derivation.order (i, j))))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rows' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocks : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin 8)
  (j : V2.ZK.Hybrid.Lazy.Forest.Expanders),
  ((V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc x).1.1 i).2.1 j =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockAt (i, j))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.coordinates : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin 8) (j : Fin 3) (k : Fin 16)
  (l : Fin 22),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pool x i).1.1 j k =
      x
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt
          (i, V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.number (Sum.inl (j, k)))) ∧
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pool x i).2 l =
      x
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt
          (i, V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinary l))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.queries : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin 8),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pool x i).1.2 =
    (V2.Sound.RO.Exchange.scanWords.symm fun j =>
        x
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt
            (i, V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.number (Sum.inr (Sum.inl j))))).1
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords ≃
  V2.ZK.Hybrid.Lazy.Observer.Draw × V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Binding.lean](P9/Binding.lean)

```text
V2.Sound.RO.Exchange.Strict.Sequential.prefixSize : ∀ (r : ℕ) (tag : V2.Sound.RO.Exchange.Bytes) (n : ℕ),
  r ≤ 55 →
    V2.Sound.RO.Exchange.shape r = some (tag, n) →
      38 + List.length tag = if (V2.Sound.RO.Exchange.stageOf r).1.ctorIdx ≤ V2.Sound.Test.ood.ctorIdx then 39 else 38
'V2.Sound.RO.Exchange.Strict.Sequential.prefixSize' depends on axioms: [propext, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.bodyRead : ∀ (r : ℕ) (tag : V2.Sound.RO.Exchange.Bytes) (n : ℕ)
  (d : V2.Sound.RO.Digest) (data : V2.Sound.RO.Exchange.Bytes),
  r ≤ 55 →
    V2.Sound.RO.Exchange.shape r = some (tag, n) →
      V2.Sound.RO.Exchange.Strict.Sequential.payload (V2.Sound.RO.Exchange.stageOf r).1
          (V2.Sound.RO.Exchange.octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ V2.Sound.RO.Exchange.le32 n) ++ data)) =
        data
'V2.Sound.RO.Exchange.Strict.Sequential.bodyRead' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.boundBody : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace)
  (b : V2.Sound.RO.Exchange.Strict.Script Q) (x claims : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (pubBytes : V2.Sound.RO.Exchange.Bytes)
  (z : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.Strict.Sequential.parseProof t b x claims stops pubBytes = some z →
    ∀ (r : ℕ) (tag : V2.Sound.RO.Exchange.Bytes) (n : ℕ),
      r ∈ V2.Sound.RO.Exchange.Strict.Sequential.rows →
        V2.Sound.RO.Exchange.shape r = some (tag, n) →
          (V2.Sound.RO.Exchange.stageOf r).2 <
              V2.Sound.RO.Exchange.Strict.Sequential.arity (V2.Sound.RO.Exchange.stageOf r).1 →
            V2.Sound.RO.Exchange.Strict.Sequential.bodies t b (V2.Sound.RO.Exchange.stageOf r).1
                (V2.Sound.RO.Exchange.stageOf r).2 =
              V2.Sound.RO.Exchange.Strict.Sequential.pieces x claims r n
'V2.Sound.RO.Exchange.Strict.Sequential.boundBody' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.claimBytes : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace)
  (b : V2.Sound.RO.Exchange.Strict.Script Q) (x claims : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (pubBytes : V2.Sound.RO.Exchange.Bytes)
  (z : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.Strict.Sequential.parseProof t b x claims stops pubBytes = some z →
    V2.Sound.RO.Exchange.Strict.Sequential.bodies t b V2.Sound.Test.finalBatch 0 = claims
'V2.Sound.RO.Exchange.Strict.Sequential.claimBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [BlockKeys.lean](P9/BlockKeys.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockLen : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
  List.length (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockKey x i) =
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.lengthOf i.2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockRange : ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Expanders),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.lengthOf i ∈ [36, 37, 69, 79]
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockRange' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fRow : ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Blocks 3072),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.col i.1 =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.col j.1 →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.suffix (Sum.inr (Sum.inr i)) =
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.suffix (Sum.inr (Sum.inr j)) →
      i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fRow' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockInj : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockKey x i =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockKey x j →
        i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockInj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLength : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
  List.length (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x i) =
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLen i.2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedRange : ∀ (j : Fin 5),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLen j ∈ [182, 184, 135, 137]
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedInj : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x i =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x j →
        i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedInj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Bound.lean](P9/Bound.lean)

```text
V2.Sound.RO.Exchange.Strict.Sequential.restore : ∀ (u : V2.Sound.RO.Exchange.User)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (p : V2.Sound.IOP.Payment.Public) (C₀ : V2.Sound.IOP.Codes D) (Q : ℕ),
  V2.Sound.RO.Restoration D layout (V2.Sound.RO.Exchange.Strict.Sequential.submissions u e D layout packing p Q)
    (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
    (V2.Sound.RO.Exchange.book D C₀
      (V2.Sound.RO.Exchange.readPrefix D layout
        (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
        V2.Sound.RO.Exchange.Payload.decode
        (V2.Sound.RO.Exchange.Strict.Sequential.aux D layout p.toStatement C₀ packing)))
    C₀
'V2.Sound.RO.Exchange.Strict.Sequential.restore' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.paymentBound : ∀ (u : V2.Sound.RO.Exchange.User)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (p : V2.Sound.IOP.Payment.Public) (scan : V2.Sound.IOP.Scan),
  V2.Sound.IOP.Codes D →
    V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
      ∀ (Q : ℕ),
        V2.Sound.prob
              (V2.Sound.event fun y =>
                V2.Sound.RO.Exchange.Strict.Sequential.failure e D layout packing p scan Q
                  (V2.Sound.RO.Exchange.byteRun u Q [] y)) ≤
            ↑Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q ∧
          V2.Sound.RO.factor - 1 < 1 / 2 ^ 95 ∧ V2.Sound.RO.factor * V2.Sound.readLimit < V2.Sound.R
'V2.Sound.RO.Exchange.Strict.Sequential.paymentBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Cache.lean](P9/Cache.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.small : ∀
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Exposure a),
  (V2.ZK.avg (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) fun x =>
      if V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.riskAt f h i x then 1 else 0) ≤
    1 / ↑V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.small' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fresh : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  {a : ℕ} (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a) (d : V2.Sound.RO.Digest)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  (∀ (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Exposure a),
      ¬V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.riskAt f h i x) →
    V2.ZK.Hybrid.Lazy.Fresh h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f) x
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cached : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  {a : ℕ} (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a) {V : Type}
  (k : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords → PMF V),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment fun w => k (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.real p b f h w).1)
    (V2.ZK.Hybrid.experiment k) (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cost a)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.disjoint : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.both
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.real : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.ZK.Hybrid.Lazy.Forest.Payload →
    (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
      {a : ℕ} →
        V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords →
            V2.ZK.Hybrid.Labels V2.ZK.Hybrid.internal V2.Sound.RO.radix ×
              V2.ZK.Hybrid.Lazy.Cache V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Channels.lean](P9/Channels.lean)

```text
V2.ZK.Concrete.Dependence.lift : ∀ (p : V2.ZK.Concrete.Points)
  (f g : V2.ZK.Concrete.Dependence.Y →ₗ[V2.Sound.G] V2.Sound.G),
  (∀ (j : Fin 1024), f ((V2.ZK.Concrete.unrestricted p).col j) = g ((V2.ZK.Concrete.unrestricted p).col j)) →
    ∀ (y : ↥(V2.ZK.Concrete.U p)), f ↑y = g ↑y
'V2.ZK.Concrete.Dependence.lift' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.low : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  ∀ n < 92,
    (V2.ZK.Concrete.Dependence.read n) ((V2.ZK.Concrete.unrestricted p).col j) =
      (algebraMap V2.Sound.F V2.Sound.G) (V2.ZK.Concrete.W p n ↑j)
'V2.ZK.Concrete.Dependence.low' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.high : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024) (n : ℕ),
  92 ≤ n →
    n < 254 →
      (V2.ZK.Concrete.Dependence.read n) ((V2.ZK.Concrete.unrestricted p).col j) = V2.ZK.Concrete.L p (n - 92) ↑j
'V2.ZK.Concrete.Dependence.high' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.splitLine : ∀ (x : V2.Sound.M) (n : ℕ),
  V2.ZK.Concrete.line x n 8 = V2.ZK.Concrete.line x (n % 4) 8 * V2.ZK.Concrete.line x (4 * (n / 4)) 8
'V2.ZK.Concrete.Dependence.splitLine' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.origin : ∀ (p : V2.ZK.Concrete.Points) (q : Fin 21), V2.ZK.Concrete.Dependence.basis p q 0 = 1
'V2.ZK.Concrete.Dependence.origin' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.original : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024) (q : Fin 21),
  ∀ t < 4,
    (V2.ZK.Concrete.Dependence.read (8 + 4 * ↑q + t)) ((V2.ZK.Concrete.unrestricted p).col j) =
      if ↑j % 4 = t then V2.ZK.Concrete.Dependence.basis p q (↑j / 4) else 0
'V2.ZK.Concrete.Dependence.original' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.channel : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024) (q : Fin 21),
  ∀ s < 4,
    (V2.ZK.Concrete.Dependence.read (156 + 4 * ↑q + s)) ((V2.ZK.Concrete.unrestricted p).col j) =
      if ↑j / 4 % 4 = s then p.alpha ^ (↑j % 4) * V2.ZK.Concrete.Dependence.basis p q (4 * (↑j / 16)) else 0
'V2.ZK.Concrete.Dependence.channel' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.finalEntry : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  ∀ i < 64,
    (V2.ZK.Concrete.Dependence.read (92 + i)) ((V2.ZK.Concrete.unrestricted p).col j) =
      if ↑j / 16 = i then p.alpha ^ (↑j % 4) * p.beta ^ (↑j / 4 % 4) else 0
'V2.ZK.Concrete.Dependence.finalEntry' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.applyDot : ∀ (n : ℕ) (f : ℕ → V2.Sound.G) (r : ℕ → ℕ) (y : V2.ZK.Concrete.Dependence.Y),
  (V2.ZK.Concrete.Dependence.dot n f r) y = ∑ i ∈ Finset.range n, f i * (V2.ZK.Concrete.Dependence.read (r i)) y
'V2.ZK.Concrete.Dependence.applyDot' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.isolated : ∀ {n a : ℕ},
  a < n →
    ∀ (f : ℕ → V2.Sound.G) (r : ℕ → ℕ) (y : V2.ZK.Concrete.Dependence.Y) (x : V2.Sound.G),
      (∀ i < n, (V2.ZK.Concrete.Dependence.read (r i)) y = if a = i then x else 0) →
        (V2.ZK.Concrete.Dependence.dot n f r) y = f a * x
'V2.ZK.Concrete.Dependence.isolated' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.firstLine : ∀ (p : V2.ZK.Concrete.Points) (q : Fin 21) (y : ↥(V2.ZK.Concrete.U p)),
  (V2.ZK.Concrete.Dependence.dot 4 (fun x => p.alpha ^ x) (V2.ZK.Concrete.Dependence.orig q)) ↑y =
    (V2.ZK.Concrete.Dependence.dot 4 (V2.ZK.Concrete.Dependence.basis p q) (V2.ZK.Concrete.Dependence.chan q)) ↑y
'V2.ZK.Concrete.Dependence.firstLine' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.secondLine : ∀ (p : V2.ZK.Concrete.Points) (q : Fin 21) (y : ↥(V2.ZK.Concrete.U p)),
  (V2.ZK.Concrete.Dependence.dot 4 (fun x => p.beta ^ x) (V2.ZK.Concrete.Dependence.chan q)) ↑y =
    (V2.ZK.Concrete.Dependence.dot 64 (fun i => V2.ZK.Concrete.Dependence.basis p q (4 * i))
        V2.ZK.Concrete.Dependence.msg)
      ↑y
'V2.ZK.Concrete.Dependence.secondLine' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.read : ℕ → V2.ZK.Concrete.Dependence.Y →ₗ[V2.Sound.G] V2.Sound.G
'V2.ZK.Concrete.Dependence.read' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Circles.lean](P9/Circles.lean)

```text
V2.ZK.Honest.Trial.Sampling.atomCost : V2.Sound.atom ≤ V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.atomCost' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.agreed : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (x : V2.ZK.Honest.Trial.Triple)
  (t : Fin 3 ↪ V2.Sound.Outside V2.Sound.Record.excluded),
  V2.Sound.RO.circles e x = some t → ∀ (j : Fin 3), V2.ZK.Honest.Trial.Sampling.fill e (x j) = ↑(t j)
'V2.ZK.Honest.Trial.Sampling.agreed' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.noneFirst : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (x : V2.ZK.Honest.Trial.Sampling.Block),
  V2.Sound.RO.outsideDraw V2.Sound.Record.excluded (V2.Sound.RO.reduce e) 16 x = none →
    V2.Sound.RO.reduce e (x 0) ∈ V2.Sound.Record.excluded
'V2.ZK.Honest.Trial.Sampling.noneFirst' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.fillMass : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (y : V2.Sound.F),
  V2.Sound.prob (V2.Sound.event fun x => V2.ZK.Honest.Trial.Sampling.fill e x = y) ≤ V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.fillMass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Distinct.lean](P9/Distinct.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.transcriptCase : ∀
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt) (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.message p f x i = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k = 3
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.transcriptCase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.which : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input) (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.input p d b f x i = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.kind i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.which' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.distinctKeys : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input) (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.input p d b f x i = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.input p d b f x j = some k → i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.distinctKeys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Domains.lean](P9/Domains.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.defaultCase : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (k : V2.Sound.RO.Exchange.Bytes),
  List.length k ≠ 36 →
    List.length k ≠ 66 →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k =
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.basic (List.length k)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.defaultCase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.regular : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (k : V2.Sound.RO.Exchange.Bytes) (l : List ℕ)
  (j : ℕ),
  (∀ n ∈ l, n ≠ 36 ∧ n ≠ 66 ∧ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.basic n = j) →
    List.length k ∈ l → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shortKey : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (k : V2.Sound.RO.Exchange.Bytes) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input),
      List.length k = 36 →
        V2.Sound.RO.Exchange.digest k 0 = x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address i) →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k =
            V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.zone i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shortKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.baseCase : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i : Fin V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m) (k : V2.Sound.RO.Exchange.Bytes),
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit p d b).input i
            (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior) =
          some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x k = 0
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.baseCase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedsCase : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x i) =
    1
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedsCase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocksCase : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.family x
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockKey x i) =
        2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocksCase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Expanders.lean](P9/Expanders.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causalSeed : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
  (∀ j < V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedAt i, x j = y j) →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x i =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d y i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causalSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceFirst : ∀
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockSource i <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockAt i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockPin : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
  V2.Sound.RO.Exchange.digest (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockKey x i)
      (List.length (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockPrefix i.2)) =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockSource i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedPin : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
  V2.Sound.RO.Exchange.digest (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedKey p d x i)
      (List.length (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedDomain i.2)) =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedSource i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counterUnique : ∀ {n : ℕ},
  n ≤ 21345 →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Blocks n),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.le64
            (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter i) =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.le64
            (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter j) →
        i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counterUnique' depends on axioms: [propext, Quot.sound]
```

## [Fibre.lean](P9/Fibre.lean)

```text
@V2.ZK.Honest.Trial.Lines.rootCost : ∀ {A K : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {x : A → Fin n → K},
  V2.ZK.Honest.Predict p x a →
    0 ≤ a →
      ∀ (f : MvPolynomial (Fin n) K),
        f ≠ 0 → f.totalDegree ≤ d → (V2.ZK.Honest.chance p fun i => (MvPolynomial.eval (x i)) f = 0) ≤ ↑d * a
'V2.ZK.Honest.Trial.Lines.rootCost' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Honest.Trial.Lines.rational : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] {P : A → Prop} {c : ℚ},
  V2.ZK.Honest.chance (PMF.uniformOfFintype A) P ≤ ↑c → V2.Sound.prob (V2.Sound.event P) ≤ c
'V2.ZK.Honest.Trial.Lines.rational' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Lines.fixed : ∀ (f : MvPolynomial (Fin 21) V2.Sound.M),
  f ≠ 0 →
    f.totalDegree ≤ 128520 →
      V2.Sound.prob (V2.Sound.event fun v => (MvPolynomial.eval (V2.ZK.Honest.Trial.Lines.values v)) f = 0) ≤
        V2.Sound.RO.Rate.line
'V2.ZK.Honest.Trial.Lines.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Lines.varying : ∀ (bad : V2.ZK.Honest.Trial.Pool → Prop),
  (∀ (y : V2.ZK.Honest.Trial.Lines.Other),
      ∃ f,
        f ≠ 0 ∧
          f.totalDegree ≤ 128520 ∧
            ∀ (v : V2.ZK.Honest.Trial.ScanWords),
              bad (V2.ZK.Honest.Trial.Lines.apart.symm (v, y)) →
                (MvPolynomial.eval (V2.ZK.Honest.Trial.Lines.values v)) f = 0) →
    V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) bad ≤ ↑V2.Sound.RO.Rate.line
'V2.ZK.Honest.Trial.Lines.varying' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [First.lean](P9/First.lean)

```text
@V2.ZK.Honest.Trial.Lines.first : ∀ {I : Type} [inst : Fintype I] [inst_1 : Inhabited I],
  20 < ↑(Fintype.card I) →
    ∀ (k : ℕ) (s : Finset I),
      s.card ≤ 20 →
        ∀ (z : I) (n : ℕ),
          k + 1 ≤ n →
            V2.Sound.prob (V2.Sound.event fun x => V2.ZK.Honest.Trial.Lines.pick n (k + 1) s x (Fin.last k) = z) ≤
              1 / (↑(Fintype.card I) - 20)
'V2.ZK.Honest.Trial.Lines.first' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Folds.lean](P9/Folds.lean)

```text
V2.ZK.Concrete.Dependence.boundary : ∀ (w : ℕ → V2.Sound.G),
  ∀ t < 4, V2.ZK.Concrete.Dependence.tap w t 0 + V2.ZK.Concrete.Dependence.tap w t 4 = w t / 4
'V2.ZK.Concrete.Dependence.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.specialise : ∀ (w : ℕ → V2.Sound.G) (x : V2.Sound.G),
  ∀ t < 4,
    ∑ d ∈ Finset.range 7, x ^ d * V2.ZK.Concrete.Dependence.tap w t d = x ^ t * V2.ZK.Concrete.Dependence.dualAt w x
'V2.ZK.Concrete.Dependence.specialise' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.cEntry : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  ∀ d < 7,
    (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.C d)) ((V2.ZK.Concrete.unrestricted p).col j) =
      V2.ZK.Concrete.Dependence.tap (V2.ZK.Concrete.Dependence.w₀ p ↑j) (↑j % 4) d
'V2.ZK.Concrete.Dependence.cEntry' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.eEntry : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  ∀ d < 7,
    (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.E d)) ((V2.ZK.Concrete.unrestricted p).col j) =
      p.alpha ^ (↑j % 4) * V2.ZK.Concrete.Dependence.tap (V2.ZK.Concrete.Dependence.w₁ p ↑j) (↑j / 4 % 4) d
'V2.ZK.Concrete.Dependence.eEntry' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.cValue : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  (V2.ZK.Concrete.Dependence.dot 7 (fun x => p.alpha ^ x) V2.ZK.Concrete.Dependence.C)
      ((V2.ZK.Concrete.unrestricted p).col j) =
    p.alpha ^ (↑j % 4) * V2.ZK.Concrete.dual p (↑j / 4)
'V2.ZK.Concrete.Dependence.cValue' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.eValue : ∀ (p : V2.ZK.Concrete.Points) (j : Fin 1024),
  (V2.ZK.Concrete.Dependence.dot 7 (fun x => p.beta ^ x) V2.ZK.Concrete.Dependence.E)
      ((V2.ZK.Concrete.unrestricted p).col j) =
    p.alpha ^ (↑j % 4) *
      (p.beta ^ (↑j / 4 % 4) * V2.ZK.Concrete.Dependence.dualAt (V2.ZK.Concrete.Dependence.w₁ p ↑j) p.beta)
'V2.ZK.Concrete.Dependence.eValue' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.firstBoundary : ∀ (p : V2.ZK.Concrete.Points) (y : ↥(V2.ZK.Concrete.U p)),
  (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.C 0)) ↑y +
      (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.C 4)) ↑y =
    (V2.ZK.Concrete.Dependence.dot 8 (fun x => (algebraMap V2.Sound.F V2.Sound.G) p.kappa ^ x) id) ↑y / 4
'V2.ZK.Concrete.Dependence.firstBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.secondBoundary : ∀ (p : V2.ZK.Concrete.Points) (y : ↥(V2.ZK.Concrete.U p)),
  (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.E 0)) ↑y +
      (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.E 4)) ↑y =
    (V2.ZK.Concrete.Dependence.dot 7 (fun x => p.alpha ^ x) V2.ZK.Concrete.Dependence.C) ↑y / 4
'V2.ZK.Concrete.Dependence.secondBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.finalEvaluation : ∀ (p : V2.ZK.Concrete.Points) (y : ↥(V2.ZK.Concrete.U p)),
  (V2.ZK.Concrete.Dependence.dot 7 (fun x => p.beta ^ x) V2.ZK.Concrete.Dependence.E) ↑y =
    (V2.ZK.Concrete.Dependence.dot 64 (V2.ZK.Concrete.Dependence.lastDual p) V2.ZK.Concrete.Dependence.msg) ↑y
'V2.ZK.Concrete.Dependence.finalEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Forest.lean](P9/Forest.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.causalRead : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Call) (x y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words),
  (∀ j < V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clock i, x j = y j) →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read p d b x i =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read p d b y i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.causalRead' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.saltKey : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words) (t : V2.ZK.Hybrid.Lazy.Forest.Tree)
  (j : V2.ZK.Hybrid.Lazy.Forest.Leaf),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit p d b).input
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (t, Sum.inr (Sum.inl j))) x =
    some
      (V2.Sound.RO.Exchange.octets
          (x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old (V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex t))) ++
        V2.Sound.RO.Exchange.le32 ↑j)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.saltKey' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.nodeKey : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words) (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit p d b).input
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (V2.ZK.Hybrid.Lazy.Forest.output i)) x =
    some (V2.ZK.Hybrid.Lazy.Forest.key (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire) b i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.nodeKey' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.embed : ∀ (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.label (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old)
      (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.out) =
    x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.embed' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.distinct : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words),
  Function.Injective x → Function.Injective (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read p d b x)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Payload →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Call → Option V2.Sound.RO.Exchange.Bytes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Payload →
      V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [ForestLaw.lean](P9/ForestLaw.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recovered : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Call)
  (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read p d b x i = some k →
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.guardAt i) =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.project k i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recovered' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.rareKey : ∀ {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.BadKey a),
  (V2.ZK.avg (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words) fun x =>
      if V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clash h i x then 1 else 0) ≤
    1 / ↑V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.rareKey' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.freshRead : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words),
  (∀ (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.BadKey a),
      ¬V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clash h i x) →
    V2.ZK.Hybrid.Lazy.Fresh h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit p d b) x
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.freshRead' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.coupledWords : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a) {V : Type}
  (k : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words → PMF V),
  V2.ZK.Close (V2.ZK.Hybrid.experiment fun w => k (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compute p b h w).1)
    (V2.ZK.Hybrid.experiment k)
    (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m * (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m + (↑a + 1)) /
      ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.coupledWords' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compute : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.ZK.Hybrid.Lazy.Forest.Payload →
    {a : ℕ} →
      V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Words →
          V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m V2.Sound.RO.radix ×
            V2.ZK.Hybrid.Lazy.Cache V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compute' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Frames.lean](P9/Frames.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shapeLen : ∀ (r : ℕ) (tag : V2.Sound.RO.Exchange.Bytes) (n : ℕ),
  r ≤ 55 →
    V2.Sound.RO.Exchange.shape r = some (tag, n) →
      38 + List.length tag + n ∈ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sizes
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shapeLen' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.frame : ∀
  (f : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) (r : ℕ) (b : V2.Sound.RO.Exchange.Bytes),
  r ≤ 55 →
    V2.Sound.RO.Exchange.Strict.Sequential.frameBytes f.proof f.claims r = some b →
      32 + List.length b ∈ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sizes ∧ b[1]? = some (160 + r).toUInt8
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.frame' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rangeOf : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (f : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) (v : V2.Sound.RO.Digest)
  (o : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op) (n u : ℕ),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n u o →
    ∀ (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.encodeOp p f v o = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.extent o (List.length k)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rangeOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classes : ∀
  (o q : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op) (n : ℕ),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.extent o n →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.extent q n →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.category o =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.category q ∧
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.offset o =
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.offset q
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Guide.lean](P9/Guide.lean)

```text
V2.Sound.RO.Exchange.Strict.Sequential.truthChain : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (a : V2.Sound.RO.Exchange.Strict.Sequential.Packet D)
  (v : V2.Sound.IOP.Tuple V2.Sound.F),
  V2.Sound.IOP.listed D (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a) v →
    ∃ j,
      V2.Sound.IOP.Chain
        (fun i =>
          ↑(V2.Sound.RO.Exchange.Strict.Sequential.actualTruth D layout s C₀ a
              (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) V2.Sound.Test.masked a.w) i j
              (V2.Sound.prefixAt i (a.w V2.Sound.Test.masked))))
        (a.w V2.Sound.Test.masked)
        (V2.Sound.IOP.trueTotal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded a.w
          V2.Sound.IOP.Payment.booleanRows v)
        (V2.Sound.IOP.terminal D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded a.w
          (V2.Sound.IOP.trueAnswers D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded a.w v))
'V2.Sound.RO.Exchange.Strict.Sequential.truthChain' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.sameHistory : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} {i : V2.Sound.Test} {k : ℕ},
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a i k b →
    V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) i a.w =
      V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) i b.w
'V2.Sound.RO.Exchange.Strict.Sequential.sameHistory' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.cutFixed : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  (z : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (i : V2.Sound.Test),
  i ≠ V2.Sound.Test.masked →
    i ≠ V2.Sound.Test.finalRounds →
      ∀ (f g : V2.Sound.IOP.Payment.Truth D) (q : V2.Sound.History (V2.Sound.IOP.Game D V2.Sound.Record.excluded) i),
        V2.Sound.IOP.Payment.fixedStrategy D s C₀ z V2.Sound.IOP.Payment.booleanRows f i q =
          V2.Sound.IOP.Payment.fixedStrategy D s C₀ (V2.Sound.RO.Exchange.Strict.Sequential.cut i z)
            V2.Sound.IOP.Payment.booleanRows g i q
'V2.Sound.RO.Exchange.Strict.Sequential.cutFixed' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.cutEq : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} {i : V2.Sound.Test} {k : ℕ},
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a i k b →
    V2.Sound.RO.Exchange.Strict.Sequential.cut i (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a) =
      V2.Sound.RO.Exchange.Strict.Sequential.cut i (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout b)
'V2.Sound.RO.Exchange.Strict.Sequential.cutEq' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.sameListAt : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes) (C₀ : V2.Sound.IOP.Codes D)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : Fin 10),
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a V2.Sound.Test.masked (↑i) b → ⋯.choose = ⋯.choose
'V2.Sound.RO.Exchange.Strict.Sequential.sameListAt' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.blockGuide : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : V2.Sound.Test),
  i ≠ V2.Sound.Test.masked →
    i ≠ V2.Sound.Test.finalRounds →
      V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a i 0 b →
        V2.Sound.RO.Exchange.Strict.Sequential.guide D layout s C₀ a i =
          V2.Sound.play (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
            (V2.Sound.RO.Exchange.Strict.Sequential.full D layout s C₀ b) i b.w
'V2.Sound.RO.Exchange.Strict.Sequential.blockGuide' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.maskedGuide : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : Fin 10),
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a V2.Sound.Test.masked (↑i) b →
    (V2.Sound.RO.Exchange.Strict.Sequential.guide D layout s C₀ a V2.Sound.Test.masked).sent i 0 =
        (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout b).semantic i ∧
      ∀ (j : Fin 469),
        (V2.Sound.RO.Exchange.Strict.Sequential.guide D layout s C₀ a V2.Sound.Test.masked).truth i j 0 =
          V2.Sound.RO.Exchange.Strict.Sequential.actualTruth D layout s C₀ b
            (V2.Sound.before (V2.Sound.IOP.Game D V2.Sound.Record.excluded) V2.Sound.Test.masked b.w) i j 0
'V2.Sound.RO.Exchange.Strict.Sequential.maskedGuide' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.endGuide : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : Fin 6),
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a V2.Sound.Test.finalRounds (↑i) b →
    V2.Sound.RO.Exchange.Strict.Sequential.guide D layout s C₀ a V2.Sound.Test.finalRounds i 0 =
      V2.Sound.play (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
        (V2.Sound.RO.Exchange.Strict.Sequential.full D layout s C₀ b) V2.Sound.Test.finalRounds b.w i
        (V2.Sound.prefixAt i (b.w V2.Sound.Test.finalRounds))
'V2.Sound.RO.Exchange.Strict.Sequential.endGuide' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.actualTruth : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
    V2.Sound.IOP.Payment.Statement →
      V2.Sound.IOP.Codes D → V2.Sound.RO.Exchange.Strict.Sequential.Packet D → V2.Sound.IOP.Payment.Truth D
'V2.Sound.RO.Exchange.Strict.Sequential.actualTruth' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.full : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
    V2.Sound.IOP.Payment.Statement →
      V2.Sound.IOP.Codes D →
        V2.Sound.RO.Exchange.Strict.Sequential.Packet D →
          V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
'V2.Sound.RO.Exchange.Strict.Sequential.full' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.guide : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
    V2.Sound.IOP.Payment.Statement →
      V2.Sound.IOP.Codes D →
        V2.Sound.RO.Exchange.Strict.Sequential.Packet D →
          (i : V2.Sound.Test) → (V2.Sound.IOP.Game D V2.Sound.Record.excluded i).message
'V2.Sound.RO.Exchange.Strict.Sequential.guide' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [History.lean](P9/History.lean)

```text
@V2.Sound.RO.Exchange.Strict.Sequential.frame : ∀ {Q : ℕ} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q},
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    ∀ (j : V2.Sound.Test),
      ∀ n < V2.Sound.RO.Exchange.Strict.Sequential.arity j, V2.Sound.RO.Exchange.Strict.framedAt e t (c.script j n) j n
'V2.Sound.RO.Exchange.Strict.Sequential.frame' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.foundEarlier : ∀ {Q : ℕ} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q} (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : V2.Sound.Test} {k : ℕ},
  V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
    k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
      ∀ (j : V2.Sound.Test),
        ∀ n < V2.Sound.RO.Exchange.Strict.Sequential.arity j,
          V2.Sound.RO.Exchange.Strict.Sequential.prior i k j n →
            V2.Sound.RO.Exchange.Strict.Sequential.history (V2.Sound.RO.Exchange.Strict.calls D c v i k).path j n =
              some (V2.Sound.RO.Exchange.Strict.cellAt v (c.script j n).pos)
'V2.Sound.RO.Exchange.Strict.Sequential.foundEarlier' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.located : ∀ {Q : ℕ} {t : V2.Sound.RO.Exchange.Trace}
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q} (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : V2.Sound.Test} {k : ℕ},
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
        ∀ (j : V2.Sound.Test),
          ∀ n < V2.Sound.RO.Exchange.Strict.Sequential.arity j,
            V2.Sound.RO.Exchange.Strict.Sequential.upto i k j n →
              V2.Sound.RO.Exchange.Strict.Sequential.includeCurrent (V2.Sound.RO.Exchange.Strict.calls D c v i k).pre
                  (V2.Sound.RO.Exchange.Strict.calls D c v i k).path
                  ((V2.Sound.RO.Exchange.Strict.calls D c v i k).key i k) j n =
                some
                  ((V2.Sound.RO.Exchange.Strict.calls D c v j n).pre,
                    (V2.Sound.RO.Exchange.Strict.calls D c v j n).key j n)
'V2.Sound.RO.Exchange.Strict.Sequential.located' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.seen : ∀ {Q : ℕ} {t : V2.Sound.RO.Exchange.Trace}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  {packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded)}
  {c : V2.Sound.RO.Exchange.Strict.Claim D Q} (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : V2.Sound.Test} {k : ℕ},
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      k < V2.Sound.RO.Exchange.Strict.Sequential.arity i →
        ∀ (j : V2.Sound.Test),
          j.ctorIdx ≤ i.ctorIdx →
            ∀ (bs : List Bool),
              V2.Sound.RO.Exchange.Strict.Sequential.treeAt layout (V2.Sound.RO.Exchange.Strict.calls D c v i k).pre
                  (V2.Sound.RO.Exchange.Strict.calls D c v i k).path
                  ((V2.Sound.RO.Exchange.Strict.calls D c v i k).key i k) j bs =
                (V2.Sound.RO.Exchange.Strict.tree v (c.script j 0)).value bs layout.zero
'V2.Sound.RO.Exchange.Strict.Sequential.seen' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.ordered : {Q : ℕ} →
  V2.Sound.RO.Exchange.Trace → V2.Sound.RO.Exchange.Strict.Script Q → Prop
'V2.Sound.RO.Exchange.Strict.Sequential.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Joint.lean](P9/Joint.lean)

```text
@V2.ZK.Campaign.jointView : ∀ {Z View : Type} {a : ℕ} (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (frames : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode :
    List V2.ZK.Honest.Reason →
      V2.ZK.Honest.Trial.Pool → V2.ZK.Base V2.Sound.M → V2.ZK.V V2.Sound.F 600 × V2.ZK.V V2.Sound.F 270 → Z)
  (error : List V2.ZK.Honest.Reason → Bool → Z) (failure : List V2.ZK.Honest.Reason → Z)
  (view : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF View),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.runView
        (V2.ZK.Campaign.observe e s D f v encode error failure) view p b frames h))
    ((V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
          (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node))
          (V2.ZK.simulated (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node))
            (fun rs i k z => PMF.pure (encode rs i k z)) fun rs a => PMF.pure (error rs a))
          8 []).bind
      fun z => (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun t => view t z)
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cost a +
      (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF)))
'V2.ZK.Campaign.jointView' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Lines.lean](P9/Lines.lean)

```text
V2.ZK.Honest.Trial.Lines.predict21 : V2.ZK.Honest.Predict (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
  V2.ZK.Honest.Trial.Lines.nodes (1 / (2097152 - 20))
'V2.ZK.Honest.Trial.Lines.predict21' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Lines.screen21 : ∀ (f : MvPolynomial (Fin 21) V2.Sound.M),
  f ≠ 0 →
    f.totalDegree ≤ 128520 →
      ∃ s c,
        ∀ (i : V2.ZK.Honest.Trial.Pool),
          c.state (Fin.last 21) i = (MvPolynomial.eval (V2.ZK.Honest.Trial.Lines.nodes i)) f
'V2.ZK.Honest.Trial.Lines.screen21' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Lines.nodes : V2.ZK.Honest.Trial.Pool → Fin 21 → V2.Sound.M
'V2.ZK.Honest.Trial.Lines.nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Locate.lean](P9/Locate.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.affine : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (n : ℕ),
  134 ≤ n →
    n < 192 →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n)
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s n)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.scan : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (n : ℕ),
  205 ≤ n →
    n < 221 →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n)
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s n)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.scan' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.last : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (n : ℕ),
  224 ≤ n →
    n < 245 →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n)
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s n)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.last' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.valid : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (i : Fin 245),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates (↑i)
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s ↑i)
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s ↑i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Locator.lean](P9/Locator.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.triple : ∀ (j r n u : ℕ),
  j < 3 →
    r ≤ 55 →
      n = V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locateRow r + j →
        (j ≠ 0 → u = V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locateRow r) →
          u ≠ 133 ∧ u ≠ 196 ∧ u ≠ 200 →
            V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n u
              (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tripleAt j r)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.triple' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.early : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops),
  ∀ n < 83,
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n)
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s n)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.early' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.outside : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (n : ℕ),
  83 ≤ n →
    n ≤ 131 →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates n
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n)
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s n)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Messages.lean](P9/Messages.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sameOp : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (f : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) (v : V2.Sound.RO.Digest)
  (o q : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op) (i j u : ℕ),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates i u o →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.locates j u q →
      ∀ (k : V2.Sound.RO.Exchange.Bytes),
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.encodeOp p f v o = some k →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.encodeOp p f v q = some k → i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sameOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceEq : ∀
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fromSlot (f i.1).stops i =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fromSlot (f j.1).stops j →
    i.1 = j.1 ∧
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt (f i.1).stops ↑i.2 =
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt (f j.1).stops ↑j.2
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.messageInj : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  Function.Injective x →
    ∀ (i j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt) (k : V2.Sound.RO.Exchange.Bytes),
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.message p f x i = some k →
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.message p f x j = some k → i = j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.messageInj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Minors.lean](P9/Minors.lean)

```text
V2.ZK.Concrete.Dependence.helperUpper : ∀ (p : V2.ZK.Concrete.Points), (V2.ZK.Concrete.helperMatrix p).rank ≤ 209
'V2.ZK.Concrete.Dependence.helperUpper' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.maskUpper : ∀ (p : V2.ZK.Concrete.Points), (V2.ZK.Concrete.maskW p).rank ≤ 91
'V2.ZK.Concrete.Dependence.maskUpper' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.lower : ∀ {n m r : ℕ} {K : Type} [inst : Field K] (A : Matrix (Fin n) (Fin m) K),
  V2.ZK.Concrete.Dependence.Minor A r → r ≤ A.rank
'V2.ZK.Concrete.Dependence.lower' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.exactRanks : ∀ (p : V2.ZK.Concrete.Points),
  V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.traceMatrix p) 119 →
    V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.helperMatrix p) 209 →
      V2.ZK.Concrete.Dependence.Minor (V2.ZK.Concrete.maskW p) 91 →
        (V2.ZK.Concrete.traceMatrix p).rank = 119 ∧
          (V2.ZK.Concrete.helperMatrix p).rank = 209 ∧ (V2.ZK.Concrete.maskW p).rank = 91
'V2.ZK.Concrete.Dependence.exactRanks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Next.lean](P9/Next.lean)

```text
@V2.ZK.Honest.Trial.Lines.next : ∀ {I : Type} [inst : Fintype I] [inst_1 : Inhabited I],
  20 < ↑(Fintype.card I) →
    ∀ (n k : ℕ) (s : Finset I),
      s.card + k ≤ 21 →
        k ≤ n →
          ∀ (j : Fin k) (g : (Fin n → I) → I),
            (∀ (u v : Fin n → I),
                (∀ i > j, V2.ZK.Honest.Trial.Lines.pick n k s u i = V2.ZK.Honest.Trial.Lines.pick n k s v i) →
                  g u = g v) →
              V2.Sound.prob (V2.Sound.event fun x => g x = V2.ZK.Honest.Trial.Lines.pick n k s x j) ≤
                1 / (↑(Fintype.card I) - 20)
'V2.ZK.Honest.Trial.Lines.next' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Node.lean](P9/Node.lean)

```text
V2.ZK.Honest.Trial.Domain.revAdd : ∀ (n m u : ℕ),
  V2.ZK.Honest.Trial.Domain.rev (n + m) u =
    V2.ZK.Honest.Trial.Domain.rev n u * 2 ^ m + V2.ZK.Honest.Trial.Domain.rev m (u / 2 ^ n)
'V2.ZK.Honest.Trial.Domain.revAdd' depends on axioms: [propext]

V2.ZK.Honest.Trial.Domain.revMod : ∀ (n u : ℕ),
  V2.ZK.Honest.Trial.Domain.rev n (u % 2 ^ n) = V2.ZK.Honest.Trial.Domain.rev n u
'V2.ZK.Honest.Trial.Domain.revMod' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.generator : V2.ZK.Honest.Trial.Domain.unit V2.ZK.Honest.Trial.Domain.g
'V2.ZK.Honest.Trial.Domain.generator' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.powerAdd : ∀ (n k : ℕ),
  V2.ZK.Honest.Trial.Domain.power (n + k) =
    V2.ZK.Honest.Trial.Domain.mul (V2.ZK.Honest.Trial.Domain.power n) (V2.ZK.Honest.Trial.Domain.power k)
'V2.ZK.Honest.Trial.Domain.powerAdd' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.onCircle : ∀ (n : ℕ), V2.ZK.Honest.Trial.Domain.unit (V2.ZK.Honest.Trial.Domain.power n)
'V2.ZK.Honest.Trial.Domain.onCircle' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.tables : ∀ (u : ℕ), V2.ZK.Honest.Trial.Domain.factored u = V2.ZK.Honest.Trial.Domain.direct u
'V2.ZK.Honest.Trial.Domain.tables' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.double : ∀ (i : V2.Sound.Line₁),
  V2.ZK.Honest.Trial.Domain.node i =
    (V2.ZK.Honest.Trial.Domain.power
        (2 * (128 + 512 * V2.ZK.Honest.Trial.Domain.rev 21 ↑(V2.Sound.RO.Exchange.line i)))).1
'V2.ZK.Honest.Trial.Domain.double' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.selected : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (w : V2.ZK.Honest.Trial.Pool)
  (q : V2.Sound.RO.Picked V2.Sound.Line₁),
  V2.Sound.RO.chooseSet w.1.2 = some q →
    ∀ (i : Fin 21),
      (V2.ZK.Honest.Trial.pointsOf e V2.ZK.Honest.Trial.Domain.node (V2.ZK.Honest.Trial.remaining w)).node i =
        V2.ZK.Honest.Trial.Domain.node ↑((V2.Sound.IOP.order q) i)
'V2.ZK.Honest.Trial.Domain.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Nodes.lean](P9/Nodes.lean)

```text
V2.ZK.Honest.Trial.Domain.revBound : ∀ (n u : ℕ), V2.ZK.Honest.Trial.Domain.rev n u < 2 ^ n
'V2.ZK.Honest.Trial.Domain.revBound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.revInj : ∀ (n u v : ℕ),
  u < 2 ^ n → v < 2 ^ n → V2.ZK.Honest.Trial.Domain.rev n u = V2.ZK.Honest.Trial.Domain.rev n v → u = v
'V2.ZK.Honest.Trial.Domain.revInj' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.inv : ∀ (i : ℕ),
  V2.ZK.Honest.Trial.Domain.mul (V2.ZK.Honest.Trial.Domain.power i)
      ((V2.ZK.Honest.Trial.Domain.power i).1, -(V2.ZK.Honest.Trial.Domain.power i).2) =
    (1, 0)
'V2.ZK.Honest.Trial.Domain.inv' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.exponents : ∀ (i j : ℕ),
  i < 2 ^ 31 → j < 2 ^ 31 → V2.ZK.Honest.Trial.Domain.power i = V2.ZK.Honest.Trial.Domain.power j → i = j
'V2.ZK.Honest.Trial.Domain.exponents' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.cosines : ∀ (u v : ℕ),
  u < 2 ^ 21 →
    v < 2 ^ 21 →
      (V2.ZK.Honest.Trial.Domain.power (2 * (128 + 512 * u))).1 =
          (V2.ZK.Honest.Trial.Domain.power (2 * (128 + 512 * v))).1 →
        u = v
'V2.ZK.Honest.Trial.Domain.cosines' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.injective : Function.Injective V2.ZK.Honest.Trial.Domain.node
'V2.ZK.Honest.Trial.Domain.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Observation.lean](P9/Observation.lean)

```text
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.restrict : ∀ {V I : Type} [inst : Fintype I]
  [inst_1 : DecidableEq I] {n : ℕ} (u : I → Fin n),
  Function.Injective u →
    ∀ (f : (I → V2.Sound.RO.Digest) → PMF V),
      (V2.ZK.Hybrid.experiment fun w => f (w ∘ u)) = (PMF.uniformOfFintype (I → V2.Sound.RO.Digest)).bind f
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.joint : ∀ {V Z : Type}
  (observe : V2.ZK.Hybrid.Lazy.Observer.Bundle → Z)
  (view : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF V),
  V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seen observe view) =
    (PMF.map observe (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Observer.Bundle)).bind fun z =>
      (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun t => view t z
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.joint' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.jointCost : ∀ {V Z : Type}
  (observe : V2.ZK.Hybrid.Lazy.Observer.Bundle → Z)
  (view : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF V)
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a) {ε : ℝ} {sim : PMF Z},
  V2.ZK.Close (PMF.map observe (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Observer.Bundle)) sim ε →
    V2.ZK.Close
      (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.runView observe view p b f h))
      (sim.bind fun z =>
        (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun t => view t z)
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cost a + ε)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.jointCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Order.lean](P9/Order.lean)

```text
@V2.ZK.Honest.Trial.Domain.squareStep : ∀ {n : ℕ} {a b : V2.ZK.Honest.Trial.Domain.Point},
  V2.ZK.Honest.Trial.Domain.power (2 ^ n) = a →
    V2.ZK.Honest.Trial.Domain.mul a a = b → V2.ZK.Honest.Trial.Domain.power (2 ^ (n + 1)) = b
'V2.ZK.Honest.Trial.Domain.squareStep' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.half : V2.ZK.Honest.Trial.Domain.power (2 ^ 30) = (-1, 0)
'V2.ZK.Honest.Trial.Domain.half' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.full : V2.ZK.Honest.Trial.Domain.power (2 ^ 31) = (1, 0)
'V2.ZK.Honest.Trial.Domain.full' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.repeatUnit : ∀ (k n : ℕ),
  V2.ZK.Honest.Trial.Domain.power k = (1, 0) → V2.ZK.Honest.Trial.Domain.power (k * n) = (1, 0)
'V2.ZK.Honest.Trial.Domain.repeatUnit' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Domain.period : ∀ (k : ℕ), V2.ZK.Honest.Trial.Domain.power k = (1, 0) → 2 ^ 31 ∣ k
'V2.ZK.Honest.Trial.Domain.period' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Packet.lean](P9/Packet.lean)

```text
@V2.Sound.RO.Exchange.Strict.Sequential.semPrefix : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : Fin 10),
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a V2.Sound.Test.masked (↑i) b →
    (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).semantic i =
      (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout b).semantic i
'V2.Sound.RO.Exchange.Strict.Sequential.semPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.lastPrefix : ∀ {D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G}
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  {a b : V2.Sound.RO.Exchange.Strict.Sequential.Packet D} (i : Fin 6),
  V2.Sound.RO.Exchange.Strict.Sequential.Agrees D a V2.Sound.Test.finalRounds (↑i) b →
    (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a).certificate i =
      (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout b).certificate i
'V2.Sound.RO.Exchange.Strict.Sequential.lastPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.prefixEq : ∀ {n : ℕ} (i : Fin n) (r s : Fin n → V2.Sound.F),
  (∀ j < i, r j = s j) → V2.Sound.prefixAt i r = V2.Sound.prefixAt i s
'V2.Sound.RO.Exchange.Strict.Sequential.prefixEq' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.foldRound : V2.Sound.RO.Exchange.Bytes →
  V2.Sound.G → V2.Sound.IOP.Short V2.Sound.G 6
'V2.Sound.RO.Exchange.Strict.Sequential.foldRound' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.messages : (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
  V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
    V2.Sound.RO.Exchange.Strict.Sequential.Packet D → V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G
'V2.Sound.RO.Exchange.Strict.Sequential.messages' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Payment.lean](P9/Payment.lean)

```text
@V2.ZK.Campaign.paymentForest : ∀ {Z View : Type} {a : ℕ} (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (node : V2.Sound.Line₁ → V2.Sound.M) (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (f : V2.ZK.Honest.Trial.Family s D)
  (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation s D))
  (encode : List V2.ZK.Honest.Reason → V2.ZK.Honest.Trial.Pool → V2.ZK.Decode V2.Sound.M V2.Sound.F Z)
  (error : List V2.ZK.Honest.Reason → Bool → PMF Z) (failure : List V2.ZK.Honest.Reason → PMF Z)
  (obs : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF View),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.seeded p b h
        (V2.ZK.Hybrid.Lazy.PrivateDraws.seeded e (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node))
          (V2.ZK.Hybrid.Lazy.trialProjection e node)
          (V2.ZK.Honest.data (V2.ZK.Honest.Trial.model e node) (V2.Sound.IOP.Payment.relation s D)
            (V2.ZK.Honest.Trial.payment s e node D f) v)
          encode error failure (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
          (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node)))
        obs))
    ((V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e node))
          (V2.ZK.simulated (V2.ZK.Honest.publicData (V2.ZK.Honest.Trial.model e node)) encode error) 8 []).bind
      fun z => (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun y => obs y z)
    (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m * (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m + (↑a + 1)) /
        ↑V2.Sound.RO.radix +
      (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF)))
'V2.ZK.Campaign.paymentForest' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Positions.lean](P9/Positions.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.marking : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.marking' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.oldFirst : ∀ (j : Fin 80)
  (u : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Extra ⊕ V2.ZK.Hybrid.Lazy.Forest.Site),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old j < V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clock (Sum.inr u)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.oldFirst' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.earlier : ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (V2.ZK.Hybrid.Lazy.Forest.pin i) <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clock (Sum.inr (Sum.inr i))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.earlier' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.sibling : ∀ (t : V2.ZK.Hybrid.Lazy.Forest.Tree)
  (j : V2.ZK.Hybrid.Lazy.Forest.Parent),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (t, Sum.inr (Sum.inr (V2.ZK.Hybrid.Lazy.Forest.right j))) <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clock (Sum.inr (Sum.inr (t, Sum.inr (Sum.inr j))))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.sibling' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.written : ∀ (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (V2.ZK.Hybrid.Lazy.Forest.output i) =
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.clock (Sum.inr (Sum.inr i))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.written' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Predict.lean](P9/Predict.lean)

```text
@V2.ZK.Honest.Trial.Sampling.slice : ∀ {U X Y : Type} [inst : Fintype U] [inst_1 : Fintype X] [Fintype Y] [Nonempty X]
  [Nonempty Y] [Nonempty U] (s : U ≃ X × Y) (f : X → V2.Sound.F),
  (∀ (v : V2.Sound.F), V2.Sound.prob (V2.Sound.event fun x => f x = v) ≤ V2.Sound.accepted) →
    ∀ (g : U → V2.Sound.F),
      (∀ (u v : U), (s u).2 = (s v).2 → g u = g v) →
        V2.Sound.prob (V2.Sound.event fun u => g u = f (s u).1) ≤ V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.slice' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.whole : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (j : Fin 18)
  (g : V2.ZK.Honest.Trial.Pool → V2.Sound.F),
  (∀ (u v : V2.ZK.Honest.Trial.Pool),
      (∀ (i : Fin 18), i ≠ j → V2.ZK.Honest.Trial.Sampling.draw e u i = V2.ZK.Honest.Trial.Sampling.draw e v i) →
        g u = g v) →
    V2.Sound.prob (V2.Sound.event fun x => g x = V2.ZK.Honest.Trial.Sampling.draw e x j) ≤ V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.whole' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Honest.Trial.Sampling.toReal : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] {P : A → Prop} {c : ℚ},
  V2.Sound.prob (V2.Sound.event P) ≤ c → V2.ZK.Honest.chance (PMF.uniformOfFintype A) P ≤ ↑c
'V2.ZK.Honest.Trial.Sampling.toReal' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.predict18 : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Honest.Predict (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.Sampling.draw e)
    ↑V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.predict18' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.screens18 : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (f : MvPolynomial (Fin 18) V2.Sound.F) {d : ℕ},
  f ≠ 0 →
    f.totalDegree ≤ d →
      ∃ s c,
        ∀ (i : V2.ZK.Honest.Trial.Pool),
          c.state (Fin.last 18) i = (MvPolynomial.eval (V2.ZK.Honest.Trial.Sampling.draw e i)) f
'V2.ZK.Honest.Trial.Sampling.screens18' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.draw : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Honest.Trial.Pool → Fin 18 → V2.Sound.F
'V2.ZK.Honest.Trial.Sampling.draw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Program.lean](P9/Program.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causal : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input)
  (x y : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  (∀ j < V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address i, x j = y j) →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.input p d b f x i =
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.input p d b f y i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pinAt : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin V2.ZK.Hybrid.internal)
  (k : V2.Sound.RO.Exchange.Bytes),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input i x = some k →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fieldAt f k
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address.symm i) =
      x
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceAt f
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address.symm i))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pinAt' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Payload →
      (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
        V2.ZK.Hybrid.Lazy.Program V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix V2.ZK.Hybrid.internal
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Projection.lean](P9/Projection.lean)

```text
@V2.ZK.Concrete.Dependence.kept : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ k < 209, (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.keep p k)) ↑y = 0
'V2.ZK.Concrete.Dependence.kept' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.fixed : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ (n : ℕ), n < 8 ∨ 92 ≤ n ∧ n < 156 → (V2.ZK.Concrete.Dependence.read n) ↑y = 0
'V2.ZK.Concrete.Dependence.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.nonconstant : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ (q : Fin 21) (s : ℕ),
      0 < s →
        s < 4 →
          (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.orig q s)) ↑y = 0 ∧
            (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.chan q s)) ↑y = 0
'V2.ZK.Concrete.Dependence.nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.concentrated : ∀ {n : ℕ} {f : ℕ → V2.Sound.G} {r : ℕ → ℕ} {z : V2.ZK.Concrete.Dependence.Y},
  ∀ a < n,
    (∀ i < n, i ≠ a → (V2.ZK.Concrete.Dependence.read (r i)) z = 0) →
      (V2.ZK.Concrete.Dependence.dot n f r) z = f a * (V2.ZK.Concrete.Dependence.read (r a)) z
'V2.ZK.Concrete.Dependence.concentrated' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.zeroDot : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)} (n : ℕ)
  (f : ℕ → V2.Sound.G) (r : ℕ → ℕ),
  (∀ i < n, (V2.ZK.Concrete.Dependence.read (r i)) ↑y = 0) → (V2.ZK.Concrete.Dependence.dot n f r) ↑y = 0
'V2.ZK.Concrete.Dependence.zeroDot' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.channels : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ (q : Fin 21),
      ∀ s < 4,
        (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.orig q s)) ↑y = 0 ∧
          (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.chan q s)) ↑y = 0
'V2.ZK.Concrete.Dependence.channels' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.firstZero : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ d < 7, (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.C d)) ↑y = 0
'V2.ZK.Concrete.Dependence.firstZero' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.twoFree : ∀ (b x y z : V2.Sound.G),
  x + z = 0 → x + b * y + b ^ 4 * z = 0 → (if b = 0 then y else x) = 0 → x = 0 ∧ y = 0 ∧ z = 0
'V2.ZK.Concrete.Dependence.twoFree' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Concrete.Dependence.secondZero : ∀ {p : V2.ZK.Concrete.Points} {y : ↥(V2.ZK.Concrete.U p)},
  (V2.ZK.Concrete.Dependence.project p) y = 0 →
    ∀ d < 7, (V2.ZK.Concrete.Dependence.read (V2.ZK.Concrete.Dependence.E d)) ↑y = 0
'V2.ZK.Concrete.Dependence.secondZero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Publication.lean](P9/Publication.lean)

```text
V2.ZK.Honest.Trial.fromPolynomials : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
  (trace : MvPolynomial (Fin 65) V2.Sound.M) (helper mask : MvPolynomial (Fin 18) V2.Sound.F),
  trace ≠ 0 →
    trace.totalDegree ≤ 15870 →
      helper ≠ 0 →
        helper.totalDegree ≤ 47770 →
          mask ≠ 0 →
            mask.totalDegree ≤ 70386 →
              (∀ (y : V2.ZK.Honest.Trial.Lines.Other),
                  ∃ f,
                    f ≠ 0 ∧
                      f.totalDegree ≤ 128520 ∧
                        ∀ (v : V2.ZK.Honest.Trial.ScanWords),
                          V2.ZK.Honest.Trial.residual e trace helper mask (V2.ZK.Honest.Trial.Lines.apart.symm (v, y)) →
                            (MvPolynomial.eval (V2.ZK.Honest.Trial.Lines.values v)) f = 0) →
                (9387089 / 10000000 <
                    V2.ZK.Honest.chance (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) fun i =>
                      V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node) i =
                        Sum.inr (some i)) ∧
                  V2.ZK.yes
                      (V2.ZK.retry (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool)
                        (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.model e V2.ZK.Honest.Trial.Domain.node))
                        V2.ZK.Honest.noPublication 8 []) <
                    1992 / 10 ^ 13
'V2.ZK.Honest.Trial.fromPolynomials' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Registration.lean](P9/Registration.lean)

```text
V2.Sound.RO.Exchange.Strict.Sequential.aligned : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) (a : V2.Sound.RO.Exchange.Strict.Sequential.Packet D)
  (p : V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)),
  (∀ (i : V2.Sound.Test),
      i ≠ V2.Sound.Test.masked →
        i ≠ V2.Sound.Test.finalRounds →
          V2.Sound.IOP.msg D V2.Sound.Record.excluded a.w p i =
            V2.Sound.play (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
              (V2.Sound.RO.Exchange.Strict.Sequential.full D layout s C₀ a) i a.w) →
    V2.Sound.IOP.msg D V2.Sound.Record.excluded a.w p V2.Sound.Test.masked =
        V2.Sound.play (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
          (V2.Sound.RO.Exchange.Strict.Sequential.full D layout s C₀ a) V2.Sound.Test.masked a.w →
      (∀ (j : Fin 6),
          V2.Sound.IOP.msg D V2.Sound.Record.excluded a.w p V2.Sound.Test.finalRounds j
              (V2.Sound.prefixAt j (a.w V2.Sound.Test.finalRounds)) =
            V2.Sound.play (V2.Sound.IOP.Game D V2.Sound.Record.excluded)
              (V2.Sound.RO.Exchange.Strict.Sequential.full D layout s C₀ a) V2.Sound.Test.finalRounds a.w j
              (V2.Sound.prefixAt j (a.w V2.Sound.Test.finalRounds))) →
        V2.Sound.IOP.Tables D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
          (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout a) a.w p V2.Sound.IOP.Payment.booleanRows
          (V2.Sound.IOP.Payment.links s)
'V2.Sound.RO.Exchange.Strict.Sequential.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.registration : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (s : V2.Sound.IOP.Payment.Statement) (C₀ : V2.Sound.IOP.Codes D) {Q : ℕ} {u : V2.Sound.RO.Exchange.User}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (c : V2.Sound.RO.Exchange.Strict.Claim D Q)
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l),
  V2.Sound.RO.Exchange.Strict.Read e D packing t c →
    V2.Sound.RO.Exchange.Strict.Sequential.ordered t c.script →
      V2.Sound.IOP.Tables D (V2.Sound.IOP.Payment.completeAir s D) V2.Sound.Record.excluded
        (V2.Sound.RO.Exchange.Strict.Sequential.messages D layout
          (V2.Sound.RO.Exchange.Strict.Sequential.whole layout D c v))
        c.w
        (V2.Sound.RO.Exchange.combine D
          (V2.Sound.RO.Exchange.readPrefix D layout
            (V2.Sound.RO.grouped (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) packing)
            V2.Sound.RO.Exchange.Payload.decode (V2.Sound.RO.Exchange.Strict.Sequential.aux D layout s C₀ packing))
          (V2.Sound.RO.Exchange.Strict.calls D c v))
        V2.Sound.IOP.Payment.booleanRows (V2.Sound.IOP.Payment.links s)
'V2.Sound.RO.Exchange.Strict.Sequential.registration' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Repeated.lean](P9/Repeated.lean)

```text
@V2.ZK.Campaign.Stopped.budget : ∀ {Q a : ℕ},
  a ≤ Q →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cost a +
        (V2.ZK.Hybrid.Lazy.samplingCost + 8 * (272 * V2.ZK.atom V2.Sound.RO.radix V2.Sound.RO.orderF)) ≤
      V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF
'V2.ZK.Campaign.Stopped.budget' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.Stopped.single : ∀ {S : Type} {Q : ℕ} {x y : PMF S},
  V2.ZK.Campaign.Stopped.Pair S Q x y → V2.ZK.Close x y (min 1 (V2.ZK.charge Q V2.Sound.RO.radix V2.Sound.RO.orderF))
'V2.ZK.Campaign.Stopped.single' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Campaign.Stopped.repeated : ∀ {S I View : Type} [Fintype S] (plan : V2.ZK.Campaign.Plan S I View) (n q k p : ℕ)
  (start : PMF S),
  (∀ (i : I) (x : S), V2.ZK.Campaign.Stopped.Pair S (V2.ZK.Campaign.reads n q k p) (plan.real i x) (plan.sim i x)) →
    V2.ZK.Close (start.bind (V2.ZK.Campaign.run plan plan.real n 0)) (start.bind (V2.ZK.Campaign.run plan plan.sim n 0))
      (V2.ZK.Campaign.bound n q k p V2.Sound.RO.radix V2.Sound.RO.orderF)
'V2.ZK.Campaign.Stopped.repeated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Retain.lean](P9/Retain.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atTree : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (j : V2.ZK.Hybrid.Lazy.Forest.Site),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.wire (V2.ZK.Hybrid.Lazy.Forest.output j)))
      x =
    some (V2.ZK.Hybrid.Lazy.Forest.key (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeSlotLabel) b j)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atHash : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt j) x =
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.message p f x j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retain : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin V2.ZK.Hybrid.internal),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.savedSlot i →
    (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input i
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rebuild
            (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x)) =
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input i x ∧
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rebuild
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x) i =
        x i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.publicEntry : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (k : V2.Sound.RO.Exchange.Bytes)
  (y : V2.Sound.RO.Digest),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved p d b f
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x) k =
      some y →
    ∃ i, (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input i x = some k ∧ x i = y
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.publicEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hidden : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin V2.ZK.Hybrid.internal)
  (k : V2.Sound.RO.Exchange.Bytes),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input i x = some k →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved p d b f
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x) k =
        none →
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
          (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceAt f
            (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address.symm i)) =
        true
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
  V2.Sound.RO.Digest →
    V2.ZK.Hybrid.Lazy.Forest.Payload →
      (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
        V2.ZK.Hybrid.Visible V2.ZK.Hybrid.internal V2.Sound.RO.radix →
          V2.Sound.RO.Exchange.Bytes → Option V2.Sound.RO.Digest
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Rounds.lean](P9/Rounds.lean)

```text
@V2.Sound.IOP.Sequential.uniqueLinear : ∀ {K : Type} [inst : Field K] {d : ℕ} (raw : V2.Sound.IOP.Short K (d + 1))
  (b x : K), V2.Sound.IOP.boundary (↑raw + Polynomial.C x * Polynomial.X) = b ↔ x = b - V2.Sound.IOP.boundary ↑raw
'V2.Sound.IOP.Sequential.uniqueLinear' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Sequential.restored : ∀ {K : Type} [inst : Field K] {d : ℕ} (raw : V2.Sound.IOP.Short K (d + 1)) (b : K),
  V2.Sound.IOP.boundary ↑(V2.Sound.IOP.Sequential.restore raw b) = b
'V2.Sound.IOP.Sequential.restored' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Sequential.uniqueFourth : ∀ {K : Type} [inst : Field K],
  4 ≠ 0 → ∀ (b a x : K), 4 * (a + x) = b ↔ x = b / 4 - a
'V2.Sound.IOP.Sequential.uniqueFourth' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Sequential.causal : ∀ {K : Type} [inst : Field K] {d n : ℕ} {a b : Fin n → V2.Sound.IOP.Short K (d + 1)}
  {r s : Fin n → K} {u v : K} (i : Fin n),
  u = v →
    (∀ j ≤ i, a j = b j) →
      (∀ j < i, r j = s j) → V2.Sound.IOP.Sequential.sent a r u i = V2.Sound.IOP.Sequential.sent b s v i
'V2.Sound.IOP.Sequential.causal' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.IOP.Sequential.boundaries : ∀ {K : Type} [inst : Field K] {d n : ℕ}
  (a : Fin (n + 1) → V2.Sound.IOP.Short K (d + 1)) (r : Fin (n + 1) → K) (u : K),
  V2.Sound.IOP.Chain (fun j => ↑(V2.Sound.IOP.Sequential.sent a r u j)) r u
    (V2.Sound.IOP.Sequential.running a r u (n + 1))
'V2.Sound.IOP.Sequential.boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Schedule.lean](P9/Schedule.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.earlier : ∀
  (i : Fin V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.New),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior i <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address (Sum.inr j)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.earlier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeBlock : ∀
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.BlocksAt),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedAt i <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockAt j
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeCall : ∀ (i : Fin 8) (j k : Fin 245),
  j < k →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt (i, j) <
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt (i, k)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counts : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m =
    150995016 ∧
  96 + 40 + 522672 + 1960 + 376 = 525144 ∧
    V2.ZK.Hybrid.internal = V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m + 40 + 522672 + 1960 + 376
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counts' depends on axioms: [propext]
```

## [Sequence.lean](P9/Sequence.lean)

```text
@V2.ZK.Honest.Trial.Lines.space : ∀ {I : Type} (n : ℕ) (x : Fin n → I) (s : Finset I),
  (V2.Sound.RO.collect n x s).card ≤ s.card + n
'V2.ZK.Honest.Trial.Lines.space' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Honest.Trial.Lines.contains : ∀ {I : Type} [inst : Inhabited I] (n k : ℕ) (s : Finset I) (x : Fin n → I),
  s.card + k = 21 →
    (V2.Sound.RO.collect n x s).card = 21 →
      ∀ (i : I), i ∈ V2.Sound.RO.collect n x s ↔ i ∈ s ∨ ∃ j, V2.ZK.Honest.Trial.Lines.pick n k s x j = i
'V2.ZK.Honest.Trial.Lines.contains' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Honest.Trial.Lines.count : ∀ {A : Type} [inst : Fintype A] (q : V2.Sound.RO.Picked A), (↑q).card = 21
'V2.ZK.Honest.Trial.Lines.count' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Lines.exactSet : ∀ (x : V2.ZK.Honest.Trial.Pool) (q : V2.Sound.RO.Picked V2.Sound.Line₁),
  V2.Sound.RO.chooseSet x.1.2 = some q → ∀ (i : V2.Sound.Line₁), i ∈ ↑q ↔ ∃ j, V2.ZK.Honest.Trial.Lines.sequence x j = i
'V2.ZK.Honest.Trial.Lines.exactSet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Session.lean](P9/Session.lean)

```text
@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.afterQueries : ∀ {S V : Type}
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (r : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V) (q : ℕ) {a : ℕ}
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.execute h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full p d b f r q)))
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.programmed h (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session p d b f r q)))
    (↑(V2.ZK.Hybrid.Lazy.cost V2.ZK.Hybrid.internal V2.ZK.Hybrid.internal a q) / ↑V2.Sound.RO.radix)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.afterQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session : {S V : Type} →
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
    V2.Sound.RO.Digest →
      V2.ZK.Hybrid.Lazy.Forest.Payload →
        (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V →
            (q : ℕ) → V2.ZK.Hybrid.Lazy.Session V2.Sound.RO.Exchange.Bytes S V V2.Sound.RO.radix V2.ZK.Hybrid.internal q
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full : {S V : Type} →
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Public →
    V2.Sound.RO.Digest →
      V2.ZK.Hybrid.Lazy.Forest.Payload →
        (Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V →
            (q : ℕ) →
              V2.ZK.Hybrid.Lazy.Circuit V2.Sound.RO.Exchange.Bytes S V Unit Unit V2.Sound.RO.radix V2.ZK.Hybrid.internal
                V2.ZK.Hybrid.internal q
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.wiring : {S V : Type} →
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) →
    (d : V2.Sound.RO.Digest) →
      (b : V2.ZK.Hybrid.Lazy.Forest.Payload) →
        (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) →
          (r : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Continuation S V) →
            (q : ℕ) →
              (z : Unit) →
                V2.ZK.Hybrid.Lazy.Wiring (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full p d b f r q) z
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.wiring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Slots.lean](P9/Slots.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryRange : ∀ (i : Fin 22),
  ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinary i) < 83 ∨
    186 ≤ ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinary i) ∧
      ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinary i) < 205
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryInj : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinary
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryInj' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.numberInj : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.number
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.numberInj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.selectedInj : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.selected
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.selectedInj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.squeezeSlots : ∀
  (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops) (i : Fin 3) (j : Fin 16) (k : Fin 8),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s
        ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.number (Sum.inl (i, j))) =
      if ↑j ≤ ↑(s.outside i) then
        V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op.readAt [1, (↑i).toUInt8, (↑j).toUInt8]
      else V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op.skip) ∧
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.operation s
        ↑(V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.number (Sum.inr (Sum.inl k))) =
      if ↑k ≤ ↑s.scan then V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op.readAt [1]
      else V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op.skip
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.squeezeSlots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Split.lean](P9/Split.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retryInput : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retrySlot x =
    some
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.retry ++
          V2.Sound.RO.Exchange.octets
            (x
              (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior
                (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old 0))) ++
        [1])
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retryInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fixedRetry : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) (z : V2.ZK.Hybrid.Lazy.Observer.Draw)
  (x : V2.ZK.Hybrid.Labels V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.Sound.RO.radix),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f).input
      V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retrySlot
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc.symm (z, x)) =
    some (V2.ZK.Hybrid.Lazy.Forest.Derivation.retry ++ V2.Sound.RO.Exchange.octets ((z.1 0).1 0) ++ [1])
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fixedRetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.incompatible : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) {S V Z : Type} {q : ℕ}
  (c :
    V2.ZK.Hybrid.Lazy.Circuit V2.Sound.RO.Exchange.Bytes S V V2.ZK.Hybrid.Lazy.Observer.Draw Z V2.Sound.RO.radix
      V2.ZK.Hybrid.Lazy.Observer.remainingSlots V2.ZK.Hybrid.internal q),
  c.toProgram = V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program p d b f →
    c.split = V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc →
      ∀ (z : V2.ZK.Hybrid.Lazy.Observer.Draw), IsEmpty (V2.ZK.Hybrid.Lazy.Wiring c z)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.incompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Stopped.lean](P9/Stopped.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.noOverlap : Function.Injective
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.pick
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.noOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.restricted : ∀ {V : Type} {n : ℕ}
  (u : Fin 80 ⊕ V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → Fin n),
  Function.Injective u →
    ∀ (f : (Fin 80 ⊕ V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest) → PMF V),
      (V2.ZK.Hybrid.experiment fun w => f (w ∘ u)) =
        (PMF.uniformOfFintype (Fin 80 ⊕ V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs → V2.Sound.RO.Digest)).bind f
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.restricted' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.independent : ∀ {Z V : Type}
  (k : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → PMF Z)
  (obs : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF V),
  (V2.ZK.Hybrid.experiment fun x =>
      (k (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old)).bind
        (obs (x ∘ V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.out))) =
    (V2.ZK.Hybrid.experiment k).bind fun z =>
      (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun y => obs y z
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.independent' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compareStopped : ∀ {Z V : Type} {a : ℕ}
  (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public) (b : V2.ZK.Hybrid.Lazy.Forest.Payload)
  (h : V2.ZK.Hybrid.Lazy.History V2.Sound.RO.Exchange.Bytes V2.Sound.RO.radix a)
  (k : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape → PMF Z)
  (obs : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape → Z → PMF V) {ε : ℝ} {sim : PMF Z},
  V2.ZK.Close (V2.ZK.Hybrid.experiment k) sim ε →
    V2.ZK.Close (V2.ZK.Hybrid.experiment (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.seeded p b h k obs))
      (sim.bind fun z =>
        (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.ForestTape).bind fun y => obs y z)
      (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m * (↑V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.m + (↑a + 1)) /
          ↑V2.Sound.RO.radix +
        ε)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compareStopped' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Tagged.lean](P9/Tagged.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.tagByte : ∀ (a : V2.ZK.Hybrid.Lazy.Forest.Inputs) (i : Fin 8) (b : UInt8),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.tagged a i b)[V2.ZK.Hybrid.Lazy.Forest.domain.length + 64]? = some b
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.tagByte' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recoverExtra : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Extra),
  V2.Sound.RO.Exchange.digest (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extra p d x j)
      (V2.ZK.Hybrid.Lazy.Forest.domain.length + 32) =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.order (j.1, 1))
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recoverExtra' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraLength : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Extra),
  (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extra p d x j).length = 138
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraLength' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraDistinct : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape),
  Function.Injective x → Function.Injective (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extra p d x)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraDistinct' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.apart : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (d : V2.Sound.RO.Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape)
  (j : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Extra) (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.request p d x i ≠
    some (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extra p d x j)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.apart' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.forestLength : ∀ (y : V2.ZK.Hybrid.Lazy.Forest.Label → V2.Sound.RO.Digest)
  (b : V2.ZK.Hybrid.Lazy.Forest.Payload) (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  List.length (V2.ZK.Hybrid.Lazy.Forest.key y b i) ∈ [36, 66, 194, 546]
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.forestLength' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Trace.lean](P9/Trace.lean)

```text
V2.ZK.Honest.Trial.Sampling.density : V2.Sound.base ^ 4 * V2.Sound.accepted ≤ V2.Sound.RO.Rate.density / V2.Sound.base
'V2.ZK.Honest.Trial.Sampling.density' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.guessBase : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (j : Fin 65)
  (f : V2.ZK.Honest.Trial.Pool → V2.Sound.M),
  (∀ (u v : V2.ZK.Honest.Trial.Pool),
      (∀ i > j, V2.ZK.Honest.Trial.Sampling.coords e u i = V2.ZK.Honest.Trial.Sampling.coords e v i) → f u = f v) →
    V2.Sound.prob (V2.Sound.event fun x => f x = V2.ZK.Honest.Trial.Sampling.coords e x j) ≤
      V2.Sound.base ^ 4 * V2.Sound.accepted
'V2.ZK.Honest.Trial.Sampling.guessBase' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.predict65 : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.ZK.Honest.Predict (PMF.uniformOfFintype V2.ZK.Honest.Trial.Pool) (V2.ZK.Honest.Trial.Sampling.coords e)
    (↑V2.Sound.RO.Rate.density / ↑V2.Sound.base)
'V2.ZK.Honest.Trial.Sampling.predict65' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Honest.Trial.Sampling.coords : Fin V2.Sound.RO.orderF ≃ V2.Sound.F → V2.ZK.Honest.Trial.Pool → Fin 65 → V2.Sound.M
'V2.ZK.Honest.Trial.Sampling.coords' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Transcript.lean](P9/Transcript.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.backwards : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (n : ℕ), n ≠ 0 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.parentAt s n < n
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.backwards' depends on axioms: [propext, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.before : ∀ (s : V2.Sound.RO.Exchange.Strict.Sequential.Stops)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fromSlot s i <
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashAt i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.initLength : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public),
  List.length (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.initialKey p) =
    List.length V2.Sound.RO.Exchange.header + 2037
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.initLength' depends on axioms: [propext]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.recoverOp : ∀ (p : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
  (f : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames) (v : V2.Sound.RO.Digest)
  (a : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Op) (k : V2.Sound.RO.Exchange.Bytes),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.encodeOp p f v a = some k →
    V2.Sound.RO.Exchange.digest k (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.offset a) = v
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.recoverOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Upper.lean](P9/Upper.lean)

```text
V2.ZK.Concrete.Dependence.injective : ∀ (p : V2.ZK.Concrete.Points),
  Function.Injective ⇑(V2.ZK.Concrete.Dependence.project p)
'V2.ZK.Concrete.Dependence.injective' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.unrestrictedUpper : ∀ (p : V2.ZK.Concrete.Points), (V2.ZK.Concrete.unrestricted p).rank ≤ 209
'V2.ZK.Concrete.Dependence.unrestrictedUpper' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.interval : ∀ (p : V2.ZK.Concrete.Points),
  Function.Surjective ⇑(V2.ZK.Concrete.basisPair p) →
    209 ≤ (V2.ZK.Concrete.helperMatrix p).rank →
      91 ≤ (V2.ZK.Concrete.maskW p).rank →
        509 ≤ Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).spare.range ∧
          (V2.ZK.Concrete.jointMatrix p).rank ≤ 510 ∧ (V2.ZK.Concrete.blocks p).Pass
'V2.ZK.Concrete.Dependence.interval' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Concrete.Dependence.certified : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.traceMatrix p).rank = 119 →
    209 ≤ (V2.ZK.Concrete.helperMatrix p).rank → 91 ≤ (V2.ZK.Concrete.maskW p).rank → V2.ZK.Honest.Trial.ranks p
'V2.ZK.Concrete.Dependence.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Visible.lean](P9/Visible.lean)

```text
V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.oldHidden : ∀ (i : Fin 80),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.prior
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.old i)) =
    true
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.oldHidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tagHidden : ∀
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Extra),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tagAt i) =
    true
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tagHidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedHidden : ∀
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Seeds),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedAt i) =
    true
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedHidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cover : ∀
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Input),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hide
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceAt f i) =
      true ∨
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.savedSlot
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.address i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cover' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.keep : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords) (i : Fin V2.ZK.Hybrid.internal),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposed i →
    V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rebuild
        (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x) i =
      x i
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.keep' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashKeep : ∀
  (f : Fin 8 → V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Frames)
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.CallsAt),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rebuild
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x)
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fromSlot (f i.1).stops i) =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fromSlot (f i.1).stops i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeKeep : ∀
  (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.AllWords)
  (i : V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs),
  V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rebuild
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.projectVisible x)
      (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeSlot i) =
    x (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeSlot i)
'V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## [Wire.lean](P9/Wire.lean)

```text
V2.Sound.RO.Exchange.Strict.Sequential.offsets : V2.Sound.RO.Exchange.Strict.Sequential.recordOffset 4 + 5 = 73 ∧
  V2.Sound.RO.Exchange.Strict.Sequential.recordOffset 16 + 5 = 165 ∧
    V2.Sound.RO.Exchange.Strict.Sequential.recordOffset 17 + 5 = 190 ∧
      V2.Sound.RO.Exchange.Strict.Sequential.recordOffset 27 + 5 + 2400 = 8040 ∧
        12952 + 21 * 928 + (347 + 347 + 307) * 32 = 64472 ∧ 64472 + 6 * 80 + 21 * 20 = 65372
'V2.Sound.RO.Exchange.Strict.Sequential.offsets' does not depend on any axioms

@V2.Sound.RO.Exchange.Strict.Sequential.absorbedBefore : ∀ {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace)
  (b : V2.Sound.RO.Exchange.Strict.Script Q) (x claims : V2.Sound.RO.Exchange.Bytes)
  (stops : V2.Sound.RO.Exchange.Strict.Sequential.Stops) {state d : V2.Sound.RO.Digest} {r : ℕ},
  V2.Sound.RO.Exchange.Strict.Sequential.step t b x claims stops state r = some d →
    ∃ f v,
      V2.Sound.RO.Exchange.Strict.Sequential.frameBytes x claims r = some f ∧
        V2.Sound.RO.Exchange.Strict.input t
              (b (V2.Sound.RO.Exchange.stageOf r).1 (V2.Sound.RO.Exchange.stageOf r).2).pos =
            V2.Sound.RO.Exchange.octets state ++ f ∧
          List.lookup (V2.Sound.RO.Exchange.octets state ++ f) t = some v ∧
            V2.Sound.RO.Exchange.Strict.Sequential.squeezeRow t stops r v = some d
'V2.Sound.RO.Exchange.Strict.Sequential.absorbedBefore' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.byteOracle : ∀ (u : V2.Sound.RO.Exchange.User)
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (packing : V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded))
  (p : V2.Sound.IOP.Payment.Public) (scan : V2.Sound.IOP.Scan),
  V2.Sound.IOP.Codes D →
    V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
      ∀ (Q : ℕ),
        V2.Sound.prob
              (V2.Sound.event fun y =>
                V2.Sound.RO.Exchange.Strict.Sequential.wireFailure e D layout packing p scan Q
                  (V2.Sound.RO.Exchange.byteRun u Q [] y)) ≤
            ↑Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q ∧
          V2.Sound.RO.factor - 1 < 1 / 2 ^ 95 ∧ V2.Sound.RO.factor * V2.Sound.readLimit < V2.Sound.R
'V2.Sound.RO.Exchange.Strict.Sequential.byteOracle' depends on axioms: [propext, Classical.choice, Quot.sound]

@V2.Sound.RO.Exchange.Strict.Sequential.parseProof : {Q : ℕ} →
  V2.Sound.RO.Exchange.Trace →
    V2.Sound.RO.Exchange.Strict.Script Q →
      V2.Sound.RO.Exchange.Bytes →
        V2.Sound.RO.Exchange.Bytes →
          V2.Sound.RO.Exchange.Strict.Sequential.Stops → V2.Sound.RO.Exchange.Bytes → Option V2.Sound.RO.Digest
'V2.Sound.RO.Exchange.Strict.Sequential.parseProof' depends on axioms: [propext, Classical.choice, Quot.sound]

V2.Sound.RO.Exchange.Strict.Sequential.wireFailure : (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) →
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) →
    V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes →
      V2.Sound.RO.Packing (V2.Sound.RO.v2 e) (V2.Sound.IOP.Game D V2.Sound.Record.excluded) →
        V2.Sound.IOP.Payment.Public → V2.Sound.IOP.Scan → ℕ → V2.Sound.RO.Exchange.Trace → Prop
'V2.Sound.RO.Exchange.Strict.Sequential.wireFailure' depends on axioms: [propext, Classical.choice, Quot.sound]

```
