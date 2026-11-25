# RR-SALT round 143

Proved an ordered retry mechanism with terminal outcomes, its salt-only legacy-log instance, adaptive squeeze-transcript invariance, symbolic acceptance-input transport, and salt-field pairing with a materialised stage's complete read-log/root transport. Proved the product-coin entropy term `8n * (2 / 2^256)^16` and its event-union rule, and the shared node-layout equality. The corrected campaign/END execution and its full old-run instance remain open. Pairing actual installed stage histories and A1 remain open at the submitted residual below; the entropy-to-END attachment, Y2 with its factor two, X2, D0, A2, A3, X4 and the terminal mass bounds remain open. Out of scope: the real program; any bit figure.

Obligation note: these are model program and probability lemmas advancing RR obligation 15 toward obligations 14 and 13. They are not source refinements or a composed security theorem.

## Resume and scope

The inherited worktree was clean. The earlier round-143 record and empty receipt list were already committed. No inherited round-143 build attempt or running scope was found. Rounds 141 and 142 were reused, not recompiled. The merge of `origin/future-version` was already up to date. Only new round-143 Lean modules and this round's record, receipts and path list are changed. No wallet key was created or removed.

The acceptance-input ruling is represented by a separate private parameter and the actual answers received from an adaptive squeeze program. This does not yet identify that parameter with an execution of the private expander, nor identify the squeeze plan with every phase of the pinned transcript. The source inventory of round 142 is reused; no new Rust-source finding is claimed here.

## J1: ordered execution, partial

`AspisRRSalt143Ordered.lean:21` defines `orderedLoop`. It runs each attempt before testing its verdict; only `some false` retries. `none` terminates and `some true` accepts. The final allowed rejection gives exhaustion. At line 36, `orderedFamily` reads that family's derivation addresses, then consumes those answers in its height-18 nodeC tree. At line 43, `receivedTranscript` records every squeeze answer in chronological order, including adaptive choices of later squeeze states. At lines 52 and 70, `orderedAttempt` and `orderedCall` execute families 0 and 1, the adaptive squeeze plan, family 2, and acceptance inside the retry loop. No salt list or internal-address log is an acceptance argument.

The private, early-check, payload and squeeze-plan functions are arbitrary honest-code parameters. The model covers early terminal and rejection outcomes and a late optional Boolean verdict; it does not identify intermediate source exits with those outcomes. This is a corrected stage-model interface, not the complete corrected campaign. The existing stage model has its squeeze phase between the second and folded trees; no correspondence with all the source's transcript phases is asserted.

`legacy_instance` proves exactly the salt-only specialization's log equality with `loopR`, for every old acceptance callback. It does not equate `orderedCall` with the old sampler-then-code execution. `batching_changes_order` is a two-read counterexample to exchanging query order even when acceptance ignores both answers. It is not a counterexample evaluated on the full height-18 campaign. Thus the full requested old-run instance is still owed; the salt-only specialization is the limited instance established here.

`terminal_stops` has the single hypothesis that the current attempt evaluates to a terminal verdict. This is the named terminal branch, not an independence assumption. The other J1 theorems have no proposition hypotheses.

## J2: acceptance input under the tree helper, partial

`AspisRRSalt143Swap.lean:14` and line 19 prove squeeze-frame separation from leaf and actual derivation addresses, directly from the address formats. `receivedTranscript_swap`, at line 29, preserves the complete squeeze log and every received answer for an arbitrary adaptive plan under a swap of two leaf addresses.

`treeInput`, at line 44, constructs the private/transcript pair by executing two trees and the adaptive squeeze plan. `acceptance_input_swap`, at line 56, derives equality of that pair from round 137's bounded leaf-address correspondence for the two trees; internal-node separation is discharged from the grammar. `acceptance_verdict_swap` transports every check of that pair. Their only proposition premises are the two explicit bounded structural leaf correspondences. They are the tree-helper interface, not an assumed equality of acceptance answers. These correspondences have not been attached to the two actual installed executions of `orderedCall`. The private value is identical by construction and is not read through the oracle here; its source-level noninterference is not established by the type parameter.

The first height-18 proof attempt, `rr-salt-r143-swap-b2`, exited 1 at the kernel memory guard (7,168,628 KiB peak RSS). It was replaced by a symbolic-height statement and proof using `tree_read_swap_bounded`. The replacement `rr-salt-r143-swap-b3` exits 0 at 4,410,012 KiB peak RSS. No resource limit was raised and the memory-failing attempt was not rerun unchanged.

## J3: materialised stages and the submitted A1 stage target

`AspisRRSalt143Pair.lean:13` materialises a vector by replacing only the templates' salt fields. `salt_leaf_pairing`, at line 19, derives the bounded leaf-address correspondence when one selected coordinate changes and both old and updated salt vectors are injective. The unchanged leaves avoid both swapped addresses because equality of leaf addresses forces equality of salts. `materialized_stage_swap`, at line 58, then preserves the computed root and maps the complete tree read history by the swap.

The two injectivity conditions are the two salt-collision exclusions already required by the swap route. They are not proved to hold surely and are not restrictions on adversarial queries or submissions. Their masses must be charged in Y2, including its factor two. No such mass transport is claimed here.

The installed honest-family statement `honest_stage_swap` was submitted as `rr-salt-r143-honest-target-b1` and exits 1 with the goal below. It includes the stage's own derivation reads and changes the selected derivation answer in the log as well as renaming the two leaf addresses. The materialised-stage theorem alone does not discharge this installed-oracle equality. Whole-call stage/history pairing, the corrected campaign visits, and full A1 remain open.

The unproved target has only the old/new salt-injectivity conditions; the public data, seed, family, payload, salt vector, selected coordinate, replacement and background oracle are universally quantified. No condition is imposed on an adversary. The target was kept as an unfinished proof attempt and is not a committed Lean theorem.

## J4: entropy and shared layout, partial

`AspisRRSalt143Entropy.lean:15-21` defines a draw as two independent uniform 256-bit states, the rejected-draw event as either zero block, exhaustion as every draw rejected, and the campaign entropy event as exhaustion in any of the `8n` padded attempts. The probability is the uniform mean on that explicit product coin space; there is no independence hypothesis hidden in a field.

`bad_draw_bound` bounds one rejected draw by `2 / 2^256`; `exhaustion_law` proves the exact power law for independent redraws; `exhaustion_bound` gives its power bound. `entropy_failure_bound` gives `8n * (2 / 2^256)^16`. `event_with_entropy` adds that explicit failure arm to any event on the same coin space. These theorems have no proposition hypotheses. This union rule does not identify the corrected END event with the union: the program transport attaching entropy failure to the END execution remains open. A zero public nonce and an OS entropy error are outside this draw-exhaustion event, as already recorded in round 141.

`AspisRRSalt143Layout.lean:8` proves `RoundSalt46.nodeC = RoundKS9.nodeC 0xFF` by definitional equality. The existing RR-KS object was reused from the read-only overlay.

Y2, X2, D0, A2, A3 and X4 are not proved. No new premise has been asserted to hold on the round-108 one-call game; its earlier joint satisfier is reused only for its earlier premises. The ten-item list retains items 1-3 at their earlier model scope; item 4 is partial, item 5's earlier public replay does not cover this new retry execution, item 6 is partial, item 7 covers its earlier premises only, item 8 is partial, and items 9-10 remain open.

## Exact proved statements

All names below are in `AspisRR.RoundSalt143`; the cited files supply their namespaces and definitions. Every public theorem is audited with `#print axioms`. The successful outputs contain only `propext`, `Classical.choice` and `Quot.sound` (individual subsets are in the receipts).

`AspisRRSalt143Ordered.lean:81`

```lean
theorem legacy_instance (P : PubData) (acc : AccFn) (m : Nat)
    (s : CallSeeds) (H : Bytes → State) : ∀ r k,
    (eval H (orderedLoop (fun j => bind (readList (attemptInputs P m s j))
      (fun v => .done (some (acc m j v)))) k r)).1 =
      (eval H (loopR P acc m s k r)).1
```

`AspisRRSalt143Ordered.lean:100`

```lean
theorem batching_changes_order (H : Bytes → State) :
    eval H (.ask ([] : Bytes) fun _ => .ask [0] fun _ => .done ()) ≠
      eval H (.ask [0] fun _ => .ask ([] : Bytes) fun _ => .done ())
```

`AspisRRSalt143Ordered.lean:108`

```lean
theorem terminal_stops (attempt : Nat → Program Bytes State (Option Bool))
    (H : Bytes → State) (k r : Nat)
    (h : (eval H (attempt k)).2 = none) :
    eval H (orderedLoop attempt k r) = ((eval H (attempt k)).1, Exit.terminal k)
```

`AspisRRSalt143Swap.lean:14`

```lean
theorem squeeze_ne_leaf (st : State) (l : Leaf) : bytes st ++ [1] ≠ l.address
```

`AspisRRSalt143Swap.lean:19`

```lean
theorem squeeze_ne_derivation (st : State) (P : PubData) (m : Nat)
    (s : CallSeeds) (k : Nat) (f : Fin 3) (i : Fin 262144) :
    bytes st ++ [1] ≠ addrR P m s k f i
```

`AspisRRSalt143Swap.lean:29`

```lean
theorem receivedTranscript_swap (H : Bytes → State) (a b : Leaf)
    (plan : Program State State Unit) :
    eval (H ∘ Equiv.swap a.address b.address) (receivedTranscript plan) =
      eval H (receivedTranscript plan)
```

`AspisRRSalt143Swap.lean:56`

```lean
theorem acceptance_input_swap {Private : Type} (p : Private)
    (transcript : Private → State → State → Program State State Unit)
    (H : Bytes → State) (a b : Leaf)
    (leaf0 leaf0' : Nat → Leaf) (leaf1 leaf1' : State → Nat → Leaf)
    (height : Nat)
    (h0 : ∀ i < 2^height,
      (leaf0' i).address = Equiv.swap a.address b.address (leaf0 i).address)
    (h1 : ∀ root i, i < 2^height →
      (leaf1' root i).address = Equiv.swap a.address b.address (leaf1 root i).address) :
    (eval (H ∘ Equiv.swap a.address b.address) (treeInput p transcript leaf0' leaf1' height)).2 =
      (eval H (treeInput p transcript leaf0 leaf1 height)).2
```

`AspisRRSalt143Swap.lean:77`

```lean
theorem acceptance_verdict_swap {Private : Type} (p : Private)
    (transcript : Private → State → State → Program State State Unit)
    (accept : Private → List State → Option Bool)
    (H : Bytes → State) (a b : Leaf)
    (leaf0 leaf0' : Nat → Leaf) (leaf1 leaf1' : State → Nat → Leaf)
    (height : Nat)
    (h0 : ∀ i < 2^height,
      (leaf0' i).address = Equiv.swap a.address b.address (leaf0 i).address)
    (h1 : ∀ root i, i < 2^height →
      (leaf1' root i).address = Equiv.swap a.address b.address (leaf1 root i).address) :
    let x := (eval (H ∘ Equiv.swap a.address b.address) (treeInput p transcript leaf0' leaf1' height)).2
    let y := (eval H (treeInput p transcript leaf0 leaf1 height)).2
    accept x.1 x.2 = accept y.1 y.2
```

`AspisRRSalt143Pair.lean:19`

```lean
theorem salt_leaf_pairing (height : Nat) (base : Nat → Leaf)
    (salts : Fin (2^height) → State) (selected : Fin (2^height)) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    let old := saltLeaves height base salts
    let fresh := saltLeaves height base (Function.update salts selected replacement)
    ∀ j < 2^height, (fresh j).address =
      Equiv.swap (old selected.val).address (fresh selected.val).address (old j).address
```

`AspisRRSalt143Pair.lean:58`

```lean
theorem materialized_stage_swap (height : Nat) (base : Nat → Leaf)
    (salts : Fin (2^height) → State) (selected : Fin (2^height)) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let old := saltLeaves height base salts
    let fresh := saltLeaves height base (Function.update salts selected replacement)
    let swap := Equiv.swap (old selected.val).address (fresh selected.val).address
    eval (H ∘ swap) (program nodeC (fun j => (fresh j).address) height 0) =
      ((eval H (program nodeC (fun j => (old j).address) height 0)).1.map
        (fun av => (swap av.1,av.2)),
       (eval H (program nodeC (fun j => (old j).address) height 0)).2)
```

`AspisRRSalt143Entropy.lean:39`

```lean
theorem bad_draw_bound : mean (fun d : EntropyDraw => ind (badDraw d)) ≤ 2/(2:ℚ)^256
```

`AspisRRSalt143Entropy.lean:51`

```lean
theorem exhaustion_law (r : Nat) :
    mean (fun v : Fin r → EntropyDraw => ind (exhaustedEntropy r v)) =
      (mean (fun d : EntropyDraw => ind (badDraw d)))^r
```

`AspisRRSalt143Entropy.lean:71`

```lean
theorem exhaustion_bound (r : Nat) :
    mean (fun v : Fin r → EntropyDraw => ind (exhaustedEntropy r v)) ≤
      (2/(2:ℚ)^256)^r
```

`AspisRRSalt143Entropy.lean:93`

```lean
theorem entropy_failure_bound (n : Nat) :
    mean (fun coins : EntropyCoins n => ind (entropyFailure n coins)) ≤ entropyTerm n
```

`AspisRRSalt143Entropy.lean:130`

```lean
theorem event_with_entropy (n : Nat) (E : EntropyCoins n → Prop) :
    mean (fun coins : EntropyCoins n => ind (E coins ∨ entropyFailure n coins)) ≤
      mean (fun coins : EntropyCoins n => ind (E coins)) + entropyTerm n
```

`AspisRRSalt143Layout.lean:8`

```lean
theorem nodeC_layout : RoundSalt46.nodeC = RoundKS9.nodeC 0xFF
```

## Submitted statement and residual goal

```lean
def familySalt (v : Fin 262144 → State) (i : Nat) : State :=
  if hi : i < 262144 then v ⟨i,hi⟩ else 0

theorem honest_stage_swap (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let derive := fun i : Fin 262144 => addrR P m s k f i
    let fresh := Function.update salts selected replacement
    let a := famAddr f.val pay (familySalt salts) selected.val
    let b := famAddr f.val pay (familySalt fresh) selected.val
    let swap := Equiv.swap a b
    let K := complete (Round102.install derive salts emptyTable) H
    let K' := complete (Round102.install derive fresh emptyTable) (H ∘ swap)
    eval K' (orderedFamily P m s k f pay) =
      ((eval K (orderedFamily P m s k f pay)).1.map (fun av =>
        if av.1 = derive selected then (av.1,replacement) else (swap av.1,av.2)),
       (eval K (orderedFamily P m s k f pay)).2)
```

Lean residual, verbatim:

```text
P : PubData
m : ℕ
s : CallSeeds
k : ℕ
f : Fin 3
pay : ℕ → Bytes
salts : Fin 262144 → State
selected : Fin 262144
replacement : State
oldDistinct : Function.Injective salts
newDistinct : Function.Injective (Function.update salts selected replacement)
H : Bytes → State
⊢ eval
      (complete (Round102.install (fun i => addrR P m s k f i) (Function.update salts selected replacement) emptyTable)
        (H ∘
          ⇑(Equiv.swap (famAddr (↑f) pay (familySalt salts) ↑selected)
              (famAddr (↑f) pay (familySalt (Function.update salts selected replacement)) ↑selected))))
      (orderedFamily P m s k f pay) =
    (List.map
        (fun av =>
          if av.1 = addrR P m s k f selected then (av.1, replacement)
          else
            ((Equiv.swap (famAddr (↑f) pay (familySalt salts) ↑selected)
                  (famAddr (↑f) pay (familySalt (Function.update salts selected replacement)) ↑selected))
                av.1,
              av.2))
        (eval (complete (Round102.install (fun i => addrR P m s k f i) salts emptyTable) H)
            (orderedFamily P m s k f pay)).1,
      (eval (complete (Round102.install (fun i => addrR P m s k f i) salts emptyTable) H)
          (orderedFamily P m s k f pay)).2)
```

## Validation and stopping point

Five final modules have focused exit-0 X20 compiles and axioms audits in `RR-SALT-ROUND143-RECEIPTS.json`. That file also records the replaced memory attempt and the unresolved installed-stage target. The path list is `RR-SALT-ROUND143-LEAN-PATH.txt`, identical to the round-16 list. Earlier dependency objects were reused; no unchanged manifest or package replay was run. Every started job has finished; no round-143 background job remains.

Stopped at the actual installed-family history equality displayed above, before full corrected-call/campaign pairing. Next: prove a symbolic characteristic equation for `orderedFamily` under installed derivation answers, transport its tree execution outside the derivation domain, then combine that equation with `materialized_stage_swap`. After that, pair the successive attempt stages and attach the constructed acceptance input and terminal outcomes to campaign visits. The old-run instance, two-world law, entropy-to-END transport and joint satisfier for the new premises are still required before the terminal bound can be composed.

Landing check exits 0.

## J5: final compile-free cone note

No `RR_end_R3` theorem or corrected END campaign is defined. Therefore its declaration-level import cone is not available and G1 is not delivered. The new acceptance-interface declarations are `orderedAttempt`, `orderedCall`, `treeInput`, `acceptance_input_swap` and `acceptance_verdict_swap`; this short interface list is not presented as the absent end theorem's cone. No compile was run for this note.

Status: target not yet established.
