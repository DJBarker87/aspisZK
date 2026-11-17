# Round 49 full theorem statements

Namespace `AspisRR.Round49`; all are authored model diagnostics, not source refinement.
Definitions are in AspisRR49WellFormed.lean:15–72; their complete text is the source of record.

## AspisRR49WellFormed.lean:75

```lean
theorem single_saved (t u : Tree) (l q : Leaf) (v : State) :
    Saved (single t l v) u q ↔ u = t ∧ q = l
```

## AspisRR49WellFormed.lean:79

```lean
theorem commit_violator (x : Public) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ v) :
    ¬ WellFormedCommit x Provenance.empty.history (single t l v)
```

## AspisRR49WellFormed.lean:85

```lean
theorem commit_satisfier (x : Public) (t : Tree) (l : Leaf) :
    WellFormedCommit x Provenance.empty.history (single t l l.label)
```

## AspisRR49WellFormed.lean:98

```lean
theorem tree_violator (x : Public) (h : History) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ l.root) : ¬ WellFormedTree x h (single t l v)
```

## AspisRR49WellFormed.lean:112

```lean
theorem tree_satisfier (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    WellFormedTree x Provenance.empty.history (single t l l.label)
```

## AspisRR49WellFormed.lean:136

```lean
theorem honest_satisfier : HonestCodeWellFormed emptyCode
```

## AspisRR49WellFormed.lean:149

```lean
theorem honest_violator (x : Public) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ v) : ¬ HonestCodeWellFormed (badCode t l v)
```

## AspisRR49WellFormed.lean:160

```lean
theorem node_only_wellformed (x : Public) (h : History) (a b v : State) :
    WellFormedCommit x h (nodeOnly a b v) ∧
    WellFormedTree x h (nodeOnly a b v) ∧
    (∀ t l, ¬ Saved (nodeOnly a b v) t l)
```

## AspisRR49WellFormed.lean:176

```lean
theorem node_only_received (x : Public) (a b v : State) :
    (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (nodeOnly a b v))).roots = [v]
```

