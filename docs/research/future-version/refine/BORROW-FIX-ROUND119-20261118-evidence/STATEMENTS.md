# Full theorem statements

## checkpoint_selected_state119

```lean
theorem checkpoint_selected_state119
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (i : Fin 8) :
    (lanes.val[i.val]'(by simp)) =
      ⟨b i, master, UScalar.ofNat i.val (by scalar_tac), t i⟩
```

## checkpoint_selected_keys119

```lean
theorem checkpoint_selected_keys119
    (table : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (table i).key)) (i : Fin 8) :
    (table ⟨i.val + 1, by omega⟩).key ≠ (table 9).key ∧
    (table ⟨i.val + 1, by omega⟩).key ≠ (table 0).key
```

## checkpoint_selected_frame119

```lean
theorem checkpoint_selected_frame119
    (table : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (table i).key))
    (checkpoint : ObservedTransaction13)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (i : Fin 8) :
    (checkpoint.1.after (table ⟨i.val + 1, by omega⟩).key).copied_data =
      (checkpoint.1.entry (table ⟨i.val + 1, by omega⟩).key).copied_data
```

## checkpoint_selected_decode119

```lean
theorem checkpoint_selected_decode119
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (i : Fin 8) (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (wm : Array U8 32#usize) (wid wbump : U8) (wt : Tree12) (empty : EmptyRoots12)
    (cn : master.val ≠ List.replicate 32 (0#u8))
    (wn : wm.val ≠ List.replicate 32 (0#u8))
    (wr : wid.val < 8) (ci : (t i).next_leaf_index.val ≤ 2^20)
    (wi : wt.next_leaf_index.val ≤ 2^20)
    (cr : CanonicalWords11 (t i).root) (wroot : CanonicalWords11 wt.root)
    (cf : CanonicalNodes12 (t i).frontier) (wf : CanonicalNodes12 wt.frontier)
    (cv : IncrementalMerkleTreeV1.validate_with_empty_roots (t i) empty = .ok (.Ok ()))
    (wv : IncrementalMerkleTreeV1.validate_with_empty_roots wt empty = .ok (.Ok ()))
    (reads : Array.to_slice (laneBytes3 master (UScalar.ofNat i.val (by scalar_tac)) (b i) (t i)) =
      Array.to_slice (laneBytes3 wm wid wbump wt)) :
    (lanes.val[i.val]'(by simp)) = (⟨wbump,wm,wid,wt⟩ : PoolV1PairForestLaneStateV1)
```
