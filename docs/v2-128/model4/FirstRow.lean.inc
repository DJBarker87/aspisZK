/-- Row zero contains no payload. Reserve three fewer trie steps here to
pay for the three additional bytes in the initial domain tag. -/
theorem firstFrameLength (x claims f : Exchange.Bytes)
    (h : Exchange.Strict.Sequential.frameBytes x claims 0 = some f) :
    f.length ≤ 2563 := by
  unfold Exchange.Strict.Sequential.frameBytes at h
  rw [show Exchange.shape 0 = some ([0],0) from rfl] at h
  simp only [Option.bind_eq_bind, Option.bind_some, show (0 : ℕ) ≠ 33 by decide, ↓reduceIte] at h
  split at h
  · obtain rfl := Option.some.inj h
    simp [Exchange.Strict.Sequential.pieces, Exchange.Strict.Sequential.slice, Exchange.le32]
  · contradiction

theorem pin3RowsCost (fwd : ByteTrie Digest) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops) (acc : ReplayAcc) :
    (replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows acc).cost ≤
      rowBudget 2595 + 40 • replayRowMaxCost := by
  let tail := Exchange.Strict.Sequential.rows.tail
  have len : tail.length = 40 := by decide
  rw [show Exchange.Strict.Sequential.rows = 0 :: tail from rfl, replayRowsM, bind_cost]
  refine OpCost.add_le_add (replayRowBudget fwd x claims stops acc 0 2563
    (firstFrameLength x claims)) ?_
  cases (replayRowM fwd x claims stops acc 0).val with
  | none => exact OpCost.zero_le _
  | some a =>
    rw [← len]
    exact replayRowsM_cost_le fwd x claims stops tail a

#print axioms pin3RowsCost
