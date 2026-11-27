import AspisDigOperations

/-! Round 222, item 1, part A: the read lists of the verifier's rows.

`AspisRefine.Operations.row` is the explicit byte-request schedule of one row of the R33 verifier
(`row_eq`: it equals the unchanged sampler).  Here its complete read list and next state are
computed for each message shape, and the Q22 scan's returned state is located among the advance
answers.  Nothing here constrains the proof or the oracle. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- Row 0: the public initialization, the empty record, the squeeze and the advance. -/
theorem row_zero_log (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (root : State)
    (hm : LiteralTranscript.erase m = .initial root) :
    (eval H (AspisRefine.Operations.row 0 P m)).1 =
      [(RawTranscriptFrameBytes.publicInit P.statement.pubBytes root,
          H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root)),
       (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root)),
          H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root)))),
       (squeeze (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root))))),
          H (squeeze (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root))))))),
       (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root))))),
          H (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root)))))))] ∧
    (eval H (AspisRefine.Operations.row 0 P m)).2.2 =
      H (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root)))))) := by
  simp only [AspisRefine.Operations.row, hm, AspisRefine.Operations.plain, eval, and_self]

/-- An ordinary row (not 0, 26, 31): absorb at the current state, squeeze, advance. -/
theorem row_plain_log (H : Bytes → State) (j : Nat) (h26 : j + 1 ≠ 26) (h31 : j + 1 ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (msg : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload msg) :
    (eval H (AspisRefine.Operations.row (j+1) P m)).1 =
      [(RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val,
          H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val)),
       (squeeze (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val))),
          H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val))))),
       (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val))),
          H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val)))))] ∧
    (eval H (AspisRefine.Operations.row (j+1) P m)).2.2 =
      H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) (j+1) msg.val)))) := by
  simp only [AspisRefine.Operations.row, hm, h26, h31, ite_false, AspisRefine.Operations.plain, eval, and_self]

/-- Row 26: as an ordinary row, then the reseed read at the advance answer. -/
theorem row_reseed_log (H : Bytes → State)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (msg : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload msg) :
    (eval H (AspisRefine.Operations.row 26 P m)).1 =
      [(RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val,
          H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val)),
       (squeeze (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val))),
          H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val))))),
       (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val))),
          H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val))))),
       (RawTranscriptFrameBytes.reseed P.statement.tag
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val))))),
          H (RawTranscriptFrameBytes.reseed P.statement.tag
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val)))))))] ∧
    (eval H (AspisRefine.Operations.row 26 P m)).2.2 =
      H (RawTranscriptFrameBytes.reseed P.statement.tag
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 26 msg.val)))))) := by
  simp only [AspisRefine.Operations.row, hm, ite_true, eval, and_self]


/-! ### Row 31: eight paired squeeze and advance reads. -/

/-- The state after `t` advances from `s`: `pst H s 0 = s`, then the advance answer. -/
def pst (H : Bytes → State) : State → Nat → State
  | s, 0 => s
  | s, t+1 => pst H (H (advance (bytes s))) t

/-- The log of `k` paired reads started at the state `s`. -/
def pairsLog (H : Bytes → State) : Nat → State → List (Bytes × State)
  | 0, _ => []
  | k+1, s =>
    [(squeeze (bytes s), H (squeeze (bytes s))), (advance (bytes s), H (advance (bytes s)))] ++
      pairsLog H k (H (advance (bytes s)))

/-- The squeeze answers of `k` pairs. -/
def pairsB (H : Bytes → State) : Nat → State → List State
  | 0, _ => []
  | k+1, s => H (squeeze (bytes s)) :: pairsB H k (H (advance (bytes s)))

/-- The advance answers of `k` pairs. -/
def pairsX (H : Bytes → State) : Nat → State → List State
  | 0, _ => []
  | k+1, s => H (advance (bytes s)) :: pairsX H k (H (advance (bytes s)))

theorem pairs_eval (H : Bytes → State) (out : List State → List State → AspisRefine.Operations.C) (k : Nat) :
    ∀ (s : State) (bs xs : List State),
      eval H (AspisRefine.Operations.pairs out k s bs xs) =
        (pairsLog H k s, out (bs ++ pairsB H k s) (xs ++ pairsX H k s)) := by
  induction k with
  | zero => intro s bs xs; simp [AspisRefine.Operations.pairs, pairsLog, pairsB, pairsX, eval]
  | succ k ih =>
    intro s bs xs
    simp only [AspisRefine.Operations.pairs, eval]
    rw [ih]
    simp [pairsLog, pairsB, pairsX]

theorem pairsX_get (H : Bytes → State) (k : Nat) :
    ∀ (s : State) (t : Nat), t < k → (pairsX H k s)[t]? = some (pst H s (t+1)) := by
  induction k with
  | zero => intro s t h; omega
  | succ k ih =>
    intro s t h
    cases t with
    | zero => simp [pairsX, pst]
    | succ t =>
      simp only [pairsX, List.getElem?_cons_succ, pst]
      exact ih _ t (by omega)

/-- The returned state of the Q22 scan is the start state or one of the advance answers. -/
theorem scanOut_state : ∀ (n : Nat) (q : AspisV8R19.Q22WordScan.ScanState) (bs xs : List State) (s : State),
    (R0C.V3.Q22.scanOut n q bs xs s).2 = s ∨
      ∃ k, k < n ∧ xs[k]? = some (R0C.V3.Q22.scanOut n q bs xs s).2 := by
  intro n
  induction n with
  | zero => intro q bs xs s; left; simp [R0C.V3.Q22.scanOut]
  | succ n ih =>
    intro q bs xs s
    cases bs with
    | nil => left; simp [R0C.V3.Q22.scanOut]
    | cons b bs =>
      cases xs with
      | nil => left; simp [R0C.V3.Q22.scanOut]
      | cons x xs =>
        by_cases hd : q.draws < 64
        · by_cases hs : (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).2 = true
          · right; refine ⟨0, by omega, ?_⟩
            simp [R0C.V3.Q22.scanOut, hd, hs]
          · right
            have hrec : R0C.V3.Q22.scanOut (n+1) q (b :: bs) (x :: xs) s =
                R0C.V3.Q22.scanOut n (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).1 bs xs x := by
              simp [R0C.V3.Q22.scanOut, hd, hs]
            rw [hrec]
            rcases ih (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).1 bs xs x with h | ⟨k, hk, hx⟩
            · exact ⟨0, by omega, by simp [h]⟩
            · exact ⟨k+1, by omega, by simpa using hx⟩
        · left; simp [R0C.V3.Q22.scanOut, hd]

/-- At the first iteration (`draws < 64`) the state is an advance answer, never the start. -/
theorem scanOut_first (n : Nat) (q : AspisV8R19.Q22WordScan.ScanState) (hd : q.draws < 64)
    (b : State) (bs : List State) (x : State) (xs : List State) (s : State) :
    ∃ k, k < n + 1 ∧ (x :: xs)[k]? = some (R0C.V3.Q22.scanOut (n+1) q (b :: bs) (x :: xs) s).2 := by
  by_cases hs : (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).2 = true
  · exact ⟨0, by omega, by simp [R0C.V3.Q22.scanOut, hd, hs]⟩
  · have hrec : R0C.V3.Q22.scanOut (n+1) q (b :: bs) (x :: xs) s =
        R0C.V3.Q22.scanOut n (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).1 bs xs x := by
      simp [R0C.V3.Q22.scanOut, hd, hs]
    rw [hrec]
    rcases scanOut_state n (AspisV8R19.Q22WordScan.scan q (AspisV8R19.SamplerWords.words 18 b)).1 bs xs x with h | ⟨k, hk, hx⟩
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨k+1, by omega, by simpa using hx⟩

/-- Row 31: the absorb read followed by eight pairs; the next state is one of the eight advance
answers (so a state reached after one to eight advances). -/
theorem row_query_log (H : Bytes → State)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (msg : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload msg) :
    (eval H (AspisRefine.Operations.row 31 P m)).1 =
      (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val,
        H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) ::
      pairsLog H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) ∧
    ∃ t, t < 8 ∧ (eval H (AspisRefine.Operations.row 31 P m)).2.2 =
      pst H (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) (t+1) := by
  have e : eval H (AspisRefine.Operations.row 31 P m) =
      ((RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val,
        H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) ::
        pairsLog H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)),
       UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0
        (pairsB H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))
        (pairsX H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))
        (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))) := by
    simp only [AspisRefine.Operations.row, hm]
    simp only [show ¬ ((30 : Nat) + 1 = 26) by decide, show ((30 : Nat) + 1 = 31) by decide, ite_false, ite_true, eval]
    rw [pairs_eval]
    simp
  rw [e]
  refine ⟨rfl, ?_⟩
  simp only [UnifiedSampler.liftQuery]
  obtain ⟨k, hk, hx⟩ := scanOut_first 7 R0C.V3.Q22.q0 (by simp [R0C.V3.Q22.q0])
    (H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))))
    (pairsB H 7 (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val))))))
    (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))))
    (pairsX H 7 (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val))))))
    (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val))
  have hget := pairsX_get H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) k (by omega)
  refine ⟨k, by omega, ?_⟩
  have h8 : pairsX H 8 (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)) =
      H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val)))) ::
      pairsX H 7 (H (advance (bytes (H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf AspisRefine.Operations.p (LiteralTranscript.erasePrefix P)) 31 msg.val))))) := rfl
  rw [h8] at hget
  exact Option.some.inj (hx.symm.trans hget)

#print axioms pairs_eval
#print axioms pairsX_get
#print axioms scanOut_state
#print axioms scanOut_first

#print axioms row_query_log
#print axioms row_zero_log
#print axioms row_plain_log
#print axioms row_reseed_log
end AspisRR.Round222
end
