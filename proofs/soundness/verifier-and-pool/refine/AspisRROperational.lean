import AspisRRHybrids

/-! Operational shared-table hybrids. Simulator code remains a parameter, with
S1--S5 uninstantiated. No new oracle or resampling at call boundaries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
open AspisV8PairedCommitment

/-- Instrument the original digest Program, retaining every query, including
rejected-attempt queries. The only randomness is still the outer lazy table. -/
def track {O : Type} : Program Bytes State O → History → Program Bytes State (O × History)
  | .done o, h => .done (o,h)
  | .ask a k, h => .ask a fun v => track (k v)
      ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩

/-- The instrumented history is exactly the ordered trace folded into the
prior table. No rejected suffix is dropped at the bookkeeping boundary. -/
theorem track_eval {O : Type} (P : Program Bytes State O) (h : History)
    (oracle : Bytes → State) :
    eval oracle (track P h) =
      let r := eval oracle P
      (r.1, (r.2, ⟨r.1.foldl (fun tab av => put tab av.1 av.2) h.table,
        h.log ++ r.1, h.replies⟩)) := by
  induction P generalizing h with
  | done o => simp [track, eval]
  | ask a next ih => simp [track, eval, ih, List.append_assoc]

/-- Erasing instrumentation preserves the Program itself, not merely its final
acceptance decision; hence query order and the combined extractor log agree. -/
theorem track_erase {O R : Type} (P : Program Bytes State O) (h : History)
    (k : O → Program Bytes State R) :
    bind (track P h) (fun oh => k oh.1) = bind P k := by
  induction P generalizing h with
  | done o => rfl
  | ask a next ih =>
    simp only [track, AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v _

variable {Seed : Type}

/-- Real and ideal are the round-1 relation gate around one whole entry call.
The simulator receives x, private coins and the prior history, never w. -/
def call (cut j : Nat)
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (x : Public) (w : Witness) :
    Program Bytes State Reply :=
  if j < cut then Prove (fun x _ seed => sim seed x h) seed x w
  else Prove entry seed x w

/-- H_cut simulates positions strictly below cut. Each call advances the position
on bottom as well as success. Honest sampling and verification share the same
Program with calls, adversary hash queries, and rejected attempts. -/
def hybridGame (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → History →
      Program Bytes State Outcome
  | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q, h => .ask a fun v =>
      hybridGame cut sample entry sim noteCoins proverCoins (k v) j xs hs (q+1)
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩
  | .prove x w k, j, xs, hs, q, h =>
      bind (track (call cut j entry sim (proverCoins j) h x w) h) fun rh =>
        hybridGame cut sample entry sim noteCoins proverCoins (k rh.1) (j+1)
          (x::xs) hs q ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1]⟩
  | .prove_h i k, j, xs, hs, q, h =>
      bind (track (sample i (noteCoins j)) h) fun xh =>
        bind (track (call cut j entry sim (proverCoins j) xh.2 xh.1.1 xh.1.2) xh.2)
          fun rh => hybridGame cut sample entry sim noteCoins proverCoins (k rh.1)
            (j+1) (xh.1.1::xs) (xh.1.1::hs) q
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1]⟩

/-- Operational adjacent hybrid changes exactly the call at position j. -/
theorem call_at_boundary (j : Nat)
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (x : Public) (w : Witness) :
    call j j entry sim seed h x w = Prove entry seed x w ∧
    call (j+1) j entry sim seed h x w =
      Prove (fun x _ seed => sim seed x h) seed x w := by
  simp only [call, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, and_self]

/-- Exact real endpoint, for every prior state and adversary, at Program level.
This transports all queries and the eventual soundness extractor's log. -/
theorem hybrid_zero
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    hybridGame 0 sample entry sim noteCoins proverCoins adv j xs hs q h =
      game sample entry noteCoins proverCoins adv j xs hs q := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simp only [hybridGame, game]
    congr 1
    funext v
    exact ih v _ _ _ _ _
  | prove x w k ih =>
    simp only [hybridGame, call, Nat.not_lt_zero, ↓reduceIte, game]
    simp only [ih]
    exact track_erase _ _ (fun reply =>
      game sample entry noteCoins proverCoins (k reply) (j+1) (x::xs) hs q)
  | prove_h i k ih =>
    simp only [hybridGame, call, Nat.not_lt_zero, ↓reduceIte, game, Prove_h]
    simp only [ih]
    conv_lhs =>
      arg 2
      ext xh
      rw [track_erase _ _ (fun reply =>
        game sample entry noteCoins proverCoins (k reply) (j+1)
          (xh.1.1::xs) (xh.1.1::hs) q)]
    rw [track_erase (sample i (noteCoins j)) h (fun xw : Public × Witness =>
      bind (Prove entry (proverCoins j) xw.1 xw.2) fun reply =>
        game sample entry noteCoins proverCoins (k reply) (j+1)
          (xw.1::xs) (xw.1::hs) q)]
    simp only [AspisR33.program_bind_assoc, AspisV8R19.OracleProgramOps.bind]

/-- A structural call budget, including all adaptive continuations. This is
an admissibility condition, not a cryptographic or simulator hypothesis. -/
def CallLimit (cap : Nat) : Adversary → Nat → Prop
  | .output _, _ => True
  | .hash _ k, j => ∀ v, CallLimit cap (k v) j
  | .prove _ _ k, j => j < cap ∧ ∀ reply, CallLimit cap (k reply) (j+1)
  | .prove_h _ k, j => j < cap ∧ ∀ reply, CallLimit cap (k reply) (j+1)

/-- Independently defined all-simulated endpoint. Invalid relation inputs still
return bottom, and every call still counts. -/
def allSimGame
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → History →
      Program Bytes State Outcome
  | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q, h => .ask a fun v =>
      allSimGame sample sim noteCoins proverCoins (k v) j xs hs (q+1)
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩
  | .prove x w k, j, xs, hs, q, h =>
      bind (track (Prove (fun x _ seed => sim seed x h) (proverCoins j) x w) h) fun rh =>
        allSimGame sample sim noteCoins proverCoins (k rh.1) (j+1)
          (x::xs) hs q ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1]⟩
  | .prove_h i k, j, xs, hs, q, h =>
      bind (track (sample i (noteCoins j)) h) fun xh =>
        bind (track (Prove (fun x _ seed => sim seed x xh.2)
          (proverCoins j) xh.1.1 xh.1.2) xh.2) fun rh =>
            allSimGame sample sim noteCoins proverCoins (k rh.1) (j+1)
              (xh.1.1::xs) (xh.1.1::hs) q
              ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1]⟩

/-- Exact simulated endpoint under the explicit structural Q_P budget. No
whole-call density or simulator correctness is assumed to prove this equality. -/
theorem hybrid_all (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (budget : CallLimit cap adv j) :
    hybridGame cap sample entry sim noteCoins proverCoins adv j xs hs q h =
      allSimGame sample sim noteCoins proverCoins adv j xs hs q h := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simp only [hybridGame, allSimGame]
    congr 1
    funext v
    exact ih v _ _ _ _ _ (budget v)
  | prove x w k ih =>
    simp only [CallLimit] at budget
    simp only [hybridGame, allSimGame, call, if_pos budget.1]
    congr 1
    funext rh
    exact ih rh.1 _ _ _ _ _ (budget.2 rh.1)
  | prove_h i k ih =>
    simp only [CallLimit] at budget
    simp only [hybridGame, allSimGame, call, if_pos budget.1]
    congr 1
    funext xh
    congr 1
    funext rh
    exact ih rh.1 _ _ _ _ _ (budget.2 rh.1)

/-- Adjacent schedules agree at every position other than the replaced call. -/
theorem call_off_boundary (j k : Nat) (hk : k ≠ j)
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (x : Public) (w : Witness) :
    call j k entry sim seed h x w = call (j+1) k entry sim seed h x w := by
  have hi : (k < j) = (k < j+1) := propext (by omega)
  simp only [call, hi]

/-- A concrete Program family, interpreted by the existing lazyMean. S3 must
still relate sim to the named law S; this definition asserts no such instance. -/
def H (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (adv : Adversary) :=
  experiment D d (hybridGame cut sample entry sim noteCoins proverCoins adv 0 [] [] 0
    ⟨fun _ => none, [], []⟩)

theorem H_zero
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (adv : Adversary) :
    H 0 sample entry sim noteCoins proverCoins D d adv =
      experiment D d (game sample entry noteCoins proverCoins adv 0 [] [] 0) := by
  unfold H
  rw [hybrid_zero]

#print axioms track_eval
#print axioms track_erase
#print axioms call_at_boundary
#print axioms hybrid_zero
#print axioms hybrid_all
#print axioms call_off_boundary
#print axioms H_zero
end AspisRR.Operational
end
