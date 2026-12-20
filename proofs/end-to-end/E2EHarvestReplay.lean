import E2EHarvestWalk

/-! Evaluate every checkpoint from the ordered inserted leaves. A run of
checkpoints between insertions needs only one upper-tree evaluation. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.PoolPoseidonBridge
open AspisE2E.UtxoConservation
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

def push (xs : Raw) (ev : InsertedLeafEvent) : Raw :=
  replaceLane xs ev.lane (xs ev.lane ++ [ev.pairLeaf])

def add (t : Lanes) (xs : Raw) (ev : InsertedLeafEvent) :=
  advance t ev.lane (xs ev.lane).length (digest12ToM31 ev.pairLeaf)

def scan : List InsertedLeafEvent → Lanes → Raw → Prog Lanes
  | [], t, _ => bind (upper t) fun _ => .done t
  | ev :: es, t, xs => bind (upper t) fun _ =>
      bind (add t xs ev) fun updated =>
        scan es (replaceLane t ev.lane updated) (push xs ev)

abbrev evaluate (p : Prog Lanes) := eval R0P.poseidonPermutation p
def Includes (a : Log) (xs : Raw) := ∀ p ∈ forestCompressPairs (mapped xs), Seen a p

theorem Includes.mono {a b : Log} {xs : Raw} (h : Includes a xs) (sub : a ⊆ b) :
    Includes b xs := fun p hp => sub (h p hp)

theorem Valid.mono {a b : Log} {t : Lanes} {xs : History} (h : Valid a t xs)
    (sub : a ⊆ b) : Valid b t xs :=
  ⟨sub h.1, h.2.1, fun i => extend sub _ (h.2.2 i)⟩

variable {pool master : solana_pubkey.Pubkey}
abbrev Snap := RecordedForestSnapshot

def Result (a : Log) (xs ys : Raw) (es : List InsertedLeafEvent)
    (ss : List (Snap pool master)) (v : Log × Lanes) : Prop :=
  v.1.length ≤ 27 * es.length + 7 ∧ Valid (a ++ v.1) v.2 (mapped ys) ∧
  Includes (a ++ v.1) xs ∧ ∀ s ∈ ss, Includes (a ++ v.1) s.laneLeaves

theorem scan_nil (a : Log) (t : Lanes) (xs : Raw) (h : Valid a t (mapped xs)) :
    Result (pool := pool) (master := master) a xs xs [] [] (evaluate (scan [] t xs)) := by
  obtain ⟨count, _, cover⟩ := snapshot a t _ h
  unfold evaluate
  rw [scan, eval_bind]
  simp only [eval, List.append_nil]
  exact ⟨Nat.le_of_eq count, h.mono (fun _ m => List.mem_append.mpr (.inl m)), cover,
    fun _ m => nomatch m⟩

theorem scan_cons (a : Log) (t : Lanes) (xs ys : Raw) (ev : InsertedLeafEvent)
    (es : List InsertedLeafEvent) (ss sn : List (Snap pool master))
    (h : Valid a t (mapped xs)) (cap : ∀ i, (push xs ev i).length ≤ 2^20)
    (same : ∀ s ∈ sn, s.laneLeaves = xs)
    (next : ∀ b u, Valid b u (mapped (push xs ev)) →
      Result b (push xs ev) ys es ss (evaluate (scan es.reverse u (push xs ev)))) :
    Result a xs ys (es ++ [ev]) (ss ++ sn)
      (evaluate (scan (es ++ [ev]).reverse t xs)) := by
  let up := run (upper t)
  let step := run (add t xs ev)
  let mid := replaceLane t ev.lane step.2
  let tail := evaluate (scan es.reverse mid (push xs ev))
  have top := snapshot a t _ h
  have old : Valid (a ++ up.1) t (mapped xs) :=
    h.mono (fun _ m => List.mem_append.mpr (.inl m))
  have ins := advance_event _ t xs ev old cap
  have suffix : Result (a ++ up.1 ++ step.1) (push xs ev) ys es ss tail :=
    next _ mid ins.2
  have eq : evaluate (scan (es ++ [ev]).reverse t xs) =
      (up.1 ++ (step.1 ++ tail.1), tail.2) := by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    unfold evaluate
    rw [scan, eval_bind]
    dsimp only
    rw [eval_bind]
  rw [eq]
  unfold Result at suffix ⊢
  dsimp only
  simp only [← List.append_assoc]
  have beginCov : Includes (a ++ up.1) xs := top.2.2
  have full : Includes (a ++ up.1 ++ step.1 ++ tail.1) xs :=
    beginCov.mono (fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m))))
  refine ⟨?_, suffix.2.1, full, ?_⟩
  · have c1 : up.1.length = 7 := top.1
    have c2 : step.1.length ≤ 20 := ins.1
    have c3 := suffix.1
    simp only [List.length_append, List.length_singleton]
    omega
  · intro s hs
    rcases List.mem_append.mp hs with later | now
    · exact suffix.2.2.2 s later
    · rw [same s now]
      exact full

theorem scan_walk {n xs ys es} {ss : List (Snap pool master)}
    (path : Walk n xs ys es ss) (a : Log) (t : Lanes) (h : Valid a t (mapped xs)) :
    es.length ≤ n ∧ Result a xs ys es ss (evaluate (scan es.reverse t xs)) := by
  induction path generalizing a t with
  | nil => exact ⟨Nat.le_refl _, scan_nil a t _ h⟩
  | @cons n xs mid ys now tail sn rest step cap same next ih =>
    cases step with
    | unchanged =>
      obtain ⟨size, cost, final, beginCov, later⟩ := ih a t h
      rw [List.append_nil]
      refine ⟨Nat.le.step size, cost, final, beginCov, ?_⟩
      intro s hs
      rcases List.mem_append.mp hs with old | new
      · exact later s old
      · rw [same s new]
        exact beginCov
    | append ev =>
      have size : tail.length ≤ n := by
        have before := advance_event a t xs ev h cap
        exact (ih _ _ before.2).1
      rw [List.length_append, List.length_singleton]
      exact ⟨Nat.succ_le_succ size, scan_cons a t xs ys ev tail rest sn h cap same
        (fun b u hu => (ih b u hu).2)⟩

def replay (es : List InsertedLeafEvent) : Prog Lanes :=
  bind (start 20) fun tree => scan es.reverse (fun _ => tree) (fun _ => [])

theorem replay_walk {n ys es} {ss : List (Snap pool master)}
    (path : Walk n (fun _ => []) ys es ss) :
    let v := evaluate (replay es)
    v.1.length ≤ 28 + 27 * es.length ∧ Valid v.1 v.2 (mapped ys) ∧
    ∀ s ∈ ss, Includes v.1 s.laneLeaves := by
  have h : Valid (run (start 20)).1 (fun _ => (run (start 20)).2)
      (mapped (fun _ => [])) := initial.2
  obtain ⟨sz, cost, final, _, seen⟩ := scan_walk path _ _ h
  unfold evaluate replay
  rw [eval_bind]
  refine ⟨?_, final, seen⟩
  dsimp only
  rw [List.length_append]
  have init : (eval R0P.poseidonPermutation (start 20)).1.length = 21 := start_cost _ _
  unfold evaluate run at cost
  omega

theorem Walk.concat {n m xs mid ys es fs} {ss ts : List (Snap pool master)}
    (first : Walk n xs mid es ss) (second : Walk m mid ys fs ts) :
    Walk (n + m) xs ys (fs ++ es) (ts ++ ss) := by
  induction first with
  | nil => simpa only [Nat.zero_add, List.append_nil] using second
  | cons step cap same _ ih =>
    rw [Nat.succ_add, ← List.append_assoc, ← List.append_assoc]
    exact Walk.cons step cap same (ih second)

/-- The recorded table consists exclusively of histories covered by one replay.
All event bodies are still inputs to this program. -/
def TableCovered (n : Nat) (es : List InsertedLeafEvent)
    (table : Nat → Nat → List Raw) : Prop :=
  let a := (evaluate (replay es)).1
  a.length ≤ 28 + 27*n ∧ ∀ i j, ∀ xs ∈ table i j, Includes a xs

theorem cover_table {n budget ys es} {ss : List (Snap pool master)}
    (path : Walk n (fun _ => []) ys es ss) (bound : es.length ≤ budget) (table : Nat → Nat → List Raw)
    (origin : ∀ i j, ∀ xs ∈ table i j, ∃ s ∈ ss, s.laneLeaves = xs) :
    TableCovered budget es table := by
  obtain ⟨cost, _, found⟩ := replay_walk path
  refine ⟨cost.trans (by omega), ?_⟩
  intro i j xs hx
  obtain ⟨s, hs, rfl⟩ := origin i j xs hx
  exact found s hs

#print axioms Walk.concat
#print axioms cover_table
#print axioms scan_walk
#print axioms replay_walk
end AspisE2E.HarvestCache
