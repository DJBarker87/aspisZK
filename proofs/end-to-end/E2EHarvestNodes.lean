import E2EHarvestPath

/-! Node collision recovery for three supplied lists and a replay. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

def visit {X : Type} (f : X → Prog DigestM31) : List X → Prog Unit
  | [] => .done ()
  | x :: xs => bind (f x) fun _ => visit f xs

theorem visit_cost {X : Type} (f : X → Prog DigestM31) (n : Nat)
    (h : ∀ x, (runP (f x)).1.length = n) (xs : List X) :
    (runP (visit f xs)).1.length = n * xs.length := by
  induction xs with
  | nil => simp only [visit, runP, eval, List.length_nil, Nat.mul_zero]
  | cons x xs ih =>
    unfold runP at *
    rw [visit, eval_bind]
    simp only [List.length_append, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem visit_sub {X : Type} (f : X → Prog DigestM31) {xs : List X} {x : X} (mem : x ∈ xs) :
    (runP (f x)).1 ⊆ (runP (visit f xs)).1 := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    unfold runP
    rw [visit, eval_bind]
    intro row hr
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_append.mpr (Or.inl hr)
    · exact List.mem_append.mpr (Or.inr (ih rest hr))

theorem path_cost (leaf : DigestM31) (d : Nat) (path : Fin d → Bool × DigestM31) :
    (runP (pathProg leaf d path)).1.length = d := (path_spec leaf d path).1

theorem witness_cost (w : SpendWitness) : (runP (witnessProg w)).1.length = 25 := by
  unfold runP
  rw [witnessProg, eval_bind]
  dsimp only
  rw [List.length_append, path_cost, (compress_spec _).1]

def dep (hash : NotePreimage → Prog DigestM31) (p : NotePreimage) :=
  bind (hash p) fun c => compress (c,zeroDigest)

def collect (hash : NotePreimage → Prog DigestM31) (deps : List NotePreimage)
    (outputs : List Pair) (ws : List SpendWitness) (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) :=
  bind (visit (dep hash) deps) fun _ =>
    bind (visit compress outputs) fun _ =>
      bind (visit witnessProg ws) fun _ => replay es

theorem collect_log (hash : NotePreimage → Prog DigestM31) (deps : List NotePreimage)
    (outputs : List Pair) (ws : List SpendWitness) (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) :
    (runP (collect hash deps outputs ws es)).1 =
    (runP (visit (dep hash) deps)).1 ++ ((runP (visit compress outputs)).1 ++
      ((runP (visit witnessProg ws)).1 ++ (runP (replay es)).1)) := by
  simp only [runP, collect, eval_bind]

structure Hashes (hash : NotePreimage → Prog DigestM31) : Prop where
  count : ∀ p, (runP (hash p)).1.length = 3
  value : ∀ p, (runP (hash p)).2 = p.commit

theorem dep_spec {hash : NotePreimage → Prog DigestM31} (h : Hashes hash) (p : NotePreimage) :
    (runP (dep hash p)).1.length = 4 ∧ Seen (runP (dep hash p)).1 (p.commit,zeroDigest) := by
  unfold runP
  rw [dep, eval_bind]
  dsimp only
  rw [List.length_append, h.count, h.value, (compress_spec _).1]
  exact ⟨rfl, List.mem_append.mpr (Or.inr (compress_spec _).2.2)⟩

theorem collect_cost {hash : NotePreimage → Prog DigestM31} (h : Hashes hash)
    (deps : List NotePreimage) (outputs : List Pair) (ws : List SpendWitness)
    (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) :
    (runP (collect hash deps outputs ws es)).1.length =
      4 * deps.length + outputs.length + 25 * ws.length + (runP (replay es)).1.length := by
  rw [collect_log, List.length_append, List.length_append, List.length_append,
    visit_cost _ 4 (fun p => (dep_spec h p).1), visit_cost _ 1 (fun p => (compress_spec p).1),
    visit_cost _ 25 witness_cost]
  omega

def terminalPairs (pub : R0P.Public M31) : List Pair :=
  match pub.variant, pub.recipient with
  | .privateTransfer, some r => [(r, pub.change)]
  | .withdrawal, _ => [(pub.change, zeroDigest)]
  | _, _ => []

structure Rows (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
    (deps : List NotePreimage) (outputs : List Pair) (ws : List SpendWitness) : Prop where
  deposits : ∀ l o v a s, LedgerEvent.deposit l o v a s ∈ events → ⟨o,v,a,s⟩ ∈ deps
  terminals : ∀ l pub, LedgerEvent.terminal l pub ∈ events → terminalPairs pub ⊆ outputs
  witnesses : ∀ i (hi : i < events.length) l pub, events[i]'hi = .terminal l pub →
    ∃ w ∈ ws, extW i = some w ∧ SpendRelationCore pub w

theorem collect_logs {hash : NotePreimage → Prog DigestM31} (h : Hashes hash)
    {deps : List NotePreimage} {outputs : List Pair} {ws : List SpendWitness}
    {es : List AspisE2E.LeafTreeCore.InsertedLeafEvent}
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (rows : Rows events extW deps outputs ws)
    (snaps : ∀ xs, LedgerEvent.checkpoint xs ∈ events →
      Logs (runP (replay es)).1 (forestCompressPairs xs)) :
    Logs (runP (collect hash deps outputs ws es)).1 (seqCompressInputs events extW) := by
  rw [collect_log]
  intro p hp
  rcases List.mem_append.mp hp with event | path
  · obtain ⟨e, mem, here⟩ := List.mem_flatMap.mp event
    cases e with
    | deposit l o v a s =>
      have eq : p = (NotePreimage.commit ⟨o,v,a,s⟩,zeroDigest) := List.mem_singleton.mp here
      subst p
      have hit := visit_sub (dep hash) (rows.deposits l o v a s mem) (dep_spec h _).2
      exact List.mem_append.mpr (.inl hit)
    | terminal l pub =>
      have hit := visit_sub compress (rows.terminals l pub mem here) (compress_spec p).2.2
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hit)))
    | checkpoint xs =>
      have hit := snaps xs mem p here
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hit)))))
  · obtain ⟨i, hi, here⟩ := List.mem_flatMap.mp path
    have bound := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem bound] at here
    cases he : events[i] with
    | deposit => rw [he] at here; cases here
    | checkpoint => rw [he] at here; cases here
    | terminal l pub =>
      obtain ⟨w, hw, found, ok⟩ := rows.witnesses i bound l pub he
      rw [he, found] at here
      have hit := visit_sub witnessProg hw ((witness_spec pub w ok).2 p here)
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hit)))))

theorem logged_collision {X : Type} (p : Prog X) {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness}
    (allSeen : Logs (runP p).1 (seqCompressInputs events extW))
    (bad : SeqNodeCompressCollision events extW) :
    ∃ u v, (runP (finder p)).2 = some (u,v) ∧ Collision u v := by
  obtain ⟨x, hx, y, hy, different, equal⟩ := bad
  have ne : x ≠ y := by
    rintro rfl
    exact different.elim (fun h => h rfl) (fun h => h rfl)
  obtain ⟨u,v,hit⟩ := recover_complete _ x y (allSeen x hx) (allSeen y hy) ⟨ne,equal⟩
  exact ⟨u,v,by rw [runP, finder_exact]; exact hit, recover_sound _ (valid_eval p) hit⟩

#print axioms logged_collision
#print axioms collect_logs
#print axioms collect_cost
end AspisE2E.HarvestCache
