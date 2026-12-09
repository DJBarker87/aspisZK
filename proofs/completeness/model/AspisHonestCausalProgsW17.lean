import AspisHonestOpeningCausalW15
import AspisHonestProviderW15

/-! W17, part 1 (2 December 2026): Causal oracle subprograms and erased-event readers
for the concrete honest attempt `wAttempt` at `AspisRR.RoundKS23.node`.

Every subprogram queries `H` exclusively through `AspisRR.Repaired.OwnFrame` / `.prefix`
at `frameAddressNode AspisRR.RoundKS23.node pub`, and is proved to satisfy:
1. Exact `TableSound` and `executeNode AspisRR.RoundKS23.node` oracle-log agreement;
2. Exact `.prefix` event count (`1` for `prefixProg`, `0` for all tree and transcript rows);
3. Exact reply equality with `layerN AspisRR.RoundKS23.node` (for Merkle trees) and
   `LiteralByteSampler.samp` (for all 40 transcript rows);
4. Exact leaf/row recovery from erased `List PVSim.Round23.Event` (for `byteOutputW17`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalProgsW17
open FS FS2 FS2.Duplex
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open PVSim.Round23.Provenance
open AspisRR.Repaired
open AspisRefine.CompleteV2
open AspisRefine.NodeMerkleW14
open AspisRefine.HonestProviderW15
attribute [local instance] Classical.propDecidable

/-! ### 1. Generic erased-event log lookup and attempt slicing -/

/-- Lookup the first recorded answer for address `a` in an oracle log. -/
def lookupLog (log : List (Bytes × State)) (a : Bytes) : State :=
  ((log.find? (fun kv => decide (kv.1 = a))).map Prod.snd).getD 0

theorem lookupLog_eq_of_mem (H : Bytes → State) (log : List (Bytes × State))
    (hsound : ∀ kv ∈ log, kv.2 = H kv.1)
    (a : Bytes) (hmem : ∃ v, (a, v) ∈ log) :
    lookupLog log a = H a := by
  unfold lookupLog
  induction log with
  | nil =>
      rcases hmem with ⟨v, hv⟩
      cases hv
  | cons kv tl ih =>
      by_cases h : kv.1 = a
      · simp [List.find?, h, hsound kv (List.mem_cons_self ..)]
      · have hne : decide (kv.1 = a) = false := decide_eq_false h
        simp only [List.find?, hne]
        apply ih (fun x hx => hsound x (List.mem_cons_of_mem _ hx))
        rcases hmem with ⟨v, hv⟩
        rcases List.mem_cons.mp hv with rfl | htl
        · exact absurd rfl h
        · exact ⟨v, htl⟩

/-- Oracle reconstructed purely from erased events (no `H`, no `w`). -/
def oracleOfEvents (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (evs : List PVSim.Round23.Event) : Bytes → State :=
  lookupLog (evs.flatMap (eventReadsNode node pub))

/-- Extract the suffix starting at the last delimiter (inclusive). -/
def fromLastDelim {α : Type} (isDelim : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
      let tail := fromLastDelim isDelim xs
      if tail.isEmpty then
        if isDelim x then x :: xs else []
      else tail

theorem fromLastDelim_single {α : Type} (isDelim : α → Bool) (p : α) (rest : List α)
    (hp : isDelim p = true) (hrest : ∀ e ∈ rest, isDelim e = false) :
    fromLastDelim isDelim (p :: rest) = p :: rest := by
  have hnil : ∀ l, (∀ e ∈ l, isDelim e = false) → fromLastDelim isDelim l = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
        simp [fromLastDelim, ht, ha]
  simp [fromLastDelim, hnil rest hrest, hp]

theorem fromLastDelim_append_delim {α : Type} (isDelim : α → Bool) (xs ys : List α)
    (hy : (fromLastDelim isDelim ys).isEmpty = false) :
    fromLastDelim isDelim (xs ++ ys) = fromLastDelim isDelim ys := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
      simp [fromLastDelim, ih, hy]

/-- Recover the leaf payload for `(tag, pos)` from `.save` events in an erased event list. -/
def findLeaf (tag : Fin 256) (pos : Nat) : List PVSim.Round23.Event → Option Bytes
  | [] => none
  | .save l :: rest =>
      if l.tag = tag ∧ l.position = pos then some l.payload else findLeaf tag pos rest
  | _ :: rest => findLeaf tag pos rest

theorem findLeaf_append_left (tag : Fin 256) (pos : Nat)
    (xs ys : List PVSim.Round23.Event) {b : Bytes}
    (hx : findLeaf tag pos xs = some b) :
    findLeaf tag pos (xs ++ ys) = some b := by
  induction xs with
  | nil => cases hx
  | cons e t ih =>
      cases e with
      | save l =>
          simp only [List.cons_append, findLeaf] at hx ⊢
          split at hx
          · rename_i h; simp [h, hx]
          · rename_i h; simp [h]; exact ih hx
      | «prefix» _ _ _ | query _ _ _ _ _ | opening _ =>
          simp only [List.cons_append, findLeaf] at hx ⊢
          exact ih hx

theorem findLeaf_append_right (tag : Fin 256) (pos : Nat)
    (xs ys : List PVSim.Round23.Event)
    (hx : findLeaf tag pos xs = none) :
    findLeaf tag pos (xs ++ ys) = findLeaf tag pos ys := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
      cases e with
      | save l =>
          simp only [List.cons_append, findLeaf] at hx ⊢
          split at hx
          · cases hx
          · rename_i h; simp [h]; exact ih hx
      | «prefix» _ _ _ | query _ _ _ _ _ | opening _ =>
          simp only [List.cons_append, findLeaf] at hx ⊢
          exact ih hx

/-- Recover the framed message bytes for transcript row `row ≥ 1` from erased events. -/
def findRowBytes (row : Nat) : List PVSim.Round23.Event → Option Bytes
  | [] => none
  | .query (.semantic _ r tag payload) _ _ _ _ :: rest =>
      if r = row then
        some ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)
      else findRowBytes row rest
  | .query (.opening _ r payload) _ _ _ _ :: rest =>
      if r = row then
        some (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)
      else findRowBytes row rest
  | _ :: rest => findRowBytes row rest

/-- Recover the initial C1 Merkle root `r0` from the `.start r0` query event. -/
def findStartRoot : List PVSim.Round23.Event → Option State
  | [] => none
  | .query (.start r0) _ _ _ _ :: _ => some r0
  | _ :: rest => findStartRoot rest

/-- Recover the attempt index `k` from the leading `.prefix` event. -/
def findAttemptIndex : List PVSim.Round23.Event → Option Nat
  | [] => none
  | .prefix a _ _ :: _ => some a.attempt
  | _ :: rest => findAttemptIndex rest

/-! ### 2. Single-frame query helper and prefix program -/

/-- Query one `OwnFrame` against the oracle at `frameAddressNode node pub f`,
returning `(answer, SEvent)`. -/
def askFrameNode (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (f : OwnFrame) (pole commit : Bool) (origin : State × List Bytes) :
    Program Bytes State (State × SEvent) :=
  Program.ask (frameAddressNode node pub f) fun ans =>
    Program.done (ans, SEvent.ordinary (.query f ans pole commit origin))

theorem askFrameNode_eval (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (f : OwnFrame) (pole commit : Bool) (origin : State × List Bytes) :
    eval H (askFrameNode node pub f pole commit origin) =
      ([(frameAddressNode node pub f, H (frameAddressNode node pub f))],
        (H (frameAddressNode node pub f),
         SEvent.ordinary (.query f (H (frameAddressNode node pub f)) pole commit origin))) := rfl

theorem askFrameNode_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (f : OwnFrame) (pole commit : Bool) (origin : State × List Bytes)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (askFrameNode node pub f pole commit origin)
    TableSound H ((r.2.2.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  simp only [askFrameNode_eval, SEvent.erase, List.foldl_cons, List.foldl_nil,
    stepNode, eventReadsNode]
  exact readOne_sound H s (frameAddressNode node pub f) hs

/-- Per-attempt public prefix program: reads statement digest and precommit binding. -/
def prefixProg (pub : AspisRR.Public) (k : Nat) (nonce : State) :
    Program Bytes State (State × State × SEvent) :=
  Program.ask (AspisRR.Fixed.statementDigestAddress pub) fun dAns =>
    Program.ask (AspisRR.Fixed.precommitAddress pub 2 dAns nonce) fun bAns =>
      Program.done (dAns, bAns,
        SEvent.ordinary (.prefix ⟨k, some (2, dAns, nonce)⟩ dAns bAns))

theorem prefixProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (k : Nat) (nonce : State)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (prefixProg pub k nonce)
    TableSound H ((r.2.2.2.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.2.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  simp only [prefixProg, eval, SEvent.erase, List.foldl_cons, List.foldl_nil,
    stepNode, eventReadsNode]
  have h1 := readOne_sound H s (AspisRR.Fixed.statementDigestAddress pub) hs
  have h2 := readOne_sound H (PVSim.Round23.readOne s
    (AspisRR.Fixed.statementDigestAddress pub, H (AspisRR.Fixed.statementDigestAddress pub)))
    (AspisRR.Fixed.precommitAddress pub 2 (H (AspisRR.Fixed.statementDigestAddress pub)) nonce) h1.1
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.2, List.append_assoc]
  rfl

theorem prefixProg_attempts (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (nonce : State) :
    (PVSim.Round23.attempts ((eval H (prefixProg pub k nonce)).2.2.2.erase)).length = 1 := rfl

theorem prefixProg_reads_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (k : Nat) (nonce : State) :
    ∀ kv ∈ ((eval H (prefixProg pub k nonce)).2.2.2.erase).flatMap (eventReadsNode node pub),
      kv.2 = H kv.1 := by
  intro kv hkv
  simp only [prefixProg, eval, SEvent.erase, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl <;> rfl

/-! ### 3. Recursive Merkle tree commitment program (never unfolds `2^18`) -/

/-- Recursive binary Merkle commitment program of depth `n` rooted at `(n, i)`.
Queries leaves at `OwnFrame.leaf tag (payloadFn j) (saltFn j)` and internal nodes at
`OwnFrame.node l r` (which evaluates to `node ![l, r]`). -/
def commitTreeProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    Nat → Nat → Program Bytes State (State × List SEvent)
  | 0, i =>
      Program.ask (frameAddressNode node pub (.leaf tag (payloadFn i) (saltFn i))) fun ans =>
        let leaf : PVSim.Round23.Leaf :=
          ⟨iid, 0, i, tag, payloadFn i, saltFn i, ans⟩
        Program.done (ans, [SEvent.commit tree leaf ans false true (0, [])])
  | n + 1, i =>
      bind (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i)) fun lr =>
        bind (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i + 1)) fun rr =>
          Program.ask (frameAddressNode node pub (.node lr.1 rr.1)) fun ans =>
            Program.done (ans,
              lr.2 ++ rr.2 ++
                [SEvent.buildNode iid tree n i 0 0 lr.1 rr.1 ans false true (0, [])])

/-- Full depth-18 Merkle tree commitment program with ghost `treeBuilt` marker. -/
def commitFullTreeProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    Program Bytes State (State × List SEvent) :=
  bind (commitTreeProg node pub iid tree tag payloadFn saltFn 18 0) fun res =>
    Program.done (res.1, res.2 ++ [SEvent.treeBuilt iid tree 18 0 res.1])

theorem commitTreeProg_root_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i,
      (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.1 =
        layerN node H
          (fun j => H (AspisR1.BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)))) n i
  | 0, i => rfl
  | n + 1, i => by
      simp only [commitTreeProg, eval_bind, eval, layerN, frameAddressNode]
      rw [commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * i),
          commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * i + 1)]
      rfl

theorem commitTreeProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i (s : PVSim.Round23.Acc), TableSound H s.table →
      let r := eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)
      TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
      ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1
  | 0, i, s, hs => by
      simp only [commitTreeProg, eval, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SEvent.erase, List.foldl_cons, List.foldl_nil, stepNode, eventReadsNode]
      have h1 := readOne_sound H s (frameAddressNode node pub (.leaf tag (payloadFn i) (saltFn i))) hs
      exact ⟨h1.1, h1.2⟩
  | n + 1, i, s, hs => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.foldl_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, SEvent.erase,
        List.foldl_cons, List.foldl_nil, stepNode, eventReadsNode]
      have hl := commitTreeProg_sound node pub H iid tree tag payloadFn saltFn n (2 * i) s hs
      have hr := commitTreeProg_sound node pub H iid tree tag payloadFn saltFn n (2 * i + 1) _ hl.1
      have hn := readOne_sound H _ (frameAddressNode node pub (.node
        (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i))).2.1
        (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i + 1))).2.1)) hr.1
      refine ⟨hn.1, ?_⟩
      rw [hn.2, hr.2, hl.2, List.append_assoc, List.append_assoc]

theorem commitTreeProg_no_prefix (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i, ∀ e ∈ (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase,
      isPrefixEvent e = false
  | 0, i => by
      intro e he
      simp only [commitTreeProg, eval, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SEvent.erase, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
  | n + 1, i => by
      intro e he
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with (hl | hr) | rfl
      · exact commitTreeProg_no_prefix node pub H iid tree tag payloadFn saltFn n (2 * i) e hl
      · exact commitTreeProg_no_prefix node pub H iid tree tag payloadFn saltFn n (2 * i + 1) e hr
      · rfl

theorem commitTreeProg_reads_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i, ∀ kv ∈ ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode node pub),
      kv.2 = H kv.1
  | 0, i => by
      intro kv hkv
      simp only [commitTreeProg, eval, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; rfl
  | n + 1, i => by
      intro kv hkv
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase, eventReadsNode,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with (hl | hr) | rfl
      · exact commitTreeProg_reads_sound node pub H iid tree tag payloadFn saltFn n (2 * i) kv hl
      · exact commitTreeProg_reads_sound node pub H iid tree tag payloadFn saltFn n (2 * i + 1) kv hr
      · rfl

theorem commitTreeProg_findLeaf (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i pos, i * 2 ^ n ≤ pos → pos < (i + 1) * 2 ^ n →
      findLeaf tag pos
        ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase) =
        some (payloadFn pos)
  | 0, i, pos, hlo, hhi => by
      have hpos : pos = i := by simp at hlo hhi; omega
      subst hpos
      simp [commitTreeProg, eval, SEvent.erase, findLeaf]
  | n + 1, i, pos, hlo, hhi => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase]
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      by_cases hmid : pos < (2 * i + 1) * 2 ^ n
      · apply findLeaf_append_left
        apply findLeaf_append_left
        exact commitTreeProg_findLeaf node pub H iid tree tag payloadFn saltFn n (2 * i) pos
          (by rw [hpow] at hlo; linarith) hmid
      · have hnone : ∀ n' i' pos', (pos' < i' * 2 ^ n' ∨ (i' + 1) * 2 ^ n' ≤ pos') →
            findLeaf tag pos'
              ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n' i')).2.2.flatMap SEvent.erase) =
              none := by
          intro n'
          induction n' with
          | zero =>
              intro i' pos' hout
              have hne : i' ≠ pos' := by simp at hout; omega
              simp [commitTreeProg, eval, SEvent.erase, findLeaf, hne]
          | succ m ihm =>
              intro i' pos' hout
              simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, SEvent.erase]
              have hpm : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              have hl : findLeaf tag pos'
                  ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn m (2 * i'))).2.2.flatMap SEvent.erase) = none :=
                ihm (2 * i') pos' (by
                  rcases hout with h | h
                  · left; rw [hpm] at h; nlinarith
                  · right; rw [hpm] at h; nlinarith)
              have hr : findLeaf tag pos'
                  ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn m (2 * i' + 1))).2.2.flatMap SEvent.erase) = none :=
                ihm (2 * i' + 1) pos' (by
                  rcases hout with h | h
                  · left; rw [hpm] at h; nlinarith
                  · right; rw [hpm] at h; nlinarith)
              rw [findLeaf_append_right _ _ _ _ (by rw [findLeaf_append_right _ _ _ _ hl]; exact hr)]
              rfl
        apply findLeaf_append_left
        rw [findLeaf_append_right _ _ _ _ (hnone n (2 * i) pos (Or.inr (by omega)))]
        exact commitTreeProg_findLeaf node pub H iid tree tag payloadFn saltFn n (2 * i + 1) pos
          (by omega) (by rw [hpow] at hhi; linarith)

theorem commitTreeProg_findLeaf_other (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag tag' : Fin 256)
    (hne : tag ≠ tag') (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i pos,
      findLeaf tag' pos
        ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase) = none
  | 0, i, pos => by
      simp [commitTreeProg, eval, SEvent.erase, findLeaf, hne]
  | n + 1, i, pos => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase]
      rw [findLeaf_append_right _ _ _ _ (by
        rw [findLeaf_append_right _ _ _ _ (commitTreeProg_findLeaf_other node pub H iid tree tag tag' hne payloadFn saltFn n (2 * i) pos)]
        exact commitTreeProg_findLeaf_other node pub H iid tree tag tag' hne payloadFn saltFn n (2 * i + 1) pos)]
      rfl

/-- Every leaf and internal node query of `commitTreeProg` is present in its erased reads,
so any `H'` agreeing with `H` on those reads computes the same `layerN` at every subtree. -/
theorem commitTreeProg_layerN_agree (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H H' : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i,
      (∀ kv ∈ ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode node pub), H' kv.1 = H kv.1) →
      ∀ m j, m ≤ n → i * 2 ^ (n - m) ≤ j → j < (i + 1) * 2 ^ (n - m) →
        layerN node H' (fun t => H' (AspisR1.BinMerkle32Leaf.leafInput tag (payloadFn t) (bytes (saltFn t)))) m j =
        layerN node H  (fun t => H  (AspisR1.BinMerkle32Leaf.leafInput tag (payloadFn t) (bytes (saltFn t)))) m j
  | 0, i, hag, m, j, hm, hlo, hhi => by
      have hm0 : m = 0 := by omega
      subst hm0
      have hj : j = i := by simp at hlo hhi; omega
      rw [hj]
      simp only [layerN]
      have hmem : (frameAddressNode node pub (.leaf tag (payloadFn i) (saltFn i)),
          H (frameAddressNode node pub (.leaf tag (payloadFn i) (saltFn i)))) ∈
          ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn 0 i)).2.2.flatMap
            SEvent.erase).flatMap (eventReadsNode node pub) := by
        simp [commitTreeProg, eval, SEvent.erase, eventReadsNode]
      exact hag _ hmem
  | n + 1, i, hag, m, j, hm, hlo, hhi => by
      have hagL : ∀ kv ∈ ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i))).2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode node pub), H' kv.1 = H kv.1 := by
        intro kv hkv
        apply hag kv
        simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.mem_append]
        exact Or.inl (Or.inl hkv)
      have hagR : ∀ kv ∈ ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i + 1))).2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode node pub), H' kv.1 = H kv.1 := by
        intro kv hkv
        apply hag kv
        simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.mem_append]
        exact Or.inl (Or.inr hkv)
      by_cases htop : m = n + 1
      · subst htop
        have hj : j = i := by simp at hlo hhi; omega
        rw [hj]
        simp only [layerN]
        have ihL := commitTreeProg_layerN_agree node pub H H' iid tree tag payloadFn saltFn n (2 * i) hagL
          n (2 * i) (le_refl n) (by simp) (by simp)
        have ihR := commitTreeProg_layerN_agree node pub H H' iid tree tag payloadFn saltFn n (2 * i + 1) hagR
          n (2 * i + 1) (le_refl n) (by simp) (by simp)
        rw [ihL, ihR]
        have hmem : (frameAddressNode node pub (.node
            (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i))).2.1
            (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i + 1))).2.1),
            H (frameAddressNode node pub (.node
              (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i))).2.1
              (eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n (2 * i + 1))).2.1))) ∈
            ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn (n + 1) i)).2.2.flatMap
              SEvent.erase).flatMap (eventReadsNode node pub) := by
          simp [commitTreeProg, eval_bind, eval, SEvent.erase, eventReadsNode]
        have hrootL := commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * i)
        have hrootR := commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * i + 1)
        have hnode := hag _ hmem
        simp only [frameAddressNode, hrootL, hrootR] at hnode
        exact hnode
      · have hmn : m ≤ n := by omega
        have hsub : n + 1 - m = (n - m) + 1 := by omega
        have hpow : 2 ^ (n + 1 - m) = 2 * 2 ^ (n - m) := by rw [hsub]; ring
        by_cases hmid : j < (2 * i + 1) * 2 ^ (n - m)
        · exact commitTreeProg_layerN_agree node pub H H' iid tree tag payloadFn saltFn n (2 * i) hagL
            m j hmn (by rw [hpow] at hlo; linarith) hmid
        · exact commitTreeProg_layerN_agree node pub H H' iid tree tag payloadFn saltFn n (2 * i + 1) hagR
            m j hmn (by omega) (by rw [hpow] at hhi; linarith)

/-! ### 4. Causal transcript row programs (rows 0..39) -/

/-- Row 0: public init (`start r0`), row-0 empty semantic frame, squeeze, advance. -/
def row0Prog (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (r0 : State) :
    Program Bytes State (LiteralTranscript.Challenge × List SEvent) :=
  bind (askFrameNode node pub (.start r0) false false (0, [])) fun s0 =>
    bind (askFrameNode node pub (.semantic s0.1 0 0 []) false false (0, [])) fun a0 =>
      bind (askFrameNode node pub (.challenge a0.1) true false (0, [])) fun b0 =>
        bind (askFrameNode node pub (.advance a0.1) false false (0, [])) fun x0 =>
          Program.done (TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ 0 b0.1, x0.1),
            [s0.2, a0.2, b0.2, x0.2])

/-- Plain semantic row (`1 ≤ i ≤ 25`): absorb semantic frame, squeeze, advance. -/
def plainSemRowProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (st : State) (i : Nat) (tag : Fin 256) (payload : Bytes) :
    Program Bytes State (LiteralTranscript.Challenge × List SEvent) :=
  bind (askFrameNode node pub (.semantic st i tag payload) false false (0, [])) fun s1 =>
    bind (askFrameNode node pub (.challenge s1.1) (decide (i = 1)) false (0, [])) fun b =>
      bind (askFrameNode node pub (.advance s1.1) false false (0, [])) fun x =>
        Program.done (TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ i b.1, x.1),
          [s1.2, b.2, x.2])

/-- Reseeded semantic row 26: absorb semantic frame, squeeze, advance, openingStart reseed. -/
def reseedSemRowProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (st : State) (tag : Fin 256) (payload : Bytes) :
    Program Bytes State (LiteralTranscript.Challenge × List SEvent) :=
  bind (askFrameNode node pub (.semantic st 26 tag payload) false false (0, [])) fun s1 =>
    bind (askFrameNode node pub (.challenge s1.1) false false (0, [])) fun b =>
      bind (askFrameNode node pub (.advance s1.1) false false (0, [])) fun x =>
        bind (askFrameNode node pub (.openingStart pub.tag x.1) false false (0, [])) fun y =>
          Program.done (TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ 26 b.1, y.1),
            [s1.2, b.2, x.2, y.2])

/-- Plain opening / rho / final row (`i ∈ {27..30, 32..39}`): absorb opening frame, squeeze, advance. -/
def plainOpenRowProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (st : State) (i : Nat) (payload : Bytes) :
    Program Bytes State (LiteralTranscript.Challenge × List SEvent) :=
  bind (askFrameNode node pub (.opening st i payload) false false (0, [])) fun s1 =>
    bind (askFrameNode node pub (.challenge s1.1) false false (0, [])) fun b =>
      bind (askFrameNode node pub (.advance s1.1) false false (0, [])) fun x =>
        Program.done (TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ i b.1, x.1),
          [s1.2, b.2, x.2])

/-- 8-step query-sampler duplex chain for row 31. -/
def queryChainProg (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) :
    Nat → State → List State → List State →
    Program Bytes State (List State × List State × List SEvent)
  | 0, _, bs, xs => Program.done (bs, xs, [])
  | n + 1, s, bs, xs =>
      bind (askFrameNode node pub (.challenge s) false false (0, [])) fun b =>
        bind (askFrameNode node pub (.advance s) false false (0, [])) fun x =>
          bind (queryChainProg node pub n x.1 (bs ++ [b.1]) (xs ++ [x.1])) fun rest =>
            Program.done (rest.1, rest.2.1, b.2 :: x.2 :: rest.2.2)

/-- Row 31 (query sampler): absorb opening frame, run 8 squeeze/advance pairs, scan queries. -/
def queryRow31Prog (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (st : State) (payload : Bytes) :
    Program Bytes State (LiteralTranscript.Challenge × List SEvent) :=
  bind (askFrameNode node pub (.opening st 31 payload) false false (0, [])) fun s0 =>
    bind (queryChainProg node pub 8 s0.1 [] []) fun ch =>
      Program.done
        (UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 ch.1 ch.2.1 s0.1),
          s0.2 :: ch.2.2)

/-! ### 5. Soundness (log-match) and no-prefix lemmas for all transcript row programs -/

theorem row0Prog_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (r0 : State) (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (row0Prog node pub r0)
    TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  dsimp only
  simp only [row0Prog, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
    List.foldl_nil, stepNode, eventReadsNode]
  let s0 := H (frameAddressNode node pub (.start r0))
  let a0 := H (frameAddressNode node pub (.semantic s0 0 0 []))
  have h1 := readOne_sound H s (frameAddressNode node pub (.start r0)) hs
  have h2 := readOne_sound H _ (frameAddressNode node pub (.semantic s0 0 0 [])) h1.1
  have h3 := readOne_sound H _ (frameAddressNode node pub (.challenge a0)) h2.1
  have h4 := readOne_sound H _ (frameAddressNode node pub (.advance a0)) h3.1
  exact ⟨h4.1, by rw [h4.2, h3.2, h2.2, h1.2]; simp only [List.append_assoc]; rfl⟩

theorem plainSemRowProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (i : Nat) (tag : Fin 256) (payload : Bytes)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (plainSemRowProg node pub st i tag payload)
    TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  dsimp only
  simp only [plainSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
    List.foldl_nil, stepNode, eventReadsNode]
  let s1 := H (frameAddressNode node pub (.semantic st i tag payload))
  have h1 := readOne_sound H s (frameAddressNode node pub (.semantic st i tag payload)) hs
  have h2 := readOne_sound H _ (frameAddressNode node pub (.challenge s1)) h1.1
  have h3 := readOne_sound H _ (frameAddressNode node pub (.advance s1)) h2.1
  exact ⟨h3.1, by rw [h3.2, h2.2, h1.2]; simp only [List.append_assoc]; rfl⟩

theorem reseedSemRowProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (tag : Fin 256) (payload : Bytes)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (reseedSemRowProg node pub st tag payload)
    TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  dsimp only
  simp only [reseedSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
    List.foldl_nil, stepNode, eventReadsNode]
  let s1 := H (frameAddressNode node pub (.semantic st 26 tag payload))
  let x := H (frameAddressNode node pub (.advance s1))
  have h1 := readOne_sound H s (frameAddressNode node pub (.semantic st 26 tag payload)) hs
  have h2 := readOne_sound H _ (frameAddressNode node pub (.challenge s1)) h1.1
  have h3 := readOne_sound H _ (frameAddressNode node pub (.advance s1)) h2.1
  have h4 := readOne_sound H _ (frameAddressNode node pub (.openingStart pub.tag x)) h3.1
  exact ⟨h4.1, by rw [h4.2, h3.2, h2.2, h1.2]; simp only [List.append_assoc]; rfl⟩

theorem plainOpenRowProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (i : Nat) (payload : Bytes)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (plainOpenRowProg node pub st i payload)
    TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  dsimp only
  simp only [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
    List.foldl_nil, stepNode, eventReadsNode]
  let s1 := H (frameAddressNode node pub (.opening st i payload))
  have h1 := readOne_sound H s (frameAddressNode node pub (.opening st i payload)) hs
  have h2 := readOne_sound H _ (frameAddressNode node pub (.challenge s1)) h1.1
  have h3 := readOne_sound H _ (frameAddressNode node pub (.advance s1)) h2.1
  exact ⟨h3.1, by rw [h3.2, h2.2, h1.2]; simp only [List.append_assoc]; rfl⟩

theorem queryChainProg_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n st bs xs (s : PVSim.Round23.Acc), TableSound H s.table →
      let r := eval H (queryChainProg node pub n st bs xs)
      TableSound H ((r.2.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
      ((r.2.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1
  | 0, _, _, _, s, hs => by simp [queryChainProg, eval, hs]
  | n + 1, st, bs, xs, s, hs => by
      dsimp only
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
        List.foldl_nil, stepNode, eventReadsNode]
      let b := H (frameAddressNode node pub (.challenge st))
      let x := H (frameAddressNode node pub (.advance st))
      have h1 := readOne_sound H s (frameAddressNode node pub (.challenge st)) hs
      have h2 := readOne_sound H _ (frameAddressNode node pub (.advance st)) h1.1
      have ih := queryChainProg_sound node pub H n x (bs ++ [b]) (xs ++ [x]) _ h2.1
      exact ⟨ih.1, by rw [ih.2, h2.2, h1.2]; simp only [List.append_assoc, List.append_nil]; rfl⟩

theorem queryRow31Prog_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (st : State) (payload : Bytes)
    (s : PVSim.Round23.Acc) (hs : TableSound H s.table) :
    let r := eval H (queryRow31Prog node pub st payload)
    TableSound H ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
    ((r.2.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
  dsimp only
  simp only [queryRow31Prog, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
    List.cons_append, List.nil_append, SEvent.erase, List.foldl_cons,
    List.foldl_nil, stepNode, eventReadsNode]
  let s0 := H (frameAddressNode node pub (.opening st 31 payload))
  have h1 := readOne_sound H s (frameAddressNode node pub (.opening st 31 payload)) hs
  have h2 := queryChainProg_sound node pub H 8 s0 [] [] _ h1.1
  exact ⟨h2.1, by rw [h2.2, h1.2]; simp only [List.append_assoc, List.append_nil]; rfl⟩

/-! ### 6. Exact reply agreement with `LiteralByteSampler.samp` -/

theorem frameAddressNode_start (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (r0 : State) :
    frameAddressNode node pub (.start r0) =
      (PublicInitFrame.addr pub.pubBytes pub.initFits r0).toBytes := by
  simpa only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticStartAddress] using
    AspisR1.RawTranscriptFrameBytes.publicInit_eq pub.pubBytes pub.initFits r0

theorem frameAddressNode_row0 (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (s : State) :
    frameAddressNode node pub (.semantic s 0 0 []) =
      (PublicInitFrame.row0 SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) s).toBytes := by
  simp only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticAbsorbAddress,
    AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.lengthBytes,
    AspisR1.RawTranscriptFrameBytes.label, List.length_nil, List.append_nil]
  rw [PublicInitFrame.row0_bytes]
  rfl

theorem frameAddressNode_challenge (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (s : State) :
    frameAddressNode node pub (.challenge s) =
      (squeezeA SelectedTranscriptParams.params s).toBytes := by
  simp [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.challengeInput,
    squeezeA, Addr.toBytes_ofBytes, squeeze]

theorem frameAddressNode_advance (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (s : State) :
    frameAddressNode node pub (.advance s) =
      (advanceA SelectedTranscriptParams.params s).toBytes := by
  simp [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.advanceInput,
    advanceA, Addr.toBytes_ofBytes, AspisV8R19.DuplexFrames.advance]

theorem frameAddressNode_openingStart (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) (s : State) :
    frameAddressNode node pub (.openingStart pub.tag s) =
      (OpeningReseedFrame.addr (L := SelectedTranscriptParams.L) pub.tag
        (by have := pub.initFits; omega) s).toBytes := by
  rw [OpeningReseedFrame.addr_bytes]
  rfl

theorem row0Prog_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (r0 : State) (c1w : LiteralTranscript.C1Word) :
    (eval H (row0Prog node pub r0)).2.1 =
      (eval H (LiteralByteSampler.samp 0 ⟨pub, []⟩ (.initial r0 c1w)).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  simp only [mapView, LiteralTranscript.samp, LiteralTranscript.erase,
    LiteralTranscript.erasePrefix, UnifiedSampler.row_zero, DuplexSamplers.initial_eval,
    row0Prog, eval_bind, eval, askFrameNode_eval]
  rw [frameAddressNode_start node pub r0,
      frameAddressNode_row0 node pub _,
      frameAddressNode_challenge node pub _,
      frameAddressNode_advance node pub _]

theorem plainSemRowProg_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (P : LiteralTranscript.Prefix) (hpub : P.statement = pub)
    (i : Nat) (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31) (hi40 : i < 40)
    (m : LiteralTranscript.Message) (mb : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload mb)
    (tag : Fin 256) (payload : Bytes)
    (hbytes : mb.val = [tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload) :
    (eval H (plainSemRowProg node pub (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix P)) i tag payload)).2.1 =
      (eval H (LiteralByteSampler.samp i P m).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  simp only [mapView, LiteralTranscript.samp, hm,
    UnifiedSampler.row_ordinary _ _ i hi0 hi26 hi31, DuplexSamplers.plain_eval,
    plainSemRowProg, eval_bind, eval, askFrameNode_eval]
  have habs : frameAddressNode node pub (.semantic
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
      i tag payload) =
      (UnifiedSampler.absorb SelectedTranscriptParams.params i
        (LiteralTranscript.erasePrefix P) mb).toBytes := by
    rw [AspisRows40.Protocol.absorb_bytes i hi40]
    simp only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticAbsorbAddress,
      AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.label, hbytes]
    congr 2
    ext
    simp [Nat.mod_eq_of_lt (show 160 + i < 256 by omega)]
  rw [habs, frameAddressNode_challenge node pub _, frameAddressNode_advance node pub _]

theorem reseedSemRowProg_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (P : LiteralTranscript.Prefix) (hpub : P.statement = pub)
    (m : LiteralTranscript.Message) (mb : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload mb)
    (tag : Fin 256) (payload : Bytes)
    (hbytes : mb.val = [tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload) :
    (eval H (reseedSemRowProg node pub (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix P)) tag payload)).2.1 =
      (eval H (LiteralByteSampler.samp 26 P m).toProgram).2 := by
  rcases P with ⟨pst, prounds⟩
  dsimp only at hpub
  subst hpub
  rw [LiteralByteSampler.eval_eq]
  simp only [mapView, LiteralTranscript.samp, hm,
    UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval,
    reseedSemRowProg, eval_bind, eval, askFrameNode_eval]
  have habs : frameAddressNode node pst (.semantic
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix ⟨pst, prounds⟩))
      26 tag payload) =
      (UnifiedSampler.absorb SelectedTranscriptParams.params 26
        (LiteralTranscript.erasePrefix ⟨pst, prounds⟩) mb).toBytes := by
    rw [AspisRows40.Protocol.absorb_bytes 26 (by omega)]
    simp only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticAbsorbAddress,
      AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.label, hbytes]
  rw [habs, frameAddressNode_challenge node pst _, frameAddressNode_advance node pst _,
      frameAddressNode_openingStart node pst _]
  rfl

theorem plainOpenRowProg_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (i : Nat) (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31) (hi40 : i < 40)
    (m : LiteralTranscript.Message) (mb : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload mb)
    (payload : Bytes)
    (hbytes : mb.val = AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload) :
    (eval H (plainOpenRowProg node pub (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix P)) i payload)).2.1 =
      (eval H (LiteralByteSampler.samp i P m).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  simp only [mapView, LiteralTranscript.samp, hm,
    UnifiedSampler.row_ordinary _ _ i hi0 hi26 hi31, DuplexSamplers.plain_eval,
    plainOpenRowProg, eval_bind, eval, askFrameNode_eval]
  have habs : frameAddressNode node pub (.opening
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
      i payload) =
      (UnifiedSampler.absorb SelectedTranscriptParams.params i
        (LiteralTranscript.erasePrefix P) mb).toBytes := by
    rw [AspisRows40.Protocol.absorb_bytes i hi40]
    simp only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.openingAbsorbAddress,
      AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.label, hbytes]
    congr 2
    ext
    simp [Nat.mod_eq_of_lt (show 160 + i < 256 by omega)]
  rw [habs, frameAddressNode_challenge node pub _, frameAddressNode_advance node pub _]

theorem queryChainProg_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs (out : List State → List State → LiteralTranscript.Challenge),
      out (eval H (queryChainProg node pub n s bs xs)).2.1
          (eval H (queryChainProg node pub n s bs xs)).2.2.1 =
        (eval (fun a => H a.toBytes)
          (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs).toProgram).2
  | 0, _, _, _, _ => rfl
  | n + 1, s, bs, xs, out => by
      simp only [queryChainProg, QuerySampler.chain, Sampler.toProgram, eval_bind, eval,
        askFrameNode_eval]
      rw [frameAddressNode_challenge node pub s, frameAddressNode_advance node pub s]
      exact queryChainProg_reply_eq node pub H n _ _ _ out

theorem queryRow31Prog_reply_eq (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (mb : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload mb)
    (payload : Bytes)
    (hbytes : mb.val = AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload) :
    (eval H (queryRow31Prog node pub (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix P)) payload)).2.1 =
      (eval H (LiteralByteSampler.samp 31 P m).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  simp only [mapView, LiteralTranscript.samp, hm,
    UnifiedSampler.row_query, QuerySamplerBridge.sampler, Sampler.toProgram,
    queryRow31Prog, eval_bind, eval, askFrameNode_eval]
  have habs : frameAddressNode node pub (.opening
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
      31 payload) =
      (UnifiedSampler.absorb SelectedTranscriptParams.params 31
        (LiteralTranscript.erasePrefix P) mb).toBytes := by
    rw [AspisRows40.Protocol.absorb_bytes 31 (by omega)]
    simp only [frameAddressNode, AspisRR.Repaired.frameAddress, AspisRR.Fixed.openingAbsorbAddress,
      AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.label, hbytes]
  rw [habs]
  exact queryChainProg_reply_eq node pub H 8 _ [] []
    (fun bs xs => UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs _))

end AspisRefine.HonestCausalProgsW17
end
