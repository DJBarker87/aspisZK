import AspisRR211Salts

/-! Round 211, item 2: honest-read-free reference programs for the chain of round 209.

The chain's programs `midR` and `runR` run, besides the adversary's reads and the public reads of the
published code,
  * the honest sampler of a call (262,144 reads at the derivation addresses, then the read at `[]`),
  * the two reads at the leaf addresses of the salts at positions 0 and 1 in `postR`.
The reference programs have no history, no tape and no salts:

* `StR`, `toR`: the run state without histories (a finished call keeps its root).
* `adv0Ref`: the adversary's reads; an honest call is the read at `[]` of the public sampler.
* `postRef root`: the reads of `postR` without the two leaf reads; same reply.
* `midRef`: the program of a stage before its tree.
* `subRef`, `runRef0`, `finRef`: the final stage (campaign without honest call left): the adversary's
  reads, its submission, and the verifier on the forged input, `witnessFreeGame` of `advOf P`
  being a pure replay of the adversary's reads (`witness_sub`).

Equality lemmas, for every oracle `K`, tape and history:
* `adv0_split`: `adv0` and `adv0Ref` have the same state up to `toR`; the log of `adv0` is the log of
  `adv0Ref` with entries at derivation addresses of the call inserted (`InsRel`).
* `InsRel E ref real`: `real` is `ref` with entries satisfying `E` inserted.
* `postR_split`: the log of `postR` is the log of `postRef` followed by two entries; the reply is the
  same.
* `midR_split`: the same for `midR` and `midRef`.
* `runC_zero`, `runR_after_zero`, `runR_fresh_zero`: the final stage, for a campaign without honest
  call left: the outcome is the same, and the log of `runR` is that of `finRef` with the two leaf
  reads of `postR` inserted.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

/-- The run state without histories. -/
inductive StR
  | fresh {n : Nat} (C : CampN n) (j : Nat) (xs hs : List Public) (q : Nat)
  | ready {n : Nat} (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat)
  | after {n : Nat} (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (root : State)

def toR : St → StR
  | .fresh C j xs hs q _ => .fresh C j xs hs q
  | .ready f j xs hs q _ => .ready f j xs hs q
  | .after f j xs hs q _ tr => .after f j xs hs q tr.2

/-- `postR` without the two reads at the leaf addresses of the salts. -/
def postRef (root : State) : Program Bytes State Reply :=
  bind (Round87.capture (Round77.buildProgram Round155.fixedPublic root Round87.payload 71))
    fun chain => .ask (Fixed.challengeInput chain.2) fun _ =>
      .done (some (Round155.proofInput Round155.fixedPublic root))

/-- The adversary's reads until the next honest call; an honest call is the read at `[]` of the
public part of the sampler. -/
def adv0Ref : {n : Nat} → CampN n → Nat → List Public → List Public → Nat →
    Program Bytes State StR
  | _, .submit P, j, xs, hs, q => .done (.fresh (.submit P) j xs hs q)
  | _, .ask a f, j, xs, hs, q => .ask a (fun v => adv0Ref (f v) j xs hs (q+1))
  | _, .call f, j, xs, hs, q => .ask [] (fun _ => .done (.ready f j xs hs q))

def midRef : StR → Program Bytes State StR
  | .fresh C j xs hs q => adv0Ref C j xs hs q
  | .ready f j xs hs q => .done (.ready f j xs hs q)
  | .after f j xs hs q root =>
      bind (postRef root) (fun r =>
        adv0Ref (f r) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q)

/-- The adversary's program `P` run as the game's hash adversary: its reads, then the outcome. -/
def subRef : Program Bytes State Input → Nat → List Public → List Public → Nat →
    Program Bytes State Outcome
  | .done i, j, xs, hs, q => .done ⟨i, xs, hs, q, j⟩
  | .ask a k, j, xs, hs, q => .ask a (fun v => subRef (k v) j xs hs (q+1))

/-- The final stage. An honest call is not part of the final stage of the chain (no call is left);
for completeness the call case continues with the reply `none`. -/
def runRefG (D : LiteralByteProtocol.Decoder) : {n : Nat} → CampN n → Nat → List Public →
    List Public → Nat → Program Bytes State (Outcome × Bool)
  | _, .submit P, j, xs, hs, q => bind (subRef P j xs hs q) (Vt D)
  | _, .ask a f, j, xs, hs, q => .ask a (fun v => runRefG D (f v) j xs hs (q+1))
  | _, .call f, j, xs, hs, q => runRefG D (f none) (j+1) xs hs q

/-- The final stage for a campaign without honest call left. -/
def runRef0 (D : LiteralByteProtocol.Decoder) (C : CampN 0) (j : Nat) (xs hs : List Public)
    (q : Nat) : Program Bytes State (Outcome × Bool) :=
  runRefG D C j xs hs q

/-- The final stage from the state after the last tree. -/
def finRef (D : LiteralByteProtocol.Decoder) (f : Reply → CampN 0) (j : Nat) (xs hs : List Public)
    (q : Nat) (root : State) : Program Bytes State (Outcome × Bool) :=
  bind (postRef root) (fun r =>
    runRef0 D (f r) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q)

/-! ### The final stage -/

theorem witness_sub (tape : Nat → State) :
    ∀ (P : Program Bytes State Input) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      witnessFreeGame (sampleN tape) (simr tape) Round155.tape Round155.tape
        (Round188.advOf P) j xs hs q h = subRef P j xs hs q
  | .done i, j, xs, hs, q, h => rfl
  | .ask a k, j, xs, hs, q, h => by
      simp only [Round188.advOf, witnessFreeGame, subRef]
      congr 1
      funext v
      exact witness_sub tape (k v) j xs hs (q+1) _

theorem runC_zero_gen (tape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    ∀ {n : Nat} (C : CampN n), n = 0 → ∀ (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      runC tape D C j xs hs q h = runRefG D C j xs hs q
  | _, .submit P, _, j, xs, hs, q, h => by
      simp only [runC, runRefG, witness_sub]
  | _, .ask a f, hn, j, xs, hs, q, h => by
      simp only [runC, runRefG]
      congr 1
      funext v
      exact runC_zero_gen tape D (f v) hn j xs hs (q+1) _
  | _, .call f, hn, j, xs, hs, q, h => absurd hn (Nat.succ_ne_zero _)

theorem runC_zero (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (C : CampN 0)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    runC tape D C j xs hs q h = runRef0 D C j xs hs q :=
  runC_zero_gen tape D C rfl j xs hs q h

/-! ### The reads of the published code after the tree -/

/-! ### Logs that differ by private entries -/

/-- `l` is `r` with entries satisfying `E` inserted. -/
inductive InsRel (E : Bytes × State → Prop) : List (Bytes × State) → List (Bytes × State) → Prop
  | nil : InsRel E [] []
  | keep (e : Bytes × State) {r l : List (Bytes × State)} : InsRel E r l → InsRel E (e :: r) (e :: l)
  | skip (e : Bytes × State) {r l : List (Bytes × State)} : E e → InsRel E r l →
      InsRel E r (e :: l)

theorem InsRel.refl (E : Bytes × State → Prop) : ∀ l : List (Bytes × State), InsRel E l l
  | [] => .nil
  | e :: l => .keep e (InsRel.refl E l)

theorem InsRel.append {E : Bytes × State → Prop} {a1 b1 : List (Bytes × State)}
    (h1 : InsRel E a1 b1) {a2 b2 : List (Bytes × State)} (h2 : InsRel E a2 b2) :
    InsRel E (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | keep e _ ih => exact .keep e ih
  | skip e he _ ih => exact .skip e he ih

theorem InsRel.mono {E E' : Bytes × State → Prop} (hE : ∀ e, E e → E' e) {a b : List (Bytes × State)}
    (h : InsRel E a b) : InsRel E' a b := by
  induction h with
  | nil => exact .nil
  | keep e _ ih => exact .keep e ih
  | skip e he _ ih => exact .skip e (hE e he) ih

theorem InsRel.skips {E : Bytes × State → Prop} (r : List (Bytes × State)) :
    ∀ xs : List (Bytes × State), (∀ e ∈ xs, E e) → InsRel E r (xs ++ r)
  | [], _ => InsRel.refl E r
  | e :: xs, h => .skip e (h e List.mem_cons_self)
      (InsRel.skips r xs (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem InsRel.ins_right {E : Bytes × State → Prop} :
    ∀ (r xs : List (Bytes × State)), (∀ e ∈ xs, E e) → InsRel E r (r ++ xs)
  | [], xs, h => by simpa using InsRel.skips (E := E) [] xs h
  | e :: r, xs, h => .keep e (InsRel.ins_right r xs h)

theorem InsRel.mem {E : Bytes × State → Prop} {a b : List (Bytes × State)} (h : InsRel E a b) :
    ∀ e ∈ b, e ∈ a ∨ E e := by
  induction h with
  | nil => intro e he; simp at he
  | keep e' _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl List.mem_cons_self
    · exact (ih e he).imp (List.mem_cons_of_mem _) id
  | skip e' hE _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr hE
    · exact ih e he

/-- A read at a derivation address of call `j < N`. -/
def DerivE (N : Nat) (tape : Nat → State) (K : Bytes → State) (j : Nat) (e : Bytes × State) :
    Prop :=
  j < N ∧ ∃ i : Fin KK, e = (deriveN tape j i.val, K (deriveN tape j i.val))

/-- A read at a leaf address of the salts at position 0 or 1 of the call of the history `hx`. -/
def LeafE (tape : Nat → State) (K : Bytes → State) (hx : History) (e : Bytes × State) : Prop :=
  ∃ b : Nat, b < 2 ∧
    e = (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) b,
      K (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) b))

/-- The leaf reads of `postR` of a state after its tree. -/
def LeafSt (tape : Nat → State) (K : Bytes → State) : St → Bytes × State → Prop
  | .after _ _ _ _ _ hx _, e => LeafE tape K hx e
  | _, _ => False

/-- A private read of a stage from the state `y`: a derivation address of a call below `N`, or a leaf
address of positions 0 and 1 of the call of the state after its tree. -/
def PrivE (N : Nat) (tape : Nat → State) (K : Bytes → State) (y : St) (e : Bytes × State) : Prop :=
  (∃ j : Nat, DerivE N tape K j e) ∨ LeafSt tape K y e

theorem postR_split (tape : Nat → State) (hx : History) (root : State) (K : Bytes → State) :
    (eval K (postR tape hx root)).2 = (eval K (postRef root)).2 ∧
    (eval K (postR tape hx root)).1 = (eval K (postRef root)).1 ++
      [(Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 0,
          K (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 0)),
       (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 1,
          K (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 1))] := by
  refine ⟨by simp only [postR, postRef, eval_bind, eval], ?_⟩
  simp only [postR, postRef, eval_bind, eval, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

theorem postR_ext (tape : Nat → State) (hx : History) (root : State) (K : Bytes → State) :
    InsRel (LeafE tape K hx) (eval K (postRef root)).1 (eval K (postR tape hx root)).1 := by
  rw [(postR_split tape hx root K).2]
  refine InsRel.ins_right _ _ (fun e he => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨0, by norm_num, rfl⟩
  · exact ⟨1, by norm_num, rfl⟩

theorem adv0_split (tape : Nat → State) (N : Nat) (K : Bytes → State) :
    ∀ {m : Nat} (C : CampN m) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      j + m = N →
      toR (eval K (adv0 tape C j xs hs q h)).2 = (eval K (adv0Ref C j xs hs q)).2 ∧
      InsRel (DerivE N tape K j) (eval K (adv0Ref C j xs hs q)).1
        (eval K (adv0 tape C j xs hs q h)).1
  | _, .submit P, j, xs, hs, q, h, _ => by
      simp only [adv0, adv0Ref, eval, toR]
      exact ⟨trivial, InsRel.refl _ _⟩
  | _, .ask a f, j, xs, hs, q, h, hj => by
      simp only [adv0, adv0Ref, eval]
      obtain ⟨h1, h2⟩ := adv0_split tape N K (f (K a)) j xs hs (q+1) _ hj
      exact ⟨h1, .keep (a, K a) h2⟩
  | _, .call f, j, xs, hs, q, h, hj => by
      generalize hL : inputsN tape j = L
      have hlog : (eval K (track (sampleN tape j 0) h)).1 =
          L.map (fun z => (z, K z)) ++ [([], K [])] := by
        rw [track_eval, sampleN_eval, hL]
      have e1 : (eval K (adv0 tape (CampN.call f) j xs hs q h)).1 =
          L.map (fun z => (z, K z)) ++ [([], K [])] := by
        show (eval K (bind (track (sampleN tape j 0) h)
          (fun xh => Program.done (St.ready f j xs hs q xh.2)))).1 = _
        rw [eval_bind]
        dsimp only
        rw [hlog]
        simp [eval]
      refine ⟨?_, ?_⟩
      · show toR (eval K (bind (track (sampleN tape j 0) h)
          (fun xh => Program.done (St.ready f j xs hs q xh.2)))).2 = _
        rw [eval_bind_done_snd]
        rfl
      · rw [e1]
        have e2 : (eval K (adv0Ref (CampN.call f) j xs hs q)).1 = [([], K [])] := rfl
        rw [e2]
        refine InsRel.skips _ _ (fun e he => ?_)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
        rw [← hL] at hz
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 hz
        exact ⟨by omega, i, by rw [← hi]⟩

theorem midR_split (tape : Nat → State) (N : Nat) (K : Bytes → State) (y : St) (hy : RepInv N y) :
    toR (eval K (midR tape y)).2 = (eval K (midRef (toR y))).2 ∧
      InsRel (PrivE N tape K y) (eval K (midRef (toR y))).1 (eval K (midR tape y)).1 := by
  cases y with
  | fresh C j xs hs q h =>
    obtain ⟨h1, h2⟩ := adv0_split tape N K C j xs hs q h hy.2
    exact ⟨h1, h2.mono (fun e he => Or.inl ⟨j, he⟩)⟩
  | ready f j xs hs q hx =>
    simp only [midR, midRef, toR, eval]
    exact ⟨trivial, InsRel.refl _ _⟩
  | @after n f j xs hs q hx tr =>
    simp only [midR, midRef, toR, eval_bind]
    have hp := postR_split tape hx tr.2 K
    have ht : (eval K (track (postR tape hx tr.2) hx)).2.1 = (eval K (postR tape hx tr.2)).2 := by
      rw [track_eval]
    have hl : (eval K (track (postR tape hx tr.2) hx)).1 = (eval K (postR tape hx tr.2)).1 := by
      rw [track_eval]
    rw [ht, hl, hp.1]
    have hy2 : j + 1 + n = N := by have := hy.2; omega
    obtain ⟨h1, h2⟩ := adv0_split tape N K (f (eval K (postRef tr.2)).2) (j+1)
      (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
      (histReply (eval K (track (postR tape hx tr.2) hx)).2) hy2
    exact ⟨h1, ((postR_ext tape hx tr.2 K).mono (fun e he => Or.inr he)).append
      (h2.mono (fun e he => Or.inl ⟨j+1, he⟩))⟩

/-! ### The final stage -/

theorem runR_fresh_zero (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (C : CampN 0)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    runR tape D (St.fresh C j xs hs q h) = runRef0 D C j xs hs q := by
  show runC tape D C j xs hs q h = _
  exact runC_zero tape D C j xs hs q h

theorem runR_after_zero (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (f : Reply → CampN 0) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History)
    (tr : List (Bytes × State) × State) :
    (eval K (runR tape D (St.after f j xs hs q hx tr))).2 =
      (eval K (finRef D f j xs hs q tr.2)).2 ∧
    InsRel (LeafE tape K hx) (eval K (finRef D f j xs hs q tr.2)).1
      (eval K (runR tape D (St.after f j xs hs q hx tr))).1 := by
  simp only [runR, finRef, eval_bind]
  have hp := postR_split tape hx tr.2 K
  have ht : (eval K (track (postR tape hx tr.2) hx)).2.1 = (eval K (postR tape hx tr.2)).2 := by
    rw [track_eval]
  have hl : (eval K (track (postR tape hx tr.2) hx)).1 = (eval K (postR tape hx tr.2)).1 := by
    rw [track_eval]
  rw [ht, hl, hp.1, runC_zero]
  exact ⟨rfl, (postR_ext tape hx tr.2 K).append (InsRel.refl _ _)⟩

#print axioms witness_sub
#print axioms runC_zero
#print axioms postR_split
#print axioms postR_ext
#print axioms adv0_split
#print axioms midR_split
#print axioms runR_fresh_zero
#print axioms runR_after_zero
end AspisRR.Round211
end
