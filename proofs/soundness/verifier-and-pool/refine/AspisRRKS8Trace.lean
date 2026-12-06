import AspisRRKS5Weight

/-! RR-KS round 8, step 1: the trace shape of a merged Merkle slot.

A merged slot of the verifier (`verifyMerged`, the frozen-order slot program with the Aspis
parameters) issues its oracle reads in two blocks: the leaf reads of `hashLeaves`, then the node
reads of `runLevels`.  Round 5 counted these reads (at most `22` leaf reads, at most
`mergedCapacity + 21` node reads) and showed that the leaf frames are never decoded.  This module
proves the structure those counts did not use: WHICH DIGEST each node read consumes.

* `ConsumedBy g x`: the read `x` is a node frame whose children are the answers of the reads in `g`
  (one answer and a sibling, or two answers).
* `runLevel_level`: for every live list `L` (whose digests are the answers of the reads `src`), the
  node reads of `runLevel` consume the answers of distinct reads of `src` (a sublist, so each answer
  at most once, in order), and the digests of the next live list are exactly the answers of the
  reads of this level.
* `runLevels_chain`: for `runLevels`, the node reads split into levels; the first level consumes
  answers of `src`, every later level consumes answers of the previous level only (`ChainG`).
* `hashLeaves_sub`, `hashLeaves_length`: the digests of the live list returned by `hashLeaves` are
  answers of its leaf reads, and it issues at most as many reads as positions.
* `verifyMerged_shape`: the whole slot: `leaf reads ++ node reads`, at most `22` leaf reads, each
  leaf read an answered leaf frame, the node reads a `ChainG` over a sublist of the leaf reads.

So every node read of a pass consumes at least one digest, and that digest is an answer of an
earlier read of the same pass (a leaf read or a node read of the previous level), consumed once.
The sibling, when there is one, is supplied by the proof bytes (`nodes`).  Model theorems about the
slot program; nothing here concerns tables, probability or the decoder. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS8
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisOneTx
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

/-- The read `x` is a node read that consumes the digests of the reads in `g`: one digest (the other
child is a sibling) or two (both children are digests). -/
def ConsumedBy (g : List (Bytes × State)) (x : Bytes × State) : Prop :=
  (∃ (e : Bytes × State) (w : State), g = [e] ∧
      (x.1 = BinMerkle32Path.nodeInput (children e.2 w) ∨
       x.1 = BinMerkle32Path.nodeInput (children w e.2))) ∨
  (∃ e e' : Bytes × State, g = [e, e'] ∧ x.1 = BinMerkle32Path.nodeInput (children e.2 e'.2))

theorem eval_answers (H : Bytes → State) {O : Type} (p : Program Bytes State O) :
    ∀ x ∈ (eval H p).1, x.2 = H x.1 := by
  induction p with
  | done o => intro x hx; simp [eval] at hx
  | ask i next ih =>
    intro x hx
    simp only [eval, List.mem_cons] at hx
    rcases hx with h | h
    · subst h; rfl
    · exact ih _ x h

/-- One level step: a node read followed by the rest of the level. -/
theorem ask_level (H : Bytes → State) (i : Nat) (addr : Bytes)
    (K : Program Bytes State (Option (Live × Bytes))) (src : List (Bytes × State))
    (g : List (Bytes × State)) (gs' : List (List (Bytes × State)))
    (hK1 : (g ++ gs'.flatten).Sublist src)
    (hK2 : List.Forall₂ ConsumedBy gs' (eval H K).1)
    (hK3 : ∀ next rem, (eval H K).2 = some (next, rem) →
        next.map Prod.snd = (eval H K).1.map Prod.snd)
    (hg : ConsumedBy g (addr, H addr)) :
    let P : Program Bytes State (Option (Live × Bytes)) :=
      Program.ask addr fun d => AspisV8R19.OracleProgramOps.bind K fun out =>
        Program.done (Option.map (fun x => ((i / 2, d) :: x.1, x.2)) out)
    (∃ gs : List (List (Bytes × State)), gs.flatten.Sublist src ∧
        List.Forall₂ ConsumedBy gs (eval H P).1) ∧
    (∀ next rem, (eval H P).2 = some (next, rem) →
        next.map Prod.snd = (eval H P).1.map Prod.snd) := by
  intro P
  have hev : eval H P = ((addr, H addr) :: (eval H K).1,
      Option.map (fun x => ((i / 2, H addr) :: x.1, x.2)) (eval H K).2) := by
    simp only [P, eval, eval_bind, List.append_nil]
  rw [hev]
  refine ⟨⟨g :: gs', by simpa using hK1, List.Forall₂.cons hg hK2⟩, ?_⟩
  intro next rem hn
  simp only [Option.map_eq_some_iff] at hn
  obtain ⟨x, hx, hxe⟩ := hn
  obtain ⟨nx, rx⟩ := x
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨h1, h2⟩ := hxe
  subst h1
  simp only [List.map_cons]
  congr 1
  exact hK3 nx rx hx

theorem runLevel_level (H : Bytes → State) : ∀ (fuel : Nat) (L : Live)
    (src : List (Bytes × State)) (nodes : Bytes),
    L.map Prod.snd = src.map Prod.snd →
    (∃ gs : List (List (Bytes × State)), gs.flatten.Sublist src ∧
        List.Forall₂ ConsumedBy gs (eval H (runLevel fuel L nodes)).1) ∧
    (∀ next rem, (eval H (runLevel fuel L nodes)).2 = some (next, rem) →
        next.map Prod.snd = (eval H (runLevel fuel L nodes)).1.map Prod.snd) := by
  intro fuel
  induction fuel with
  | zero =>
    intro L src nodes h
    refine ⟨⟨[], by simp, ?_⟩, ?_⟩
    · simp [runLevel, eval]
    · intro next rem hn; simp [runLevel, eval] at hn ⊢; exact hn.1 ▸ rfl
  | succ fuel ih =>
    intro L src nodes h
    cases L with
    | nil =>
      refine ⟨⟨[], by simp, ?_⟩, ?_⟩
      · simp [runLevel, eval]
      · intro next rem hn; simp [runLevel, eval] at hn ⊢; exact hn.1 ▸ rfl
    | cons e rest =>
      obtain ⟨i, v⟩ := e
      cases src with
      | nil => simp at h
      | cons s srest =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨hv, hrest⟩ := h
        -- the unpaired step, used in two places
        have unpaired : ∀ (rest : List (Nat × State)) (srest : List (Bytes × State)),
            List.map Prod.snd rest = List.map Prod.snd srest →
            (∃ gs : List (List (Bytes × State)), gs.flatten.Sublist (s :: srest) ∧
              List.Forall₂ ConsumedBy gs (eval H (match SemanticRecordCodec.decodeState (List.take 32 nodes) with
                | none => Program.done none
                | some sibling =>
                  Program.ask (BinMerkle32Path.nodeInput (if i % 2 = 0 then children v sibling else children sibling v))
                    fun d => AspisV8R19.OracleProgramOps.bind (runLevel fuel rest (List.drop 32 nodes)) fun out =>
                      Program.done (Option.map (fun x => ((i / 2, d) :: x.1, x.2)) out))).1) ∧
            (∀ next rem, (eval H (match SemanticRecordCodec.decodeState (List.take 32 nodes) with
                | none => Program.done none
                | some sibling =>
                  Program.ask (BinMerkle32Path.nodeInput (if i % 2 = 0 then children v sibling else children sibling v))
                    fun d => AspisV8R19.OracleProgramOps.bind (runLevel fuel rest (List.drop 32 nodes)) fun out =>
                      Program.done (Option.map (fun x => ((i / 2, d) :: x.1, x.2)) out))).2 = some (next, rem) →
              next.map Prod.snd = (eval H (match SemanticRecordCodec.decodeState (List.take 32 nodes) with
                | none => Program.done none
                | some sibling =>
                  Program.ask (BinMerkle32Path.nodeInput (if i % 2 = 0 then children v sibling else children sibling v))
                    fun d => AspisV8R19.OracleProgramOps.bind (runLevel fuel rest (List.drop 32 nodes)) fun out =>
                      Program.done (Option.map (fun x => ((i / 2, d) :: x.1, x.2)) out))).1.map Prod.snd) := by
          intro rest srest hr
          cases hd : SemanticRecordCodec.decodeState (List.take 32 nodes) with
          | none =>
            refine ⟨⟨[], by simp, ?_⟩, ?_⟩
            · simp [eval]
            · intro next rem hn; simp [eval] at hn
          | some sibling =>
            obtain ⟨⟨gs', hs1, hs2⟩, h3⟩ := ih rest srest (List.drop 32 nodes) hr
            refine ask_level H i _ _ (s :: srest) [s] gs' ?_ hs2 h3 ?_
            · simpa using hs1
            · left
              refine ⟨s, sibling, rfl, ?_⟩
              subst hv
              split_ifs
              · left; rfl
              · right; rfl
        cases rest with
        | nil =>
          have hsrest : srest = [] := by simpa using hrest.symm
          subst hsrest
          simp only [runLevel, Bool.false_eq_true, ite_false]
          exact unpaired [] [] hrest
        | cons e2 rest' =>
          obtain ⟨j, w⟩ := e2
          by_cases hp : paired i j
          · simp only [runLevel, decide_eq_true_eq, hp, ite_true]
            cases srest with
            | nil => simp at hrest
            | cons s' srest' =>
              simp only [List.map_cons, List.cons.injEq] at hrest
              obtain ⟨hw, hrest'⟩ := hrest
              obtain ⟨⟨gs', hs1, hs2⟩, h3⟩ := ih rest' srest' nodes hrest'
              have e1 : ((j, w) :: rest').head!.2 = w := rfl
              have e2 : List.drop 1 ((j, w) :: rest') = rest' := rfl
              rw [e1, e2]
              refine ask_level H i _ _ (s :: s' :: srest') [s, s'] gs' ?_ hs2 h3 ?_
              · simpa using (hs1.cons_cons s').cons_cons s
              · right
                refine ⟨s, s', rfl, ?_⟩
                subst hv; subst hw; rfl
          · simp only [runLevel, decide_eq_true_eq, hp, ite_false]
            exact unpaired _ srest hrest

/-- The level chain of a run of `runLevels`: each level consumes digests of the level before it
(the reads of the previous level; for the first level, the reads `src`), each digest at most once. -/
inductive ChainG : List (Bytes × State) → List (List (Bytes × State)) →
    List (List (List (Bytes × State))) → Prop
  | nil (src : List (Bytes × State)) : ChainG src [] []
  | cons {src tr : List (Bytes × State)} {levels : List (List (Bytes × State))}
      {gs : List (List (Bytes × State))} {gss : List (List (List (Bytes × State)))} :
      gs.flatten.Sublist src → List.Forall₂ ConsumedBy gs tr → ChainG tr levels gss →
      ChainG src (tr :: levels) (gs :: gss)

theorem runLevels_chain (H : Bytes → State) : ∀ (h : Nat) (L : Live) (src : List (Bytes × State))
    (nodes : Bytes), L.map Prod.snd = src.map Prod.snd →
    ∃ levels gss, (eval H (runLevels h L nodes)).1 = levels.flatten ∧ ChainG src levels gss := by
  intro h
  induction h with
  | zero =>
    intro L src nodes _
    exact ⟨[], [], by simp [runLevels, eval], ChainG.nil _⟩
  | succ h ih =>
    intro L src nodes hL
    obtain ⟨⟨gs, hg1, hg2⟩, hn⟩ := runLevel_level H L.length L src nodes hL
    rw [levels_step]
    cases hout : (eval H (runLevel L.length L nodes)).2 with
    | none =>
      refine ⟨[(eval H (runLevel L.length L nodes)).1], [gs], ?_, ChainG.cons hg1 hg2 (ChainG.nil _)⟩
      simp [eval]
    | some pr =>
      obtain ⟨next, rem⟩ := pr
      obtain ⟨levels, gss, he, hc⟩ := ih next (eval H (runLevel L.length L nodes)).1 rem
        (hn next rem hout)
      refine ⟨(eval H (runLevel L.length L nodes)).1 :: levels, gs :: gss, ?_,
        ChainG.cons hg1 hg2 hc⟩
      simp only [he, List.flatten_cons]

theorem hashLeaves_sub (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ∀ (ps : List Nat) (rev : Live) (revR : List (Bytes × State)),
    rev.map Prod.snd = revR.map Prod.snd → ∀ live,
    (eval H (hashLeaves p q kind ps rev)).2 = some live →
    ∃ src : List (Bytes × State),
      src.Sublist (revR.reverse ++ (eval H (hashLeaves p q kind ps rev)).1) ∧
      src.map Prod.snd = live.map Prod.snd := by
  intro ps
  induction ps with
  | nil =>
    intro rev revR hr live hl
    simp only [hashLeaves, eval, Option.some.injEq] at hl
    subst hl
    refine ⟨revR.reverse, by simp [hashLeaves, eval], ?_⟩
    simp only [List.map_reverse, hr]
  | cons pos rest ih =>
    intro rev revR hr live hl
    cases rev with
    | nil =>
      have hR : revR = [] := by simpa using hr.symm
      subst hR
      simp only [hashLeaves, eval] at hl ⊢
      obtain ⟨src, hs, hm⟩ := ih [(index q kind pos, H (leaf p kind pos))]
        [(leaf p kind pos, H (leaf p kind pos))] (by simp) live hl
      exact ⟨src, by simpa using hs, hm⟩
    | cons e tail =>
      obtain ⟨j, v⟩ := e
      by_cases he : index q kind pos = j
      · by_cases hd : H (leaf p kind pos) = v
        · simp only [hashLeaves, eval, he, hd, ite_true] at hl ⊢
          obtain ⟨src, hs, hm⟩ := ih _ revR hr live hl
          exact ⟨src, hs.trans (by simp), hm⟩
        · simp only [hashLeaves, eval, he, hd, ite_true, ite_false] at hl
          simp at hl
      · simp only [hashLeaves, eval, he, ite_false] at hl ⊢
        obtain ⟨src, hs, hm⟩ := ih ((index q kind pos, H (leaf p kind pos)) :: (j, v) :: tail)
          ((leaf p kind pos, H (leaf p kind pos)) :: revR) (by simpa using hr) live hl
        exact ⟨src, by simpa using hs, hm⟩

theorem hashLeaves_length (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ∀ (ps : List Nat) (rev : Live), (eval H (hashLeaves p q kind ps rev)).1.length ≤ ps.length := by
  intro ps
  induction ps with
  | nil => intro rev; simp [hashLeaves, eval]
  | cons pos rest ih =>
    intro rev
    cases rev with
    | nil => simp only [hashLeaves, eval, List.length_cons]; have := ih [(index q kind pos, H (leaf p kind pos))]; omega
    | cons e tail =>
      obtain ⟨j, v⟩ := e
      by_cases he : index q kind pos = j
      · by_cases hd : H (leaf p kind pos) = v
        · simp only [hashLeaves, eval, he, hd, ite_true, List.length_cons]; have := ih ((j, v) :: tail); omega
        · simp only [hashLeaves, eval, he, hd, ite_true, ite_false, List.length_cons, List.length_nil]; omega
      · simp only [hashLeaves, eval, he, ite_false, List.length_cons]
        have := ih ((index q kind pos, H (leaf p kind pos)) :: (j, v) :: tail); omega

theorem tailB_shape (H : Bytes → State) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live)
    (src : List (Bytes × State)) (hs : src.map Prod.snd = live.map Prod.snd) :
    ∃ levels gss, (eval H (tailB n cap start p kind live)).1 = levels.flatten ∧
      ChainG src levels gss := by
  have none_case : ∃ (levels : List (List (Bytes × State)))
      (gss : List (List (List (Bytes × State)))),
      ([] : List (Bytes × State)) = levels.flatten ∧ ChainG src levels gss :=
    ⟨[], [], rfl, ChainG.nil _⟩
  unfold tailB
  dsimp only
  split
  · split
    · unfold verifyInPlaceB
      split
      · obtain ⟨levels, gss, he, hc⟩ := runLevels_chain H 18 live src
          (List.take (32 * nodeCount 18 (List.map Prod.fst live)) (slice p.wire start (32 * cap))) hs.symm
        refine ⟨levels, gss, ?_, hc⟩
        simp only [eval_bind, eval, he, List.append_nil]
      · simpa [eval] using none_case
    · simpa [eval] using none_case
  · simpa [eval] using none_case

theorem verifyMerged_shape (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ∃ (leafTr src : List (Bytes × State)) (levels : List (List (Bytes × State)))
      (gss : List (List (List (Bytes × State)))),
      (eval H (verifyMerged p q kind)).1 = leafTr ++ levels.flatten ∧
      leafTr.length ≤ 22 ∧
      (∀ x ∈ leafTr, ∃ pos, pos ∈ sortedAll q kind ∧ x.1 = leaf p kind pos ∧ x.2 = H x.1) ∧
      src.Sublist leafTr ∧ ChainG src levels gss := by
  have hlen := hashLeaves_length H p q kind (sortedAll q kind) []
  rw [sortedAll_length] at hlen
  have hans := eval_answers H (hashLeaves p q kind (sortedAll q kind) [])
  have haddr := AspisRR.RoundKS5.hashLeaves_addr H p q kind (sortedAll q kind) []
  simp only [verifyMerged, slotB, eval_bind]
  cases hout : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none =>
    refine ⟨(eval H (hashLeaves p q kind (sortedAll q kind) [])).1, [], [], [], ?_, hlen, ?_,
      List.nil_sublist _, ChainG.nil _⟩
    · simp [eval]
    · intro x hx
      obtain ⟨pos, hp, he⟩ := haddr x hx
      exact ⟨pos, hp, he, hans x hx⟩
  | some live =>
    obtain ⟨src, hsub, hm⟩ := hashLeaves_sub H p q kind (sortedAll q kind) [] [] rfl live hout
    obtain ⟨levels, gss, he, hc⟩ := tailB_shape H 22 (mergedCapacity kind) (mergedStart kind) p kind live
      src hm
    refine ⟨(eval H (hashLeaves p q kind (sortedAll q kind) [])).1, src, levels, gss, ?_, hlen, ?_,
      by simpa using hsub, hc⟩
    · simp only [hout]; rw [he]
    · intro x hx
      obtain ⟨pos, hp, he'⟩ := haddr x hx
      exact ⟨pos, hp, he', hans x hx⟩

#print axioms hashLeaves_sub
#print axioms hashLeaves_length
#print axioms tailB_shape
#print axioms verifyMerged_shape
#print axioms runLevel_level
#print axioms runLevels_chain
end AspisRR.RoundKS8
end
