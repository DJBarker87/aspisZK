import ComposeReadback50aP
/- Pass 36 pivot port of lean/ComposeReadback50b.lean (sha256 1b56d74045bb17fa): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fourth pass (ComposeReadback50bP).  NEW file; imports ComposeReadback50aP only; no existing file edited.
(2) the TR reader trAt50, the TR-coordinate equation of the publication roots and openings, the leaf payloads at a
    stage in decoded-record form, and publish50 with its equality to the native publication.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


section TR50

theorem tr_tree50 (b : Block33) (i t j : Nat) (h : site33 b i = treeSite33 t j) :
    ¬tcIndex33 (b,i) ∧ ¬jIndex33 (b,i) := by
  unfold tcIndex33 jIndex33
  simp only [h, treeSite33]
  split_ifs <;> simp

theorem tr_salt50 (b : Block33) (i t j : Nat) (h : site33 b i = saltSite33 t j) :
    ¬tcIndex33 (b,i) ∧ ¬jIndex33 (b,i) := by
  unfold tcIndex33 jIndex33
  simp only [h, saltSite33]
  split_ifs <;> simp

theorem tr_c1Salts50 (i : Nat) : ¬tcIndex33 (Block33.c1Salts,i) ∧ ¬jIndex33 (Block33.c1Salts,i) :=
  tr_salt50 _ _ 0 i rfl

theorem tr_c2Salts50 (i : Nat) : ¬tcIndex33 (Block33.c2Salts,i) ∧ ¬jIndex33 (Block33.c2Salts,i) :=
  tr_salt50 _ _ 1 i rfl

theorem tr_prefix1_50 (i : Nat) (h : i < PModel.offset 18 19) :
    ¬tcIndex33 (Block33.prefixTranscript,i) ∧ ¬jIndex33 (Block33.prefixTranscript,i) :=
  tr_tree50 _ _ 0 i (prefix_c1_site36s i h)

theorem tr_prefix2_50 (i : Nat) (h : i < PModel.offset 18 19) :
    ¬tcIndex33 (Block33.prefixTranscript,2*2^18+6+i) ∧ ¬jIndex33 (Block33.prefixTranscript,2*2^18+6+i) :=
  tr_tree50 _ _ 1 i (prefix_c2_site36s i h)

theorem tr_openSalt50 (i : Nat) (h : i < 2*2^18) :
    ¬tcIndex33 (Block33.opening,10+i) ∧ ¬jIndex33 (Block33.opening,10+i) :=
  tr_salt50 _ _ 2 i (opening_salts_site36s i h)

theorem tr_openTree50 (i : Nat) (h : i < PModel.offset 18 19) :
    ¬tcIndex33 (Block33.opening,10+2*2^18+i) ∧ ¬jIndex33 (Block33.opening,10+2*2^18+i) :=
  tr_tree50 _ _ 2 i (opening_tree_site36s i h)

variable {C D : Type} (s : CallInputs21 C D) (store : Store)

/-- Total reader of a TR slice at a (block, ordinal) coordinate. -/
def trAt50 (tr : TRIndex33 (guarded33 s store) → State) (b : Block33) (i : Nat) : State :=
  if h : ¬tcIndex33 (indexEncode33 (guarded33 s store) (b,i)).val ∧
      ¬jIndex33 (indexEncode33 (guarded33 s store) (b,i)).val
  then tr ⟨indexEncode33 (guarded33 s store) (b,i), h⟩ else 0

theorem trAt50_eq (t : Fin 8 → Slice38 s store) (k : Nat) (b : Block33) (i : Nat)
    (ht : ¬tcIndex33 (b,i)) (hj : ¬jIndex33 (b,i)) :
    trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 b i = rhoT38 s store t (k,b,i) := by
  have h : ¬tcIndex33 (indexEncode33 (guarded33 s store) (b,i)).val ∧
      ¬jIndex33 (indexEncode33 (guarded33 s store) (b,i)).val := by
    by_cases hr : (b,i) ∈ indexCover33 (guarded33 s store)
    · simp only [indexEncode33, dif_pos hr]; exact ⟨ht, hj⟩
    · simp only [indexEncode33, dif_neg hr, indexAnchor33]
      constructor <;> simp [tcIndex33, jIndex33, site33]
  unfold trAt50 rhoT38
  rw [dif_pos h]
  have e : fullEncode33 (guarded33 s store) (k,b,i) =
      (⟨k % 8, Nat.mod_lt _ (by omega)⟩, indexEncode33 (guarded33 s store) (b,i)) := rfl
  rw [e]
  generalize indexEncode33 (guarded33 s store) (b,i) = r0 at h ⊢
  simp [role_split33, reindexFull33, role_split29, role_split28, indexPartition33, h.1, h.2]

/-- Publications are determined by their four fields. -/
theorem pub_ext50 (a b : PVSim.Causal.Publication) (h1 : a.roots = b.roots) (h2 : a.records = b.records)
    (h3 : a.queries = b.queries) (h4 : a.openings = b.openings) : a = b := by
  cases a; cases b; simp_all

/-- An opening payload read from a publication whose opening list is the image of the query list. -/
theorem openingPayload_map50 (pub : PVSim.Causal.Publication) (qs : List Nat) (F : Nat → QueryOpening8)
    (hp : pub.openings = qs.map F) (i : Fin 22) (hi : i.val < qs.length) :
    openingPayload23 pub i 0 = (F (qs.getD i.val 0)).c1.leaf.payload ∧
    openingPayload23 pub i 1 = (F (qs.getD i.val 0)).c2.leaf.payload ∧
    openingPayload23 pub i 2 = (F (qs.getD i.val 0)).folded.leaf.payload := by
  have hq : qs[i.val]? = some (qs.getD i.val 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [openingPayload23, hp, List.getElem?_map, hq, Option.map_some]
  simp

end TR50

#print axioms trAt50_eq
#print axioms pub_ext50
#print axioms openingPayload_map50

section Roots50

/-- The three published roots are TR coordinates of the prefix and opening blocks; and every folded input whose events
are the opening's tree has the folded root equal to the third coordinate. -/
theorem roots_value50 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (Hs49 G) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st) pub) :
    pub.roots = (ρ (k, .prefixTranscript, PModel.offset 18 18 + 0),
      ρ (k, .prefixTranscript, 2*2^18+6+(PModel.offset 18 18 + 0)),
      ρ (k, .opening, 10+2*2^18+(PModel.offset 18 18 + 0))) ∧
    ∀ d : PModel.Input, q.op.tree = foldedEvents6 s.publicInput (Hs49 G) d 18 →
      foldedRoot6 s.publicInput (Hs49 G) d 18 = ρ (k, .opening, 10+2*2^18+(PModel.offset 18 18 + 0)) := by
  have w18 : 0 < PModel.width 18 18 := by simp [PModel.width]
  obtain ⟨df, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, hbefore, htree⟩ :=
    opening_block49 (Hs49 G) s k st pub q
  have hf : foldedRoot6 s.publicInput (Hs49 G) df 18 = ρ (k, .opening, 10+2*2^18+(PModel.offset 18 18 + 0)) := by
    obtain ⟨l', lb, idx', ib, same, v⟩ := folded_value_at49 G k st reached pub q df word ctx seed before after hlen
      hreads hpay hsalt hbefore (PModel.offset 18 18 + 0) (offset_lt49 18 0 le_rfl w18)
    obtain ⟨rfl, rfl⟩ := offset_inj49 18 18 l' 0 idx' w18 ib same
    exact v
  have rall : ∀ d : PModel.Input, q.op.tree = foldedEvents6 s.publicInput (Hs49 G) d 18 →
      foldedRoot6 s.publicInput (Hs49 G) d 18 = ρ (k, .opening, 10+2*2^18+(PModel.offset 18 18 + 0)) := fun d hd =>
    ((folded_events49 (Hs49 G) s k st pub q d hd).1.symm.trans
      (folded_events49 (Hs49 G) s k st pub q df htree).1).trans hf
  refine ⟨?_, rall⟩
  have hr : pub.roots =
      (rootData8 ((body27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++ q.op.tree) .C1,
       rootData8 ((body27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++ q.op.tree) .C2,
       rootData8 ((body27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++ q.op.tree) .folded) :=
    congrArg Publication.roots q.publication
  rw [hr, (c1_events47 (Hs49 G) s k st pub q).1, (c2_events49 (Hs49 G) s k st pub q).1,
    (folded_events49 (Hs49 G) s k st pub q df htree).1, hf]
  have e1 := c1_fold49 G k st reached pub q 18 0 le_rfl w18
  have e2 := c2_fold49 G k st reached pub q 18 0 le_rfl w18
  exact Prod.ext e1 (Prod.ext e2 rfl)

end Roots50

#print axioms roots_value50

section Openings50

/-- The 22 openings of the publication as a function of the opened positions, the TR reader and the decoded record. -/
def openingsOf50 {F E : Type} [Field F] [Field E] (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (qs : List Nat) (tr : Block33 → Nat → State) (D : Full F E 10 64 22) : List QueryOpening8 :=
  List.ofFn (fun i : Fin 22 =>
    QueryOpening8.mk (qs.getD i.val 0)
      ⟨.C1, qs.getD i.val 0, ⟨0x71, c1fromOrig50 rep D.2.2.2.1 i, tr .c1Salts (2*(qs.getD i.val 0)+1),
        tr .prefixTranscript (qs.getD i.val 0)⟩,
        (List.range 18).map fun l => tr .prefixTranscript
          (PModel.offset 18 l + siblingIndex8 ((qs.getD i.val 0) / 2^l))⟩
      ⟨.C2, qs.getD i.val 0, ⟨0xf1, c2fromOrig50 rep D.2.2.2.1 i, tr .c2Salts (2*(qs.getD i.val 0)+1),
        tr .prefixTranscript (2*2^18+6+(qs.getD i.val 0))⟩,
        (List.range 18).map fun l => tr .prefixTranscript
          (2*2^18+6+(PModel.offset 18 l + siblingIndex8 ((qs.getD i.val 0) / 2^l)))⟩
      ⟨.folded, (qs.getD i.val 0)/4, ⟨0x72, (encodeE23 (fun s : Fin 4 => ext.symm (D.2.2.2.2.2.2.2 i s))).val,
        tr .opening (10+(2*((qs.getD i.val 0)/4)+1)), tr .opening (10+2*2^18+((qs.getD i.val 0)/4))⟩,
        (List.range 18).map fun l => tr .opening
          (10+2*2^18+(PModel.offset 18 l + siblingIndex8 (((qs.getD i.val 0)/4) / 2^l)))⟩)

variable {C D : Type} (s : CallInputs21 C D) (store : Store)

/-- The TR reader replaces the oracle coordinates in every opened tree path. -/
theorem opening_tr50 (t : Fin 8 → Slice38 s store) (k : Nat) (q0 : Nat) (hq : q0 < 2^18) (P1 P2 P3 : Bytes) :
    QueryOpening8.mk q0
      ⟨.C1, q0, ⟨0x71, P1, rhoT38 s store t (k, .c1Salts, 2*q0+1), rhoT38 s store t (k, .prefixTranscript, q0)⟩,
        (List.range 18).map fun l => rhoT38 s store t (k, .prefixTranscript,
          PModel.offset 18 l + siblingIndex8 (q0 / 2^l))⟩
      ⟨.C2, q0, ⟨0xf1, P2, rhoT38 s store t (k, .c2Salts, 2*q0+1),
        rhoT38 s store t (k, .prefixTranscript, 2*2^18+6+q0)⟩,
        (List.range 18).map fun l => rhoT38 s store t (k, .prefixTranscript,
          2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q0 / 2^l)))⟩
      ⟨.folded, q0/4, ⟨0x72, P3, rhoT38 s store t (k, .opening, 10+(2*(q0/4)+1)),
        rhoT38 s store t (k, .opening, 10+2*2^18+(q0/4))⟩,
        (List.range 18).map fun l => rhoT38 s store t (k, .opening,
          10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q0/4) / 2^l)))⟩ =
    QueryOpening8.mk q0
      ⟨.C1, q0, ⟨0x71, P1, trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .c1Salts (2*q0+1),
        trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript q0⟩,
        (List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript
          (PModel.offset 18 l + siblingIndex8 (q0 / 2^l))⟩
      ⟨.C2, q0, ⟨0xf1, P2, trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .c2Salts (2*q0+1),
        trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript (2*2^18+6+q0)⟩,
        (List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript
          (2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q0 / 2^l)))⟩
      ⟨.folded, q0/4, ⟨0x72, P3, trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening (10+(2*(q0/4)+1)),
        trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening (10+2*2^18+(q0/4))⟩,
        (List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening
          (10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q0/4) / 2^l)))⟩ := by
  have cnt := height18_count36s
  have pw : 0 < (2^18 : Nat) := by positivity
  have hq1 : q0 < PModel.offset 18 19 := by generalize (2^18 : Nat) = n at *; omega
  have hq4 : q0/4 < 2^18 := by omega
  have hq4' : q0/4 < PModel.offset 18 19 := by generalize (2^18 : Nat) = n at *; omega
  have hsalt : 2*(q0/4)+1 < 2*2^18 := by generalize (2^18 : Nat) = n at *; omega
  have a1 := trAt50_eq s store t k .c1Salts (2*q0+1) (tr_c1Salts50 _).1 (tr_c1Salts50 _).2
  have a2 := trAt50_eq s store t k .c2Salts (2*q0+1) (tr_c2Salts50 _).1 (tr_c2Salts50 _).2
  have b1 := trAt50_eq s store t k .prefixTranscript q0 (tr_prefix1_50 _ hq1).1 (tr_prefix1_50 _ hq1).2
  have b2 := trAt50_eq s store t k .prefixTranscript (2*2^18+6+q0) (tr_prefix2_50 _ hq1).1 (tr_prefix2_50 _ hq1).2
  have c1 := trAt50_eq s store t k .opening (10+(2*(q0/4)+1)) (tr_openSalt50 _ hsalt).1 (tr_openSalt50 _ hsalt).2
  have c2 := trAt50_eq s store t k .opening (10+2*2^18+(q0/4)) (tr_openTree50 _ hq4').1 (tr_openTree50 _ hq4').2
  have s1 : ((List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript
      (PModel.offset 18 l + siblingIndex8 (q0 / 2^l))) =
      (List.range 18).map fun l => rhoT38 s store t (k, .prefixTranscript, PModel.offset 18 l + siblingIndex8 (q0 / 2^l)) := by
    apply List.map_congr_left
    intro l hl
    have hl' := List.mem_range.mp hl
    have hb := offset_lt49 l _ (by omega) (sib_lt49 q0 l hl' hq)
    exact trAt50_eq s store t k .prefixTranscript _ (tr_prefix1_50 _ (by omega)).1 (tr_prefix1_50 _ (by omega)).2
  have s2 : ((List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript
      (2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q0 / 2^l)))) =
      (List.range 18).map fun l => rhoT38 s store t (k, .prefixTranscript,
        2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q0 / 2^l))) := by
    apply List.map_congr_left
    intro l hl
    have hl' := List.mem_range.mp hl
    have hb := offset_lt49 l _ (by omega) (sib_lt49 q0 l hl' hq)
    exact trAt50_eq s store t k .prefixTranscript _ (tr_prefix2_50 _ (by omega)).1 (tr_prefix2_50 _ (by omega)).2
  have s3 : ((List.range 18).map fun l => trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening
      (10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q0/4) / 2^l)))) =
      (List.range 18).map fun l => rhoT38 s store t (k, .opening,
        10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q0/4) / 2^l))) := by
    apply List.map_congr_left
    intro l hl
    have hl' := List.mem_range.mp hl
    have hb := offset_lt49 l _ (by omega) (sib_lt49 (q0/4) l hl' hq4)
    exact trAt50_eq s store t k .opening _ (tr_openTree50 _ (by omega)).1 (tr_openTree50 _ (by omega)).2
  rw [a1, a2, b1, b2, c1, c2, s1, s2, s3]

end Openings50

#print axioms opening_tr50

section OpeningsStage50

/-- The opening list of a published stage, as the explicit function openingsOf50 of the decoded query positions, the
TR reader and the decoded record, given the decoded-record form of the three payload families. -/
theorem openings_stage50 {F E : Type} [Field F] [Field E] (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)) (k : Nat) (st : Store)
    (reached : Reached35 (Hs49 G) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st) pub)
    (variantTwo : (attemptData7 (backbone21 s).data k st).variant = 2)
    (Dd : Full F E 10 64 22)
    (hc1 : ∀ i : Fin 22, openingPayload23 pub i 0 = c1fromOrig50 rep Dd.2.2.2.1 i)
    (hc2 : ∀ i : Fin 22, openingPayload23 pub i 1 = c2fromOrig50 rep Dd.2.2.2.1 i)
    (hc3 : ∀ i : Fin 22, openingPayload23 pub i 2 =
      (encodeE23 (fun s : Fin 4 => ext.symm (Dd.2.2.2.2.2.2.2 i s))).val) :
    pub.openings = openingsOf50 rep ext q.received.queries
      (trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2) Dd := by
  obtain ⟨df, word, hpay, hop⟩ := openings_value49 G k st reached pub q
  obtain ⟨hlen, hofn, hbd⟩ := stage_queries27 (Hs49 G) (attemptInput27 (Hs49 G) s k st)
    (attemptData7 (backbone21 s).data k st) pub q variantTwo
  have pl := fun i : Fin 22 => openingPayload_map50 pub q.received.queries _ hop i (by omega)
  rw [hop]
  conv_lhs => rw [← hofn]
  rw [List.map_ofFn]
  unfold openingsOf50
  congr 1
  funext i
  have hb := hbd i
  have h1 := (pl i).1
  have h2 := (pl i).2.1
  have h3 := (pl i).2.2
  rw [hc1 i] at h1
  rw [hc2 i] at h2
  rw [hc3 i] at h3
  have e := opening_tr50 s store t k (q.received.queries.getD i.val 0) hb (c1fromOrig50 rep Dd.2.2.2.1 i)
    (c2fromOrig50 rep Dd.2.2.2.1 i) (encodeE23 (fun s : Fin 4 => ext.symm (Dd.2.2.2.2.2.2.2 i s))).val
  refine Eq.trans ?_ e
  simp only [Function.comp] at *
  rw [← h1, ← h2, ← h3]

end OpeningsStage50

#print axioms openings_stage50

end PTOP.ComposeReadback50P
end
