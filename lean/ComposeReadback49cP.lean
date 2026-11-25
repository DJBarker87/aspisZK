import ComposeReadback49bP
/- Pass 36 pivot port of lean/ComposeReadback49c.lean (sha256 d7e7528995165214): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-third pass (ComposeReadback49cP).  NEW file; imports ComposeReadback49bP only.
(3) the 22-opening bridge: every opened leaf digest and sibling digest of the three trees is a TR coordinate at the
    position given by the decoded query (offset 18 l + siblingIndex8 (q0/2^l)); salts are TR coordinates too; the
    payload bytes are NOT TR coordinates and stay as the named payload functions (item (4) concerns them).
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback49cP
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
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

section Pos49

theorem offset_inj49 (h l l' idx idx' : Nat) (hi : idx < PModel.width h l) (hi' : idx' < PModel.width h l')
    (e : PModel.offset h l + idx = PModel.offset h l' + idx') : l = l' ∧ idx = idx' := by
  have e1 : ∀ n, PModel.offset h (n+1) = PModel.offset h n + PModel.width h n := fun n => rfl
  rcases lt_trichotomy l l' with hl | hl | hl
  · exfalso
    have := Semantic.offset_mono h (l+1) l' hl
    rw [e1] at this
    omega
  · subst hl; exact ⟨rfl, by omega⟩
  · exfalso
    have := Semantic.offset_mono h (l'+1) l hl
    rw [e1] at this
    omega

theorem offset_lt49 (l idx : Nat) (hl : l ≤ 18) (hi : idx < PModel.width 18 l) :
    PModel.offset 18 l + idx < PModel.offset 18 19 := by
  have e1 : PModel.offset 18 (l+1) = PModel.offset 18 l + PModel.width 18 l := rfl
  have := Semantic.offset_mono 18 (l+1) 19 (by omega)
  omega

theorem sib_lt49 (i l : Nat) (hl : l < 18) (hi : i < 2^18) :
    siblingIndex8 (i / 2^l) < PModel.width 18 l := by
  unfold PModel.width siblingIndex8
  have hw : 2^(18-l) = 2 * 2^(17-l) := by
    have : 18 - l = (17 - l) + 1 := by omega
    rw [this, pow_succ]; ring
  have hd : i / 2^l < 2^(18-l) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2^(18-l) * 2^l = 2^18 := by rw [← pow_add]; congr 1; omega
    omega
  have hc : 0 < 2^(17-l) := by positivity
  rw [hw] at hd ⊢
  split_ifs <;> omega

end Pos49

#print axioms offset_inj49
#print axioms offset_lt49
#print axioms sib_lt49


section Bridge49

abbrev Hs49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) : Hash :=
  sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma

theorem queries_bound49 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∀ q0 ∈ q.received.queries, q0 < 2^18 ∧ q0 / 4 < 2^16 := by
  obtain ⟨m, ctx, seed, st', hm, hop⟩ := body_opening26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.op q.opening
  have ev := openingCode_eval (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant st'
    (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed
  have hq : q.op = closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed :=
    hop.trans (congrArg Prod.snd ev)
  have hcut : (closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed).cut = .success := by
    rw [← hq]; exact q.op_cut
  have hch : challenges7 q.sem q.sc q.circ (closedOpening6 (backbone21 s).arith5 m s.publicInput H
      (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
      ctx seed) = some q.received := by
    rw [← hq]; exact q.challenges
  obtain ⟨hlen, hofn, hb⟩ := published_queries24 (backbone21 s).arith5 m s.publicInput H
    (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
    ctx seed q.sem q.sc q.circ q.received hcut hch
  intro q0 hq0
  rw [← hofn] at hq0
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hq0
  rw [← hi]
  exact hb i

theorem tree_nodes49 (es : List SEvent) (t : Tree) (x : AspisRR.Public) (Ht : Hash) (d : PModel.Input) (tag : Fin 256)
    (hL : ∀ i, i < 2^18 → leafData8 es t i = some ⟨tag, d.payload i, d.salt i, PModel.leafWord x Ht d i⟩)
    (hN : ∀ l i, l < 18 → i < PModel.width 18 (l+1) →
      nodeData8 es t (l+1) i = some (PModel.foldRow x Ht d (l+1) i)) :
    ∀ l idx, l < 18 → idx < PModel.width 18 l → nodeData8 es t l idx = some (PModel.foldRow x Ht d l idx) := by
  intro l idx hl hi
  cases l with
  | zero =>
    have : idx < 2^18 := by simpa [PModel.width] using hi
    simp only [nodeData8, hL idx this, Option.map_some]
    rfl
  | succ l => exact hN l idx (by omega) hi

theorem openingData8_eq49 (es : List SEvent) (t : Tree) (i : Nat) (hi : i < 2^18) (lv : OpenedLeaf8)
    (g : Nat → Nat → State) (hleaf : leafData8 es t i = some lv)
    (hnode : ∀ l idx, l < 18 → idx < PModel.width 18 l → nodeData8 es t l idx = some (g l idx)) :
    openingData8 es t i = ⟨t, i, lv, (List.range 18).map fun l => g l (siblingIndex8 (i / 2^l))⟩ := by
  unfold openingData8
  rw [hleaf]
  simp only [Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  rw [hnode l _ hl (sib_lt49 i l hl hi)]
  rfl

theorem c1_fold49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (Hs49 G) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st) pub)
    (l idx : Nat) (hl : l ≤ 18) (hi : idx < PModel.width 18 l) :
    PModel.foldRow s.publicInput (Hs49 G) (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) l idx =
      ρ (k, .prefixTranscript, PModel.offset 18 l + idx) := by
  obtain ⟨l', lb, idx', ib, same, v⟩ := c1_value44 G k st reached pub q (PModel.offset 18 l + idx) (offset_lt49 l idx hl hi)
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi ib same
  exact v

theorem c2_fold49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (Hs49 G) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st) pub)
    (l idx : Nat) (hl : l ≤ 18) (hi : idx < PModel.width 18 l) :
    PModel.foldRow s.publicInput (Semantic.c2Hash (Hs49 G))
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) l idx =
      ρ (k, .prefixTranscript, 2*2^18+6+(PModel.offset 18 l + idx)) := by
  obtain ⟨hs, hhs, l', lb, idx', ib, same, v⟩ := c2_value47 G k st reached pub q (PModel.offset 18 l + idx)
    (offset_lt49 l idx hl hi)
  subst hhs
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi ib same
  exact v

end Bridge49

#print axioms queries_bound49
#print axioms tree_nodes49
#print axioms openingData8_eq49
#print axioms c1_fold49
#print axioms c2_fold49


section Main49

theorem tree_eq49 (t : Tree) (i : Nat) (tag : Fin 256) (p : Bytes) (salt dig sal' dig' : State)
    (g g' : Nat → Nat → State) (hs : salt = sal') (hd : dig = dig')
    (hg : ∀ l, l < 18 → g l (siblingIndex8 (i / 2^l)) = g' l (siblingIndex8 (i / 2^l))) :
    (⟨t, i, ⟨tag, p, salt, dig⟩, (List.range 18).map fun l => g l (siblingIndex8 (i / 2^l))⟩ : TreeOpening8) =
    ⟨t, i, ⟨tag, p, sal', dig'⟩, (List.range 18).map fun l => g' l (siblingIndex8 (i / 2^l))⟩ := by
  subst hs hd
  congr 1
  apply List.map_congr_left
  intro l hl
  exact hg l (List.mem_range.mp hl)

theorem off0_49 (i : Nat) : PModel.offset 18 0 + i = i := by simp [PModel.offset]


theorem openings_value49 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (Hs49 G) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (Hs49 G) (attemptInput27 (Hs49 G) s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∃ (df : PModel.Input) (word : Vector5 (2^18)),
      (∀ i, df.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      pub.openings = q.received.queries.map (fun q0 =>
        QueryOpening8.mk q0
          ⟨.C1, q0, ⟨0x71, q.ready.payload q0, ρ (k, .c1Salts, 2*q0+1), ρ (k, .prefixTranscript, q0)⟩,
            (List.range 18).map fun l => ρ (k, .prefixTranscript, PModel.offset 18 l + siblingIndex8 (q0 / 2^l))⟩
          ⟨.C2, q0, ⟨0xf1, (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
              q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).payload q0,
              ρ (k, .c2Salts, 2*q0+1), ρ (k, .prefixTranscript, 2*2^18+6+q0)⟩,
            (List.range 18).map fun l =>
              ρ (k, .prefixTranscript, 2*2^18+6+(PModel.offset 18 l + siblingIndex8 (q0 / 2^l)))⟩
          ⟨.folded, q0/4, ⟨0x72, df.payload (q0/4), ρ (k, .opening, 10+(2*(q0/4)+1)),
              ρ (k, .opening, 10+2*2^18+(q0/4))⟩,
            (List.range 18).map fun l =>
              ρ (k, .opening, 10+2*2^18+(PModel.offset 18 l + siblingIndex8 ((q0/4) / 2^l)))⟩) := by
  obtain ⟨df, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, hbefore, htree⟩ :=
    opening_block49 (Hs49 G) s k st pub q
  refine ⟨df, word, hpay, ?_⟩
  obtain ⟨r1, l1, n1⟩ := c1_events47 (Hs49 G) s k st pub q
  obtain ⟨r2, l2, n2⟩ := c2_events49 (Hs49 G) s k st pub q
  obtain ⟨r3, l3, n3⟩ := folded_events49 (Hs49 G) s k st pub q df htree
  rw [pub_openings47]
  apply List.map_congr_left
  intro q0 hq0
  obtain ⟨hb1, hb2⟩ := queries_bound49 (Hs49 G) s k st pub q q0 hq0
  have hb4 : q0 / 4 < 2^18 := by omega
  have s1 := ready_salt_value47 G k st reached pub q q0 hb1
  have s3 := folded_salt_at49 G k st reached pub q df word ctx seed before after hlen hreads hpay hsalt hbefore
    (q0/4) hb4
  have f1 := c1_fold49 G k st reached pub q
  have f2 := c2_fold49 G k st reached pub q
  have f3 : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      PModel.foldRow s.publicInput (foldedHash6 (Hs49 G)) df l idx = ρ (k, .opening, 10+2*2^18+(PModel.offset 18 l + idx)) := by
    intro l idx hl hi
    obtain ⟨l', lb, idx', ib, same, v⟩ := folded_value_at49 G k st reached pub q df word ctx seed before after hlen
      hreads hpay hsalt hbefore (PModel.offset 18 l + idx) (offset_lt49 l idx hl hi)
    obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi ib same
    exact v
  have o1 := openingData8_eq49 _ .C1 q0 hb1 ⟨0x71, (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready).payload q0,
      (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready).salt q0,
      PModel.leafWord s.publicInput (Hs49 G) (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) q0⟩
    (fun l idx => PModel.foldRow s.publicInput (Hs49 G) (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) l idx)
    (l1 q0 hb1)
    (tree_nodes49 _ .C1 s.publicInput (Hs49 G) (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 0x71 l1 n1)
  have o2 := openingData8_eq49 _ .C2 q0 hb1 ⟨0xf1, (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
        q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).payload q0,
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
        q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).salt q0,
      PModel.leafWord s.publicInput (Semantic.c2Hash (Hs49 G)) (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
        q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) q0⟩
    (fun l idx => PModel.foldRow s.publicInput (Semantic.c2Hash (Hs49 G)) (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
        q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) l idx)
    (l2 q0 hb1)
    (tree_nodes49 _ .C2 s.publicInput (Semantic.c2Hash (Hs49 G)) (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
        q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 0xf1 l2 n2)
  have o3 := openingData8_eq49 _ .folded (q0/4) hb4 ⟨0x72, df.payload (q0/4), df.salt (q0/4),
      PModel.leafWord s.publicInput (foldedHash6 (Hs49 G)) df (q0/4)⟩
    (fun l idx => PModel.foldRow s.publicInput (foldedHash6 (Hs49 G)) df l idx)
    (l3 (q0/4) hb4)
    (tree_nodes49 _ .folded s.publicInput (foldedHash6 (Hs49 G)) df 0x72 l3 n3)
  dsimp only
  rw [o1, o2, o3]
  have hw0 : 0 ≤ 18 := by omega
  have hq0w : q0 < PModel.width 18 0 := by simpa [PModel.width] using hb1
  have hq4w : q0 / 4 < PModel.width 18 0 := by simpa [PModel.width] using hb4
  have d1 := f1 0 q0 hw0 hq0w
  have d2 := f2 0 q0 hw0 hq0w
  have d3 := f3 0 (q0/4) hw0 hq4w
  rw [off0_49] at d1 d2 d3
  refine congr (congr (congrArg (QueryOpening8.mk q0) ?_) ?_) ?_
  · exact tree_eq49 .C1 q0 0x71 _ _ _ _ _ (fun l idx => PModel.foldRow s.publicInput (Hs49 G) (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) l idx) (fun l idx => ρ (k, .prefixTranscript, PModel.offset 18 l + idx)) s1.1 d1 (fun l hl => f1 l _ (by omega) (sib_lt49 q0 l hl hb1))
  · exact tree_eq49 .C2 q0 0xf1 _ _ _ _ _ (fun l idx => PModel.foldRow s.publicInput (Semantic.c2Hash (Hs49 G)) (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) l idx) (fun l idx => ρ (k, .prefixTranscript, 2*2^18+6+(PModel.offset 18 l + idx))) s1.2 d2 (fun l hl => f2 l _ (by omega) (sib_lt49 q0 l hl hb1))
  · exact tree_eq49 .folded (q0/4) 0x72 _ _ _ _ _ (fun l idx => PModel.foldRow s.publicInput (foldedHash6 (Hs49 G)) df l idx) (fun l idx => ρ (k, .opening, 10+2*2^18+(PModel.offset 18 l + idx))) s3 d3 (fun l hl => f3 l _ (by omega) (sib_lt49 (q0/4) l hl hb4))

end Main49

#print axioms openings_value49


section Canon49

/-- Every decoder of ComposeArithmetic23P is `Function.invFun` of an injective encoder, so a byte string in the range of
the encoder is re-encoded to itself by `encode (decode b)`: payload canonicality for native payloads. -/
theorem canon_invFun49 {X : Type} [Nonempty X] (f : X → Bytes) (b : Bytes) (h : ∃ x, f x = b) :
    f (Function.invFun f b) = b := Function.invFun_eq h

theorem canon_det49 {X : Type} [Nonempty X] (f : X → Bytes) (b b' : Bytes) (h : ∃ x, f x = b) (h' : ∃ x, f x = b')
    (e : Function.invFun f b = Function.invFun f b') : b = b' := by
  rw [← canon_invFun49 f b h, ← canon_invFun49 f b' h', e]

theorem canonQ49 (n : Nat) (b : Bytes) (h : ∃ v : Values4 n, (encodeQ23 v).val = b) :
    (encodeQ23 (decodeQ23 n b)).val = b :=
  canon_invFun49 (fun v : Values4 n => (encodeQ23 v).val) b h

theorem detQ49 (n : Nat) (b b' : Bytes) (h : ∃ v : Values4 n, (encodeQ23 v).val = b)
    (h' : ∃ v : Values4 n, (encodeQ23 v).val = b') (e : decodeQ23 n b = decodeQ23 n b') : b = b' :=
  canon_det49 (fun v : Values4 n => (encodeQ23 v).val) b b' h h' e

theorem canonE49 (n : Nat) (b : Bytes) (h : ∃ v : Vector5 n, (encodeE23 v).val = b) :
    (encodeE23 (decodeE23 n b)).val = b :=
  canon_invFun49 (fun v : Vector5 n => (encodeE23 v).val) b h

theorem detE49 (n : Nat) (b b' : Bytes) (h : ∃ v : Vector5 n, (encodeE23 v).val = b)
    (h' : ∃ v : Vector5 n, (encodeE23 v).val = b') (e : decodeE23 n b = decodeE23 n b') : b = b' :=
  canon_det49 (fun v : Vector5 n => (encodeE23 v).val) b b' h h' e

theorem canonRaw49 (b : Bytes) (h : ∃ v : Q4, rawQ23 v = b) : rawQ23 (decodeRawQ23 b) = b :=
  canon_invFun49 rawQ23 b h

theorem detRaw49 (b b' : Bytes) (h : ∃ v : Q4, rawQ23 v = b) (h' : ∃ v : Q4, rawQ23 v = b')
    (e : decodeRawQ23 b = decodeRawQ23 b') : b = b' :=
  canon_det49 rawQ23 b b' h h' e

theorem canonLimb49 (b : Bytes) (h : ∃ v : Fin 2147483647, le v.val 4 = b) :
    le (decodeLimb23 b).val 4 = b :=
  canon_invFun49 (fun v : Fin 2147483647 => le v.val 4) b h

theorem detLimb49 (b b' : Bytes) (h : ∃ v : Fin 2147483647, le v.val 4 = b)
    (h' : ∃ v : Fin 2147483647, le v.val 4 = b') (e : decodeLimb23 b = decodeLimb23 b') : b = b' :=
  canon_det49 (fun v : Fin 2147483647 => le v.val 4) b b' h h' e

/-- the base limb decoded by `words.decode` determines the limb: `words.decode` is an equivalence. -/
theorem limb_det49 {F : Type} [Field F] (base : Subfield F) (words : CanonicalWords18 base) (b b' : Bytes)
    (h : ∃ v : Fin 2147483647, le v.val 4 = b) (h' : ∃ v : Fin 2147483647, le v.val 4 = b')
    (e : (words.decode (decodeLimb23 b) : F) = (words.decode (decodeLimb23 b') : F)) : b = b' := by
  apply detLimb49 b b' h h'
  have := words.decode.injective (Subtype.ext e)
  exact this

end Canon49

#print axioms canonQ49
#print axioms detQ49
#print axioms canonE49
#print axioms detE49
#print axioms canonRaw49
#print axioms detRaw49
#print axioms canonLimb49
#print axioms detLimb49
#print axioms limb_det49

end PTOP.ComposeReadback49cP
end
