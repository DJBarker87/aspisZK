import AspisRRRustMassReal

/-! Step 2 of job rg5: squeeze-query count bound for ONE honest prover call
`PVSim.Causal.honestCallGuarded21`.

Every Merkle leaf hash (`saltedLeafAddress`, length `payload.length + 34 ≥ 34`),
every Merkle node hash (`nodeAddress`, length `66`), and every non-statement
`ExtraFrame` (`precommit`, `maskSeed`, `sourceSeed`, `attemptBinding`, `dSeed`,
`expand`, `salt`, all length `≥ 37`) has byte length `≠ 33` and therefore is
NOT a squeeze query (`isSqueezeQuery q ↔ q.length = 33 ∧ q[32]? = some 1`).

Summing the remaining reads part-by-part across every oracle, store, and early
exit gives:
- `prelude`: `≤ 1` (only `.statement` can have length 33)
- `honestCode3`: `≤ 1 + 0 (C1) + 1 (start) + 6 (beforeHelper) + 0 (C2) + 39 (rows) = 47`
- `afterPrefix4`: `≤ 36` (total read cap)
- `afterPrefix6` / `openingCode`: `≤ 1 (start) + 9 (first) + 0 (saltReads) + 0 (foldedTree) + 3 (second) + 17 (queries) + 3 (rho) = 33`
- Per attempt (`attemptCode21`): `≤ 47 + 36 + 33 = 116`
- Per honest prover call (up to 8 attempts, `honestCallGuarded21`): `≤ 8 * 116 = 928 ≤ 4,000,000`.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRRRustMass

open Classical
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State bytes)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open PVSim.Causal

/-! ### 1. Basic `squeezeCount` algebra -/

theorem squeezeCount_nil : squeezeCount [] = 0 := rfl

theorem squeezeCount_cons (qa : Bytes × State) (l : List (Bytes × State)) :
    squeezeCount (qa :: l) = (if isSqueezeQuery qa.1 then 1 else 0) + squeezeCount l := by
  unfold squeezeCount
  by_cases h : isSqueezeQuery qa.1 <;> simp [h] <;> omega

theorem squeezeCount_append (l1 l2 : List (Bytes × State)) :
    squeezeCount (l1 ++ l2) = squeezeCount l1 + squeezeCount l2 := by
  simp [squeezeCount, List.filter_append, List.length_append]

theorem squeezeCount_le_length (l : List (Bytes × State)) :
    squeezeCount l ≤ l.length := by
  unfold squeezeCount
  exact List.length_filter_le _ l

theorem squeezeCount_eq_zero_of_forall (l : List (Bytes × State))
    (h : ∀ qa ∈ l, ¬ isSqueezeQuery qa.1) : squeezeCount l = 0 := by
  induction l with
  | nil => rfl
  | cons qa tl ih =>
    have h1 : ¬ isSqueezeQuery qa.1 := h qa (by simp)
    have h2 : squeezeCount tl = 0 := ih (fun x hx => h x (by simp [hx]))
    rw [squeezeCount_cons, if_neg h1, h2]

theorem not_isSqueezeQuery_of_length_ne {q : Bytes} (h : q.length ≠ 33) :
    ¬ isSqueezeQuery q :=
  fun hq => h hq.1

/-! ### 2. Non-squeeze query-form lemmas (length > 33) -/

private theorem bytes_state_len (s : State) : (bytes s).length = 32 := by
  simp [bytes]

private theorem contextBytes_len (d n : State) : (AspisRR.Fixed.contextBytes d n).length = 81 := by
  simp [AspisRR.Fixed.contextBytes, bytes_state_len]

theorem saltedLeafAddress_not_squeeze (tag : Fin 256) (payload : Bytes) (salt : State) :
    ¬ isSqueezeQuery (AspisRR.Fixed.saltedLeafAddress tag payload salt) := by
  apply not_isSqueezeQuery_of_length_ne
  simp only [AspisRR.Fixed.saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput,
    List.length_cons, List.length_append, bytes_state_len]
  omega

theorem nodeAddress_not_squeeze (l r : State) :
    ¬ isSqueezeQuery (AspisRR.Fixed.nodeAddress l r) := by
  apply not_isSqueezeQuery_of_length_ne
  simp only [AspisRR.Fixed.nodeAddress, List.length_append, List.length_cons, List.length_nil,
    bytes_state_len]
  omega

private theorem le_bytes_len (n k : Nat) : (PVSim.Prelude.le n k).length = k := by
  simp [PVSim.Prelude.le]

theorem extraFrame_nonStatement_not_squeeze (f : ExtraFrame) (h : ∀ p, f ≠ .statement p) :
    ¬ isSqueezeQuery f.address := by
  apply not_isSqueezeQuery_of_length_ne
  cases f with
  | statement p => exact False.elim (h p rfl)
  | precommit p v d n =>
    simp only [ExtraFrame.address, List.length_append, List.length_cons, List.length_nil,
      contextBytes_len]
    omega
  | maskSeed b d n r =>
    simp only [ExtraFrame.address, List.length_append, bytes_state_len, contextBytes_len]
    omega
  | sourceSeed b d n r =>
    simp only [ExtraFrame.address, List.length_append, bytes_state_len, contextBytes_len]
    omega
  | attemptBinding b d n =>
    simp only [ExtraFrame.address, List.length_append, bytes_state_len, contextBytes_len]
    omega
  | dSeed a s =>
    simp only [ExtraFrame.address, List.length_append, bytes_state_len]
    omega
  | expand source s c =>
    simp only [ExtraFrame.address, List.length_append, bytes_state_len, le_bytes_len]
    omega
  | salt a n tag i s =>
    simp only [ExtraFrame.address, List.length_append, List.length_cons, List.length_nil,
      bytes_state_len, le_bytes_len]
    omega

/-! ### 3. Prelude squeeze count (`≤ 1`) -/

private theorem next_no_statement (H : Hash) (source : Bool) (seed : State) (s : Cursor) :
    ∀ f ∈ (Prelude.next H source seed s).2.2, ∀ p, f ≠ .statement p := by
  unfold Prelude.next
  split
  · intro f hf p
    simp only [List.mem_singleton] at hf
    subst hf; intro hc; cases hc
  · intro f hf; simp at hf

private theorem sample_no_statement (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor) :
    ∀ f ∈ (Prelude.sample H source seed k s).trace, ∀ p, f ≠ .statement p := by
  induction k generalizing s with
  | zero => intro f hf; simp [Prelude.sample] at hf
  | succ k ih =>
    have hn := next_no_statement H source seed s
    have ht := ih (Prelude.next H source seed s).2.1
    simp only [Prelude.sample]
    generalize he : Prelude.next H source seed s = z at *
    rcases z with ⟨v, cur, es⟩
    dsimp only at hn ht ⊢
    split
    · exact hn
    · intro f hf p
      simp only [List.mem_append] at hf
      rcases hf with hf | hf
      · exact hn f hf p
      · exact ht f hf p

private theorem stream_no_statement (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor) :
    ∀ f ∈ (Prelude.stream H source seed n s).trace, ∀ p, f ≠ .statement p := by
  induction n generalizing s with
  | zero => intro f hf; simp [Prelude.stream] at hf
  | succ n ih =>
    have ha := sample_no_statement H source seed 16 s
    have ht := ih (Prelude.sample H source seed 16 s).cursor
    simp only [Prelude.stream]
    split
    · exact ha
    · intro f hf p
      simp only [List.mem_append] at hf
      rcases hf with hf | hf
      · exact ha f hf p
      · exact ht f hf p

private theorem saltTrace_no_statement (H : Hash) (c : Context) (s : State) (tag : Fin 256) :
    ∀ f ∈ Prelude.saltTrace H c s tag, ∀ p, f ≠ .statement p := by
  intro f hf p
  simp only [Prelude.saltTrace, List.mem_flatMap] at hf
  rcases hf with ⟨i, _, hi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · intro hc; cases hc
  · intro hc; cases hc

private theorem material_no_statement (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    ∀ f ∈ (Prelude.material H enc w c s store).trace, ∀ p, f ≠ .statement p := by
  have hm := stream_no_statement H false (Prelude.answer H (maskFrame c s.root)) 21345 initial
  have hd := stream_no_statement H true
    (Prelude.answer H (.dSeed (Prelude.answer H (bindingFrame c)) (Prelude.answer H (sourceFrame c s.root))))
    4096 initial
  unfold Prelude.material
  dsimp only
  generalize Prelude.stream H false (Prelude.answer H (maskFrame c s.root)) 21345 initial = m at hm ⊢
  generalize Prelude.stream H true
    (Prelude.answer H (.dSeed (Prelude.answer H (bindingFrame c)) (Prelude.answer H (sourceFrame c s.root))))
    4096 initial = d at hd ⊢
  rcases m with ⟨mval, mcur, mtr⟩
  rcases d with ⟨dval, dcur, dtr⟩
  dsimp only at hm hd ⊢
  cases mval with
  | none =>
    intro f hf p
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · intro hc; cases hc
    · exact hm f hf p
  | some ms =>
    cases dval with
    | none =>
      intro f hf p
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | hf) | (rfl | rfl | rfl)) | hf
      · intro hc; cases hc
      · exact hm f hf p
      · intro hc; cases hc
      · intro hc; cases hc
      · intro hc; cases hc
      · exact hd f hf p
    | some ds =>
      intro f hf p
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
      rcases hf with (((rfl | hf) | (rfl | rfl | rfl)) | hf) | (hf | hf)
      · intro hc; cases hc
      · exact hm f hf p
      · intro hc; cases hc
      · intro hc; cases hc
      · intro hc; cases hc
      · exact hd f hf p
      · exact saltTrace_no_statement H c s.saltSeed 0x71 f hf p
      · exact saltTrace_no_statement H c s.saltSeed 0xf1 f hf p

private theorem raw_trace_squeeze_zero (x : Public) (H : Hash) (fs : Prelude.Trace)
    (h : ∀ f ∈ fs, ∀ p, f ≠ .statement p) :
    squeezeCount (ereads3 x H (fs.map EEvent.read)) = 0 := by
  apply squeezeCount_eq_zero_of_forall
  intro qa hqa
  simp only [ereads3, List.mem_flatMap, List.mem_map] at hqa
  rcases hqa with ⟨e, ⟨f, hf, rfl⟩, hqa⟩
  simp only [PreludeJoin.eventReads, List.mem_singleton] at hqa
  subst hqa
  exact extraFrame_nonStatement_not_squeeze f (h f hf)

private theorem prelude_squeeze_le_one (x : Public) (st : Statement) (w : Witness) (c : Coins)
    (H : Hash) (enc : Encoder) (available : Fin 16 → Bool) (store : Store) :
    squeezeCount (ereads3 x H ((Prelude.prelude st w c H enc available store).trace.map EEvent.read)) ≤ 1 := by
  unfold Prelude.prelude
  split
  · split <;> simp [ereads3, squeezeCount]
  · rename_i s hs
    dsimp only
    split
    · simp only [List.map_cons, List.map_nil, ereads3, List.flatMap_cons, List.flatMap_nil,
        PreludeJoin.eventReads, List.cons_append, List.nil_append, squeezeCount_cons,
        squeezeCount_nil]
      have hbf : ¬ isSqueezeQuery (ExtraFrame.precommit st.pub.pubBytes st.variant
          (Prelude.answer H (ExtraFrame.statement st.pub.pubBytes)) s.nonce).address :=
        extraFrame_nonStatement_not_squeeze _ (fun _ hc => by cases hc)
      rw [if_neg hbf]
      split_ifs <;> omega
    · rename_i ns hns
      let pf := ExtraFrame.statement st.pub.pubBytes
      let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (Prelude.answer H pf) s.nonce
      have hm := raw_trace_squeeze_zero x H
        (Prelude.material H enc w ⟨Prelude.answer H pf, Prelude.answer H bf, s.nonce⟩ s ns).trace
        (material_no_statement H enc w _ s ns)
      dsimp only [pf, bf] at hm ⊢
      simp only [List.map_append, List.map_cons, List.map_nil, ereads3, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, PreludeJoin.eventReads, List.cons_append,
        List.nil_append, squeezeCount_append, squeezeCount_cons]
      have hbf : ¬ isSqueezeQuery (ExtraFrame.precommit st.pub.pubBytes st.variant
          (Prelude.answer H (ExtraFrame.statement st.pub.pubBytes)) s.nonce).address :=
        extraFrame_nonStatement_not_squeeze _ (fun _ hc => by cases hc)
      rw [if_neg hbf]
      change _ + (0 + squeezeCount (ereads3 x H _)) ≤ 1
      rw [hm]
      split_ifs <;> omega

/-! ### 4. `honestCode3` squeeze count (`≤ 47`) -/

private theorem ereads3_append (x : Public) (H : Hash) (es fs : List EEvent) :
    ereads3 x H (es ++ fs) = ereads3 x H es ++ ereads3 x H fs := by
  simp [ereads3, List.flatMap_append]

private theorem squeezeCount_ereads3_le_readCount (x : Public) (H : Hash) (es : List EEvent) :
    squeezeCount (ereads3 x H es) ≤ Semantic.readCount x H es :=
  squeezeCount_le_length (ereads3 x H es)

private theorem c1_closed_squeeze_zero (x : Public) (H : Hash) (d : PModel.Input) (height shift : Nat) :
    squeezeCount (ereads3 x H ((PModel.closed x H d height (PModel.foldRow x H d height 0) height).map
      (fun e => .structured (relocate shift e)))) = 0 := by
  apply squeezeCount_eq_zero_of_forall
  intro qa hqa
  simp only [ereads3, List.mem_flatMap, List.mem_map, PModel.closed, List.mem_append] at hqa
  rcases hqa with ⟨e, ⟨q, (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩), rfl⟩, hqa⟩
  · simp only [PreludeJoin.eventReads, relocate, PModel.leafEvent, PModel.leaf, SEvent.erase,
      PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact saltedLeafAddress_not_squeeze _ _ _
  · simp only [PreludeJoin.eventReads, relocate, PModel.nodeEvent, SEvent.erase,
      PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact nodeAddress_not_squeeze _ _

private theorem join_squeeze_le (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result) (height : Nat) :
    squeezeCount (ereads3 x H (join x H a c p height).events) ≤
      squeezeCount (ereads3 x H (p.trace.map EEvent.read)) + 1 := by
  cases hp : p.outcome with
  | Rejected why => simp [join, hp]
  | Accepted r =>
    simp only [join, hp, ereads3_append, squeezeCount_append, PModel.events_exact,
      List.map_append, List.map_cons, List.map_nil]
    rw [c1_closed_squeeze_zero, Nat.zero_add]
    exact Nat.add_le_add_left
      (le_trans (squeezeCount_le_length _)
        (by simp [ereads3, PreludeJoin.eventReads, relocate, SEvent.erase, PVSim.Round23.eventReads])) _

private theorem c2_closed_squeeze_zero (x : Public) (H : Hash) (d : PModel.Input) (h shift : Nat) :
    squeezeCount (ereads3 x H ((PModel.closed x (Semantic.c2Hash H) d h (Semantic.root x H d h) h).map
      (fun e => .structured (relocate shift (Semantic.c2Event e))))) = 0 := by
  apply squeezeCount_eq_zero_of_forall
  intro qa hqa
  simp only [ereads3, List.mem_flatMap, List.mem_map, PModel.closed, List.mem_append] at hqa
  rcases hqa with ⟨e, ⟨q, (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩), rfl⟩, hqa⟩
  · simp only [PreludeJoin.eventReads, relocate, Semantic.c2Event, Semantic.c2Leaf,
      PModel.leafEvent, PModel.leaf, SEvent.erase, PVSim.Round23.eventReads,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact saltedLeafAddress_not_squeeze _ _ _
  · simp only [PreludeJoin.eventReads, relocate, Semantic.c2Event, PModel.nodeEvent,
      SEvent.erase, PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact nodeAddress_not_squeeze _ _

private theorem tree_squeeze_zero (x : Public) (H : Hash) (d : PModel.Input) (h shift : Nat) :
    squeezeCount (ereads3 x H ((Semantic.tree x H d h).map (fun e => .structured (relocate shift e)))) = 0 := by
  rw [Semantic.tree_exact]
  simp only [Semantic.treeClosed, List.map_append, List.map_map, List.map_cons, List.map_nil,
    ereads3_append, squeezeCount_append]
  have hc2 : squeezeCount (ereads3 x H ((PModel.closed x (Semantic.c2Hash H) d h (Semantic.root x H d h) h).map
      ((fun e => EEvent.structured (relocate shift e)) ∘ Semantic.c2Event))) = 0 :=
    c2_closed_squeeze_zero x H d h shift
  rw [hc2]
  simp [ereads3, PreludeJoin.eventReads, relocate, SEvent.erase, squeezeCount]

private theorem before_squeeze_le (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result)
    (r : Ready) (h : Nat) :
    squeezeCount (ereads3 x H (Semantic.beforeHelper x H a c p r h)) ≤
      squeezeCount (ereads3 x H (join x H a c p h).events) + 6 := by
  simp only [Semantic.beforeHelper, ereads3_append, squeezeCount_append]
  have h1 := squeezeCount_ereads3_le_readCount x H (Semantic.first x H a r h).events
  have h2 := squeezeCount_ereads3_le_readCount x H (Semantic.second x H a r h).events
  have h1l : Semantic.readCount x H (Semantic.first x H a r h).events = 3 := by
    simp [Semantic.first, Semantic.step_count]
  have h2l : Semantic.readCount x H (Semantic.second x H a r h).events = 3 := by
    simp [Semantic.second, Semantic.step_count]
  omega

private theorem finish_squeeze_le (x : Public) (H : Hash) (a : Nat) (r : Ready) (h : Nat)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (hs : List Semantic.Q) (before : List EEvent) :
    squeezeCount (ereads3 x H (Semantic.finish x H a r h enc mask hs before).1) ≤
      squeezeCount (ereads3 x H before) + 39 := by
  simp only [Semantic.finish, ereads3_append, squeezeCount_append]
  rw [tree_squeeze_zero, Nat.add_zero]
  refine Nat.add_le_add_left ?_ _
  refine le_trans (squeezeCount_ereads3_le_readCount x H _) ?_
  rw [Semantic.rows_count]

private theorem run_squeeze_le3 (x : Public) (H : Hash) (a : Nat) (c : Coins) (p : Prelude.Result)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    squeezeCount (ereads3 x H (Semantic.run x H a c p helper pad enc mask 18).events) ≤
      squeezeCount (ereads3 x H (p.trace.map EEvent.read)) + 46 := by
  have hj := join_squeeze_le x H a c p 18
  cases hp : p.outcome with
  | Rejected why => simp only [Semantic.run, hp]; omega
  | Accepted r =>
    have hb := before_squeeze_le x H a c p r 18
    cases hh : helper (Semantic.first x H a r 18).value (Semantic.second x H a r 18).value with
    | error why => simp only [Semantic.run, hp, hh]; omega
    | ok raw =>
      cases hd : pad raw with
      | error u => simp only [Semantic.run, hp, hh, hd]; omega
      | ok hs =>
        by_cases hl : hs.length = 1024
        · by_cases hz : Semantic.sum hs = Semantic.zero
          · simp only [Semantic.run, hp, hh, hd, hl, hz, ne_eq, not_true_eq_false, ite_false]
            have hf := finish_squeeze_le x H a r 18 enc mask hs (Semantic.beforeHelper x H a c p r 18)
            omega
          · simp [Semantic.run, hp, hh, hd, hl, hz]; omega
        · simp [Semantic.run, hp, hh, hd, hl]; omega

theorem honestCode3_squeeze_le {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    squeezeCount (eval H (honestCode3 data seed x h helper padding enc mask)).1 ≤ 47 := by
  rw [causal_eval3]
  dsimp only
  have hp := prelude_squeeze_le_one x ⟨x, (data seed).variant⟩ (data seed).witness (data seed).coins H
    (eraseEncoder (data seed).encoder) (data seed).available (data seed).store
  have hr := run_squeeze_le3 x H (nonceId (data seed).coins.1) (data seed).coins
    (Prelude.prelude ⟨x, (data seed).variant⟩ (data seed).witness (data seed).coins H
      (eraseEncoder (data seed).encoder) (data seed).available (data seed).store)
    helper (Semantic.applyPadding padding) (fun r => enc (restrictReady r)) (fun r => mask (restrictReady r))
  unfold runAttempt3R Semantic.runAttempt
  dsimp only at hr ⊢
  omega

/-! ### 5. `honestCode4` squeeze count (`≤ 83`) -/

theorem honestCode4_squeeze_le {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    squeezeCount (eval H (honestCode4 data seed x h helper padding enc mask a)).1 ≤ 83 := by
  rw [honestCode4_eval, squeezeCount_append]
  have hp := honestCode3_squeeze_le data seed x h H helper padding enc mask
  have ht := le_trans (squeezeCount_le_length _)
    (afterPrefix4_count a (data seed) x H helper padding enc mask
      (eval H (honestCode3 data seed x h helper padding enc mask))).2
  omega

/-! ### 6. `openingCode` and `honestCode6` squeeze count (`≤ 33` and `≤ 116`) -/

private theorem saltReads_squeeze_zero (H : Hash) (c : Context) (s : State) (tag : Fin 256) :
    squeezeCount (Prelude.reads H (Prelude.saltTrace H c s tag)) = 0 := by
  apply squeezeCount_eq_zero_of_forall
  intro qa hqa
  simp only [Prelude.reads, List.mem_map] at hqa
  rcases hqa with ⟨f, hf, rfl⟩
  exact extraFrame_nonStatement_not_squeeze f (saltTrace_no_statement H c s tag f hf)

private theorem foldedEvents6_squeeze_zero (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    squeezeCount (sreads x (foldedEvents6 x H d h)) = 0 := by
  apply squeezeCount_eq_zero_of_forall
  intro qa hqa
  obtain ⟨e, he, hqa⟩ := List.mem_flatMap.mp hqa
  simp only [foldedEvents6, List.mem_map] at he
  rcases he with ⟨q, hq, rfl⟩
  simp only [bodyEvents3, PModel.closed, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton] at hq
  rcases hq with (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩) | rfl
  · simp only [PModel.leafEvent, PModel.leaf, foldedEvent6, foldedLeaf6, SEvent.erase,
      PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact saltedLeafAddress_not_squeeze _ _ _
  · simp only [PModel.nodeEvent, foldedEvent6, SEvent.erase, PVSim.Round23.eventReads,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton, frameAddress] at hqa
    subst hqa
    exact nodeAddress_not_squeeze _ _
  · simp [foldedEvent6, SEvent.erase] at hqa

private theorem openingResult6_squeeze_le (x : Public) (o : OpeningResult6)
    (hsalt : squeezeCount o.saltReads = 0)
    (htree : squeezeCount (sreads x o.tree) = 0)
    (hstart : o.start.length ≤ 1)
    (hfirst : (o.first.flatMap Block5.reads).length ≤ 9)
    (hsecond : ((o.second.map Block5.reads).getD []).length ≤ 3)
    (hqueries : ((o.queries.map QueryReceipt5.reads).getD []).length ≤ 17)
    (hrho : ((o.rho.map Block5.reads).getD []).length ≤ 3) :
    squeezeCount (o.reads x) ≤ 33 := by
  simp only [OpeningResult6.reads, squeezeCount_append, hsalt, htree]
  have h1 := le_trans (squeezeCount_le_length o.start) hstart
  have h2 := le_trans (squeezeCount_le_length (o.first.flatMap Block5.reads)) hfirst
  have h3 := le_trans (squeezeCount_le_length ((o.second.map Block5.reads).getD [])) hsecond
  have h4 := le_trans (squeezeCount_le_length ((o.queries.map QueryReceipt5.reads).getD [])) hqueries
  have h5 := le_trans (squeezeCount_le_length ((o.rho.map Block5.reads).getD [])) hrho
  omega

private theorem openingCode_squeeze_le {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State) :
    squeezeCount (eval H (openingCode a m x v s attempt ctx seed)).1 ≤ 33 := by
  rw [openingCode_eval]
  unfold closedOpening6
  split
  · simp [emptyOpening6, OpeningResult6.reads, sreads, squeezeCount]
  · try dsimp only
    split
    · apply openingResult6_squeeze_le
      · simp [emptyOpening6, squeezeCount]
      · simp [emptyOpening6, sreads, squeezeCount]
      · simp [emptyOpening6]
      · simp [emptyOpening6, blockReads5_length]
      · simp [emptyOpening6]
      · simp [emptyOpening6]
      · simp [emptyOpening6]
    · try dsimp only
      split
      · apply openingResult6_squeeze_le
        · simp [emptyOpening6, squeezeCount]
        · simp [emptyOpening6, sreads, squeezeCount]
        · simp [emptyOpening6]
        · simp [emptyOpening6, blockReads5_length]
        · simp [emptyOpening6]
        · simp [emptyOpening6]
        · simp [emptyOpening6]
      · try dsimp only
        split
        · apply openingResult6_squeeze_le
          · dsimp only; exact saltReads_squeeze_zero H ctx seed 0x72
          · dsimp only; exact foldedEvents6_squeeze_zero x H _ 18
          · simp
          · simp [blockReads5_length]
          · simp [blockReads5_length]
          · simp [queryAnswers5_reads_length]
          · simp [emptyOpening6]
        · apply openingResult6_squeeze_le
          · dsimp only; exact saltReads_squeeze_zero H ctx seed 0x72
          · dsimp only; exact foldedEvents6_squeeze_zero x H _ 18
          · simp
          · simp [blockReads5_length]
          · simp [blockReads5_length]
          · simp [queryAnswers5_reads_length]
          · simp [blockReads5_length]

private theorem afterPrefix6_squeeze_le {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    squeezeCount (eval H (afterPrefix6 a d x helper padding enc mask p)).1 ≤ 33 := by
  unfold afterPrefix6
  split
  · simp [eval, squeezeCount]
  · simp only [eval_bind, eval, List.append_nil]
    exact openingCode_squeeze_le ..

theorem honestCode6_squeeze_le {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    squeezeCount (eval H (honestCode6 data seed x h helper padding enc mask a4 a5)).1 ≤ 116 := by
  simp only [honestCode6, eval_bind, record_eval, squeezeCount_append]
  have hp := honestCode4_squeeze_le data seed x h H helper padding enc mask a4
  have ht := afterPrefix6_squeeze_le a5 (data seed) x H helper padding enc mask
    (eval H (honestCode4 data seed x h helper padding enc mask a4))
  omega

/-! ### 7. Per-attempt (`≤ 116`) and per-honest-call (`≤ 928`) squeeze-query caps -/

def attemptSqueezeCap : Nat := 116
def providerSqueezeCap : Nat := 928

theorem providerSqueezeCap_eq : providerSqueezeCap = 8 * attemptSqueezeCap := rfl
theorem providerSqueezeCap_le_4000000 : providerSqueezeCap ≤ 4000000 := by decide

theorem attemptCode_squeeze_le {C D : Type} (data : Nat → AttemptData) (k : Nat) (store : Store)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (pass : PublicChallenges7 → Bool) :
    squeezeCount (eval H (attemptCode data k store x h helper padding enc mask a4 a5 pass)).1 ≤
      attemptSqueezeCap := by
  rw [attemptCode_eval]
  exact honestCode6_squeeze_le ..

theorem attemptCode14m_squeeze_le {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    squeezeCount (eval H (attemptCode14m s padding k store)).1 ≤ attemptSqueezeCap := by
  apply attempt_transfer14m H s padding k store (fun r => squeezeCount r.1 ≤ attemptSqueezeCap)
  intro p
  exact attemptCode_squeeze_le ..

theorem attemptCode21_squeeze_le {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    squeezeCount (eval H (attemptCode21 s k store)).1 ≤ attemptSqueezeCap := by
  rw [attempt_reads21]
  exact attemptCode14m_squeeze_le H (backbone21 s) (padding21 s) k store

theorem callAnswers21_squeeze_le {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) :
    squeezeCount (callAnswers21 H s fuel k store).1 ≤ fuel * attemptSqueezeCap := by
  induction fuel generalizing k store with
  | zero => simp [callAnswers21, squeezeCount]
  | succ n ih =>
    have ha := attemptCode21_squeeze_le H s k store
    have ht := ih (k + 1) (attemptAnswers21 H s k store).2.store
    simp only [callAnswers21]
    split
    · rw [squeezeCount_append]
      change squeezeCount (attemptAnswers21 H s k store).1 + _ ≤ _
      change squeezeCount (attemptAnswers21 H s k store).1 ≤ attemptSqueezeCap at ha
      have hmul : (n + 1) * attemptSqueezeCap = attemptSqueezeCap + n * attemptSqueezeCap := by ring
      omega
    · have hmul : attemptSqueezeCap ≤ (n + 1) * attemptSqueezeCap := by
        simp [attemptSqueezeCap]
      exact le_trans ha hmul

/-- Every honest prover call (`honestCallGuarded21`) makes at most `928`
squeeze queries (`isSqueezeQuery`), for every oracle, store, and early exit. -/
theorem native_squeeze_envelope {C D : Type} (H : Bytes → State)
    (s : CallInputs21 C D) (store : Store) :
    squeezeCount (eval H (honestCallGuarded21 s store)).1 ≤ providerSqueezeCap := by
  rw [honestCallGuarded_eval21]
  split
  · exact callAnswers21_squeeze_le H s 8 0 store
  · simp [squeezeCount]

#check @honestCode3_squeeze_le
#check @honestCode4_squeeze_le
#check @honestCode6_squeeze_le
#check @attemptCode21_squeeze_le
#check @native_squeeze_envelope
#print axioms honestCode3_squeeze_le
#print axioms honestCode4_squeeze_le
#print axioms honestCode6_squeeze_le
#print axioms attemptCode21_squeeze_le
#print axioms native_squeeze_envelope

end AspisRRRustMass
end
