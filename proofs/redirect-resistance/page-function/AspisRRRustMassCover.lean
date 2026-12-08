import AspisRRRustMassStep
import AspisRRRustCtxConv
import AspisRRBlitzB2aModel

/-! Step 2 of job rg4: deterministic containment off `Coll`.

For any oracle `H` and any `H`-consistent trace `tr` with `firstReads emptyTable tr ≤ Q`
containing all reads of `verifyI D (rustInput d c)`, if `circlePointsCoincideCtx d c H`
holds then either `BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q (tr, ())`
or `CircleStepHit tr` holds. Works regardless of the relative read order of the row-25
and row-26 squeezes and regardless of cached re-reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustMass

open FS (emptyTable firstReads)
open FS2.Duplex (stateOfBytes stateOfBytes_bytes Read Before firstIdx
  before_total before_trans before_irrefl before_ne)
open AspisV8R19.DuplexFrames (Bytes squeeze advance squeeze_injective)
open AspisV8R19.SourceDuplexStep (State bytes bytes_length step)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8PairedCommitment (Table put)
open AspisR1
open AspisR1.OraclePortCompactDraft (Parsed rowBytes)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisR1.AllAddressCollisionTrace (outputs_injective parsed_target_after)
open AspisRefine
open AspisRefine.Messages (storedView)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (callerImage)
open AspisBlitzRustBad (CirclePointsCoincide circlePointsCoincideCtx absorb_25_ne_26)
open AspisRR.RealKSBridge (verifyI progRun_toHC)
open AspisRR.RealCoupling (progRun)
open AspisRR.BlitzB2a (modelPrefix modelMessage rowProgram verifierLog model_row_read)
open AspisRRRustCtx (rustInput pubOf rustParser)

attribute [local instance] Classical.propDecidable

/-! ### 1. Trace-stepping lemmas for `CircleStepHitFrom` -/

def execTable (t : Table Bytes State) : List (Bytes × State) → Table Bytes State
  | [] => t
  | (q, a) :: rest =>
      match t q with
      | some _ => execTable t rest
      | none => execTable (put t q a) rest

def execPending (t : Table Bytes State) (pending : List (State × CirclePoint)) :
    List (Bytes × State) → List (State × CirclePoint)
  | [] => pending
  | (q, a) :: rest =>
      match t q with
      | some _ => execPending t pending rest
      | none => execPending (put t q a) (stepNextPending t pending q a) rest

theorem circleStepHitFrom_append (t : Table Bytes State)
    (pending : List (State × CirclePoint)) (pre suf : List (Bytes × State)) :
    CircleStepHitFrom t pending (pre ++ suf) ↔
      CircleStepHitFrom t pending pre ∨
      CircleStepHitFrom (execTable t pre) (execPending t pending pre) suf := by
  induction pre generalizing t pending with
  | nil =>
    simp [CircleStepHitFrom, execTable, execPending]
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    simp only [List.cons_append, CircleStepHitFrom, execTable, execPending]
    cases ht : t q with
    | some _ =>
      exact ih t pending
    | none =>
      rw [ih (put t q a) (stepNextPending t pending q a), or_assoc]

theorem execTable_consistent_aux (H : Bytes → State) (tr : List (Bytes × State))
    (t : Table Bytes State)
    (ht : ∀ q a, t q = some a → a = H q)
    (hcons : ∀ av ∈ tr, av.2 = H av.1) :
    ∀ q, execTable t tr q =
      match t q with
      | some a => some a
      | none => if Read tr q then some (H q) else none := by
  induction tr generalizing t with
  | nil =>
    intro q
    simp only [execTable, Read, List.map_nil, List.not_mem_nil, ↓reduceIte]
    cases t q <;> rfl
  | cons qa rest ih =>
    rcases qa with ⟨q0, a0⟩
    have ha0 : a0 = H q0 := hcons (q0, a0) (List.mem_cons_self ..)
    have hrest : ∀ av ∈ rest, av.2 = H av.1 :=
      fun av hav => hcons av (List.mem_cons_of_mem _ hav)
    intro q
    simp only [execTable]
    cases h0 : t q0 with
    | some b0 =>
      simp only
      rw [ih t ht hrest q]
      cases hq : t q with
      | some b => rfl
      | none =>
        have hne : q ≠ q0 := fun h => by subst h; rw [h0] at hq; cases hq
        have hread : Read ((q0, a0) :: rest) q ↔ Read rest q := by
          simp [Read, hne]
        simp [hread]
    | none =>
      simp only
      have ht' : ∀ p b, put t q0 a0 p = some b → b = H p := by
        intro p b hp
        by_cases hpeq : p = q0
        · subst hpeq
          simp only [put, ↓reduceIte, Option.some.injEq] at hp
          exact hp.symm.trans ha0
        · simp only [put, if_neg hpeq] at hp
          exact ht p b hp
      rw [ih (put t q0 a0) ht' hrest q]
      by_cases hq0 : q = q0
      · subst hq0
        simp [put, h0, ha0, Read]
      · simp only [put, if_neg hq0]
        cases t q with
        | some b => rfl
        | none =>
          have hread : Read ((q0, a0) :: rest) q ↔ Read rest q := by
            simp [Read, hq0]
          simp [hread]

theorem execTable_consistent (H : Bytes → State) (tr : List (Bytes × State))
    (hcons : ∀ av ∈ tr, av.2 = H av.1) (q : Bytes) :
    execTable emptyTable tr q = if Read tr q then some (H q) else none := by
  simpa [emptyTable] using execTable_consistent_aux H tr emptyTable (by simp [emptyTable]) hcons q

theorem split_at_firstIdx (H : Bytes → State) (tr : List (Bytes × State)) (a : Bytes)
    (hcons : ∀ av ∈ tr, av.2 = H av.1) (ha : Read tr a) :
    ∃ pre suf, tr = pre ++ (a, H a) :: suf ∧ ¬ Read pre a ∧
      (∀ b, Read pre b ↔ Before tr b a) := by
  induction tr with
  | nil => simp [Read] at ha
  | cons qa rest ih =>
    rcases qa with ⟨q, v⟩
    have hv : v = H q := hcons (q, v) (List.mem_cons_self ..)
    have hrest : ∀ av ∈ rest, av.2 = H av.1 :=
      fun av hav => hcons av (List.mem_cons_of_mem _ hav)
    by_cases hqa : q = a
    · subst hqa; subst hv
      refine ⟨[], rest, rfl, by simp [Read], ?_⟩
      intro b
      simp only [Read, List.map_nil, List.not_mem_nil, false_iff, Before, firstIdx,
        ↓reduceIte, not_and, not_lt]
      intro _; exact Nat.zero_le _
    · have ha' : Read rest a := by
        simp only [Read, List.map_cons, List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hqa)
      obtain ⟨pre, suf, heq, hnot, hbef⟩ := ih hrest ha'
      refine ⟨(q, v) :: pre, suf, by rw [List.cons_append, heq], ?_, ?_⟩
      · simp only [Read, List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hqa, hnot⟩
      · intro b
        by_cases hbq : b = q
        · subst hbq
          simp only [Read, List.map_cons, List.mem_cons, true_or, true_iff, Before,
            firstIdx, ↓reduceIte, if_neg hqa, true_and]
          exact Nat.zero_lt_succ _
        · have hr : Read ((q, v) :: pre) b ↔ Read pre b := by
            simp [Read, hbq]
          have hb : Before ((q, v) :: rest) b a ↔ Before rest b a := by
            simp only [Before, Read, List.map_cons, List.mem_cons, hbq, false_or,
              firstIdx, if_neg (Ne.symm hbq), if_neg hqa, Nat.add_lt_add_iff_right]
          rw [hr, hb, hbef b]

/-! ### 2. Byte-shape helpers and `pending_preserved` -/

theorem bytes_stateOfBytes_eq_take (q : Bytes) (hlen : 32 ≤ q.length) :
    bytes (stateOfBytes q) = q.take 32 := by
  apply List.ext_getElem
  · simp [bytes_length, List.length_take, Nat.min_eq_left hlen]
  · intro i hi1 hi2
    have hi32 : i < 32 := by rw [bytes_length] at hi1; exact hi1
    simp only [bytes, stateOfBytes, List.getElem_ofFn, List.getElem_take]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

theorem eq_squeeze_of_isSqueezeQuery (q : Bytes) (hq : isSqueezeQuery q) :
    q = squeeze (bytes (stateOfBytes q)) := by
  rcases hq with ⟨hlen, h32⟩
  rw [squeeze, bytes_stateOfBytes_eq_take q (by omega)]
  have hdrop : q.drop 32 = [1] := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      simp only [List.getElem_drop, add_zero, List.getElem_singleton]
      rw [List.getElem?_eq_getElem (by omega)] at h32
      exact Option.some.inj h32
  rw [← hdrop, List.take_append_drop]

theorem isSqueezeQuery_squeeze (s : State) : isSqueezeQuery (squeeze (bytes s)) := by
  refine ⟨?_, ?_⟩
  · simp [squeeze, bytes_length]
  · simp [squeeze, List.getElem?_append, bytes_length]

theorem isAdvanceQuery_advance (s : State) : isAdvanceQuery (advance (bytes s)) := by
  refine ⟨?_, ?_⟩
  · simp [advance, bytes_length]
  · simp [advance, List.getElem?_append, bytes_length]

theorem isRowAbsorbQuery_absorb (s : State) (row : Nat) (payload : Bytes) :
    isRowAbsorbQuery row (RawTranscriptFrameBytes.absorb s row payload) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [RawTranscriptFrameBytes.absorb, bytes_length]; omega
  · simp [RawTranscriptFrameBytes.absorb, List.append_assoc, List.getElem?_append, bytes_length]
  · simp [RawTranscriptFrameBytes.absorb, List.append_assoc, List.getElem?_append, bytes_length]

theorem not_isRowAbsorbQuery_25_of_26 (q : Bytes) (h26 : isRowAbsorbQuery 26 q) :
    ¬ isRowAbsorbQuery 25 q := by
  intro h25
  have he := h25.2.2.symm.trans h26.2.2
  have hlab : RawTranscriptFrameBytes.label 25 = RawTranscriptFrameBytes.label 26 :=
    Option.some.inj he
  revert hlab
  decide

theorem pending_preserved (t : Table Bytes State) (pending : List (State × CirclePoint))
    (mid : List (Bytes × State)) (a25 : State) (z1 : CirclePoint)
    (hin : (a25, z1) ∈ pending) (hno : ¬ Read mid (squeeze (bytes a25))) :
    (a25, z1) ∈ execPending t pending mid := by
  induction mid generalizing t pending with
  | nil => exact hin
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    have hqne : q ≠ squeeze (bytes a25) := fun h =>
      hno (by simp [Read, h])
    have hno' : ¬ Read rest (squeeze (bytes a25)) := fun h =>
      hno (List.mem_cons_of_mem q h)
    simp only [execPending]
    cases ht : t q with
    | some _ => exact ih t pending hin hno'
    | none =>
      apply ih (put t q a) (stepNextPending t pending q a) _ hno'
      unfold stepNextPending
      cases hcls : classify t q with
      | role25 st =>
        simp only
        have hst : st ≠ a25 := by
          intro heq
          subst heq
          unfold classify at hcls
          by_cases hsq : isSqueezeQuery q
          · rw [if_pos hsq] at hcls
            dsimp only at hcls
            by_cases hex : ∃! p : Bytes, t p = some (stateOfBytes q)
            · rw [dif_pos hex] at hcls
              by_cases h25 : isRowAbsorbQuery 25 (Classical.choose hex)
              · rw [if_pos h25] at hcls
                have hst_eq : stateOfBytes q = st := ReadRole.role25.inj hcls
                have hqeq := eq_squeeze_of_isSqueezeQuery q hsq
                rw [hst_eq] at hqeq
                exact hqne hqeq
              · rw [if_neg h25] at hcls
                split_ifs at hcls <;> cases hcls
            · rw [dif_neg hex] at hcls; cases hcls
          · rw [if_neg hsq] at hcls; cases hcls
        exact List.mem_filter.mpr ⟨hin, decide_eq_true (Ne.symm hst)⟩
      | role26 a25' =>
        simp only
        cases t (squeeze (bytes a25')) with
        | some _ => exact hin
        | none => exact List.mem_cons_of_mem _ hin
      | other =>
        simp only
        exact hin

theorem classify_role25 (t : Table Bytes State) (q_abs25 : Bytes) (a25 : State)
    (ht : t q_abs25 = some a25)
    (huniq : ∀ p, t p = some a25 → p = q_abs25)
    (h25 : isRowAbsorbQuery 25 q_abs25) :
    classify t (squeeze (bytes a25)) = .role25 a25 := by
  have hsq : isSqueezeQuery (squeeze (bytes a25)) := isSqueezeQuery_squeeze a25
  have hsb : stateOfBytes (squeeze (bytes a25)) = a25 := by
    simpa [squeeze] using stateOfBytes_bytes a25 [1]
  have hex : ∃! p : Bytes, t p = some a25 := ⟨q_abs25, ht, huniq⟩
  have hch : Classical.choose hex = q_abs25 := huniq _ (Classical.choose_spec hex).1
  unfold classify
  rw [if_pos hsq]
  simp only [hsb, dif_pos hex, hch, if_pos h25]

theorem classify_role26 (t : Table Bytes State) (q_abs26 : Bytes)
    (a25 s26 a26 : State) (payload26 : Bytes)
    (hq26 : q_abs26 = RawTranscriptFrameBytes.absorb s26 26 payload26)
    (ht26 : t q_abs26 = some a26)
    (huniq26 : ∀ p, t p = some a26 → p = q_abs26)
    (htadv : t (advance (bytes a25)) = some s26)
    (huniqadv : ∀ pa, t pa = some s26 → pa = advance (bytes a25)) :
    classify t (squeeze (bytes a26)) = .role26 a25 := by
  have hsq : isSqueezeQuery (squeeze (bytes a26)) := isSqueezeQuery_squeeze a26
  have hsb26 : stateOfBytes (squeeze (bytes a26)) = a26 := by
    simpa [squeeze] using stateOfBytes_bytes a26 [1]
  have hex26 : ∃! p : Bytes, t p = some a26 := ⟨q_abs26, ht26, huniq26⟩
  have hch26 : Classical.choose hex26 = q_abs26 := huniq26 _ (Classical.choose_spec hex26).1
  have his26 : isRowAbsorbQuery 26 q_abs26 := hq26 ▸ isRowAbsorbQuery_absorb s26 26 payload26
  have hnot25 : ¬ isRowAbsorbQuery 25 q_abs26 := not_isRowAbsorbQuery_25_of_26 q_abs26 his26
  have hsbs26 : stateOfBytes q_abs26 = s26 := by
    rw [hq26, RawTranscriptFrameBytes.absorb, List.append_assoc]
    exact stateOfBytes_bytes s26 _
  have hexadv : ∃! pa : Bytes, t pa = some s26 := ⟨advance (bytes a25), htadv, huniqadv⟩
  have hchadv : Classical.choose hexadv = advance (bytes a25) :=
    huniqadv _ (Classical.choose_spec hexadv).1
  have hisadv : isAdvanceQuery (advance (bytes a25)) := isAdvanceQuery_advance a25
  have hsba25 : stateOfBytes (advance (bytes a25)) = a25 := by
    simpa [advance] using stateOfBytes_bytes a25 [2]
  unfold classify
  rw [if_pos hsq]
  simp only [hsb26, dif_pos hex26, hch26, if_neg hnot25, if_pos his26, hsbs26,
    dif_pos hexadv, hchadv, if_pos hisadv, hsba25]

/-! ### 3. Abstract 5-read containment off `Coll` -/

private theorem firstIdx_append_eq_length (pre suf : List (Bytes × State))
    (q : Bytes) (v : State) (hnot : ¬ Read pre q) :
    firstIdx q (pre ++ (q, v) :: suf) = pre.length := by
  induction pre with
  | nil => simp [firstIdx]
  | cons qa rest ih =>
    rcases qa with ⟨q0, a0⟩
    have hne : q0 ≠ q := fun h => hnot (by simp [Read, h])
    have hnr : ¬ Read rest q := fun h => hnot (List.mem_cons_of_mem q0 h)
    simp only [List.cons_append, firstIdx, if_neg hne, List.length_cons, ih hnr]

private theorem length_le_firstIdx_append (pre suf : List (Bytes × State))
    (q : Bytes) (hnot : ¬ Read pre q) :
    pre.length ≤ firstIdx q (pre ++ suf) := by
  induction pre with
  | nil => exact Nat.zero_le _
  | cons qa rest ih =>
    rcases qa with ⟨q0, a0⟩
    have hne : q0 ≠ q := fun h => hnot (by simp [Read, h])
    have hnr : ¬ Read rest q := fun h => hnot (List.mem_cons_of_mem q0 h)
    simp only [List.cons_append, firstIdx, if_neg hne, List.length_cons]
    exact Nat.succ_le_succ (ih hnr)

private theorem execTable_append (t0 : Table Bytes State) (l1 l2 : List (Bytes × State)) :
    execTable t0 (l1 ++ l2) = execTable (execTable t0 l1) l2 := by
  induction l1 generalizing t0 with
  | nil => rfl
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    simp only [List.cons_append, execTable]
    cases t0 q with
    | some _ => exact ih t0
    | none => exact ih (put t0 q a)

private theorem pred4_prefix (s : State) (tail : Bytes) :
    BinRawByteCollisionTargets.pred 4 (bytes s ++ tail) = some s := by
  rw [BinRawByteCollisionTargets.pred_prefix]
  simpa using BinRawByteCollisionTargets.fixed_frame 0 [] s tail rfl

theorem circleStepHit_of_five_reads (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ av ∈ tr, av.2 = H av.1)
    (hQ : firstReads emptyTable tr ≤ Q)
    (s25 : State) (payload25 payload26 : Bytes)
    (h_abs25 : Read tr (RawTranscriptFrameBytes.absorb s25 25 payload25))
    (h_sq25 : Read tr (squeeze (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25)))))
    (h_adv25 : Read tr (advance (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25)))))
    (h_abs26 : Read tr (RawTranscriptFrameBytes.absorb
      (H (advance (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25))))) 26 payload26))
    (h_sq26 : Read tr (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
      (H (advance (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25))))) 26 payload26)))))
    (hcoinc : R0P.SemSource.circleSample0
        (H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25))))) =
      R0P.SemSource.circleSample1
        (H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb s25 25 payload25))))) 26 payload26)))))) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q (tr, ()) ∨
    CircleStepHit tr := by
  by_cases hcoll : BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q (tr, ())
  · exact Or.inl hcoll
  · right
    set q_abs25 := RawTranscriptFrameBytes.absorb s25 25 payload25
    set a25 := H q_abs25
    set q_sq25 := squeeze (bytes a25)
    set b25 := H q_sq25
    set q_adv25 := advance (bytes a25)
    set s26 := H q_adv25
    set q_abs26 := RawTranscriptFrameBytes.absorb s26 26 payload26
    set a26 := H q_abs26
    set q_sq26 := squeeze (bytes a26)
    set b26 := H q_sq26
    have hinj : ∀ x y, Read tr x → Read tr y → x ≠ y → H x ≠ H y :=
      outputs_injective SelectedTranscriptParams.params.iv BinRawByteCollisionTargets.pred
        H tr Q hcons hQ hcoll
    have hbef_abs25_sq25 : Before tr q_abs25 q_sq25 :=
      parsed_target_after SelectedTranscriptParams.params.iv BinRawByteCollisionTargets.pred
        H tr Q hcons hQ hcoll 4 q_abs25 q_sq25 h_abs25 h_sq25 (pred4_prefix a25 [1])
    have hbef_abs25_adv25 : Before tr q_abs25 q_adv25 :=
      parsed_target_after SelectedTranscriptParams.params.iv BinRawByteCollisionTargets.pred
        H tr Q hcons hQ hcoll 4 q_abs25 q_adv25 h_abs25 h_adv25 (pred4_prefix a25 [2])
    have hbef_adv25_abs26 : Before tr q_adv25 q_abs26 :=
      parsed_target_after SelectedTranscriptParams.params.iv BinRawByteCollisionTargets.pred
        H tr Q hcons hQ hcoll 4 q_adv25 q_abs26 h_adv25 h_abs26
        (by rw [show q_abs26 = bytes s26 ++ ([0, RawTranscriptFrameBytes.label 26] ++ payload26) by
              simp [q_abs26, RawTranscriptFrameBytes.absorb, List.append_assoc]]
            exact pred4_prefix s26 _)
    have hbef_abs26_sq26 : Before tr q_abs26 q_sq26 :=
      parsed_target_after SelectedTranscriptParams.params.iv BinRawByteCollisionTargets.pred
        H tr Q hcons hQ hcoll 4 q_abs26 q_sq26 h_abs26 h_sq26 (pred4_prefix a26 [1])
    have hbef_adv25_sq26 : Before tr q_adv25 q_sq26 :=
      before_trans tr hbef_adv25_abs26 hbef_abs26_sq26
    have hsq_ne : q_sq25 ≠ q_sq26 := by
      intro heq
      have ha_eq : a25 = a26 := by
        have hb := squeeze_injective heq
        have hst := congrArg stateOfBytes hb
        simpa using (stateOfBytes_bytes a25 []).symm.trans (hst.trans (stateOfBytes_bytes a26 []))
      exact hinj q_abs25 q_abs26 h_abs25 h_abs26 (absorb_25_ne_26 s25 s26 payload25 payload26) ha_eq
    -- Helper: uniqueness of preimage in any prefix table of `tr`
    have uniq_pre : ∀ (pre : List (Bytes × State)) (x : Bytes),
        (∀ av ∈ pre, av ∈ tr) → Read pre x →
        ∀ p, execTable emptyTable pre p = some (H x) → p = x := by
      intro pre x hsub hrx p hp
      have hcons_pre : ∀ av ∈ pre, av.2 = H av.1 := fun av hav => hcons av (hsub av hav)
      rw [execTable_consistent H pre hcons_pre p] at hp
      split_ifs at hp with hrp
      have hHeq : H p = H x := Option.some.inj hp
      have hrp_tr : Read tr p := by
        rcases List.mem_map.mp hrp with ⟨av, hav, rfl⟩
        exact List.mem_map.mpr ⟨av, hsub av hav, rfl⟩
      have hrx_tr : Read tr x := by
        rcases List.mem_map.mp hrx with ⟨av, hav, rfl⟩
        exact List.mem_map.mpr ⟨av, hsub av hav, rfl⟩
      by_contra hne
      exact hinj p x hrp_tr hrx_tr hne hHeq
    rcases before_total tr q_sq25 q_sq26 h_sq25 h_sq26 hsq_ne with h25_26 | h26_25
    · -- Order A: `q_sq25` is first read before `q_sq26`
      by_cases hfb1 : R0P.SemSource.circleSample0 b25 = R0P.SemSource.circleFallback1
      · -- E1 fires at the first read of `q_sq25`
        obtain ⟨pre, suf, heq, hnot, hbef⟩ := split_at_firstIdx H tr q_sq25 hcons h_sq25
        have hsub_pre : ∀ av ∈ pre, av ∈ tr := fun av hav => by rw [heq]; exact List.mem_append_left _ hav
        have hcons_pre : ∀ av ∈ pre, av.2 = H av.1 := fun av hav => hcons av (hsub_pre av hav)
        unfold CircleStepHit
        rw [heq, circleStepHitFrom_append]
        right
        simp only [CircleStepHitFrom]
        have ht_none : execTable emptyTable pre q_sq25 = none := by
          rw [execTable_consistent H pre hcons_pre q_sq25, if_neg hnot]
        rw [ht_none]
        left
        have hread_abs25 : Read pre q_abs25 := (hbef q_abs25).mpr hbef_abs25_sq25
        have ht_abs25 : execTable emptyTable pre q_abs25 = some a25 := by
          rw [execTable_consistent H pre hcons_pre q_abs25, if_pos hread_abs25]
        have hcls : classify (execTable emptyTable pre) q_sq25 = .role25 a25 :=
          classify_role25 (execTable emptyTable pre) q_abs25 a25 ht_abs25
            (uniq_pre pre q_abs25 hsub_pre hread_abs25)
            (isRowAbsorbQuery_absorb s25 25 payload25)
        simp only [stepHit, hcls]
        exact Or.inl hfb1
      · -- E2 fires at the first read of `q_sq26`
        obtain ⟨pre, suf, heq, hnot, hbef⟩ := split_at_firstIdx H tr q_sq26 hcons h_sq26
        have hsub_pre : ∀ av ∈ pre, av ∈ tr := fun av hav => by rw [heq]; exact List.mem_append_left _ hav
        have hcons_pre : ∀ av ∈ pre, av.2 = H av.1 := fun av hav => hcons av (hsub_pre av hav)
        unfold CircleStepHit
        rw [heq, circleStepHitFrom_append]
        right
        simp only [CircleStepHitFrom]
        have ht_none : execTable emptyTable pre q_sq26 = none := by
          rw [execTable_consistent H pre hcons_pre q_sq26, if_neg hnot]
        rw [ht_none]
        left
        have hread_abs26 : Read pre q_abs26 := (hbef q_abs26).mpr hbef_abs26_sq26
        have hread_adv25 : Read pre q_adv25 := (hbef q_adv25).mpr hbef_adv25_sq26
        have hread_sq25 : Read pre q_sq25 := (hbef q_sq25).mpr h25_26
        have ht_abs26 : execTable emptyTable pre q_abs26 = some a26 := by
          rw [execTable_consistent H pre hcons_pre q_abs26, if_pos hread_abs26]
        have ht_adv25 : execTable emptyTable pre q_adv25 = some s26 := by
          rw [execTable_consistent H pre hcons_pre q_adv25, if_pos hread_adv25]
        have ht_sq25 : execTable emptyTable pre (squeeze (bytes a25)) = some b25 := by
          rw [execTable_consistent H pre hcons_pre q_sq25, if_pos hread_sq25]
        have hcls : classify (execTable emptyTable pre) q_sq26 = .role26 a25 :=
          classify_role26 (execTable emptyTable pre) q_abs26 a25 s26 a26 payload26 rfl
            ht_abs26 (uniq_pre pre q_abs26 hsub_pre hread_abs26)
            ht_adv25 (uniq_pre pre q_adv25 hsub_pre hread_adv25)
        simp only [stepHit, hcls, ht_sq25]
        exact ⟨hfb1, hcoinc.symm⟩
    · -- Order B: `q_sq26` is first read before `q_sq25`
      obtain ⟨pre1, suf1, heq1, hnot1, hbef1⟩ := split_at_firstIdx H tr q_sq26 hcons h_sq26
      have hsub_pre1 : ∀ av ∈ pre1, av ∈ tr := fun av hav => by rw [heq1]; exact List.mem_append_left _ hav
      have hcons_pre1 : ∀ av ∈ pre1, av.2 = H av.1 := fun av hav => hcons av (hsub_pre1 av hav)
      have hcons_suf1 : ∀ av ∈ suf1, av.2 = H av.1 := fun av hav =>
        hcons av (by rw [heq1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hav))
      have hnot_sq25_pre1 : ¬ Read pre1 q_sq25 := fun hr =>
        before_irrefl tr q_sq25 (before_trans tr ((hbef1 q_sq25).mp hr) h26_25)
      have hread_abs26_1 : Read pre1 q_abs26 := (hbef1 q_abs26).mpr hbef_abs26_sq26
      have hread_adv25_1 : Read pre1 q_adv25 := (hbef1 q_adv25).mpr hbef_adv25_sq26
      have ht1_abs26 : execTable emptyTable pre1 q_abs26 = some a26 := by
        rw [execTable_consistent H pre1 hcons_pre1 q_abs26, if_pos hread_abs26_1]
      have ht1_adv25 : execTable emptyTable pre1 q_adv25 = some s26 := by
        rw [execTable_consistent H pre1 hcons_pre1 q_adv25, if_pos hread_adv25_1]
      have ht1_sq26 : execTable emptyTable pre1 q_sq26 = none := by
        rw [execTable_consistent H pre1 hcons_pre1 q_sq26, if_neg hnot1]
      have ht1_sq25 : execTable emptyTable pre1 (squeeze (bytes a25)) = none := by
        rw [execTable_consistent H pre1 hcons_pre1 q_sq25, if_neg hnot_sq25_pre1]
      have hcls1 : classify (execTable emptyTable pre1) q_sq26 = .role26 a25 :=
        classify_role26 (execTable emptyTable pre1) q_abs26 a25 s26 a26 payload26 rfl
          ht1_abs26 (uniq_pre pre1 q_abs26 hsub_pre1 hread_abs26_1)
          ht1_adv25 (uniq_pre pre1 q_adv25 hsub_pre1 hread_adv25_1)
      unfold CircleStepHit
      rw [heq1, circleStepHitFrom_append]
      right
      simp only [CircleStepHitFrom, ht1_sq26]
      by_cases hfb0 : R0P.SemSource.circleSample1 b26 = R0P.SemSource.circleFallback0
      · left
        simp only [stepHit, hcls1, ht1_sq25]
        exact hfb0
      · right
        -- `(a25, circleSample1 b26)` is pushed onto `pending` and survives until `q_sq25`
        have hread_sq25_suf1 : Read suf1 q_sq25 := by
          have hmem := h_sq25
          rw [heq1, Read, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | h2 | h3
          · exact absurd h1 hnot_sq25_pre1
          · exact absurd h2 hsq_ne
          · exact h3
        obtain ⟨mid, suf2, heq2, hnot2, _⟩ := split_at_firstIdx H suf1 q_sq25 hcons_suf1 hread_sq25_suf1
        rw [heq2, circleStepHitFrom_append]
        right
        let pre2 := pre1 ++ (q_sq26, b26) :: mid
        have htr_pre2 : tr = pre2 ++ (q_sq25, b25) :: suf2 := by
          rw [heq1, heq2]
          simp only [pre2, List.append_assoc, List.cons_append, b25, b26]
        have hsub_pre2 : ∀ av ∈ pre2, av ∈ tr := fun av hav => by
          rw [htr_pre2]; exact List.mem_append_left _ hav
        have hcons_pre2 : ∀ av ∈ pre2, av.2 = H av.1 := fun av hav => hcons av (hsub_pre2 av hav)
        have hnot_sq25_pre2 : ¬ Read pre2 q_sq25 := by
          simp only [pre2, Read, List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
          exact ⟨hnot_sq25_pre1, hsq_ne, hnot2⟩
        have ht2_eq : execTable (put (execTable emptyTable pre1) q_sq26 b26) mid =
            execTable emptyTable pre2 := by
          rw [show pre2 = pre1 ++ (q_sq26, b26) :: mid from rfl, execTable_append]
          simp only [execTable, ht1_sq26]
        rw [ht2_eq]
        simp only [CircleStepHitFrom]
        have ht2_none : execTable emptyTable pre2 q_sq25 = none := by
          rw [execTable_consistent H pre2 hcons_pre2 q_sq25, if_neg hnot_sq25_pre2]
        rw [ht2_none]
        left
        have hread_abs25_2 : Read pre2 q_abs25 := by
          have hidx_sq25 : firstIdx q_sq25 tr = pre2.length := by
            rw [htr_pre2]
            exact firstIdx_append_eq_length pre2 suf2 q_sq25 b25 hnot_sq25_pre2
          by_contra hnot_abs
          have hge : pre2.length ≤ firstIdx q_abs25 tr := by
            rw [htr_pre2]
            exact length_le_firstIdx_append pre2 ((q_sq25, b25) :: suf2) q_abs25 hnot_abs
          have hlt := hbef_abs25_sq25.2
          omega
        have ht2_abs25 : execTable emptyTable pre2 q_abs25 = some a25 := by
          rw [execTable_consistent H pre2 hcons_pre2 q_abs25, if_pos hread_abs25_2]
        have hcls2 : classify (execTable emptyTable pre2) q_sq25 = .role25 a25 :=
          classify_role25 (execTable emptyTable pre2) q_abs25 a25 ht2_abs25
            (uniq_pre pre2 q_abs25 hsub_pre2 hread_abs25_2)
            (isRowAbsorbQuery_absorb s25 25 payload25)
        have hmem_pend : (a25, R0P.SemSource.circleSample1 b26) ∈
            execPending (put (execTable emptyTable pre1) q_sq26 b26)
              (stepNextPending (execTable emptyTable pre1) (execPending emptyTable [] pre1) q_sq26 b26) mid := by
          apply pending_preserved _ _ mid a25 (R0P.SemSource.circleSample1 b26) _ hnot2
          simp only [stepNextPending, hcls1, ht1_sq25]
          exact List.mem_cons_self ..
        simp only [stepHit, hcls2]
        exact Or.inr ⟨(a25, R0P.SemSource.circleSample1 b26), hmem_pend, rfl, hcoinc⟩

/-! ### 4. Connecting `verifyI D (rustInput d c)` to the five reads -/

private theorem baseMsgs_erase_early (b : Bytes) (parsed : Parsed)
    (hb : Messages.ParseFact_rowBounds b parsed) (i : Nat) (lo : 0 < i) (hi : i < 33) :
    LiteralTranscript.erase (Messages.baseMsgs b parsed i) =
      .payload ⟨rowBytes (storedView b parsed) i, hb i lo hi⟩ := by
  simp only [Messages.baseMsgs, if_neg (by omega : i ≠ 0), if_pos hi]
  have hm : Messages.bounded (rowBytes (storedView b parsed) i) =
      ⟨rowBytes (storedView b parsed) i, hb i lo hi⟩ :=
    Subtype.ext (Messages.bounded_exact _ (hb i lo hi))
  rw [hm]
  split_ifs <;> rfl

theorem modelPrefix_state_eq_causalState (D : LiteralByteProtocol.Decoder)
    (d : Input) (c : EntryContext) (H : Bytes → State) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed (callerImage d c).stored = some parsed)
    (n : Nat) (hn : n ≤ 31) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
        (modelPrefix D H (rustInput d c) n) =
      Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed n := by
  have hb := Messages.parsed_row_bounds _ _ hp
  have hstmt : (rustInput d c).statement = (callerImage d c).statement := rfl
  have hstored : (rustInput d c).stored = (callerImage d c).stored := rfl
  have hproof : (rustInput d c).proof = Messages.baseMsgs (callerImage d c).stored parsed := by
    simp [rustInput, ManySpend.RplPrem.toInput, pubOf, rustParser, hp]
  induction n with
  | zero => rfl
  | succ k ih =>
    have hmsgk : (AspisR33.pr D).msg (rustInput d c).stored (rustInput d c).proof k
        (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H (rustInput d c).statement
          (rustInput d c).proof k) = Messages.baseMsgs (callerImage d c).stored parsed k := by
      rw [AspisR33.message_off33 D _ _ _ k _ (by omega), hproof]
    have hrow_val : (eval H (rowProgram D H (rustInput d c) k)).2 =
        Messages.causalStep H (callerImage d c).statement (callerImage d c).stored parsed k
          (UnifiedSampler.stateOf SelectedTranscriptParams.params
            (modelPrefix D H (rustInput d c) k)) := by
      change (eval H (LiteralByteSampler.samp k _ _).toProgram).2 = _
      rw [← Operations.row_eq, hmsgk]
      by_cases hk0 : k = 0
      · subst k
        have hst0 : (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H
            (rustInput d c).statement (rustInput d c).proof 0).statement =
            (callerImage d c).statement := by
          simp [AspisR33.transcriptR33, hstmt]
        simp [Operations.row, Operations.p, Messages.baseMsgs, LiteralTranscript.erase,
          Operations.plain, eval, Messages.causalStep, step, hst0]
      · have he := baseMsgs_erase_early (callerImage d c).stored parsed hb k (by omega) (by omega)
        cases k with
        | zero => contradiction
        | succ j =>
          simp only [Operations.row, Operations.p, he]
          by_cases h26 : j + 1 = 26
          · simp [h26, eval, Messages.causalStep, Operations.plain, step,
              AspisR33.transcript_statement, hstmt, modelPrefix, LiteralTranscript.erasePrefix]
          · simp [h26, show j + 1 ≠ 31 by omega, eval, Messages.causalStep, Operations.plain,
              step, modelPrefix, LiteralTranscript.erasePrefix]
    change UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix ((AspisR33.transcriptR33 _ _ H _ _ k).ext _ _)) = _
    rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
    change (eval H (rowProgram D H (rustInput d c) k)).2.2 = _
    rw [hrow_val, ih (by omega)]
    rfl

theorem rustInput_row25_row26_reads (D : LiteralByteProtocol.Decoder)
    (d : Input) (c : EntryContext) (H : Bytes → State) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed (callerImage d c).stored = some parsed) :
    let pub := (callerImage d c).statement
    let b := (callerImage d c).stored
    let s25 := Messages.causalState H pub b parsed 25
    let payload25 := rowBytes (storedView b parsed) 25
    let payload26 := rowBytes (storedView b parsed) 26
    let q_abs25 := RawTranscriptFrameBytes.absorb s25 25 payload25
    let a25 := H q_abs25
    let q_sq25 := squeeze (bytes a25)
    let q_adv25 := advance (bytes a25)
    let s26 := H q_adv25
    let q_abs26 := RawTranscriptFrameBytes.absorb s26 26 payload26
    let a26 := H q_abs26
    let q_sq26 := squeeze (bytes a26)
    let log := (progRun H (verifyI D (rustInput d c))).2
    Read log q_abs25 ∧ Read log q_sq25 ∧ Read log q_adv25 ∧ Read log q_abs26 ∧ Read log q_sq26 := by
  intro pub b s25 payload25 payload26 q_abs25 a25 q_sq25 q_adv25 s26 q_abs26 a26 q_sq26 log
  have hb := Messages.parsed_row_bounds _ _ hp
  have hproof : (rustInput d c).proof = Messages.baseMsgs b parsed := by
    simp [rustInput, ManySpend.RplPrem.toInput, pubOf, rustParser, hp, b]
  have hlog : log = verifierLog D H (rustInput d c) := by
    unfold log verifyI verifierLog
    exact congrArg Prod.snd (progRun_toHC H _)
  have hs25 : UnifiedSampler.stateOf SelectedTranscriptParams.params
      (modelPrefix D H (rustInput d c) 25) = s25 :=
    modelPrefix_state_eq_causalState D d c H parsed hp 25 (by omega)
  have hs26_raw : UnifiedSampler.stateOf SelectedTranscriptParams.params
      (modelPrefix D H (rustInput d c) 26) = Messages.causalState H pub b parsed 26 :=
    modelPrefix_state_eq_causalState D d c H parsed hp 26 (by omega)
  have hs26_eq : Messages.causalState H pub b parsed 26 = s26 := by
    change (Messages.causalStep H pub b parsed 25 s25).2 = s26
    simp only [Messages.causalStep, step, show (25 : Nat) ≠ 0 by omega,
      show (25 : Nat) ≠ 26 by omega, ite_false]
    rfl
  have hs26 : UnifiedSampler.stateOf SelectedTranscriptParams.params
      (modelPrefix D H (rustInput d c) 26) = s26 := hs26_raw.trans hs26_eq
  have hrow25_eq : (eval H (rowProgram D H (rustInput d c) 25)).1.map Prod.fst =
      [q_abs25, q_sq25, q_adv25] := by
    have he25 := baseMsgs_erase_early b parsed hb 25 (by omega) (by omega)
    have hmsg25 : (AspisR33.pr D).msg (rustInput d c).stored (rustInput d c).proof 25
        (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H (rustInput d c).statement
          (rustInput d c).proof 25) = Messages.baseMsgs b parsed 25 := by
      rw [AspisR33.message_off33 D _ _ _ 25 _ (by omega), hproof]
    change (eval H (LiteralByteSampler.samp 25 _ _).toProgram).1.map Prod.fst = _
    rw [← Operations.row_eq, hmsg25]
    simp only [Operations.row, Operations.p, he25, Operations.plain, eval, List.map_cons,
      List.map_nil, show (25 : Nat) ≠ 26 by omega, show (25 : Nat) ≠ 31 by omega, ite_false]
    have hs25' : UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H
          (rustInput d c).statement (rustInput d c).proof 25)) = s25 := hs25
    rw [hs25']
  have hrow26_eq : ∃ r3 r4, (eval H (rowProgram D H (rustInput d c) 26)).1.map Prod.fst =
      [q_abs26, q_sq26, r3, r4] := by
    have he26 := baseMsgs_erase_early b parsed hb 26 (by omega) (by omega)
    have hmsg26 : (AspisR33.pr D).msg (rustInput d c).stored (rustInput d c).proof 26
        (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H (rustInput d c).statement
          (rustInput d c).proof 26) = Messages.baseMsgs b parsed 26 := by
      rw [AspisR33.message_off33 D _ _ _ 26 _ (by omega), hproof]
    change ∃ r3 r4, (eval H (LiteralByteSampler.samp 26 _ _).toProgram).1.map Prod.fst = _
    rw [← Operations.row_eq, hmsg26]
    simp only [Operations.row, Operations.p, he26, eval, List.map_cons, List.map_nil, ite_true]
    have hs26' : UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) (rustInput d c).stored H
          (rustInput d c).statement (rustInput d c).proof 26)) = s26 := hs26
    rw [hs26']
    exact ⟨_, _, rfl⟩
  have hr25 : ∀ q ∈ [q_abs25, q_sq25, q_adv25], Read log q := by
    intro q hq
    rw [hlog]
    exact model_row_read D H (rustInput d c) 25 (by omega) q (by rw [hrow25_eq]; exact hq)
  have hr26 : ∀ q ∈ [q_abs26, q_sq26], Read log q := by
    obtain ⟨r3, r4, h26⟩ := hrow26_eq
    intro q hq
    rw [hlog]
    apply model_row_read D H (rustInput d c) 26 (by omega) q
    rw [h26]
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact List.mem_cons_self ..
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · cases hq''
  exact ⟨hr25 q_abs25 (by simp), hr25 q_sq25 (by simp), hr25 q_adv25 (by simp),
    hr26 q_abs26 (by simp), hr26 q_sq26 (by simp)⟩

/-! ### 5. Top deterministic containment theorems -/

theorem circlePointsCoincide_cover
    (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext)
    (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ av ∈ tr, av.2 = H av.1)
    (hQ : firstReads emptyTable tr ≤ Q)
    (hsub : ∀ av ∈ (progRun H (verifyI D (rustInput d c))).2, av ∈ tr)
    (hcoinc : circlePointsCoincideCtx d c H) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q (tr, ()) ∨
    CircleStepHit tr := by
  obtain ⟨parsed, hp, heq⟩ := hcoinc
  have hreads := rustInput_row25_row26_reads D d c H parsed hp
  dsimp only at hreads
  have lift : ∀ q, Read (progRun H (verifyI D (rustInput d c))).2 q → Read tr q := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨av, hav, rfl⟩
    exact List.mem_map.mpr ⟨av, hsub av hav, rfl⟩
  have h_s26 : Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 26 =
      H (advance (bytes (H (RawTranscriptFrameBytes.absorb
        (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25) 25
        (rowBytes (storedView (callerImage d c).stored parsed) 25))))) := by
    change (Messages.causalStep H (callerImage d c).statement (callerImage d c).stored parsed 25
      (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25)).2 = _
    simp only [Messages.causalStep, step, show (25 : Nat) ≠ 0 by omega,
      show (25 : Nat) ≠ 26 by omega, ite_false]
  have hcoinc' : R0P.SemSource.circleSample0
        (H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
          (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25) 25
          (rowBytes (storedView (callerImage d c).stored parsed) 25)))))) =
      R0P.SemSource.circleSample1
        (H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb
            (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25) 25
            (rowBytes (storedView (callerImage d c).stored parsed) 25)))))) 26
          (rowBytes (storedView (callerImage d c).stored parsed) 26)))))) := by
    have h25 : Messages.causalBlock H (callerImage d c).statement (callerImage d c).stored parsed 25 =
        H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
          (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25) 25
          (rowBytes (storedView (callerImage d c).stored parsed) 25))))) := rfl
    have h26 : Messages.causalBlock H (callerImage d c).statement (callerImage d c).stored parsed 26 =
        H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb
          (H (advance (bytes (H (RawTranscriptFrameBytes.absorb
            (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25) 25
            (rowBytes (storedView (callerImage d c).stored parsed) 25)))))) 26
          (rowBytes (storedView (callerImage d c).stored parsed) 26))))) := by
      unfold Messages.causalBlock
      rw [h_s26]
      rfl
    rw [h25, h26] at heq
    exact heq
  exact circleStepHit_of_five_reads H tr Q hcons hQ
    (Messages.causalState H (callerImage d c).statement (callerImage d c).stored parsed 25)
    (rowBytes (storedView (callerImage d c).stored parsed) 25)
    (rowBytes (storedView (callerImage d c).stored parsed) 26)
    (lift _ hreads.1) (lift _ hreads.2.1) (lift _ hreads.2.2.1)
    (lift _ hreads.2.2.2.1) (lift _ hreads.2.2.2.2) hcoinc'

theorem firstReads_le_length (t : Table Bytes State) (tr : List (Bytes × State)) :
    firstReads t tr ≤ tr.length := by
  induction tr generalizing t with
  | nil => simp [firstReads]
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    simp only [firstReads, List.length_cons]
    split_ifs
    · have := ih (put t q a); omega
    · have := ih (put t q a); omega

theorem circlePointsCoincide_cover_len
    (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext)
    (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ av ∈ tr, av.2 = H av.1)
    (hlen : tr.length ≤ Q)
    (hsub : ∀ av ∈ (progRun H (verifyI D (rustInput d c))).2, av ∈ tr)
    (hcoinc : circlePointsCoincideCtx d c H) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q (tr, ()) ∨
    CircleStepHit tr :=
  circlePointsCoincide_cover D d c H tr Q hcons
    ((firstReads_le_length emptyTable tr).trans hlen) hsub hcoinc

#check @circlePointsCoincide_cover
#print axioms circlePointsCoincide_cover
#check @circlePointsCoincide_cover_len
#print axioms circlePointsCoincide_cover_len

end AspisRRRustMass
end
