import AspisRRKS3Weight
import AspisCollisionFailureBound
import AspisRR190Single
import AspisR33ChargePrefix

/-! RR-KS round 3, step 2 of the white-box campaign: transport of the per-proof exceptional
events to the ONE campaign log.

For the `i`-th prefix prover `pre i` the per-proof proof (`AspisRefine.Collision.union_at`) bounds
the extraction failure of the `i`-th run, oracle by oracle, by `indicator (bad40 ..) + 2^-126`,
where `bad40` is the binary collision event at `Q + 1111` or the prefix classifier hit.  Both
events are events of a PREFIX of the campaign log:

* the collision event is `hitsBad` on the recorded two-pass log, which is the single-pass log
  followed by a verbatim repeat of the verifier segment; a repeated segment adds no fresh read;
* the classifier hit is `hitsChain3` on the replay of the charged program, which is a prefix of
  the single-pass log;
* the single-pass log of the `i`-th submission is a prefix of the campaign log.

Completed events survive extension of the log, so the union over the submissions is contained in
one event on the campaign log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open AspisRR.RoundKS2
attribute [local instance] Classical.propDecidable

/-! ## Generic trace lemmas -/

section Generic
variable {I A X M C Y : Type} [DecidableEq I] [Inhabited A]

theorem bfollow_append3 (g : Y → List A → C) (pre tail : List (I × A))
    (own : BS I A Y) (pend : List (I × Option A)) (t : Table I A) (out : C)
    (h : bfollow g pre own pend t = some out) :
    bfollow g (pre ++ tail) own pend t = some out := by
  induction pre generalizing own pend t with
  | nil =>
      change finished g (pushSpawns own pend).1 (pushSpawns own pend).2 = some out at h
      cases tail with
      | nil => exact h
      | cons cell rest => simpa only [List.nil_append, bfollow, h] using h
  | cons cell rest ih =>
      rcases cell with ⟨a,v⟩
      cases hf : finished g (pushSpawns own pend).1 (pushSpawns own pend).2 with
      | some c => simpa only [List.cons_append, bfollow, hf] using h
      | none =>
          simp only [List.cons_append, bfollow, hf] at h ⊢
          split_ifs at h ⊢ <;> first | contradiction | exact ih _ _ _ h

/-- A completed causal chain survives extension of the log. -/
theorem hitsChain3_append3 (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (t : Table I A) (pre tail : List (I × A)) :
    hitsChain3 dec bad t pre → hitsChain3 dec bad t (pre ++ tail) := by
  induction pre generalizing t with
  | nil => exact False.elim
  | cons cell rest ih =>
      rcases cell with ⟨a,v⟩
      rintro (⟨fresh,own,pend,g,p,m,c,hd,hf,hb⟩ | later)
      · exact Or.inl ⟨fresh,own,pend,g,p,m,c,hd,
          bfollow_append3 g ((a,v)::rest) tail own pend t (p,m,c) hf,hb⟩
      · exact Or.inr (ih (put t a v) later)

theorem hitsBad_false_of_defined (bad : I → Table I A → A → Prop) :
    ∀ (s : List (I × A)) (t : Table I A), (∀ c ∈ s, t c.1 ≠ none) → ¬ hitsBad bad t s := by
  intro s
  induction s with
  | nil => intro t _ h; exact h
  | cons q rest ih =>
      obtain ⟨i, v⟩ := q
      intro t ht h
      simp only [hitsBad] at h
      rcases h with ⟨hnone, _⟩ | hrest
      · exact ht (i, v) (by simp) hnone
      · refine ih (put t i v) ?_ hrest
        intro c hc
        have h1 := ht c (List.mem_cons_of_mem _ hc)
        simp only [put]
        split_ifs
        · simp
        · exact h1

/-- A suffix that only repeats addresses of the prefix contributes no fresh bad read. -/
theorem hitsBad_of_append_repeat (bad : I → Table I A → A → Prop) :
    ∀ (a : List (I × A)) (t : Table I A) (s : List (I × A)),
      (∀ c ∈ s, c.1 ∈ a.map Prod.fst ∨ t c.1 ≠ none) →
      hitsBad bad t (a ++ s) → hitsBad bad t a := by
  intro a
  induction a with
  | nil =>
      intro t s hs h
      exfalso
      refine hitsBad_false_of_defined bad s t ?_ h
      intro c hc
      rcases hs c hc with hm | hn
      · simp at hm
      · exact hn
  | cons q rest ih =>
      obtain ⟨i, v⟩ := q
      intro t s hs h
      simp only [List.cons_append, hitsBad] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl h1
      · refine Or.inr (ih (put t i v) s ?_ h2)
        intro c hc
        rcases hs c hc with hm | hn
        · simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with hm | hm
          · right
            simp only [put, hm, if_true]
            simp
          · exact Or.inl hm
        · right
          simp only [put]
          split_ifs
          · simp
          · exact hn

theorem hitsBad_dup (bad : I → Table I A → A → Prop) (t : Table I A)
    (X V : List (I × A)) : hitsBad bad t (X ++ V ++ V) → hitsBad bad t (X ++ V) := by
  intro h
  refine hitsBad_of_append_repeat bad (X ++ V) t V ?_ h
  intro c hc
  left
  exact List.mem_map.mpr ⟨c, List.mem_append_right _ hc, rfl⟩

end Generic

/-! ## Structure of the campaign log -/

/-- The single-pass log of the `i`-th submission is a prefix of the campaign log. -/
theorem camp_prefix_orig (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (i : Nat), i < n →
      ∃ tail, (eval H (camp D d A n L h)).1 =
        (eval H (AspisR33.HitMass.original D d (pre D d A i L h))).1 ++ tail := by
  intro n
  induction n with
  | zero => intro L h i hi; omega
  | succ n ih =>
      intro L h i hi
      cases i with
      | zero =>
          exact ⟨_, camp_log_succ D d A H n L h⟩
      | succ i =>
          have hn : i < n := by omega
          obtain ⟨t, ht⟩ := ih (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1)
            (h ++ [(eval H (AspisR33.HitMass.original D d (A L h))).2]) i hn
          refine ⟨t, ?_⟩
          rw [camp_log_succ, ht]
          simp only [pre, original_bind, OracleProgramRecording.eval_record, List.append_assoc]

/-- Every prefix prover's own log is within a budget on the whole campaign log. -/
theorem pre_budget (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N)
    (i : Nat) (hi : i < k) :
    ∀ H : Bytes → State, (eval H (pre D AspisR33.dV_aspisR33 A i [] [])).1.length ≤ N := by
  intro H
  obtain ⟨t, ht⟩ := camp_prefix D AspisR33.dV_aspisR33 A H k [] [] i hi
  have := hbudget H
  rw [ht, List.length_append] at this
  exact le_trans (Nat.le_add_right _ _) this

/-- The charged program's log is a prefix of the single-pass log. -/
theorem charged_prefix_original (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    ∃ tail, (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 =
      (eval H (AspisR33.ChargePrefix.charged D P)).1 ++ tail := by
  have e : (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (canon P))).1 =
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 :=
    by rw [AspisRR.Round190.original_canon33 D P H]
  rw [← e]
  rw [AspisR33.HitMass.original_eval, AspisR33.HitMass.verifier,
    AspisR33.Decision.verifier, eval_bind, AspisR33.ChargePrefix.charged_eval,
    AspisR33.ChargePrefix.base_trace, AspisR33.Starts.verifier, eval_bind]
  simp only [eval, List.append_nil, List.append_assoc]
  exact ⟨_, rfl⟩

/-! ## Transport of the per-proof events -/

/-- The collision event of the `i`-th recorded two-pass run, at budget `N + 1111`, is the
collision event of the campaign log at the same budget. -/
theorem collision_transport (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (H : Bytes → State) (i : Nat) (hi : i < k) :
    RecordedBinaryExperimentBin.binaryCollision (N+1111)
        (eval H (AspisR33.exp D (pre D AspisR33.dV_aspisR33 A i [] []))) →
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111)
        (eval H (camp D AspisR33.dV_aspisR33 A k [] [])) := by
  intro hc
  set P := pre D AspisR33.dV_aspisR33 A i [] [] with hP
  have hc0 : hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (N+1111)) emptyTable
      (eval H (AspisR33.exp D P)).1 := hc
  have hlog := AspisRR.Round190.exp_log D P H
  have hcan := AspisRR.Round190.hitmass_verifier_canon D AspisR33.dV_aspisR33 (eval H P).2
  rw [hcan] at hlog
  rw [AspisR33.HitMass.original_eval] at hlog
  have hc' : hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (N+1111)) emptyTable
      ((eval H P).1 ++ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1
        ++ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1) := by
    rw [← hlog]
    exact hc0
  have hc'' := hitsBad_dup _ _ _ _ hc'
  obtain ⟨t, ht⟩ := camp_prefix_orig D AspisR33.dV_aspisR33 A H k [] [] i hi
  rw [AspisR33.HitMass.original_eval] at ht
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (N+1111)) emptyTable
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1
  rw [ht]
  exact TraceAppend.hitsBad_of_prefix _ _ _ _ hc''

/-- The classifier-hit event of the `i`-th run is the classifier-hit event of the campaign log. -/
theorem hit_transport (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (H : Bytes → State) (i : Nat) (hi : i < k) :
    AspisR33.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS) D
        (pre D AspisR33.dV_aspisR33 A i [] [])
        (eval H (AspisR33.exp D (pre D AspisR33.dV_aspisR33 A i [] []))) →
      hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1 := by
  intro hh
  set P := pre D AspisR33.dV_aspisR33 A i [] [] with hP
  have hrec : AspisR33.HitMass.recovered D P (eval H (AspisR33.exp D P)) =
      eval H (AspisR33.ChargePrefix.charged D P) :=
    AspisR33.HitMass.recovered_eval D AspisR33.dV_aspisR33 P H
  unfold AspisR33.HitMass.prefixHit at hh
  rw [hrec] at hh
  obtain ⟨t1, ht1⟩ := charged_prefix_original D P H
  obtain ⟨t2, ht2⟩ := camp_prefix_orig D AspisR33.dV_aspisR33 A H k [] [] i hi
  have h1 := hitsChain3_append3 _ _ _ _ t1 hh
  rw [← ht1] at h1
  have h2 := hitsChain3_append3 _ _ _ _ t2 h1
  rw [← ht2] at h2
  exact h2

#print axioms bfollow_append3
#print axioms hitsChain3_append3
#print axioms hitsBad_false_of_defined
#print axioms hitsBad_of_append_repeat
#print axioms hitsBad_dup
#print axioms camp_prefix_orig
#print axioms pre_budget
#print axioms charged_prefix_original
#print axioms collision_transport
#print axioms hit_transport
end AspisRR.RoundKS3
end
