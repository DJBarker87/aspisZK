import AspisRR196_193Prefix

/-! Round 193, item 2 (statement on `genN`): the adversary's view up to the start
of honest call `m` does not depend on the tape coordinate `m` (nor on any later
coordinate). For any oracle, campaign `C`, decoder and two tapes agreeing below
`m`, the log and origin lists of `genN` have a common prefix `L`/`O` ending at
the start of call `m`'s sampler segment (when `m < n`), and the blocks before it
(adversary reads, calls `0 .. m-1` with their histories and call records) agree.
In particular `tape' = Function.update tape m s` gives the same view for every
`s`. Deterministic, per oracle; the product/marginal law of the tape is the next
statement and is not proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

theorem before_call : ∀ (bs : List Blk) (m : Nat), m < (bs.filter Blk.isCall).length →
    ∃ S CL v post, bs = before m bs ++ Blk.call S CL v :: post := by
  intro bs
  induction bs with
  | nil => intro m h; simp at h
  | cons b bs ih =>
    intro m h
    cases b with
    | adv L =>
      simp only [List.filter_cons, Blk.isCall, Bool.false_eq_true, ite_false] at h
      obtain ⟨S, CL, v, post, e⟩ := ih m h
      exact ⟨S, CL, v, post, by simp only [before, List.cons_append]; rw [← e]⟩
    | call S CL v =>
      cases m with
      | zero => exact ⟨S, CL, v, bs, by simp [before]⟩
      | succ m =>
        simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons] at h
        obtain ⟨S', CL', v', post, e⟩ := ih m (by omega)
        exact ⟨S', CL', v', post, by simp only [before, List.cons_append]; rw [← e]⟩

theorem before_count : ∀ (bs : List Blk) (m : Nat), m < (bs.filter Blk.isCall).length →
    ((before m bs).filter Blk.isCall).length = m := by
  intro bs
  induction bs with
  | nil => intro m h; simp at h
  | cons b bs ih =>
    intro m h
    cases b with
    | adv L =>
      simp only [List.filter_cons, Blk.isCall, Bool.false_eq_true, ite_false] at h
      simp only [before, List.filter_cons, Blk.isCall, Bool.false_eq_true, ite_false]
      exact ih m h
    | call S CL v =>
      cases m with
      | zero => simp [before]
      | succ m =>
        simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons] at h
        simp only [before, List.filter_cons, Blk.isCall, ite_true, List.length_cons]
        rw [ih m (by omega)]

theorem seed_independent_blocks {n : Nat} (tape tape' : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (m : Nat)
    (agree : ∀ j, j < m → tape j = tape' j) :
    ∃ (bs bs' : List Blk) (V V' : List (Bytes × State)),
      (run H (genN tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genN tape' C D)).1 = bs'.flatMap Blk.log ++ V' ∧
      (run H (genN tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (run H (genN tape' C D)).2.2.1 =
        bs'.flatMap Blk.orig ++ List.replicate V'.length VisitTrace.Origin.verifier ∧
      (bs.filter Blk.isCall).length = n ∧ (bs'.filter Blk.isCall).length = n ∧
      List.Forall₂ BlkEq (before m bs) (before m bs') ∧
      (m < n →
        (∃ S CL v post, bs = before m bs ++ Blk.call S CL v :: post ∧
          S = (eval H (sampleN tape m 0)).1) ∧
        (∃ S CL v post, bs' = before m bs' ++ Blk.call S CL v :: post ∧
          S = (eval H (sampleN tape' m 0)).1)) := by
  obtain ⟨bs, bs', F, F', agr⟩ := prefix_agree tape tape' H m agree C 0 0 [] [] 0
    Round168.Fixed.initial rfl (Nat.zero_le _)
  rw [Nat.sub_zero] at agr
  obtain ⟨l, o, v, cnt, g⟩ := F
  obtain ⟨l', o', v', cnt', g'⟩ := F'
  obtain ⟨e1, e2, _⟩ := run_experiment_full D H
    (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  obtain ⟨e1', e2', _⟩ := run_experiment_full D H
    (VisitTrace.game (sampleN tape') (callCodeN tape') Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  refine ⟨bs, bs', verLog D H (GR tape H (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial).2.1,
    verLog D H (GR tape' H (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial).2.1,
    ?_, ?_, ?_, ?_, cnt, cnt', agr, ?_⟩
  · unfold genN; rw [e1]; exact congrArg (· ++ _) l
  · unfold genN; rw [e1']; exact congrArg (· ++ _) l'
  · unfold genN; rw [e2]; exact congrArg (· ++ _) o
  · unfold genN; rw [e2']; exact congrArg (· ++ _) o'
  · intro lt
    refine ⟨?_, ?_⟩
    · obtain ⟨S, CL, w, post, e⟩ := before_call bs m (by rw [cnt]; exact lt)
      refine ⟨S, CL, w, post, e, ?_⟩
      have g2 := g
      rw [e] at g2
      have h1 := (good_split tape H _ _ S CL w 0 g2).1
      rw [before_count bs m (by rw [cnt]; exact lt), Nat.zero_add] at h1
      exact h1
    · obtain ⟨S, CL, w, post, e⟩ := before_call bs' m (by rw [cnt']; exact lt)
      refine ⟨S, CL, w, post, e, ?_⟩
      have g2 := g'
      rw [e] at g2
      have h1 := (good_split tape' H _ _ S CL w 0 g2).1
      rw [before_count bs' m (by rw [cnt']; exact lt), Nat.zero_add] at h1
      exact h1

/-- The view up to the start of call `m`: a common log prefix `L` with origins `O`;
for `m < n` it ends where call `m`'s sampler segment begins. -/
theorem seed_independent_view {n : Nat} (tape tape' : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (m : Nat)
    (agree : ∀ j, j < m → tape j = tape' j) :
    ∃ (L R R' : List (Bytes × State)) (O OR OR' : List VisitTrace.Origin),
      (run H (genN tape C D)).1 = L ++ R ∧ (run H (genN tape' C D)).1 = L ++ R' ∧
      (run H (genN tape C D)).2.2.1 = O ++ OR ∧ (run H (genN tape' C D)).2.2.1 = O ++ OR' ∧
      O.length = L.length ∧
      (m < n →
        (∃ R2, R = (eval H (sampleN tape m 0)).1 ++ R2) ∧
        (∃ R2, R' = (eval H (sampleN tape' m 0)).1 ++ R2)) := by
  obtain ⟨bs, bs', V, V', l, l', o, o', cnt, cnt', agr, hm⟩ :=
    seed_independent_blocks tape tape' C D H m agree
  obtain ⟨r, er⟩ := before_prefix m bs
  obtain ⟨r', er'⟩ := before_prefix m bs'
  obtain ⟨f1, f2⟩ := forall2_flat agr
  have lenO : ((before m bs).flatMap Blk.orig).length = ((before m bs).flatMap Blk.log).length :=
    flat_orig_length _
  refine ⟨(before m bs).flatMap Blk.log, r.flatMap Blk.log ++ V, r'.flatMap Blk.log ++ V',
    (before m bs).flatMap Blk.orig,
    r.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier,
    r'.flatMap Blk.orig ++ List.replicate V'.length VisitTrace.Origin.verifier, ?_, ?_, ?_, ?_, lenO, ?_⟩
  · rw [l]; conv_lhs => rw [er]
    simp [List.flatMap_append]
  · rw [l', f1]; conv_lhs => rw [er']
    simp [List.flatMap_append]
  · rw [o]; conv_lhs => rw [er]
    simp [List.flatMap_append]
  · rw [o', f2]; conv_lhs => rw [er']
    simp [List.flatMap_append]
  · intro lt
    obtain ⟨⟨S, CL, w, post, e, hS⟩, ⟨S', CL', w', post', e', hS'⟩⟩ := hm lt
    have a1 : r = Blk.call S CL w :: post := List.append_cancel_left (er.symm.trans e)
    have a2 : r' = Blk.call S' CL' w' :: post' := List.append_cancel_left (er'.symm.trans e')
    refine ⟨⟨CL ++ post.flatMap Blk.log ++ V, ?_⟩, ⟨CL' ++ post'.flatMap Blk.log ++ V', ?_⟩⟩
    · rw [a1, ← hS]; simp [Blk.log]
    · rw [a2, ← hS']; simp [Blk.log]

#print axioms before_call
#print axioms before_count
#print axioms seed_independent_blocks
#print axioms seed_independent_view
end AspisRR.Round196
end
