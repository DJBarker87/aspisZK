import AspisRR27PrefixLocalization
import AspisRR26OperationalSimulatorMass

/-! Simulator-origin starts reach the SAME recorded invocation, prior table,
call prefix and complete later suffix. No localization callback is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.KSSelectedScan
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O R X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- Analysis event on call completions; no query or causal mark is added. -/
def VisitEvent (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) : Trace Tape O → List (Bytes × State) → Prop
  | .done _, _ => False
  | .ask _ a next, after => VisitEvent dec bad H (next (H a)) after
  | .visit _ h r next, after =>
      PrefixHit dec bad h.table r.log ((eval H (erase next)).1 ++ after) ∨
        VisitEvent dec bad H next after

theorem visitEvent_iff (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) (after : List (Bytes × State)) :
    VisitEvent dec bad H P after ↔ ∃ v ∈ (run H P).2.2.2,
      PrefixHit dec bad v.history.table v.call.log (v.after ++ after) := by
  induction P with
  | done o => simp [VisitEvent, run]
  | ask origin a next ih => exact ih (H a)
  | visit x h r next ih =>
      simp only [VisitEvent, run, List.mem_cons, exists_eq_or_imp, ← ih]
      rw [← congrArg Prod.fst (run_projection H next)]

theorem visitEvent_lift_seq (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (origin : Origin) (P : Program Bytes State O)
    (k : O → Trace Tape R) (after : List (Bytes × State)) :
    VisitEvent dec bad H (seq (lift origin P) k) after ↔
      VisitEvent dec bad H (k (eval H P).2) after := by
  induction P with
  | done o => rfl
  | ask a next ih => exact ih (H a)

theorem visitEvent_seq (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
    (after : List (Bytes × State)) :
    VisitEvent dec bad H (seq P k) after ↔
      VisitEvent dec bad H P ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
      VisitEvent dec bad H (k (eval H (erase P)).2) after := by
  induction P with
  | done o => simp [VisitEvent, seq, erase, eval]
  | ask origin a next ih => exact ih (H a)
  | visit x h r next ih =>
      simp only [VisitEvent, seq, erase, erase_seq, eval_bind, List.append_assoc]
      rw [ih]
      tauto

theorem localize_invoke (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (s : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
    (k : Reply → History → Trace Tape O) (after : List (Bytes × State))
    (tail : ∀ reply hh, TableAgrees H hh.table →
      OriginHit .simulator dec bad H (k reply hh) hh.table after →
        VisitEvent dec bad H (k reply hh) after) :
    OriginHit .simulator dec bad H (invoke (code s) x h k) h.table after →
      VisitEvent dec bad H (invoke (code s) x h k) after := by
  unfold invoke
  rw [originHit_seq, originHit_lift, erase_lift, visitEvent_lift_seq]
  have good := track_agrees H (code s x h) h agree
  have logged := (provider.2 s x h H).1
  rw [complete_agrees H h.table agree] at logged
  simp only [track_eval] at good ⊢
  simp only [VisitEvent, erase]
  rintro (⟨_,head⟩ | next)
  · left
    simpa only [logged] using head
  · right
    exact tail _ _ good next

theorem localize_game (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table)
    (after : List (Bytes × State)) :
    OriginHit .simulator dec bad H (game sample code nc pc adv j xs hs q h) h.table after →
      VisitEvent dec bad H (game sample code nc pc adv j xs hs q h) after := by
  induction adv generalizing j xs hs q h with
  | output f => exact False.elim
  | hash a k ih =>
      simp only [game, OriginHit, erase, eval, mark, AspisRR.MarkedMass.Hit,
        List.cons_append, choose, reduceCtorEq, decide_false, Bool.false_eq_true,
        false_and, false_or, VisitEvent]
      exact ih (H a) j xs hs (q+1) _ (agrees_put H h.table agree a)
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · rw [game, if_pos rel]
        apply localize_invoke dec bad H n c code provider (pc j) x h agree
        intro reply hh good
        exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
      · rw [game, if_neg rel]
        exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
      rw [game, originHit_seq, originHit_lift, erase_lift, visitEvent_lift_seq]
      simp only [reduceCtorEq, false_and, false_or]
      have good := track_agrees H (sample i (nc j)) h agree
      simp only [track_eval] at good ⊢
      apply localize_invoke dec bad H n c code provider (pc j) _ _ good
      intro reply hh good'
      exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'

/-- No premise about the classifier or its final transcript is required.
It may be chosen AFTER this whole execution, since no budget uses that choice. -/
theorem operational_simulator_localization (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    OriginHit .simulator dec bad H P emptyTable [] →
      ∃ v ∈ (run H P).2.2.2, ∃ s ∈ scan dec 0 v.history.table (v.call.log ++ v.after),
        s.index < v.call.log.length ∧ siteHit dec bad s := by
  intro P hit
  have localized : VisitEvent dec bad H P [] := by
    dsimp only [P, experiment] at hit ⊢
    rw [originHit_seq] at hit
    rcases hit with head | tail
    · apply (visitEvent_seq dec bad H _ _ _).mpr
      exact Or.inl (localize_game dec bad H n c sample code provider nc pc adv
        0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv) _ head)
    · rw [originHit_seq, originHit_lift] at tail
      rcases tail with ⟨eq,_⟩ | impossible
      · cases eq
      · exact False.elim impossible
  obtain ⟨v,member,within⟩ := (visitEvent_iff dec bad H P []).mp localized
  rw [List.append_nil] at within
  obtain ⟨s,selected,small,hit⟩ := (prefixHit_scan dec bad v.call.log v.after v.history.table 0).mp within
  exact ⟨v,member,s,selected,by simpa using small,hit⟩

#check @visitEvent_iff
#print axioms visitEvent_iff
#check @visitEvent_lift_seq
#print axioms visitEvent_lift_seq
#check @visitEvent_seq
#print axioms visitEvent_seq
#check @localize_invoke
#print axioms localize_invoke
#check @localize_game
#print axioms localize_game
#check @operational_simulator_localization
#print axioms operational_simulator_localization
end AspisRR.VisitTrace
end
