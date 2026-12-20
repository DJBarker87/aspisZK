import F2NightReadCompare

/-! Charge the extra effective-answer sites of the explicit campaign
compiler. Embedded traces already contribute through the journal meters. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit AspisRR.RealWitnessGame
open AspisE2E.F2Count
open AspisE2E.F2Reduction (Inter)

variable {Q A : Type} [DecidableEq Q]

def directReadExtra (s : OracleState Q A) (q : Q) : Nat :=
  3 * (lookupAddress q s.patches).2

theorem directRead_site_sum {Public Request Publication Ctx : Type}
    (s : OracleState Q A) (H : Q → A) (q : Q) :
    (effectiveMetered s.patches H q).2 + (effectiveMetered s.patches H q).2 +
    (effectiveMetered s.patches H q).2 + (effectiveMetered s.patches H q).2 +
    (hitListMetered (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) s.patches .requester q).2 =
      readComparisons s q + directReadExtra s q := by
  simp only [effectiveMetered, hitListMetered, readComparisons, directReadExtra]
  omega

variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- The first counter records direct asks. The second adds the cost of
using the pre-read patches separately for the continuation and each store.
The ordinary journal already charges the logged answer and marker. -/
def compileJDirect (v : WView Q A Seed) (x0 : Public) :
    Explicit Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      OracleState Q A →
      Tree Ctx Request Public (PRun Public Request Publication Q A Ctx (Bool × Store × SimStore) × (Nat × Nat))
  | .stop b, _, st, ss, _, _, _, s => .done (⟨(b, st, ss), [], s⟩, 0, 0)
  | .ask q next, c, st, ss, i, j, o, s =>
    let toNext := effectiveMetered s.patches v.oracle q
    let toStore := effectiveMetered s.patches v.oracle q
    let toSimStore := effectiveMetered s.patches v.oracle q
    let toJournal := effectiveMetered s.patches v.oracle q
    let marker := hitListMetered s.patches .requester q
    push (compileJDirect v x0 (next toNext.1) c
      (RP.base.observeRead q toStore.1 st)
      (RP.base.simObserveRead q toSimStore.1 ss) i j o
      { s with reads := (q, .requester) :: s.reads }) fun z =>
      (⟨z.1.result, .inl (.read .requester q toJournal.1) ::
        (marker.1 ++ z.1.journal), z.1.final⟩,
        1 + z.2.1, (toNext.2 + toStore.2 + toSimStore.2) + z.2.2)
  | .call r deliver next, c, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .pub (c, r) fun ans =>
        let x := ans.getD x0
        let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
        push (compileJDirect v x0 (next (if deliver then some t.result.1 else none)) c st t.result.2 (i+1) j o t.final)
          fun z => (⟨z.1.result, .inl (.event (.request i r x)) :: .inl (.event (.checked i x true)) ::
            (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.1.journal)), z.1.final⟩, z.2)
    else
      push (compileJDirect v x0 (next (if deliver then some none else none)) c st ss (i+1) j o s) fun z =>
        (⟨z.1.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.1.journal, z.1.final⟩, z.2)
  | .prove x w next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (v.ownCoins o) else .done none) st ss)).runFrom v.oracle s
    push (compileJDirect v x0 (next t.result.1) c t.result.2.1 t.result.2.2 i j (o+1) t.final)
      fun z => (⟨z.1.result, t.journal ++ (.inl (.event (.ownReply x t.result.1)) :: z.1.journal),
        z.1.final⟩, z.2)
  | .submit code next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      v.oracle t.final
    push (compileJDirect v x0 (next u.result.1) c u.result.2.1 u.result.2.2 i (j+1) o u.final)
      fun z => (⟨z.1.result, t.journal ++ (u.journal ++
        (.inl (.event (.submitted j t.result.1 u.result.1)) :: z.1.journal)), z.1.final⟩, z.2)
  | .advance proposed next, c, st, ss, i, j, o, s =>
    push (compileJDirect v x0 next (E.contextStep c proposed) st ss i j o s)
      fun z => (⟨z.1.result, .inl (.event (.contextChanged (E.contextStep c proposed))) ::
        z.1.journal, z.1.final⟩, z.2)
  | .kdf x next, c, st, ss, i, j, o, s =>
    .kdf x (fun y => compileJDirect v x0 (next y) c st ss i j o s)

private theorem push_comp {R S T : Type}
    (t : Tree Ctx Request Public R) (f : R → S) (g : S → T) :
    push (push t f) g = push t (fun z => g (f z)) := by
  induction t with
  | done => rfl
  | pub _ _ ih | kdf _ _ ih => simp only [push, ih]

theorem compileJDirect_project (v : WView Q A Seed) (x0 : Public)
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    push (compileJDirect RP E v x0 p c st ss i j o s) Prod.fst =
      compileJ RP E v x0 p c st ss i j o s := by
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | ask q next ih =>
    simp only [compileJDirect, compileJ, effectiveMetered_fst, hitListMetered_fst]
    rw [← ih (effective s.patches v.oracle q), push_comp, push_comp]
  | call r deliver next ih =>
    simp only [compileJDirect, compileJ]
    split
    · simp only [push]
      congr 1
      funext ans
      rw [← ih, push_comp, push_comp]
    · rw [← ih, push_comp, push_comp]
  | prove _ _ _ ih | submit _ _ ih | advance _ _ ih =>
    simp only [compileJDirect, compileJ]
    rw [← ih, push_comp, push_comp]
  | kdf q next ih => simp only [compileJDirect, compileJ, push, ih]

variable (v : WView Q A Seed) (x0 : Public) (O : Ctx × Request → Option Public)
variable (F : Point → AspisE2E.WitnessHardnessN1.Key)

theorem compileJDirect_eval
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    let z := (compileJDirect RP E v x0 p c st ss i j o s).eval O F
    (z.1.1, z.2) = (compileJ RP E v x0 p c st ss i j o s).eval O F := by
  rw [← compileJDirect_project, tree_eval_push]

theorem compileJDirect_kdfQs
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    (compileJDirect RP E v x0 p c st ss i j o s).kdfQs O F =
      (compileJ RP E v x0 p c st ss i j o s).kdfQs O F := by
  rw [← compileJDirect_project, push_queries]

#print axioms directRead_site_sum
#print axioms compileJDirect_project
#print axioms compileJDirect_eval
#print axioms compileJDirect_kdfQs
end AspisE2E.F2Night
