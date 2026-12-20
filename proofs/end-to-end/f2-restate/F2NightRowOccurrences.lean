import F2NightCalledRows

/-! Keep every request occurrence when projecting a concrete public
execution onto the indices of the compiled rows. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open ManySpend.Multi ManySpend.RrFix
open AspisE2E.F2Fac (answer routed)
open AspisRR.RealWitnessGame

variable {R : Type}

/-- The reply is recorded before following the continuation that it selects. -/
def requestReplies (O : Unit → ManySpend.Request → Option AspisRR.Public) :
    Program (Unit × ManySpend.Request) (Option AspisRR.Public) R →
      List (ManySpend.Request × Option AspisRR.Public)
  | .done _ => []
  | .ask q k =>
    let a := O q.1 q.2
    (q.2, a) :: requestReplies O (k a)

theorem requestReplies_handed (O : Unit → ManySpend.Request → Option AspisRR.Public)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R) :
    (requestReplies O p).filterMap (fun e => e.2.map (Prod.mk e.1)) = handedRequests O p := by
  induction p with
  | done => rfl
  | ask q k ih =>
    simp only [requestReplies, handedRequests, List.filterMap_cons, ih]
    cases O q.1 q.2 <;> rfl

/-- Each index is computed from the request's note number. An outer
`none` records a refused answer. An inner `none` records parser failure. -/
def rowOccurrences (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R) :
    List (Fin cs.length × Option (Option AspisRREnv.RealStatementTy)) :=
  (requestReplies (Function.curry (answer (routed cs hn))) p).map fun e =>
    (fixedEntry cs.length hn e.1.note, e.2.map AspisRREnv.realSourceParser.parse)

theorem rowOccurrences_indices (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R) :
    (rowOccurrences cs hn p).map Prod.fst =
      (requestReplies (Function.curry (answer (routed cs hn))) p).map
        (fun e => fixedEntry cs.length hn e.1.note) := by
  rw [rowOccurrences, List.map_map]
  rfl

theorem rowOccurrences_parsed (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R) :
    (rowOccurrences cs hn p).filterMap (fun e => e.2.join) =
      ((qeval (Function.curry (answer (routed cs hn))) p).2).filterMap
        AspisRREnv.realSourceParser.parse := by
  let O := Function.curry (answer (routed cs hn))
  rw [← handedRequests_projection O p, ← requestReplies_handed O p]
  change ((requestReplies O p).map _).filterMap _ = _
  rw [List.filterMap_map, List.filterMap_map, List.filterMap_filterMap]
  congr 1
  funext e
  obtain ⟨r, a⟩ := e
  cases a <;> rfl

/-- A parsed occurrence points to the successful invocation's exact
routed request even when several requests select the same row. -/
theorem rowOccurrences_origin (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R)
    (i : Fin cs.length) (u : AspisRREnv.RealStatementTy)
    (h : (i, some (some u)) ∈ rowOccurrences cs hn p) :
    ∃ r x, (r, x) ∈ handedRequests (Function.curry (answer (routed cs hn))) p ∧
      i = fixedEntry cs.length hn r.note ∧
      AspisRREnv.realSourceParser.parse (routed cs hn r.note) = some u := by
  obtain ⟨⟨r, a⟩, hm, he⟩ := List.mem_map.mp h
  cases a with
  | none => cases he
  | some x =>
    have hh : (r, x) ∈ handedRequests (Function.curry (answer (routed cs hn))) p := by
      rw [← requestReplies_handed]
      apply List.mem_filterMap.mpr
      exact ⟨(r, some x), hm, rfl⟩
    have hr := (answer_handed_routed cs hn p r x hh).2
    exact ⟨r, x, hh, (congrArg Prod.fst he).symm,
      hr ▸ Option.some.inj (congrArg Prod.snd he)⟩

#print axioms requestReplies_handed
#print axioms rowOccurrences_indices
#print axioms rowOccurrences_parsed
#print axioms rowOccurrences_origin

end AspisE2E.F2Night
