import F2FacOracle
import F2LawConcrete

/-! Ordered provenance of the public statements actually handed out.
Only successful requests contribute, including repeated calls of the same row. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealStatement AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Law AspisR1.SpendRelation
open AspisE2E.F2Fac (Table answer routed)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.Multi ManySpend.RrFix

variable {R : Type}

def handedRequests (O : Unit → ManySpend.Request → Option AspisRR.Public) :
    Program (Unit × ManySpend.Request) (Option AspisRR.Public) R →
      List (ManySpend.Request × AspisRR.Public)
  | .done _ => []
  | .ask q k =>
    let a := O q.1 q.2
    (a.toList.map (Prod.mk q.2)) ++ handedRequests O (k a)

theorem handedRequests_projection (O : Unit → ManySpend.Request → Option AspisRR.Public)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R) :
    (handedRequests O p).map Prod.snd = (qeval O p).2 := by
  induction p with
  | done => rfl
  | ask q k ih =>
    simp only [handedRequests, qeval, List.map_append, ih]
    cases O q.1 q.2 <;> rfl

theorem handedRequests_answer (O : Unit → ManySpend.Request → Option AspisRR.Public)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R)
    (r : ManySpend.Request) (x : AspisRR.Public) (hx : (r, x) ∈ handedRequests O p) :
    O () r = some x := by
  induction p with
  | done => simp only [handedRequests, List.not_mem_nil] at hx
  | ask q k ih =>
    rcases q with ⟨⟨⟩, req⟩
    simp only [handedRequests, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨z, hz, he⟩ := List.mem_map.mp hx
      cases ha : O () req with
      | none => simp [ha] at hz
      | some ans =>
        simp only [ha, Option.toList_some, List.mem_singleton] at hz
        cases he
        exact ha.trans (congrArg some hz.symm)
    · exact ih _ hx

theorem answer_handed_routed (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R)
    (r : ManySpend.Request) (x : AspisRR.Public)
    (hx : (r, x) ∈ handedRequests (Function.curry (answer (routed cs hn))) p) :
    x = r.publicInput ∧ x = routed cs hn r.note := by
  have h := handedRequests_answer _ p r x hx
  change answer (routed cs hn) ((), r) = some x at h
  by_cases he : r.publicInput = routed cs hn r.note
  · have hx' : r.publicInput = x := by simpa only [answer, he, ite_true, Option.some.injEq] using h
    exact ⟨hx'.symm, hx'.symm.trans he⟩
  · simp only [answer, he, ite_false] at h
    cases h

/-- Every handed parsed statement comes from its actual request occurrence.
The compiler row is fixed by that request, regardless of repeated routes. -/
theorem handedParsed_routed (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R)
    (u : AspisRREnv.RealStatementTy)
    (hu : u ∈ ((qeval (Function.curry (answer (routed cs hn))) p).2).filterMap
      AspisRREnv.realSourceParser.parse) :
    ∃ r x, (r, x) ∈ handedRequests (Function.curry (answer (routed cs hn))) p ∧
      x = r.publicInput ∧ AspisRREnv.realSourceParser.parse (routed cs hn r.note) = some u := by
  rw [← handedRequests_projection] at hu
  obtain ⟨x, hx, hp⟩ := List.mem_filterMap.mp hu
  obtain ⟨⟨r, y⟩, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hrx, hroute⟩ := answer_handed_routed cs hn p r y hr
  exact ⟨r, y, hr, hrx, hroute ▸ hp⟩

/-- Reduce the handed-nullifier condition of the witness observation to the
compiled rows at requests that actually returned a parsed statement. -/
theorem firstObservation_honestNF_of_calledRows
    {Secrets Witness Publication Q A Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness ManySpend.Request Publication Q A Unit
      Store SimStore Seed Sample SimSample) [DecidableEq Q]
    (E : Environment AspisRR.Public Witness Publication Q A Unit Seed)
    (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness ManySpend.Request Publication Q A Unit)
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
    (d : Draw Secrets Q A Seed) (cs : List CompiledPayment) (hn : 0 < cs.length)
    (hO : Function.uncurry (pubOracle RP.base d.family) = answer (routed cs hn))
    {NU : Nat} (key : Fin NU → Key)
    (hRow : ∀ r x,
      (r, x) ∈ handedRequests (pubOracle RP.base d.family)
        (witnessAdversaryFirst RP E AspisRREnv.realSourceParser () x0 C extract (wview d)) →
      ∀ u, AspisRREnv.realSourceParser.parse (routed cs hn r.note) = some u →
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key j) salt) :
    ∀ u ∈ (firstObservation RP E AspisRREnv.realSourceParser () x0 C extract d).handed.filterMap
      AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key j) salt := by
  intro u hu
  have ho : pubOracle RP.base d.family = Function.curry (answer (routed cs hn)) := by
    funext c r
    exact congrFun hO (c, r)
  simp only [firstObservation, ho] at hu
  obtain ⟨r, x, hx, _, hp⟩ := handedParsed_routed cs hn _ u hu
  exact hRow r x (ho.symm ▸ hx) u hp

#print axioms handedRequests_projection
#print axioms handedRequests_answer
#print axioms answer_handed_routed
#print axioms handedParsed_routed
#print axioms firstObservation_honestNF_of_calledRows

end AspisE2E.F2Night
