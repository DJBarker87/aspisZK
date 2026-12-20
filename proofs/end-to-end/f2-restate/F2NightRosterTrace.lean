import F2NightTraceInput
import F2NightRowOccurrences
import F2NightParsedNullifier
import F2NightAuxObserved

/-! Compare the private compiler trace with the roster at the exact called row. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealStatement AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Fac (Matches answer routed typed)
open AspisE2E.F2Law
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep)
open ManySpend.Multi ManySpend.RrFix
open AspisR1.SpendRelation (Wspend)
open PTOP.R2L

/-- Successful compiler returns match the roster at the supplied positions
if the private input cells agree with those positions. -/
theorem trace_matches (c : CompiledPayment) (hc : I3.CompileReturn32 c.payment c.compiled)
    (nk : Key) (salts : List Key) (slot : Nat)
    (hk : traceInputKey c.compiled = nk)
    (hs : salts[slot]? = some (traceInputSalt c.compiled)) :
    Matches salts nk (typed c) (some slot) := by
  refine ⟨traceInputSalt c.compiled, hs, ?_⟩
  rw [← hk]
  exact compileReturn32_trace_nullifier c.payment c.compiled hc

theorem rowOccurrence_trace_nullifier {R : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : Program (Unit × ManySpend.Request) (Option AspisRR.Public) R)
    (i : Fin cs.length) (u : AspisRREnv.RealStatementTy)
    (ho : (i, some (some u)) ∈ rowOccurrences cs hn p)
    (hc : I3.CompileReturn32 cs[i].payment cs[i].compiled) :
    u.nullifier = R0P.nullifierHash (traceInputKey cs[i].compiled)
      (traceInputSalt cs[i].compiled) := by
  obtain ⟨r, _, _, hi, hp⟩ := rowOccurrences_origin cs hn p i u ho
  subst i
  exact typed_parse_nullifier _ _ u (compileReturn32_trace_nullifier _ _ hc) hp

/-- Derive the handed part of the witness law from the compiler return and
a roster lookup on each actual parsed occurrence. -/
theorem firstObservation_honestNF_of_traceRoster
    {Secrets Witness Publication Q A Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness ManySpend.Request Publication Q A Unit
      Store SimStore Seed Sample SimSample) [DecidableEq Q]
    (E : Environment AspisRR.Public Witness Publication Q A Unit Seed)
    (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness ManySpend.Request Publication Q A Unit)
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
    (d : Draw Secrets Q A Seed) (cs : List CompiledPayment) (hn : 0 < cs.length)
    (hO : Function.uncurry (pubOracle RP.base d.family) = answer (routed cs hn))
    {NU : Nat} (keys : Fin NU → Key) (salts : Fin NU → List Key)
    (hreturned : ∀ i : Fin cs.length, I3.CompileReturn32 cs[i].payment cs[i].compiled)
    (hRoster : ∀ i u, (i, some (some u)) ∈ rowOccurrences cs hn
        (witnessAdversaryFirst RP E AspisRREnv.realSourceParser () x0 C extract (wview d)) →
      ∃ (j : Fin NU) (slot : Nat), traceInputKey cs[i].compiled = keys j ∧
        (salts j)[slot]? = some (traceInputSalt cs[i].compiled)) :
    ∀ u ∈ (firstObservation RP E AspisRREnv.realSourceParser () x0 C extract d).handed.filterMap
      AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (keys j) salt := by
  intro u hu
  have ho : pubOracle RP.base d.family = Function.curry (answer (routed cs hn)) := by
    funext c r
    exact congrFun hO (c, r)
  simp only [firstObservation, ho] at hu
  rw [← rowOccurrences_parsed cs hn] at hu
  obtain ⟨⟨i, val⟩, hi, hv⟩ := List.mem_filterMap.mp hu
  cases val with
  | none => cases hv
  | some val =>
    cases val with
    | none => cases hv
    | some val =>
      change some val = some u at hv
      cases hv
      obtain ⟨j, _, hk, _⟩ := hRoster i u hi
      exact ⟨j, traceInputSalt cs[i].compiled,
        (rowOccurrence_trace_nullifier cs hn _ i u hi (hreturned i)).trans
          (congrArg (fun k => R0P.nullifierHash k (traceInputSalt cs[i].compiled)) hk)⟩

/-- Even a partial auxiliary readout of a challenged private compilation
invalidates uniform independence on a positive-mass fibre where it succeeds. -/
theorem no_keyUniformIndep_of_compilation_fibre {Ω Aux : Type}
    (law : Law Ω) (key : Ω → Key) (aux : Ω → Aux) (a : Aux)
    (c : I1.Compilation) (readout : Aux → Option I1.Compilation)
    (hpos : 0 < law.mass (fun ω => aux ω = a))
    (hread : readout a = some c)
    (hbind : ∀ entry ∈ law.weights, 0 < entry.2 → aux entry.1 = a →
      ∀ c', readout (aux entry.1) = some c' → traceInputKey c' = key entry.1) :
    ¬ KeyUniformIndep law key aux := by
  classical
  let k : Key := if traceInputKey c 0 = 0 then fun _ => 1 else fun _ => 0
  have hne : k ≠ traceInputKey c := by
    intro he
    have h0 := congrFun he (0 : Fin 8)
    by_cases hz : traceInputKey c 0 = 0
    · simp [k, hz] at h0
    · exact hz (by simpa [k, hz] using h0.symm)
  apply no_keyUniformIndep_of_excluded_fibre law key aux a k hpos
  intro entry hm hp ha hk
  exact hne (hk.symm.trans (hbind entry hm hp ha c (ha.symm ▸ hread)).symm)

#print axioms trace_matches
#print axioms rowOccurrence_trace_nullifier
#print axioms firstObservation_honestNF_of_traceRoster
#print axioms no_keyUniformIndep_of_compilation_fibre

end AspisE2E.F2Night
