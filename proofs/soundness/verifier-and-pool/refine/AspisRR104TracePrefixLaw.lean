import AspisRR104IndexedPrefixLaw

/-! Exact chronological observation on the same query tree. Completion
records retain their actual suffixes. No selector, acceptance restriction,
or coverage conclusion is included in this interpreter identity. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round104
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance

abbrev Observation (O : Type) := List (Bytes × State) × O ×
  List VisitTrace.Origin × List (Invocation SRun)

/-- Emit the whole chronological observation as a pure result on precisely
the original query tree. In particular, `after` is computed from the suffix,
not exposed early as a completed-call prefix datum. -/
def materialize {O : Type} : Trace SRun O → Program Bytes State (Observation O)
  | .done o => .done ([],o,[],[])
  | .ask origin a next => .ask a (fun v =>
      bind (materialize (next v)) (fun z =>
        .done ((a,v)::z.1,z.2.1,origin::z.2.2.1,z.2.2.2)))
  | .visit x h call next => bind (materialize next) (fun z =>
      .done (z.1,z.2.1,z.2.2.1,⟨x,h,call,z.1⟩::z.2.2.2))

/-- Exact full observation and exact query log; all origins, refused work,
cache hits, and private call data are retained. -/
theorem materialize_eval {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    eval H (materialize T) = ((run H T).1,run H T) := by
  induction T with
  | done o => rfl
  | ask origin a next ih =>
      simp only [materialize,eval,eval_bind,ih,List.append_nil,run]
  | visit x h call next ih =>
      simp only [materialize,eval_bind,ih,eval,List.append_nil,run]

/-- Deterministic-index disintegration for the actual chronological trace,
with an arbitrary score on the complete observation. This equality is an
interpreter theorem, not a new conditional-law premise. The score is not
restricted to a terminal public projection. -/
theorem trace_indexed_law {O : Type} (i : Nat) (T : Trace SRun O)
    (t : Table Bytes State) (score : Observation O → ℚ) :
    lazyMean (materialize T) t (fun r => score r.2) =
      lazyMean (stopAt i (materialize T) t) t (fun r =>
        match r.2 with
        | .inl o => score o
        | .inr (u,q) => lazyMean q u (fun s => score s.2)) := by
  rw [indexedPrefixDisintegration (Observation O) i (materialize T) t (fun r => score r.2)]
  apply Round102.lazyMean_eval_congr
  intro H
  cases (eval (complete t H) (stopAt i (materialize T) t)).2 with
  | inl o => rfl
  | inr pair =>
      rcases pair with ⟨u,q⟩
      rfl

#print axioms materialize_eval
#print axioms trace_indexed_law
end AspisRR.Round104
end
