import AspisRR26PaidAttachment

/-! Scope of the EXISTING sampler precondition. This is an interface
 diagnostic, not a counterexample to the selected client sampler or KSFail. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {O X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- ValidSample constrains only returned pairs. It permits ANY ordinary
oracle-query prefix, so it cannot by itself localize sampler addresses. -/
theorem valid_sample_prefix (P : Program Bytes State O) (x : Public) (w : Witness)
    (valid : LiteralProtocol.relation x w) :
    ValidSample (bind P (fun _ => .done (x,w))) := by
  induction P with
  | done o => exact valid
  | ask a next ih => exact ih

/-- publicOnly retains that prefix exactly, even under valid sampling. -/
theorem public_sample_prefix (P : Program Bytes State O) (x : Public) (w : Witness) :
    publicOnly (bind P (fun _ => .done (x,w))) = bind P (fun _ => .done x) := by
  induction P with
  | done o => rfl
  | ask a next ih =>
      simp only [AspisV8R19.OracleProgramOps.bind, publicOnly]
      congr 1; funext v; exact ih v

/-- A permitted valid sampler read may satisfy the canonical start predicate.
The premise is an explicit Start witness, not a KS failure witness or an
assertion about any real Rust sampler. Both paid and S-only substitutes lose
this arm even when the simulator itself makes no queries. -/
theorem valid_sampler_start
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (x : Public) (w : Witness) (valid : LiteralProtocol.relation x w)
    (a : Bytes) (f : Input) (H : Bytes → State)
    (start : AspisRR.MarkedMass.Start dec bad emptyTable a [(a,H a)]) :
    ValidSample (.ask a (fun _ => .done (x,w))) ∧
      let P := game (Tape := Unit)
        (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
        (fun _ _ h => .done (AspisRR.Repaired.abortRecord () h))
        (fun _ => ()) (fun _ => ()) (.prove_h 0 (fun _ => .output f))
        0 [] [] 0 ⟨emptyTable,[],[]⟩
      (eval H (erase P)).1 = [(a,H a)] ∧
      AspisRR.MarkedMass.Hit dec bad (mark (choose .sampler) P) emptyTable
        (eval H (erase P)).1 := by
  refine ⟨fun _ => valid,?_⟩
  exact ⟨rfl,Or.inl ⟨rfl,start⟩⟩

#check @valid_sample_prefix
#print axioms valid_sample_prefix
#check @public_sample_prefix
#print axioms public_sample_prefix
#check @valid_sampler_start
#print axioms valid_sampler_start
end AspisRR.VisitTrace
end
