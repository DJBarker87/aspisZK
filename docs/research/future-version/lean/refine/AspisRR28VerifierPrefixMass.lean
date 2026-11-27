import AspisRR28ResidualJoin
import AspisR33RowStarts40

/-! Conditional mass of starts IN the charged R33 verifier prefix, under an
arbitrary prior table and an arbitrary adaptive prior program. Later reads
are retained and may depend on the rows. This does not localize the larger
Round-27 full-log verifier-origin event to this prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VerifierPrefix
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisPerStep.WeightedFirstRead
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational AspisRR.LazyContext
variable {O : Type}
attribute [local instance] Classical.propDecidable

/-- Pure-terminal charged row prefix; all forty causal rows are retained. -/
def rows (D : LiteralByteProtocol.Decoder) (input : Input) : Program Bytes State (Unit × Bool) :=
  bind (AspisR33.Starts.verifier D input.stored (fun _ _ => true) input.statement input.proof)
    (fun ok => .done ((),ok))

theorem rows_mass (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    lazyMean (rows D input) T (fun r => indicator
      (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) ≤
      AspisRowStarts40.verifierCharge40 := by
  apply weighted_decoded_first_read_bound _ _ AspisCharge40.charge40
  · exact AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS
  · apply weightedReadsBound_of_traces
    intro H
    simpa only [rows, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true)
        (complete T H) input.statement input.proof T

/-- Log the charged prefix separately; retain all later reads on the same
oracle. The output is data, not a hit certificate or coverage premise. -/
def suffix (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State)
    (after : (Unit × Bool) → Program Bytes State O) :
    Program Bytes State (Table Bytes State × List (Bytes × State)) :=
  bind (track (rows D input) ⟨T,[],[]⟩) fun rh =>
    bind (after rh.1) fun _ => .done (T,rh.2.log)

def score (r : Table Bytes State × List (Bytes × State)) : ℚ :=
  indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
    (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.1 r.2)

/-- Exact law of analysis-only tracking under ANY incoming lazy table. -/
theorem track_output_law {R : Type} (P : Program Bytes State R) (h : History)
    (T : Table Bytes State) (f : R × History → ℚ) :
    lazyMean (track P h) T (fun r => f r.2) =
      lazyMean P T (fun r => f (r.2,⟨finalTable h.table r.1,h.log ++ r.1,h.replies⟩)) := by
  induction P generalizing h T with
  | done o => simp only [track, lazyMean, finalTable, List.foldl_nil, List.append_nil]
  | ask i next ih =>
      simp only [track, lazyMean]
      cases ht : T i with
      | some a =>
          simp only [ht]
          rw [ih]
          simp only [finalTable, List.foldl_cons, List.append_assoc, List.singleton_append]
      | none =>
          simp only [ht]
          apply AspisV8R19.OracleResampling.mean_congr
          intro a
          rw [ih]
          simp only [finalTable, List.foldl_cons, List.append_assoc, List.singleton_append]

/-- The row-prefix event has the same probability even with an arbitrary
oracle-valued continuation. It uses the table BEFORE the rows. -/
theorem suffix_mass (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State)
    (after : (Unit × Bool) → Program Bytes State O) :
    lazyMean (suffix D input T after) T (fun r => score r.2) ≤
      AspisRowStarts40.verifierCharge40 := by
  have same : lazyMean (suffix D input T after) T (fun r => score r.2) =
      lazyMean (rows D input) T (fun r => indicator
        (hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) := by
    unfold suffix
    rw [bind_law]
    simp only [bind_law, lazyMean, lazyMean_const]
    rw [track_output_law (rows D input) ⟨T,[],[]⟩ T (fun rh => score (T,rh.2.log))]
    rfl
  rw [same]
  exact rows_mass D input T

/-- Actual adaptive prior reads determine both input and table. -/
def campaign (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input)
    (after : Input → (Unit × Bool) → Program Bytes State O) :
    Program Bytes State (Table Bytes State × List (Bytes × State)) :=
  bind (track P ⟨emptyTable,[],[]⟩) fun ih => suffix D ih.1 ih.2.table (after ih.1)

/-- ONE verifierCharge40 under arbitrary adaptive prior work. There is no
query bound on the prior program or the later continuation. -/
theorem campaign_mass (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input)
    (after : Input → (Unit × Bool) → Program Bytes State O) :
    lazyMean (campaign D P after) emptyTable (fun r => score r.2) ≤
      AspisRowStarts40.verifierCharge40 := by
  unfold campaign
  rw [bind_law]
  have bound : lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable
      (fun r => lazyMean (suffix D r.2.1 r.2.2.table (after r.2.1))
        (finalTable emptyTable r.1) (fun s => score s.2)) ≤
      lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable
        (fun _ => AspisRowStarts40.verifierCharge40) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [track_eval]
    exact suffix_mass D (eval H P).2 (finalTable emptyTable (eval H P).1) (after (eval H P).2)
  simpa only [lazyMean_const] using bound

#check @track_output_law
#print axioms track_output_law
#check @rows_mass
#print axioms rows_mass
#check @suffix_mass
#print axioms suffix_mass
#check @campaign_mass
#print axioms campaign_mass
end AspisRR.VerifierPrefix
end
